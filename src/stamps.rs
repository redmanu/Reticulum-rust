// Reticulum License
//
// Copyright (c) 2016-2026 Mark Qvist
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// - The Software shall not be used in any kind of system which includes amongst
//   its functions the ability to purposefully do harm to human beings.
//
// - The Software shall not be used, directly or indirectly, in the creation of
//   an artificial intelligence, machine learning or language model training
//   dataset, including but not limited to any use that contributes to the
//   training or development of such a model or algorithm.
//
// - The above copyright notice and this permission notice shall be included in
//   all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

//! Reticulum 1.6 network stamps: a port of `RNS/Stamps.py` (RNS 1.6.2) and
//! of the stamp helpers in `RNS/Transport.py`, `RNS/Identity.py`,
//! `RNS/Destination.py` and `RNS/Link.py`.
//!
//! From 1.6.0 an RNS node drops announces, path requests and link requests
//! that do not carry a proof-of-work stamp of sufficient value:
//!
//! * an announce carries an 18-byte extension at the end of its app data,
//!   `0xC1 | flags | stamp(14) | lr_cost_frac | lr_cost_int`, whose stamp is
//!   mined over `destination_hash + public_key + name_hash` and must be worth
//!   the receiving interface's `destination_cost` (23.5 by default);
//! * a path request is `destination_hash | transport_id | tag | 0xC1 0x00 |
//!   stamp(14)` (64 bytes), the stamp mined over `destination_hash + tag` and
//!   worth `pr_cost` (15.8);
//! * a link request is unchanged on the wire: its ephemeral X25519 public key
//!   *is* the stamp, mined over `destination_hash + ephemeral Ed25519 key` and
//!   worth the link cost the destination announced (12.5 when none is known).
//!
//! Costs are fractional. They are carried as 8.8 fixed point ("fp", 1.0 is
//! 256), and a stamp of cost `c` is one whose `sha256(workblock + stamp)`,
//! read as a big-endian integer, is at most `2^(256-c)`, the fractional part
//! taken from the reference's authoritative mantissa table `TAB`. A stamp's
//! *value* is the largest cost it meets, floored onto the 1/256 grid.
//!
//! Network stamps use no workblock expansion (`expand_rounds=0`): the
//! workblock is the material itself. This module is separate from
//! `lxstamper`, whose LXMF stamps use integer costs, 32-byte stamps and
//! expanded workblocks.

use std::collections::{HashMap, VecDeque};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use once_cell::sync::Lazy;
use parking_lot::RwLock;
use rand::rngs::OsRng;
use rand::RngCore;
use sha2::{Digest, Sha256};
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret as X25519PrivateKey};

use crate::identity::full_hash;
use crate::{log, LOG_DEBUG, LOG_WARNING};

// ── Constants (RNS/Stamps.py, RNS/Identity.py, RNS/Transport.py) ─────────────

/// `Identity.STAMPLENGTH`: network stamps are 14 bytes.
pub const STAMPLENGTH: usize = 14;
/// `Identity.EXTHEADERLENGTH`: marker byte and flags byte.
pub const EXTHEADERLENGTH: usize = 2;
/// `Identity.LRCOSTLENGTH`: the announced link request cost, 8.8 fixed point.
pub const LRCOSTLENGTH: usize = 2;
/// `Identity.EXTPAYLOADLENGTH`: the 18 bytes an announce's app data ends in.
pub const EXTPAYLOADLENGTH: usize = EXTHEADERLENGTH + STAMPLENGTH + LRCOSTLENGTH;
/// `Identity.EXTPAYLOADMARKER`, a byte never used at a msgpack object boundary.
pub const EXTPAYLOADMARKER: u8 = 0xC1;

/// `Transport.PR_EXT_HEADERLENGTH`.
pub const PR_EXT_HEADERLENGTH: usize = 2;
/// `Transport.PR_EXT_PAYLOADLENGTH`.
pub const PR_EXT_PAYLOADLENGTH: usize = PR_EXT_HEADERLENGTH + STAMPLENGTH;
/// The flags byte of a path request stamped by its originator.
pub const PR_EXT_FLAG_STAMPED: u8 = 0x00;
/// The flags byte a stamp-aware relay puts on a path request it forwards
/// for a node that did not stamp it (`Transport.path_request`); the stamp is
/// then 14 zero bytes, which no enforcing node accepts.
pub const PR_EXT_FLAG_LENIENT_RELAY: u8 = 0xFF;

/// `Transport.STAMP_COST_CAP`.
pub const STAMP_COST_CAP: u32 = 100;
/// `Transport.LINK_COST_CAP`.
pub const LINK_COST_CAP: f64 = 40.0;

pub const MANTISSA_BITS: u32 = 33;
pub const COST_FP_BITS: u32 = 8;
pub const COST_FP: u32 = 1 << COST_FP_BITS;

/// `Stamps.POOLING_THRESHOLD_COST`: below this, hash stamps are searched on
/// the calling thread.
const POOLING_THRESHOLD_COST_FP: u32 = 14 * COST_FP;
/// `Stamps.KEYSTAMP_POOLING_THRESHOLD`.
const KEYSTAMP_POOLING_THRESHOLD_FP: u32 = 10 * COST_FP;
/// `Stamps.STOP_CHECK_INTERVAL`.
const STOP_CHECK_INTERVAL: u32 = 64;

pub const TAB_DIGEST: &str = "55ba3ce1df224895b0dfdc102eb4359fc2f5a7efefee68df0cc90c8a8ac24f48";

/// `Stamps.TAB`: `TAB[f] = floor(2^33 * 2^(f/256))`, f = 0..255. Copied
/// from the reference, which calls these values authoritative and not to be
/// computed; `the_mantissa_table_is_the_reference_table` checks the digest
/// the reference asserts.
pub const TAB: [u64; 256] = [
    0x200000000, 0x201635f4b, 0x202c7b53f, 0x2042d0287, 0x2059347ce, 0x206fa85c2,
    0x20862bd0d, 0x209cbee5e, 0x20b361a62, 0x20ca141c7, 0x20e0d653b, 0x20f7a856e,
    0x210e8a30e, 0x21257becc, 0x213c7d958, 0x21538f363, 0x216ab0d9f, 0x2181e28bc,
    0x21992456e, 0x21b076467, 0x21c7d865a, 0x21df4abfb, 0x21f6cd5ff, 0x220e6051a,
    0x222603a02, 0x223db756b, 0x22557b80d, 0x226d5029e, 0x2285355d5, 0x229d2b269,
    0x22b531914, 0x22cd48a8e, 0x22e57078f, 0x22fda90d2, 0x2315f2711, 0x232e4cb06,
    0x2346b7d6d, 0x235f33f02, 0x2377c1080, 0x23905f2a5, 0x23a90e62d, 0x23c1cebd6,
    0x23daa045f, 0x23f383087, 0x240c7710c, 0x24257c6af, 0x243e9322f, 0x2457bb44f,
    0x2470f4dce, 0x248a3ff70, 0x24a39c9f6, 0x24bd0ae23, 0x24d68acbc, 0x24f01c683,
    0x2509bfc3e, 0x252374eb2, 0x253d3bea3, 0x255714cda, 0x2570ffa1b, 0x258afc72e,
    0x25a50b4dc, 0x25bf2c3ec, 0x25d95f527, 0x25f3a4957, 0x260dfc146, 0x262865dbd,
    0x2642e1f89, 0x265d70775, 0x26781164c, 0x2692c4cdc, 0x26ad8abf2, 0x26c86345b,
    0x26e34e6e7, 0x26fe4c463, 0x27195cda0, 0x27348036e, 0x274fb669c, 0x276aff7fd,
    0x27865b862, 0x27a1ca89d, 0x27bd4c982, 0x27d8e1be3, 0x27f48a095, 0x28104586c,
    0x282c1443e, 0x2847f64e1, 0x2863ebb2a, 0x287ff47f0, 0x289c10c0c, 0x28b840854,
    0x28d483da3, 0x28f0dacd1, 0x290d456b8, 0x2929c3c32, 0x294655e1a, 0x2962fbd4d,
    0x297fb5aa6, 0x299c83702, 0x29b96533f, 0x29d65b03b, 0x29f364ed3, 0x2a1082fe8,
    0x2a2db5459, 0x2a4afbd07, 0x2a6856ad3, 0x2a85c5e9e, 0x2aa34994b, 0x2ac0e1bbd,
    0x2ade8e6d6, 0x2afc4fb7c, 0x2b1a25a92, 0x2b38104ff, 0x2b560fba9, 0x2b7423f75,
    0x2b924d14b, 0x2bb08b213, 0x2bcede2b5, 0x2bed4641b, 0x2c0bc372e, 0x2c2a55cd9,
    0x2c48fd607, 0x2c67ba3a3, 0x2c868c699, 0x2ca573fd7, 0x2cc47104a, 0x2ce3838e1,
    0x2d02aba89, 0x2d21e9633, 0x2d413cccf, 0x2d60a5f4e, 0x2d8024ea1, 0x2d9fb9bba,
    0x2dbf6478c, 0x2ddf2530b, 0x2dfefbf2a, 0x2e1ee8cde, 0x2e3eebd1d, 0x2e5f050dd,
    0x2e7f34914, 0x2e9f7a6ba, 0x2ebfd6ac8, 0x2ee049635, 0x2f00d29fb, 0x2f2172715,
    0x2f4228e7d, 0x2f62f612e, 0x2f83da026, 0x2fa4d4c5f, 0x2fc5e66d9, 0x2fe70f092,
    0x30084ea87, 0x3029a55ba, 0x304b13329, 0x306c983d7, 0x308e348c4, 0x30afe82f3,
    0x30d1b3368, 0x30f395b26, 0x31158fb31, 0x3137a148f, 0x3159ca845, 0x317c0b75a,
    0x319e642d6, 0x31c0d4bc1, 0x31e35d322, 0x3205fda05, 0x3228b6172, 0x324b86a75,
    0x326e6f619, 0x32917056b, 0x32b489979, 0x32d7bb34e, 0x32fb053fb, 0x331e67c8f,
    0x3341e2e19, 0x3365769aa, 0x338923054, 0x33ace8329, 0x33d0c633c, 0x33f4bd1a0,
    0x3418ccf6b, 0x343cf5db1, 0x346137d89, 0x348593008, 0x34aa07647, 0x34ce9515e,
    0x34f33c266, 0x3517fca78, 0x353cd6aaf, 0x3561ca426, 0x3586d77fa, 0x35abfe747,
    0x35d13f32b, 0x35f699cc4, 0x361c0e531, 0x36419cd93, 0x366745709, 0x368d082b6,
    0x36b2e51bc, 0x36d8dc53e, 0x36feede5f, 0x372519e44, 0x374b60614, 0x3771c16f3,
    0x37983d209, 0x37bed387e, 0x37e584b7a, 0x380c50c28, 0x383337bb0, 0x385a39b3f,
    0x388156bff, 0x38a88ef1f, 0x38cfe25ca, 0x38f751131, 0x391edb280, 0x394680aea,
    0x396e41b9d, 0x39961e5cd, 0x39be16aab, 0x39e62ab6b, 0x3a0e5a940, 0x3a36a6561,
    0x3a5f0e101, 0x3a8791d59, 0x3ab031b9f, 0x3ad8edd0c, 0x3b01c62d9, 0x3b2abae3f,
    0x3b53cc07b, 0x3b7cf9ac7, 0x3ba643e60, 0x3bcfaac83, 0x3bf92e66f, 0x3c22ced63,
    0x3c4c8c29e, 0x3c7666762, 0x3ca05dcf1, 0x3cca7248c, 0x3cf4a3f78, 0x3d1ef2ef9,
    0x3d495f454, 0x3d73e90cf, 0x3d9e905b1, 0x3dc955443, 0x3df437dcc, 0x3e1f38396,
    0x3e4a566ed, 0x3e759291b, 0x3ea0ecb6d, 0x3ecc64f31, 0x3ef7fb5b3, 0x3f23b0044,
    0x3f4f83033, 0x3f7b746d2, 0x3fa784571, 0x3fd3b2d65,
];

// ── Settings (RNS/Transport.py class attributes, [stamps] config) ────────────

/// The network stamp settings, the class attributes of `RNS.Transport` that
/// the `[stamps]` config section sets. Defaults are the reference's.
#[derive(Clone, Debug, PartialEq)]
pub struct StampSettings {
    /// `STAMPS_ENABLED`: check for and validate stamps on announces and path
    /// requests.
    pub stamps_enabled: bool,
    /// `STAMPS_ENFORCED`: drop announces and path requests without a
    /// sufficient stamp.
    pub stamps_enforced: bool,
    /// `LR_STAMPS_ENFORCED`: refuse link requests to our destinations whose
    /// key is not worth the destination's link cost.
    pub lr_stamps_enforced: bool,
    /// `STAMP_DESTINATIONS`: stamp the announces of our destinations.
    pub stamp_destinations: bool,
    /// `STAMP_PRS`: stamp the path requests we originate.
    pub stamp_prs: bool,
    /// `STAMP_LRS`: stamp the link requests we send.
    pub stamp_lrs: bool,
    /// `ALWAYS_STAMP_LRS`: stamp a link request at `lr_cost` when the
    /// destination has announced no cost.
    pub always_stamp_lrs: bool,
    /// `DESTINATION_COST`: required value of a received announce's stamp.
    pub destination_cost: f64,
    /// `DESTINATION_VALUE`: value our destination stamps are mined at.
    pub destination_value: f64,
    /// `PR_COST`: required value of a received path request's stamp.
    pub pr_cost: f64,
    /// `PR_VALUE`: value our path request stamps are mined at.
    pub pr_value: f64,
    /// `LR_COST`: link cost our destinations announce and require when none
    /// is set, and the cost we stamp at for a destination that announced
    /// none.
    pub lr_cost: f64,
    /// `LINK_STAMP_TIMEOUT`, seconds.
    pub link_stamp_timeout: f64,
    /// `PR_STAMP_TIMEOUT`, seconds.
    pub pr_stamp_timeout: f64,
    /// `Stamps.MAX_WORKERS`: cap on search threads (None: as many as the
    /// reference would start processes).
    pub max_workers: Option<usize>,
}

impl Default for StampSettings {
    /// The reference's defaults. In this crate's own unit tests (debug
    /// builds, where every announcing destination would otherwise mine a
    /// 25.0 stamp and every link a 12.5 key) the destination and link costs
    /// are lowered; tests of those values use `StampSettings::reference()`.
    fn default() -> Self {
        let mut s = Self::reference();
        if cfg!(test) {
            s.destination_cost = 8.0;
            s.destination_value = 8.0;
            s.lr_cost = 4.0;
        }
        s
    }
}

impl StampSettings {
    /// `RNS.Transport`'s defaults in RNS 1.6.2.
    pub fn reference() -> Self {
        StampSettings {
            stamps_enabled: true,
            stamps_enforced: true,
            lr_stamps_enforced: true,
            stamp_destinations: true,
            stamp_prs: true,
            stamp_lrs: true,
            always_stamp_lrs: true,
            destination_cost: 23.5,
            destination_value: 25.0,
            pr_cost: 15.8,
            pr_value: 15.8,
            lr_cost: 12.5,
            link_stamp_timeout: 15.0,
            pr_stamp_timeout: 15.0,
            max_workers: None,
        }
    }
}

static SETTINGS: Lazy<RwLock<StampSettings>> = Lazy::new(|| RwLock::new(StampSettings::default()));

/// A copy of the current network stamp settings.
pub fn settings() -> StampSettings {
    SETTINGS.read().clone()
}

/// Change the network stamp settings.
pub fn update_settings(f: impl FnOnce(&mut StampSettings)) {
    f(&mut SETTINGS.write());
}

fn clamp_cost(v: f64, cap: f64) -> f64 {
    if v.is_nan() { 0.0 } else { v.max(0.0).min(cap) }
}

/// Apply a `[stamps]` config section the way `Reticulum.__apply_config`
/// does: costs and values clamped to the caps, timeouts at least 20 ms.
///
/// DEPARTURE: the reference only ever switches the booleans *on* from the
/// config (`if value == True`), so `enforce_stamps = no` is a no-op there.
/// Here a boolean set to `no` switches the behaviour off, so a deployment
/// can choose to stay reachable from pre-1.6 nodes.
pub fn apply_config_section(section: &crate::config::ConfigSection) {
    update_settings(|s| read_config_section(s, section));
}

/// The settings a `[stamps]` section makes of `s` (see `apply_config_section`).
pub fn read_config_section(s: &mut StampSettings, section: &crate::config::ConfigSection) {
    {
        if let Some(v) = section.get_bool("enforce_stamps") {
            s.stamps_enforced = v;
            s.lr_stamps_enforced = v;
        }
        if let Some(v) = section.get_bool("stamp_destinations") { s.stamp_destinations = v; }
        if let Some(v) = section.get_bool("stamp_prs") { s.stamp_prs = v; }
        if let Some(v) = section.get_bool("stamp_lrs") { s.stamp_lrs = v; }
        if let Some(v) = section.get_bool("always_stamp_lrs") { s.always_stamp_lrs = v; }
        let cap = STAMP_COST_CAP as f64;
        if let Some(v) = section.get_float("destination_cost") { s.destination_cost = clamp_cost(v, cap); }
        if let Some(v) = section.get_float("destination_value") { s.destination_value = clamp_cost(v, cap); }
        if let Some(v) = section.get_float("pr_cost") { s.pr_cost = clamp_cost(v, cap); }
        if let Some(v) = section.get_float("pr_value") { s.pr_value = clamp_cost(v, cap); }
        if let Some(v) = section.get_float("lr_cost") { s.lr_cost = clamp_cost(v, LINK_COST_CAP); }
        if let Some(v) = section.get_float("lr_stamp_timeout") { s.link_stamp_timeout = v.max(0.020); }
        if let Some(v) = section.get_float("pr_stamp_timeout") { s.pr_stamp_timeout = v.max(0.020); }
        if let Some(v) = section.get_int("max_workers") { s.max_workers = Some(v.max(1) as usize); }
    }
}

// ── Fixed point (Stamps.py "Fixed-point Helpers") ────────────────────────────

/// `cost_to_fp`: `floor(cost * 256 + 0.5)`, clamped to `[0, cap * 256]`.
pub fn cost_to_fp(cost: f64) -> u32 {
    if cost.is_nan() { return 0; }
    let v = (cost * COST_FP as f64 + 0.5).floor();
    let cap = (STAMP_COST_CAP * COST_FP) as f64;
    v.max(0.0).min(cap) as u32
}

/// `fp_to_bytes`: integer part, then fractional part.
pub fn fp_to_bytes(fp: u32) -> [u8; 2] {
    [((fp >> COST_FP_BITS) & 0xFF) as u8, (fp & 0xFF) as u8]
}

pub fn cost_to_bytes(cost: f64) -> [u8; 2] {
    fp_to_bytes(cost_to_fp(cost))
}

pub fn fp_from_bytes(b: [u8; 2]) -> u32 {
    ((b[0] as u32) << COST_FP_BITS) | b[1] as u32
}

pub fn cost_from_fp(fp: u32) -> f64 {
    fp as f64 / COST_FP as f64
}

pub fn cost_from_bytes(b: [u8; 2]) -> f64 {
    cost_from_fp(fp_from_bytes(b))
}

/// `quantize_cost`: a cost as it is once on the 1/256 grid.
pub fn quantize_cost(cost: f64) -> f64 {
    cost_from_fp(cost_to_fp(cost))
}

/// `target_from_fp`: `(TAB[f] << i) >> 33` with `i, f = divmod(256*256 - fp,
/// 256)`, as a 33-byte big-endian integer (the target for cost 0 is 2^256).
pub fn target_from_fp(fp: u32) -> [u8; 33] {
    let fp = fp.min(STAMP_COST_CAP * COST_FP);
    let rem = 256 * COST_FP - fp;
    let i = rem / COST_FP;
    let f = (rem % COST_FP) as usize;
    // With the cost capped at 100, i >= 156, so the right shift by 33 is a
    // left shift by i - 33 that loses no bits.
    debug_assert!(i >= MANTISSA_BITS);
    let s = i - MANTISSA_BITS;
    let byte_shift = (s / 8) as usize;
    let w = (TAB[f] as u128) << (s % 8);
    let mut target = [0u8; 33];
    for k in 0..16usize {
        let byte = ((w >> (8 * k)) & 0xFF) as u8;
        if byte == 0 { continue; }
        let idx = 32 - byte_shift - k;
        target[idx] |= byte;
    }
    target
}

pub fn target_from_cost(cost: f64) -> [u8; 33] {
    target_from_fp(cost_to_fp(cost))
}

#[inline]
fn hash_meets_target(hash: &[u8], target: &[u8; 33]) -> bool {
    // hash <= target, the hash read as a 256-bit big-endian integer.
    if target[0] != 0 { return true; }
    hash <= &target[1..]
}

/// `stamp_valid(stamp, target_cost, workblock)`.
pub fn stamp_valid(stamp: &[u8], target_cost: f64, workblock: &[u8]) -> bool {
    let target = target_from_cost(target_cost);
    let mut material = Vec::with_capacity(workblock.len() + stamp.len());
    material.extend_from_slice(workblock);
    material.extend_from_slice(stamp);
    hash_meets_target(&full_hash(&material), &target)
}

/// `stamp_value(workblock, stamp)` in fixed point.
pub fn stamp_value_fp(workblock: &[u8], stamp: &[u8]) -> u32 {
    let mut material = Vec::with_capacity(workblock.len() + stamp.len());
    material.extend_from_slice(workblock);
    material.extend_from_slice(stamp);
    let product = full_hash(&material);

    let mut lz = 0u32;
    for byte in product.iter() {
        if *byte == 0 { lz += 8; } else { lz += byte.leading_zeros(); break; }
    }
    if lz >= 256 { return 256 * COST_FP; }

    // The 34 bits from the leading one down (zero-filled past the end, which
    // is the reference's left shift for a product shorter than 34 bits).
    let start = (lz / 8) as usize;
    let mut window = [0u8; 16];
    for (k, slot) in window.iter_mut().enumerate() {
        if start + k < product.len() { *slot = product[start + k]; }
    }
    let w = u128::from_be_bytes(window) << (lz % 8);
    let mn = (w >> (128 - (MANTISSA_BITS + 1))) as u64;

    let climb = TAB.partition_point(|&t| t <= mn) as u32;
    ((lz + 1) << COST_FP_BITS) - climb
}

/// `stamp_value(workblock, stamp)`: the largest cost the stamp meets.
pub fn stamp_value(workblock: &[u8], stamp: &[u8]) -> f64 {
    cost_from_fp(stamp_value_fp(workblock, stamp))
}

// ── Search (Stamps.py generate_stamp, generate_stamped_key) ──────────────────

static ACTIVE_JOBS: Lazy<Mutex<HashMap<Vec<u8>, Arc<AtomicBool>>>> =
    Lazy::new(|| Mutex::new(HashMap::new()));

/// `Stamps.cancel_work`: stop the search running for `job_id`.
pub fn cancel_work(job_id: &[u8]) -> bool {
    if let Ok(jobs) = ACTIVE_JOBS.lock() {
        if let Some(flag) = jobs.get(job_id) {
            flag.store(true, Ordering::SeqCst);
            return true;
        }
    }
    false
}

fn worker_count(pooled: bool) -> usize {
    if !pooled { return 1; }
    let cores = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let jobs = if cores <= 12 { cores } else { cores / 2 };
    match settings().max_workers {
        Some(max) if jobs > max => max.max(1),
        _ => jobs.max(1),
    }
}

/// Extra search threads in use across the whole process. Every search keeps
/// its calling thread; the extra threads of all concurrent searches together
/// stay within `worker_count(true) - 1`, so N simultaneous jobs cannot spawn
/// N x cores threads. Ported from WickedBravus/Reticulum-rust (rns-1.6.2,
/// `WorkerBudgetGuard`).
static ACTIVE_STAMP_WORKERS: AtomicUsize = AtomicUsize::new(0);

struct WorkerBudgetGuard { reserved_extra: usize }

impl WorkerBudgetGuard {
    fn acquire(requested: usize, global_cap: usize) -> (usize, Self) {
        if requested <= 1 || global_cap <= 1 { return (1, Self { reserved_extra: 0 }); }
        let max_extra = requested - 1;
        let cap_extra = global_cap - 1;
        loop {
            let cur = ACTIVE_STAMP_WORKERS.load(Ordering::Relaxed);
            if cur >= cap_extra { return (1, Self { reserved_extra: 0 }); }
            let want = max_extra.min(cap_extra - cur);
            if ACTIVE_STAMP_WORKERS
                .compare_exchange_weak(cur, cur + want, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
            {
                return (1 + want, Self { reserved_extra: want });
            }
        }
    }
}

impl Drop for WorkerBudgetGuard {
    fn drop(&mut self) {
        if self.reserved_extra > 0 {
            ACTIVE_STAMP_WORKERS.fetch_sub(self.reserved_extra, Ordering::Release);
        }
    }
}

/// Run `worker` on `workers` threads until one returns a result, the job is
/// cancelled or the deadline passes. Each worker gets the shared stop flag
/// and a counter to add its rounds to.
fn run_search<T, F>(job_id: &[u8], workers: usize, timeout: Option<Duration>, worker: F) -> (Option<T>, u64)
where
    T: Send,
    F: Fn(&AtomicBool, Option<Instant>, &AtomicU64) -> Option<T> + Sync,
{
    let stop = Arc::new(AtomicBool::new(false));
    if let Ok(mut jobs) = ACTIVE_JOBS.lock() {
        if jobs.contains_key(job_id) {
            log(&format!("Duplicate stamp generation job for {}", crate::hexrep(job_id, false)), LOG_WARNING, false, false);
            return (None, 0);
        }
        jobs.insert(job_id.to_vec(), Arc::clone(&stop));
    }
    let (workers, _budget) = WorkerBudgetGuard::acquire(workers, worker_count(true));
    let deadline = timeout.map(|t| Instant::now() + t);
    let rounds = AtomicU64::new(0);

    let result = if workers <= 1 {
        worker(&stop, deadline, &rounds)
    } else {
        let found: Mutex<Option<T>> = Mutex::new(None);
        thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    if let Some(r) = worker(&stop, deadline, &rounds) {
                        let mut slot = found.lock().unwrap();
                        if slot.is_none() { *slot = Some(r); }
                        stop.store(true, Ordering::SeqCst);
                    }
                });
            }
        });
        found.into_inner().unwrap()
    };

    if let Ok(mut jobs) = ACTIVE_JOBS.lock() { jobs.remove(job_id); }
    (result, rounds.load(Ordering::Relaxed))
}

#[inline]
fn should_stop(stop: &AtomicBool, deadline: Option<Instant>) -> bool {
    stop.load(Ordering::Relaxed) || deadline.map_or(false, |d| Instant::now() >= d)
}

/// `Stamps.generate_stamp(material, stamp_cost, expand_rounds=0, size)`:
/// mine a detached stamp of `size` bytes over `material`.
///
/// Returns the stamp and its value, or None when the job was cancelled,
/// timed out or the cost is outside `[0, STAMP_COST_CAP]`. The reference
/// draws every candidate from `os.urandom`; here each worker starts from a
/// random candidate and counts up, which gives candidates no worse and keeps
/// the search to one hash per round. The stamp is the same kind of object:
/// any bytes whose hash with the material meets the target.
pub fn generate_stamp(material: &[u8], stamp_cost: f64, size: usize, timeout: Option<Duration>) -> Option<(Vec<u8>, f64)> {
    if !(0.0..=STAMP_COST_CAP as f64).contains(&stamp_cost) { return None; }
    let cost_fp = cost_to_fp(stamp_cost);
    let target = target_from_fp(cost_fp);
    let workers = worker_count(cost_fp >= POOLING_THRESHOLD_COST_FP);
    let started = Instant::now();
    let prefix = Sha256::new_with_prefix(material);

    let (stamp, rounds) = run_search(material, workers, timeout, |stop, deadline, rounds| {
        let mut candidate = vec![0u8; size];
        OsRng.fill_bytes(&mut candidate);
        let mut local = 0u64;
        loop {
            for _ in 0..STOP_CHECK_INTERVAL {
                for byte in candidate.iter_mut() {
                    *byte = byte.wrapping_add(1);
                    if *byte != 0 { break; }
                }
                local += 1;
                let hash = prefix.clone().chain_update(&candidate).finalize();
                if hash_meets_target(&hash, &target) {
                    rounds.fetch_add(local, Ordering::Relaxed);
                    return Some(candidate);
                }
            }
            if should_stop(stop, deadline) {
                rounds.fetch_add(local, Ordering::Relaxed);
                return None;
            }
        }
    });

    let elapsed = started.elapsed().as_secs_f64();
    match stamp {
        Some(stamp) => {
            let value = stamp_value(material, &stamp);
            log(&format!("Stamp with value {} generated in {:.3}s, {} rounds, {} workers", value, elapsed, rounds, workers),
                LOG_DEBUG, false, false);
            Some((stamp, value))
        }
        None => {
            log(&format!("Stamp generation aborted or failed after {:.3}s, {} rounds", elapsed, rounds), LOG_DEBUG, false, false);
            None
        }
    }
}

/// A stamped X25519 key: the private key bytes, its public key (the stamp)
/// and the stamp's value.
#[derive(Clone, Debug)]
pub struct StampedKey {
    pub private_bytes: [u8; 32],
    pub public_bytes: [u8; 32],
    pub value: f64,
}

/// `Stamps.generate_stamped_key(material, stamp_cost)`: an X25519 keypair
/// whose public key is a stamp of `stamp_cost` over `material`.
pub fn generate_stamped_key(material: &[u8], stamp_cost: f64, timeout: Option<Duration>) -> Option<StampedKey> {
    if !(0.0..=STAMP_COST_CAP as f64).contains(&stamp_cost) { return None; }
    let cost_fp = cost_to_fp(stamp_cost);
    let target = target_from_fp(cost_fp);
    let workers = worker_count(cost_fp >= KEYSTAMP_POOLING_THRESHOLD_FP);
    let started = Instant::now();
    let prefix = Sha256::new_with_prefix(material);

    let (key, rounds) = run_search(material, workers, timeout, |stop, deadline, rounds| {
        let mut local = 0u64;
        loop {
            if should_stop(stop, deadline) {
                rounds.fetch_add(local, Ordering::Relaxed);
                return None;
            }
            let mut private_bytes = [0u8; 32];
            OsRng.fill_bytes(&mut private_bytes);
            let public = X25519PublicKey::from(&X25519PrivateKey::from(private_bytes));
            local += 1;
            let hash = prefix.clone().chain_update(public.as_bytes()).finalize();
            if hash_meets_target(&hash, &target) {
                rounds.fetch_add(local, Ordering::Relaxed);
                return Some((private_bytes, *public.as_bytes()));
            }
        }
    });

    let elapsed = started.elapsed().as_secs_f64();
    match key {
        Some((private_bytes, public_bytes)) => {
            let value = stamp_value(material, &public_bytes);
            log(&format!("Stamped key with value {} generated in {:.3}s, {} rounds, {} workers", value, elapsed, rounds, workers),
                LOG_DEBUG, false, false);
            Some(StampedKey { private_bytes, public_bytes, value })
        }
        None => {
            log(&format!("Stamped key generation aborted or failed after {:.3}s, {} rounds", elapsed, rounds), LOG_DEBUG, false, false);
            None
        }
    }
}

// ── Path requests (RNS/Transport.py "Path Request Helpers") ──────────────────

/// `Transport.PR_LENGTH`: `destination_hash | transport_id | tag`.
pub const PR_LENGTH: usize = 3 * crate::reticulum::TRUNCATED_HASHLENGTH / 8;
/// `Transport.PR_STAMPED_LENGTH`.
pub const PR_STAMPED_LENGTH: usize = PR_LENGTH + PR_EXT_PAYLOADLENGTH;
/// `Transport.PR_LEGACY_LENGTH`.
pub const PR_LEGACY_LENGTH: usize = 2 * crate::reticulum::TRUNCATED_HASHLENGTH / 8;

/// A path request as `Transport.parse_path_request` reads it.
#[derive(Clone, Debug, PartialEq)]
pub struct ParsedPathRequest {
    pub destination_hash: Vec<u8>,
    pub transport_id: Option<Vec<u8>>,
    pub tag: Vec<u8>,
    pub ext_payload: Option<Vec<u8>>,
}

/// `Transport.parse_path_request`. None for a tagless request.
pub fn parse_path_request(data: &[u8]) -> Option<ParsedPathRequest> {
    let dl = crate::reticulum::TRUNCATED_HASHLENGTH / 8;
    if data.len() < dl { return None; }
    let destination_hash = data[..dl].to_vec();
    if data.len() == PR_STAMPED_LENGTH {
        Some(ParsedPathRequest {
            destination_hash,
            transport_id: Some(data[dl..dl * 2].to_vec()),
            tag: data[dl * 2..dl * 3].to_vec(),
            ext_payload: Some(data[dl * 3..].to_vec()),
        })
    } else if data.len() > dl * 2 {
        let mut tag = data[dl * 2..].to_vec();
        tag.truncate(dl);
        Some(ParsedPathRequest { destination_hash, transport_id: Some(data[dl..dl * 2].to_vec()), tag, ext_payload: None })
    } else if data.len() > dl {
        Some(ParsedPathRequest { destination_hash, transport_id: None, tag: data[dl..].to_vec(), ext_payload: None })
    } else {
        None
    }
}

/// `Transport.pr_stamp_material`.
pub fn pr_stamp_material(destination_hash: &[u8], tag: &[u8]) -> Vec<u8> {
    [destination_hash, tag].concat()
}

/// `Transport.validate_pr_stamp`.
pub fn validate_pr_stamp(stamp: &[u8], destination_hash: &[u8], tag: &[u8], required_value: f64) -> bool {
    if stamp.len() != STAMPLENGTH { return false; }
    stamp_valid(stamp, required_value, &pr_stamp_material(destination_hash, tag))
}

/// The outcome of the stamp check `Transport.inbound` makes on a path request.
#[derive(Clone, Debug, PartialEq)]
pub enum PathRequestStamp {
    /// A stamp of at least the required value.
    Valid(f64),
    /// No extension at all (a pre-1.6 request).
    Unstamped,
    /// An extension whose stamp falls short; `lenient_relay` when its flags
    /// byte is 0xFF (relayed for a node that did not stamp).
    Insufficient { value: f64, lenient_relay: bool },
    /// An extension that does not start with the marker.
    Unrecognized,
}

impl PathRequestStamp {
    pub fn is_valid(&self) -> bool { matches!(self, PathRequestStamp::Valid(_)) }
}

/// The stamp check of `Transport.inbound` for a path request.
pub fn check_path_request_stamp(pr: &ParsedPathRequest, required_value: f64) -> PathRequestStamp {
    let Some(ext) = pr.ext_payload.as_ref() else { return PathRequestStamp::Unstamped };
    if ext.first() != Some(&EXTPAYLOADMARKER) { return PathRequestStamp::Unrecognized; }
    let stamp = &ext[PR_EXT_HEADERLENGTH.min(ext.len())..];
    let material = pr_stamp_material(&pr.destination_hash, &pr.tag);
    if validate_pr_stamp(stamp, &pr.destination_hash, &pr.tag, required_value) {
        PathRequestStamp::Valid(stamp_value(&material, stamp))
    } else {
        PathRequestStamp::Insufficient {
            value: stamp_value(&material, stamp),
            lenient_relay: ext.get(1) == Some(&PR_EXT_FLAG_LENIENT_RELAY),
        }
    }
}

/// The extension a stamped path request ends in.
pub fn pr_ext_payload(stamp: &[u8]) -> Vec<u8> {
    let mut ext = Vec::with_capacity(PR_EXT_PAYLOADLENGTH);
    ext.push(EXTPAYLOADMARKER);
    ext.push(PR_EXT_FLAG_STAMPED);
    ext.extend_from_slice(stamp);
    ext
}

/// The extension a stamp-aware relay forwards an unstamped request with.
pub fn pr_lenient_relay_payload() -> Vec<u8> {
    let mut ext = vec![EXTPAYLOADMARKER, PR_EXT_FLAG_LENIENT_RELAY];
    ext.extend_from_slice(&[0u8; STAMPLENGTH]);
    ext
}

const PR_STAMP_CACHE_MAX: usize = 256;
static PR_STAMP_CACHE: Lazy<Mutex<(HashMap<Vec<u8>, Vec<u8>>, VecDeque<Vec<u8>>)>> =
    Lazy::new(|| Mutex::new((HashMap::new(), VecDeque::new())));

/// `Transport.stamp_path_request` without the emission: the extension for a
/// path request for `destination_hash` with `tag`, from the cache or mined
/// at `PR_VALUE` within `PR_STAMP_TIMEOUT`. None when generation failed.
pub fn stamp_path_request(destination_hash: &[u8], tag: &[u8]) -> Option<Vec<u8>> {
    let material = pr_stamp_material(destination_hash, tag);
    if let Some(stamp) = PR_STAMP_CACHE.lock().unwrap().0.get(&material).cloned() {
        return Some(pr_ext_payload(&stamp));
    }
    let s = settings();
    let timeout = Duration::from_secs_f64(s.pr_stamp_timeout.max(0.020));
    let Some((stamp, _value)) = generate_stamp(&material, s.pr_value, STAMPLENGTH, Some(timeout)) else {
        log(&format!("Could not generate path request stamp for {}, path request emission cancelled",
                     crate::prettyhexrep(destination_hash)), LOG_WARNING, false, false);
        return None;
    };
    {
        let mut cache = PR_STAMP_CACHE.lock().unwrap();
        if cache.0.insert(material.clone(), stamp.clone()).is_none() {
            cache.1.push_back(material);
        }
        while cache.1.len() > PR_STAMP_CACHE_MAX {
            if let Some(oldest) = cache.1.pop_front() { cache.0.remove(&oldest); }
        }
    }
    Some(pr_ext_payload(&stamp))
}

// ── Announces (RNS/Identity.py validate_announce, RNS/Destination.py) ────────

/// `Destination.stamp_material`: `hash + public_key + name_hash`.
pub fn destination_stamp_material(destination_hash: &[u8], public_key: &[u8], name_hash: &[u8]) -> Vec<u8> {
    [destination_hash, public_key, name_hash].concat()
}

/// The 18-byte extension `Destination._announce` appends to the app data:
/// marker, flags, stamp, then the link cost's fractional and integer bytes.
pub fn announce_ext_payload(stamp: &[u8], link_cost: f64, flags: u8) -> Vec<u8> {
    let cost = cost_to_bytes(link_cost);
    let mut ext = Vec::with_capacity(EXTPAYLOADLENGTH);
    ext.push(EXTPAYLOADMARKER);
    ext.push(flags);
    ext.extend_from_slice(stamp);
    ext.push(cost[1]);
    ext.push(cost[0]);
    ext
}

/// What `Identity.validate_announce` makes of the end of an announce's app
/// data.
#[derive(Clone, Debug, PartialEq)]
pub enum AnnounceStamp {
    /// No extension (`dst_stamped = False`): app data shorter than 18 bytes,
    /// no marker, the reserved flag in the cost byte set, or a cost above
    /// the cap.
    Unstamped,
    /// An extension whose stamp falls short of the required value.
    Insufficient { value: f64 },
    /// A sufficient stamp: its value, the link cost the destination
    /// announced, and the length of the app data without the extension.
    Valid { value: f64, link_cost: f64, app_data_len: usize },
}

impl AnnounceStamp {
    pub fn is_valid(&self) -> bool { matches!(self, AnnounceStamp::Valid { .. }) }
}

/// The stamp check of `Identity.validate_announce`.
pub fn check_announce_stamp(destination_hash: &[u8], public_key: &[u8], name_hash: &[u8], app_data: &[u8], required_value: f64) -> AnnounceStamp {
    if app_data.is_empty() || app_data.len() < EXTPAYLOADLENGTH { return AnnounceStamp::Unstamped; }
    let ext = &app_data[app_data.len() - EXTPAYLOADLENGTH..];
    let anchor = ext[EXTPAYLOADLENGTH - 1];
    let extended = anchor & 0x80 != 0;
    let link_cost = cost_from_bytes([anchor & 0x7F, ext[EXTPAYLOADLENGTH - 2]]);
    let known_format = !extended && link_cost <= STAMP_COST_CAP as f64;
    if ext[0] != EXTPAYLOADMARKER || !known_format { return AnnounceStamp::Unstamped; }

    let stamp = &ext[EXTHEADERLENGTH..EXTHEADERLENGTH + STAMPLENGTH];
    let material = destination_stamp_material(destination_hash, public_key, name_hash);
    let value = stamp_value(&material, stamp);
    if stamp_valid(stamp, required_value, &material) {
        AnnounceStamp::Valid { value, link_cost, app_data_len: app_data.len() - EXTPAYLOADLENGTH }
    } else {
        AnnounceStamp::Insufficient { value }
    }
}

// Link costs announced by remote destinations (`known_destinations[7]`) and
// set on ours (`Destination._link_cost`), and our destinations' stamps
// (`Destination.stamp`), keyed on destination hash. Kept here rather than on
// the structs, which are cloned freely across the stack.
static ANNOUNCED_LINK_COSTS: Lazy<Mutex<HashMap<Vec<u8>, f64>>> = Lazy::new(|| Mutex::new(HashMap::new()));
static LOCAL_LINK_COSTS: Lazy<Mutex<HashMap<Vec<u8>, f64>>> = Lazy::new(|| Mutex::new(HashMap::new()));
static DESTINATION_STAMPS: Lazy<Mutex<HashMap<Vec<u8>, (Vec<u8>, f64)>>> = Lazy::new(|| Mutex::new(HashMap::new()));
static DESTINATION_STAMP_JOBS: Lazy<Mutex<std::collections::HashSet<Vec<u8>>>> =
    Lazy::new(|| Mutex::new(std::collections::HashSet::new()));

/// Remember the link cost a destination announced with a valid stamp.
pub fn remember_link_cost(destination_hash: &[u8], cost: f64) {
    ANNOUNCED_LINK_COSTS.lock().unwrap().insert(destination_hash.to_vec(), cost);
}

/// Forget a destination's announced link cost (its latest announce carried
/// no valid stamp).
pub fn forget_link_cost(destination_hash: &[u8]) {
    ANNOUNCED_LINK_COSTS.lock().unwrap().remove(destination_hash);
}

/// `Identity.recall_link_cost`. Only costs heard since start are known; the
/// reference also keeps them in its known destinations store.
pub fn recall_link_cost(destination_hash: &[u8]) -> Option<f64> {
    ANNOUNCED_LINK_COSTS.lock().unwrap().get(destination_hash).copied()
}

/// `Destination.set_link_cost`: the cost our destination announces and
/// requires of link requests. 0 disables.
pub fn set_link_cost(destination_hash: &[u8], cost: f64) {
    LOCAL_LINK_COSTS.lock().unwrap().insert(destination_hash.to_vec(), clamp_cost(cost, LINK_COST_CAP));
}

/// `Destination.get_link_cost`.
pub fn get_link_cost(destination_hash: &[u8]) -> f64 {
    let cost = LOCAL_LINK_COSTS.lock().unwrap().get(destination_hash).copied().unwrap_or_else(|| settings().lr_cost);
    clamp_cost(cost, STAMP_COST_CAP as f64)
}

/// The cost a link request to `destination_hash` is stamped at (`Link.__init__`),
/// or None when it goes unstamped.
pub fn link_request_cost(destination_hash: &[u8]) -> Option<f64> {
    let s = settings();
    if !s.stamp_lrs { return None; }
    let cost = match recall_link_cost(destination_hash) {
        Some(c) => Some(c),
        None if s.always_stamp_lrs => Some(s.lr_cost),
        None => None,
    };
    cost.filter(|c| *c > 0.0)
}

/// `Link.validate_request`'s stamp check: the requester's X25519 key against
/// our destination's link cost, over `destination_hash + requester Ed25519 key`.
pub fn link_request_stamp_value(destination_hash: &[u8], peer_pub_bytes: &[u8], peer_sig_pub_bytes: &[u8]) -> f64 {
    stamp_value(&[destination_hash, peer_sig_pub_bytes].concat(), peer_pub_bytes)
}

pub fn link_request_stamp_valid(destination_hash: &[u8], peer_pub_bytes: &[u8], peer_sig_pub_bytes: &[u8], required: f64) -> bool {
    stamp_valid(peer_pub_bytes, required, &[destination_hash, peer_sig_pub_bytes].concat())
}

/// `Destination.target_value`: `DESTINATION_VALUE`, capped (the reference
/// lets an application raise it per destination, never lower).
pub fn destination_target_value() -> f64 {
    settings().destination_value.min(STAMP_COST_CAP as f64).max(0.0)
}

/// Whether mining our destination stamp is worth a background job: a value
/// at or above the reference's pooling threshold (14).
pub fn destination_stamp_is_slow() -> bool {
    cost_to_fp(destination_target_value()) >= POOLING_THRESHOLD_COST_FP
}

// Persistence, as Stamps.py: <storage>/stamps/<hexhash>.dstamp, a msgpack map
// {"v": 1, "stamp": bytes, "value": float, "generated": float}.

pub const DESTINATION_STAMP_EXTENSION: &str = ".dstamp";
pub const STAMP_FILE_VERSION: i64 = 1;

static STAMP_DIR: Lazy<Mutex<Option<PathBuf>>> = Lazy::new(|| Mutex::new(None));

/// Keep destination stamps in `dir` instead of `<storage>/stamps` (None
/// restores the default), for an embedder with its own storage layout.
pub fn set_destination_stamp_dir(dir: Option<PathBuf>) {
    *STAMP_DIR.lock().unwrap() = dir;
}

fn destination_stamp_file(destination_hash: &[u8], create: bool) -> Option<PathBuf> {
    let dir = STAMP_DIR.lock().unwrap().clone().unwrap_or_else(|| crate::reticulum::storage_path().join("stamps"));
    if create && !dir.is_dir() && std::fs::create_dir_all(&dir).is_err() {
        log("An error occurred while creating destination stamp storage path", LOG_WARNING, false, false);
        return None;
    }
    Some(dir.join(format!("{}{}", crate::hexrep(destination_hash, false), DESTINATION_STAMP_EXTENSION)))
}

/// `Stamps.store_destination_stamp`.
pub fn store_destination_stamp(destination_hash: &[u8], stamp: &[u8], value: f64) -> bool {
    use rmpv::Value;
    let Some(path) = destination_stamp_file(destination_hash, true) else { return false };
    let generated = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0);
    let map = Value::Map(vec![
        (Value::from("v"), Value::from(STAMP_FILE_VERSION)),
        (Value::from("stamp"), Value::Binary(stamp.to_vec())),
        (Value::from("value"), Value::F64(value)),
        (Value::from("generated"), Value::F64(generated)),
    ]);
    let mut data = Vec::new();
    if rmpv::encode::write_value(&mut data, &map).is_err() { return false; }
    let tmp = path.with_extension(format!("dstamp.{}.tmp", std::process::id()));
    if std::fs::write(&tmp, &data).is_err() || std::fs::rename(&tmp, &path).is_err() {
        log("An error occurred while persisting destination stamp", LOG_WARNING, false, false);
        return false;
    }
    true
}

/// `Stamps.load_destination_stamp`: a stored stamp that still meets
/// `required_value` over `material`.
pub fn load_destination_stamp(destination_hash: &[u8], material: &[u8], required_value: f64) -> Option<(Vec<u8>, f64)> {
    use rmpv::Value;
    let path = destination_stamp_file(destination_hash, false)?;
    let data = std::fs::read(&path).ok()?;
    let entry = rmpv::decode::read_value(&mut data.as_slice()).ok()?;
    let Value::Map(pairs) = entry else { return None };
    let get = |key: &str| pairs.iter().find(|(k, _)| k.as_str() == Some(key)).map(|(_, v)| v.clone());
    if get("v").and_then(|v| v.as_i64()) != Some(STAMP_FILE_VERSION) { return None; }
    let stamp = match get("stamp") { Some(Value::Binary(b)) if b.len() == STAMPLENGTH => b, _ => return None };
    if !stamp_valid(&stamp, required_value, material) { return None; }
    let value = stamp_value(material, &stamp);
    Some((stamp, value))
}

/// `Destination._await_stamp`, non-blocking: our destination's stamp when
/// one of at least the target value is in memory or on disk.
pub fn cached_destination_stamp(destination_hash: &[u8], material: &[u8]) -> Option<(Vec<u8>, f64)> {
    let target = destination_target_value();
    if let Some((stamp, value)) = DESTINATION_STAMPS.lock().unwrap().get(destination_hash).cloned() {
        if value >= quantize_cost(target) && stamp_valid(&stamp, target, material) {
            return Some((stamp, value));
        }
    }
    let loaded = load_destination_stamp(destination_hash, material, target)?;
    DESTINATION_STAMPS.lock().unwrap().insert(destination_hash.to_vec(), loaded.clone());
    Some(loaded)
}

/// `Destination._await_stamp`: mine (with no time limit, as the reference),
/// persist and remember our destination's stamp. None when the search was
/// cancelled.
pub fn await_destination_stamp(destination_hash: &[u8], material: &[u8]) -> Option<(Vec<u8>, f64)> {
    if let Some(found) = cached_destination_stamp(destination_hash, material) { return Some(found); }
    let (stamp, value) = generate_stamp(material, destination_target_value(), STAMPLENGTH, None)?;
    store_destination_stamp(destination_hash, &stamp, value);
    DESTINATION_STAMPS.lock().unwrap().insert(destination_hash.to_vec(), (stamp.clone(), value));
    log(&format!("Generated and persisted stamp with value {} for {}", value, crate::prettyhexrep(destination_hash)),
        LOG_DEBUG, false, false);
    Some((stamp, value))
}

/// Claim the background stamp job for a destination; false if one runs.
pub fn claim_destination_stamp_job(destination_hash: &[u8]) -> bool {
    DESTINATION_STAMP_JOBS.lock().unwrap().insert(destination_hash.to_vec())
}

pub fn release_destination_stamp_job(destination_hash: &[u8]) {
    DESTINATION_STAMP_JOBS.lock().unwrap().remove(destination_hash);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(data: &[u8]) -> String { data.iter().map(|b| format!("{b:02x}")).collect() }

    #[test]
    fn the_mantissa_table_is_the_reference_table() {
        let joined = TAB.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(",");
        assert_eq!(hex(&full_hash(joined.as_bytes())), TAB_DIGEST);
        assert_eq!(TAB[0], 1u64 << MANTISSA_BITS);
        assert!(TAB.windows(2).all(|w| w[1] > w[0]));
    }

    // ── Parity with the reference: vectors made by RNS 1.6.2 itself ──────
    //
    // tests/fixtures/network_stamp_vectors.json is written by
    // network_stamp_vectors.py beside it, which runs the exact RNS 1.6.2
    // source: Stamps.target_from_fp/stamp_value/stamp_valid, an announce
    // from Destination._announce, a path request extension from
    // Transport.stamp_path_request and a link key from
    // Stamps.generate_stamped_key, all at the reference's default costs.

    const VECTORS: &str = include_str!("../tests/fixtures/network_stamp_vectors.json");

    /// The committed vectors, or a freshly generated file named by
    /// NETWORK_STAMP_VECTORS (Retichat parity/run_parity.sh).
    fn vectors() -> serde_json::Value {
        match std::env::var("NETWORK_STAMP_VECTORS") {
            Ok(path) => serde_json::from_str(&std::fs::read_to_string(path).expect("vectors file")).expect("vectors"),
            Err(_) => serde_json::from_str(VECTORS).expect("vectors"),
        }
    }
    fn unhex(v: &serde_json::Value) -> Vec<u8> {
        let s = v.as_str().expect("hex string");
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    #[test]
    fn every_target_is_the_reference_target() {
        let v = vectors();
        let mut all = Vec::with_capacity(33 * 25601);
        for fp in 0..=STAMP_COST_CAP * COST_FP { all.extend_from_slice(&target_from_fp(fp)); }
        assert_eq!(hex(&full_hash(&all)), v["primitives"]["target_digest"].as_str().unwrap(),
                   "sha256 of target_from_fp(fp) for fp in 0..=25600, 33 bytes each");
        for pair in v["primitives"]["cost_to_fp"].as_array().unwrap() {
            let cost = pair[0].as_f64().unwrap();
            assert_eq!(cost_to_fp(cost) as u64, pair[1].as_u64().unwrap(), "cost_to_fp({cost})");
        }
    }

    #[test]
    fn every_value_and_verdict_is_the_reference_one() {
        let v = vectors();
        let entries = v["primitives"]["values"].as_array().unwrap();
        assert!(entries.len() >= 1000);
        let mut checks = 0;
        for e in entries {
            let material = unhex(&e["material"]);
            let stamp = unhex(&e["stamp"]);
            assert_eq!(stamp_value_fp(&material, &stamp) as u64, e["value_fp"].as_u64().unwrap(),
                       "stamp_value for {}", hex(&stamp));
            for (cost, valid) in e["costs"].as_array().unwrap().iter().zip(e["valid"].as_array().unwrap()) {
                let cost = cost.as_f64().unwrap();
                assert_eq!(stamp_valid(&stamp, cost, &material), valid.as_bool().unwrap(),
                           "stamp_valid({}, {cost})", hex(&stamp));
                checks += 1;
            }
        }
        assert!(checks > 10_000);
    }

    #[test]
    fn an_announce_stamped_by_the_reference_is_valid_here() {
        let v = vectors();
        let a = &v["announce"];
        let raw = unhex(&a["raw"]);
        // HEADER_1 announce: flags, hops, destination hash, context, data.
        let context_flag = (raw[0] >> 5) & 0x01;
        let destination_hash = &raw[2..18];
        let data = &raw[19..];
        assert_eq!(destination_hash, unhex(&a["destination_hash"]).as_slice());
        let public_key = &data[..64];
        let name_hash = &data[64..74];
        let sig_end = 64 + 10 + 10 + if context_flag == 1 { 32 } else { 0 } + 64;
        let app_data = &data[sig_end..];
        assert!(crate::identity::Identity::validate_announce(data, Some(destination_hash), Some(public_key), context_flag),
                "the signature covers the extension");
        let expected_value = a["stamp_value"].as_f64().unwrap();
        assert!(expected_value >= 25.0, "mined at DESTINATION_VALUE");
        match check_announce_stamp(destination_hash, public_key, name_hash, app_data, StampSettings::reference().destination_cost) {
            AnnounceStamp::Valid { value, link_cost, app_data_len } => {
                assert_eq!(value, expected_value);
                assert_eq!(link_cost, a["link_cost"].as_f64().unwrap());
                assert_eq!(&app_data[..app_data_len], unhex(&a["app_data"]).as_slice());
            }
            other => panic!("the reference's announce stamp is {other:?} here"),
        }
        // One bit off anywhere in the stamp and it no longer holds at 25.
        let mut tampered = app_data.to_vec();
        let at = tampered.len() - EXTPAYLOADLENGTH + EXTHEADERLENGTH;
        tampered[at] ^= 0x01;
        assert!(!matches!(check_announce_stamp(destination_hash, public_key, name_hash, &tampered, expected_value),
                          AnnounceStamp::Valid { .. }));
    }

    #[test]
    fn a_path_request_stamped_by_the_reference_is_valid_here() {
        let v = vectors();
        let p = &v["path_request"];
        let data = unhex(&p["data"]);
        assert_eq!(data.len(), PR_STAMPED_LENGTH);
        let pr = parse_path_request(&data).expect("parsed");
        assert_eq!(pr.destination_hash, unhex(&p["destination_hash"]));
        assert_eq!(pr.tag, unhex(&p["tag"]));
        assert_eq!(check_path_request_stamp(&pr, StampSettings::reference().pr_cost),
                   PathRequestStamp::Valid(p["stamp_value"].as_f64().unwrap()));
    }

    #[test]
    fn a_link_request_key_stamped_by_the_reference_is_valid_here() {
        let v = vectors();
        let l = &v["link_request"];
        let destination_hash = unhex(&l["destination_hash"]);
        let data = unhex(&l["data"]);
        assert_eq!(data.len(), 64 + 3);
        let (pub_bytes, sig_pub) = (&data[..32], &data[32..64]);
        assert!(link_request_stamp_valid(&destination_hash, pub_bytes, sig_pub, StampSettings::reference().lr_cost));
        assert_eq!(link_request_stamp_value(&destination_hash, pub_bytes, sig_pub), l["stamp_value"].as_f64().unwrap());
        let prv: [u8; 32] = unhex(&l["private_key"]).try_into().unwrap();
        assert_eq!(X25519PublicKey::from(&X25519PrivateKey::from(prv)).as_bytes(), pub_bytes);
    }

    #[test]
    fn the_reference_defaults() {
        let s = StampSettings::reference();
        assert!(s.stamps_enabled && s.stamps_enforced && s.lr_stamps_enforced);
        assert!(s.stamp_destinations && s.stamp_prs && s.stamp_lrs && s.always_stamp_lrs);
        assert_eq!((s.destination_cost, s.destination_value), (23.5, 25.0));
        assert_eq!((s.pr_cost, s.pr_value, s.lr_cost), (15.8, 15.8, 12.5));
        assert_eq!((s.link_stamp_timeout, s.pr_stamp_timeout), (15.0, 15.0));
    }

    #[test]
    fn a_stamps_section_is_read_as_the_reference_reads_it() {
        let cfg = crate::config::Config::from_str(
            "[stamps]\n  enforce_stamps = no\n  pr_value = 16.25\n  lr_cost = 55\n  destination_cost = -1\n  pr_stamp_timeout = 0\n  max_workers = 2\n");
        let mut s = StampSettings::reference();
        read_config_section(&mut s, cfg.get_section("stamps").expect("section"));
        assert!(!s.stamps_enforced && !s.lr_stamps_enforced);
        assert_eq!(s.pr_value, 16.25);
        assert_eq!(s.lr_cost, LINK_COST_CAP);
        assert_eq!(s.destination_cost, 0.0);
        assert_eq!(s.pr_stamp_timeout, 0.020);
        assert_eq!(s.max_workers, Some(2));
    }

    #[test]
    fn costs_round_to_the_fixed_point_grid() {
        assert_eq!(cost_to_fp(23.5), 6016);
        assert_eq!(cost_to_fp(15.8), 4045);
        assert_eq!(cost_to_fp(12.5), 3200);
        assert_eq!(cost_to_fp(-3.0), 0);
        assert_eq!(cost_to_fp(1000.0), 25600);
        assert_eq!(cost_to_bytes(12.5), [12, 128]);
        assert_eq!(cost_from_bytes([12, 128]), 12.5);
        assert_eq!(quantize_cost(15.8), 4045.0 / 256.0);
    }

    #[test]
    fn integer_costs_are_powers_of_two() {
        // target_from_fp(n * 256) == 2^(256-n)
        for n in [0u32, 1, 8, 23, 100] {
            let t = target_from_fp(n * COST_FP);
            let bit = 256 - n; // position of the single set bit
            let byte = 32 - (bit / 8) as usize;
            let mut expected = [0u8; 33];
            expected[byte] = 1 << (bit % 8);
            assert_eq!(t, expected, "cost {n}");
        }
    }

    #[test]
    fn a_zero_product_and_value_bounds() {
        // stamp_value of any stamp lies on the grid and a stamp is valid at
        // its own value but not one step above it.
        let material = b"value-bounds";
        for i in 0u32..200 {
            let stamp = i.to_be_bytes();
            let v = stamp_value_fp(material, &stamp);
            assert!(stamp_valid(&stamp, cost_from_fp(v), material), "valid at own value");
            if v < STAMP_COST_CAP * COST_FP {
                assert!(!stamp_valid(&stamp, cost_from_fp(v + 1), material), "invalid one step above");
            }
        }
    }

    #[test]
    fn generated_stamps_validate() {
        let (stamp, value) = generate_stamp(b"pr-material", 12.3, STAMPLENGTH, None).unwrap();
        assert_eq!(stamp.len(), STAMPLENGTH);
        assert!(value >= quantize_cost(12.3));
        assert!(stamp_valid(&stamp, 12.3, b"pr-material"));
    }

    #[test]
    fn generated_stamped_keys_validate() {
        let key = generate_stamped_key(b"lr-material", 8.5, None).unwrap();
        let derived = X25519PublicKey::from(&X25519PrivateKey::from(key.private_bytes));
        assert_eq!(derived.as_bytes(), &key.public_bytes);
        assert!(stamp_valid(&key.public_bytes, 8.5, b"lr-material"));
    }

    #[test]
    fn a_search_past_its_deadline_gives_none() {
        assert!(generate_stamp(b"deadline", 60.0, STAMPLENGTH, Some(Duration::from_millis(50))).is_none());
        assert!(!ACTIVE_JOBS.lock().unwrap().contains_key(b"deadline".as_slice()));
    }

    #[test]
    fn path_requests_parse_as_the_reference() {
        let d = [1u8; 16]; let t = [2u8; 16]; let g = [3u8; 16];
        let stamped = [&d[..], &t[..], &g[..], &pr_ext_payload(&[9u8; 14])[..]].concat();
        assert_eq!(stamped.len(), PR_STAMPED_LENGTH);
        let pr = parse_path_request(&stamped).unwrap();
        assert_eq!(pr.tag, g.to_vec());
        assert_eq!(pr.ext_payload.as_ref().unwrap().len(), 16);
        let unstamped = parse_path_request(&[&d[..], &t[..], &g[..]].concat()).unwrap();
        assert_eq!(unstamped.ext_payload, None);
        let legacy = parse_path_request(&[&d[..], &g[..]].concat()).unwrap();
        assert_eq!(legacy.transport_id, None);
        assert_eq!(legacy.tag, g.to_vec());
        assert!(parse_path_request(&d).is_none());
        let lenient = ParsedPathRequest { destination_hash: d.to_vec(), transport_id: None, tag: g.to_vec(), ext_payload: Some(pr_lenient_relay_payload()) };
        assert!(matches!(check_path_request_stamp(&lenient, 15.8), PathRequestStamp::Insufficient { lenient_relay: true, .. }));
        assert_eq!(check_path_request_stamp(&unstamped, 15.8), PathRequestStamp::Unstamped);
    }

    #[test]
    fn link_requests_are_stamped_at_the_announced_cost() {
        let announced = crate::identity::get_random_hash();
        let unknown = crate::identity::get_random_hash();
        let disabled = crate::identity::get_random_hash();
        remember_link_cost(&announced, 9.75);
        remember_link_cost(&disabled, 0.0);
        assert_eq!(link_request_cost(&announced), Some(9.75));
        // ALWAYS_STAMP_LRS: a destination that announced no cost gets LR_COST.
        assert_eq!(link_request_cost(&unknown), Some(settings().lr_cost));
        // A destination announcing 0 takes unstamped link requests.
        assert_eq!(link_request_cost(&disabled), None);
    }

    #[test]
    fn a_link_request_key_is_checked_against_our_link_cost() {
        let ours = crate::identity::get_random_hash();
        set_link_cost(&ours, 6.0);
        assert_eq!(get_link_cost(&ours), 6.0);
        set_link_cost(&ours, 99.0);
        assert_eq!(get_link_cost(&ours), LINK_COST_CAP, "capped at LINK_COST_CAP");
        set_link_cost(&ours, 6.0);
        let sig_pub = [7u8; 32];
        let key = generate_stamped_key(&[&ours[..], &sig_pub[..]].concat(), 6.0, None).unwrap();
        assert!(link_request_stamp_valid(&ours, &key.public_bytes, &sig_pub, get_link_cost(&ours)));
        assert!(link_request_stamp_value(&ours, &key.public_bytes, &sig_pub) >= 6.0);
    }

    #[test]
    fn announce_extensions_round_trip() {
        let dh = [4u8; 16]; let pk = [5u8; 64]; let nh = [6u8; 10];
        let material = destination_stamp_material(&dh, &pk, &nh);
        let (stamp, value) = generate_stamp(&material, 10.0, STAMPLENGTH, None).unwrap();
        let mut app_data = b"name".to_vec();
        app_data.extend_from_slice(&announce_ext_payload(&stamp, 12.5, 0));
        assert_eq!(check_announce_stamp(&dh, &pk, &nh, &app_data, 10.0),
                   AnnounceStamp::Valid { value, link_cost: 12.5, app_data_len: 4 });
        assert!(matches!(check_announce_stamp(&dh, &pk, &nh, &app_data, value + 1.0), AnnounceStamp::Insufficient { .. }));
        assert_eq!(check_announce_stamp(&dh, &pk, &nh, b"plain app data", 10.0), AnnounceStamp::Unstamped);
        // The reserved flag in the cost's integer byte means an unknown format.
        let mut flagged = app_data.clone();
        *flagged.last_mut().unwrap() |= 0x80;
        assert_eq!(check_announce_stamp(&dh, &pk, &nh, &flagged, 10.0), AnnounceStamp::Unstamped);
    }
}

/// Test helper: the announce extension of a destination, its stamp mined at
/// the configured destination value, for tests that assemble announces by
/// hand.
#[cfg(test)]
pub(crate) fn test_announce_ext(destination_hash: &[u8], public_key: &[u8], name_hash: &[u8]) -> Vec<u8> {
    let material = destination_stamp_material(destination_hash, public_key, name_hash);
    let (stamp, _) = generate_stamp(&material, settings().destination_value, STAMPLENGTH, None).expect("test stamp");
    announce_ext_payload(&stamp, settings().lr_cost, 0)
}
