//! Times network stamp generation at RNS 1.6.2's default costs, on one
//! thread and on the default worker count:
//!
//!   cargo run --release --example stamp_timing -- [runs]
//!
//! A stamp search is a geometric trial, so single searches vary widely; the
//! mean over many runs and the raw hash / key rate are what to compare.

use std::time::Instant;

use reticulum_rust::stamps::{self, STAMPLENGTH};

fn rate_hashes(seconds: f64) -> f64 {
    use sha2::{Digest, Sha256};
    let prefix = Sha256::new_with_prefix([7u8; 90]);
    let mut n = 0u64;
    let mut c = [0u8; 14];
    let t = Instant::now();
    while t.elapsed().as_secs_f64() < seconds {
        for _ in 0..10_000 { c[0] = c[0].wrapping_add(1); std::hint::black_box(prefix.clone().chain_update(c).finalize()); n += 1; }
    }
    n as f64 / t.elapsed().as_secs_f64()
}

fn rate_keys(seconds: f64) -> f64 {
    use x25519_dalek::{PublicKey, StaticSecret};
    let mut n = 0u64;
    let t = Instant::now();
    while t.elapsed().as_secs_f64() < seconds {
        for i in 0..200u32 { let mut b = [9u8; 32]; b[..4].copy_from_slice(&i.to_le_bytes()); std::hint::black_box(PublicKey::from(&StaticSecret::from(b))); n += 1; }
    }
    n as f64 / t.elapsed().as_secs_f64()
}

fn stats(mut v: Vec<f64>) -> (f64, f64, f64) {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mean = v.iter().sum::<f64>() / v.len() as f64;
    (mean, v[v.len() / 2], v[v.len() - 1])
}

fn main() {
    let runs: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(20);
    let cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let default_workers = if cores <= 12 { cores } else { cores / 2 };
    println!("cores {cores}, default workers {default_workers}");
    println!("sha256(90-byte material + 14-byte stamp) rate, 1 thread: {:.2} M/s", rate_hashes(1.0) / 1e6);
    println!("x25519 keygen rate, 1 thread:          {:.0} keys/s", rate_keys(1.0));

    for (label, workers) in [("1 thread", Some(1usize)), ("default workers", None)] {
        stamps::update_settings(|s| s.max_workers = workers);
        // Material of the real sizes: an announce's is destination hash +
        // public key + name hash (90 bytes, so its first SHA-256 block is
        // hashed once), a path request's destination hash + tag (32), a
        // link request's destination hash + Ed25519 key (48).
        for (what, cost, keystamp, n, len) in [
            ("announce, destination_value 25.0", 25.0, false, (runs / 4).max(3), 90usize),
            ("announce, destination_cost 23.5", 23.5, false, (runs / 2).max(3), 90),
            ("path request, pr_value 15.8", 15.8, false, runs * 5, 32),
            ("link request key, lr_cost 12.5", 12.5, true, runs * 2, 48),
        ] {
            let mut times = Vec::new();
            for i in 0..n {
                let mut material: Vec<u8> = reticulum_rust::identity::full_hash(format!("timing-{what}-{i}-{label}").as_bytes());
                material = material.iter().cycle().take(len).copied().collect();
                let t = Instant::now();
                if keystamp {
                    stamps::generate_stamped_key(&material, cost, None).expect("key");
                } else {
                    stamps::generate_stamp(&material, cost, STAMPLENGTH, None).expect("stamp");
                }
                times.push(t.elapsed().as_secs_f64());
            }
            let (mean, median, max) = stats(times);
            println!("{label:16} {what:34} n={n:4}  mean {:8.3}s  median {:8.3}s  max {:8.3}s", mean, median, max);
        }
    }
}
