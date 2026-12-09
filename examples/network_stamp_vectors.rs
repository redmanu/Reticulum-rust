//! Writes, as JSON to <out file>, an announce, a path request and a link request
//! made by this crate's own code paths with RNS 1.6.2's default stamp costs,
//! for the reference to validate (Retichat parity/validate_rust_vectors.py):
//!
//!   cargo run --release --example network_stamp_vectors -- <stamp dir> <out file>
//!
//! The announce comes from Destination::announce (send=false), the path
//! request from Transport::path_request_data, the link request from
//! Link::initiate_prepare. The identity, destination, transport id and tag
//! are the fixed ones of tests/fixtures/network_stamp_vectors.py. The
//! destination stamp is persisted in <stamp dir>, which is emptied first so
//! the stamp is mined, and timed, here.

use std::time::Instant;

use reticulum_rust::destination::{Destination, DestinationType};
use reticulum_rust::identity::Identity;
use reticulum_rust::link::{Link, MODE_DEFAULT};
use reticulum_rust::stamps;
use reticulum_rust::transport::Transport;

const APP_DATA: &[u8] = b"\x92\xc4\x06parity\xc0";

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }

fn main() {
    let dir = std::path::PathBuf::from(std::env::args().nth(1).expect("stamp dir argument"));
    let _ = std::fs::remove_dir_all(&dir);
    stamps::set_destination_stamp_dir(Some(dir));
    let settings = stamps::settings();
    assert_eq!(settings, stamps::StampSettings::reference(), "the reference's defaults");

    let identity = Identity::from_bytes(&(0u8..64).collect::<Vec<u8>>()).expect("identity");
    let mut destination = Destination::new_inbound(Some(identity.clone()), DestinationType::Single,
        "parity".to_string(), vec!["stamps".to_string()]).expect("destination");
    destination.set_link_cost(7.3);
    let started = Instant::now();
    let mut packet = destination.announce(Some(APP_DATA), false, None, None, false)
        .expect("announce").expect("packet");
    let announce_s = started.elapsed().as_secs_f64();
    packet.pack().expect("pack");
    let material = destination.stamp_material().unwrap();
    let (_, announce_value) = stamps::cached_destination_stamp(&destination.hash, &material).expect("stamp");

    let transport_id = [0x7Eu8; 16];
    let tag = [0x11u8; 16];
    let started = Instant::now();
    let pr = Transport::path_request_data(&destination.hash, Some(&transport_id), &tag, None).expect("path request");
    let pr_s = started.elapsed().as_secs_f64();

    let public = Identity::from_public_key(&identity.get_public_key().unwrap()).unwrap();
    let out = Destination::new_outbound(Some(public), DestinationType::Single,
        "parity".to_string(), vec!["stamps".to_string()]).expect("out destination");
    assert_eq!(out.hash, destination.hash);
    let mut link = Link::new_outbound(out, MODE_DEFAULT).expect("link");
    let started = Instant::now();
    let lr = link.initiate_prepare().expect("link request");
    let lr_s = started.elapsed().as_secs_f64();

    let mut json = String::new();
    use std::fmt::Write;
    writeln!(json, "{{").unwrap();
    writeln!(json, " \"announce\": {{\"raw\": \"{}\", \"destination_hash\": \"{}\", \"app_data\": \"{}\", \"stamp_value\": {}, \"link_cost\": {}, \"rust_generation_s\": {}}},",
             hex(&packet.raw), hex(&destination.hash), hex(APP_DATA), announce_value, stamps::quantize_cost(7.3), announce_s).unwrap();
    writeln!(json, " \"path_request\": {{\"data\": \"{}\", \"destination_hash\": \"{}\", \"tag\": \"{}\", \"rust_generation_s\": {}}},",
             hex(&pr), hex(&destination.hash), hex(&tag), pr_s).unwrap();
    writeln!(json, " \"link_request\": {{\"data\": \"{}\", \"raw\": \"{}\", \"destination_hash\": \"{}\", \"private_key\": \"{}\", \"rust_generation_s\": {}}}",
             hex(&lr.data), hex(&lr.raw), hex(&destination.hash), hex(link.prv_bytes.as_deref().unwrap()), lr_s).unwrap();
    writeln!(json, "}}").unwrap();
    let out_file = std::env::args().nth(2).expect("out file argument");
    std::fs::write(&out_file, json).expect("write vectors");
}
