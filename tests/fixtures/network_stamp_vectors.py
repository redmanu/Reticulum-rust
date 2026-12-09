#!/usr/bin/env python3
# Writes network_stamp_vectors.json: RNS 1.6.2 network stamp vectors made by
# the reference itself (RNS/Stamps.py, Destination._announce,
# Transport.stamp_path_request, Stamps.generate_stamped_key), for the Rust
# parity tests in Reticulum-rust/src/stamps.rs.
#
#   <venv>/bin/python network_stamp_vectors.py > network_stamp_vectors.json
#
# The venv has the exact RNS 1.6.2 source on its path (rns162-ref). Stamps
# are found by random search, so each run gives different stamp bytes for
# the same checks. Identities, destination, transport id and tag are fixed.

import hashlib
import json
import sys
import time

import RNS
import RNS.Stamps as S

RNS.loglevel = RNS.LOG_CRITICAL

class _Owner: is_connected_to_shared_instance = False
RNS.Transport.owner = _Owner()          # Destination() registers with Transport
assert not RNS.Reticulum.storagepath    # so no destination stamp is persisted

IDENTITY_PRV   = bytes(range(64))
LR_SIGNING_PRV = bytes(range(64, 96))
TRANSPORT_ID   = bytes([0x7E]) * 16
PR_TAG         = bytes([0x11]) * 16
APP_DATA       = b"\x92\xc4\x06parity\xc0"  # a small msgpack value, as LXMF sends

def h(b): return b.hex()

def primitives():
    targets = b"".join(S.target_from_fp(fp).to_bytes(33, "big") for fp in range(0, 100*256 + 1))
    costs = [0, 0.001, 1/512, 3/512, 0.1+0.2, 1, 5.25, 7.3, 12.5, 15.8, 23.5, 25, 99.999, 100, 100.5, -1, 2.0000001, 33.49999]
    check_costs = [0, 0.5, 1, 1.25, 2, 3.7, 7.3, 12.5, 15.8, 23.5, 100]
    values = []
    def add(material, stamp):
        v = S.stamp_value(material, stamp)
        fp = int(round(v * 256)); assert fp / 256 == v
        cs = check_costs + [v, v + 1/256, max(0, v - 1/256)]
        values.append({"material": h(material), "stamp": h(stamp), "value_fp": fp,
                       "costs": cs, "valid": [S.stamp_valid(stamp, c, material) for c in cs]})
    for i in range(1000):
        m = hashlib.sha256(b"m%d" % i).digest() * 3
        material = m[:16 + (i % 75)]
        stamp = hashlib.sha256(b"s%d" % i).digest()[:14]
        add(material, stamp)
    for i, cost in enumerate([12.5, 13.1, 15.8, 16.7, 17.3]):
        material = hashlib.sha256(b"mined%d" % i).digest()
        stamp, _ = S.generate_stamp(material, cost, expand_rounds=0, size=14)
        add(material, stamp)
    return {"target_digest": hashlib.sha256(targets).hexdigest(),
            "cost_to_fp": [[c, S.cost_to_fp(c)] for c in costs],
            "values": values}

def announce():
    identity = RNS.Identity.from_bytes(IDENTITY_PRV)
    d = RNS.Destination(identity, RNS.Destination.IN, RNS.Destination.SINGLE, "parity", "stamps")
    d.set_link_cost(7.3)
    t = time.time()
    p = d._announce(app_data=APP_DATA, send=False)
    gen_s = time.time() - t
    p.pack()
    return {"raw": h(p.raw), "destination_hash": h(d.hash), "public_key": h(identity.get_public_key()),
            "name_hash": h(d.name_hash), "app_data": h(APP_DATA), "stamp_value": d.stamp_value,
            "link_cost": S.quantize_cost(7.3), "target_value": d.target_value, "python_generation_s": gen_s}

def path_request(destination_hash):
    t = time.time()
    tag, ext = RNS.Transport.stamp_path_request(destination_hash, tag=PR_TAG, return_payload=True)
    gen_s = time.time() - t
    data = destination_hash + TRANSPORT_ID + tag + ext   # as Transport.request_path builds it
    material = RNS.Transport.pr_stamp_material(destination_hash, tag)
    return {"data": h(data), "destination_hash": h(destination_hash), "tag": h(tag),
            "stamp_value": S.stamp_value(material, ext[2:]), "pr_value": RNS.Transport.PR_VALUE,
            "python_generation_s": gen_s}

def link_request(destination_hash):
    sig_prv = RNS.Cryptography.Ed25519PrivateKey.from_private_bytes(LR_SIGNING_PRV)
    sig_pub = sig_prv.public_key().public_bytes()
    material = destination_hash + sig_pub            # Link.__initiate
    t = time.time()
    (prv, pub), value = S.generate_stamped_key(material=material, stamp_cost=RNS.Transport.LR_COST)
    gen_s = time.time() - t
    signalling = RNS.Link.signalling_bytes(RNS.Reticulum.MTU, RNS.Link.MODE_DEFAULT)
    return {"destination_hash": h(destination_hash), "data": h(pub + sig_pub + signalling),
            "private_key": h(prv), "stamp_value": value, "lr_cost": RNS.Transport.LR_COST,
            "python_generation_s": gen_s}

if __name__ == "__main__":
    from RNS._version import __version__
    a = announce()
    dh = bytes.fromhex(a["destination_hash"])
    out = {"rns_version": __version__, "primitives": primitives(), "announce": a,
           "path_request": path_request(dh), "link_request": link_request(dh)}
    json.dump(out, sys.stdout, indent=1)
    print()
