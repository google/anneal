#!/usr/bin/env python3
"""Revalidation probe for SHAttered & SHA-1-is-a-Shambles SHA-1DC detection and C2SP Signed Notes.

Embeds the public 320-byte SHAttered colliding PDF prefix pair (Stevens et al., 2017)
and the 640-byte SHA-1-is-a-Shambles chosen-prefix pair (Leurent & Peyrin, 2020)
from cr-marcstevens/sha1collisiondetection, plus the official C2SP signed-note Ed25519
test vector from C2SP/C2SP:signed-note.md.

Tests:
  1. Standard SHA-1 vs. sha1-checked 0.10 and sha1collisiondetection 0.4 on raw vectors,
     Git loose blob encodings ("blob <len>\\0<payload>"), and Git packfile v2 entries.
  2. Git CLI (git hash-object, git index-pack --strict, git unpack-objects --strict)
     demonstrating the prefix-alignment/IV effect when non-Git collisions are wrapped
     with "blob <len>\\0".
  3. 64 MiB single-threaded hashing throughput (sha1 vs. sha1-checked vs. sha1collisiondetection).
  4. C2SP signed-note Ed25519 verification via ed25519-compact.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
import zlib
from pathlib import Path

# Authentic 320-byte SHAttered colliding prefix pair (shattered-1.pdf[:320], shattered-2.pdf[:320]).
# Standard SHA-1 of both: f92d74e3874587aaf443d1db961d4e26dde13e9c
SHATTERED_1_HEX = (
    "255044462d312e330a25e2e3cfd30a0a0a312030206f626a0a3c3c2f57696474"
    "682032203020522f4865696768742033203020522f547970652034203020522f"
    "537562747970652035203020522f46696c7465722036203020522f436f6c6f72"
    "53706163652037203020522f4c656e6774682038203020522f42697473506572"
    "436f6d706f6e656e7420383e3e0a73747265616d0affd8fffe00245348412d31"
    "20697320646561642121212121852fec092339759c39b1a1c63c4c97e1fffe01"
    "7346dc9166b67e118f029ab621b2560ff9ca67cca8c7f85ba84c79030c2b3de2"
    "18f86db3a90901d5df45c14f26fedfb3dc38e96ac22fe7bd728f0e45bce046d2"
    "3c570feb141398bb552ef5a0a82be331fea48037b8b5d71f0e332edf93ac3500"
    "eb4ddc0decc1a864790c782c76215660dd309791d06bd0af3f98cda4bc4629b1"
)
SHATTERED_2_HEX = (
    "255044462d312e330a25e2e3cfd30a0a0a312030206f626a0a3c3c2f57696474"
    "682032203020522f4865696768742033203020522f547970652034203020522f"
    "537562747970652035203020522f46696c7465722036203020522f436f6c6f72"
    "53706163652037203020522f4c656e6774682038203020522f42697473506572"
    "436f6d706f6e656e7420383e3e0a73747265616d0affd8fffe00245348412d31"
    "20697320646561642121212121852fec092339759c39b1a1c63c4c97e1fffe01"
    "7f46dc93a6b67e013b029aaa1db2560b45ca67d688c7f84b8c4c791fe02b3df6"
    "14f86db1690901c56b45c1530afedfb76038e972722fe7ad728f0e4904e046c2"
    "30570fe9d41398abe12ef5bc942be33542a4802d98b5d70f2a332ec37fac3514"
    "e74ddc0f2cc1a874cd0c78305a21566461309789606bd0bf3f98cda8044629a1"
)

# Authentic 640-byte SHA-1-is-a-Shambles chosen-prefix pair (sha-mbles-1.bin, sha-mbles-2.bin).
# Standard SHA-1 of both: 8ac60ba76f1999a1ab70223f225aefdc78d4ddc0
SHAMBLES_1_HEX = (
    "99040d047fe81780012000ff4b65792069732070617274206f66206120636f6c"
    "6c6973696f6e212049742773206120747261702179c61af0afcc054515d9274e"
    "7307624b1dc7fb23988bb8de8b575dba7b9eab31c1674b6d974378a827732ff5"
    "851c76a2e60772b5a47ce1eac40bb993c12d8c70e24a4f8d5fcdedc1b32c9cf1"
    "9e31af2429759d42e4dfdb31719f587623ee552939b6dcdc459fca53553b70f8"
    "7ede30a247ea3af6c759a2f20b320d760db64ff479084fd3ccb3cdd48362d96a"
    "9c430617caff6c36c637e53fde28417f626fec54ed7943a46e5f5730f2bb38fb"
    "1df6e0090010d00e24ad78bf92641993608e8d158a789f34c46fe1e6027f35a4"
    "cbfb827076c50eca0e8b7cca69bb2c2b790259f9bf9570dd8d4437a3115faff7"
    "c3cac09ad25266055c27104755178eaeff825a2caa2acfb5de64ce7641dc59a5"
    "41a9fc9c756756e2e23dc713c8c24c9790aa6b0e38a7f55f14452a1ca2850ddd"
    "9562fd9a18ad42496aa97008f74672f68ef461eb88b09933d626b4f918749cc0"
    "27fddd6c425fc4216835d0134d15285bab2cb784a4f7cbb4fb514d4bf0f6237c"
    "f00a9e9f132b9a066e6fd17f6c42987478586ff651af96747fb426b9872b9a88"
    "e4063f59bb334cc00650f83a80c42751b71974d300fc2819a2e8f1e32c1b51cb"
    "18e6bfc4db9baef675d4aaf5b1574a047f8f6dd2ec153a93412293974d928f88"
    "ced9363cfef97ce2e742bf34c96b8ef3875676fea5cca8e5f7dea0bab2413d4d"
    "e00ee71ee01f162bdb6d1eafd925e6aebaae6a354ef17cf205a404fbdb12fc45"
    "4d41fdd95cf2459664a2ad032d1da60a73264075d7f1e0d6c1403ae7a0d861df"
    "3fe5707188dd5e07d1589b9f8b6630553f8fc352b3e0c27da80bddba4c64020d"
)
SHAMBLES_2_HEX = (
    "99030d047fe81780011800ff50726163746963616c205348412d312063686f73"
    "656e2d70726566697820636f6c6c6973696f6e211d276c6ba661e1040e1f7d76"
    "7f076249ddc7fb332c8bb8c2b7575dbec79eab2be1674b7db34378b4cb732fe1"
    "891c76a0260772a5107ce1f6e80bb9977d2d8c68524a4f9d5fcdedcd0b2c9ce1"
    "9231af26e9759d5250dfdb2d4d9f58729fee553319b6dccc619fca4fb93b70ec"
    "72de30a087ea3ae67359a2ee27320d72b1b64fecc9084fc3ccb3cdd83b62d97a"
    "904306150aff6c267237e523e228417bde6fec4ecd7943b44a5f572c1ebb38ef"
    "11f6e00bc010d01e90ad78a3be641997dc8e8d0d3a789f24c46fe1eaba7f35b4"
    "c7fb8272b6c50edaba8b7cd655bb2c2fc50259e39f9570cda94437bffd5fafe3"
    "cfcac09812526615e827105b79178eaa43825a341a2acfa5de64ce7af9dc59b5"
    "4da9fc9eb56756f2563dc70ff4c24c932caa6b1418a7f54f30452a004e850dc9"
    "9962fd98d8ad4259dea97014db4672f232f461f338b09923d626b4f5a0749cd0"
    "2bfddd6e825fc431dc35d00f7115285f172cb79e84f7cba4df514d571cf62368"
    "fc0a9e9dd32b9a16da6fd16340429870c4586feee1af96647fb426b53f2b9a98"
    "e8063f5b7b334cd0b250f826bcc427550b1974c920fc280986e8f1ffc01b51df"
    "14e6bfc61b9baee6c1d4aae99d574a00c38f6dca5c153a834122939bf5928f98"
    "c2d9363e3ef97cf25342bf28f56b8ef73b5676e485cca8f5d3dea0a65e413d59"
    "ec0ee71c201f163b6f6d1eb3f525e6aa06ae6a2dfef17ce205a404f76312fc55"
    "4141fddb9cf24586d0a2ad1f111da60ecf26406ff7f1e0c6e5403afb4cd861cb"
    "33e5707348dd5e1765589b83a7663051838fc34a03e0c26da80bddb6f464021d"
)

RUST_MAIN = r'''
use std::time::Instant;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }
fn unhex(s: &str) -> Vec<u8> { (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect() }

fn check_vec(name: &str, data: &[u8]) {
    use sha1::Digest as _;
    let plain = hex(&sha1::Sha1::digest(data));

    let mut h_chk: sha1_checked::Sha1 = sha1_checked::Builder::default().safe_hash(true).build();
    sha1_checked::Digest::update(&mut h_chk, data);
    let (chk_coll, chk_hash) = match h_chk.try_finalize() {
        sha1_checked::CollisionResult::Ok(d) => (false, hex(&d)),
        sha1_checked::CollisionResult::Collision(d) | sha1_checked::CollisionResult::Mitigated(d) => (true, hex(&d)),
    };

    let mut h_dc = sha1collisiondetection::Sha1CD::default();
    h_dc.update(data);
    let mut out_dc = sha1collisiondetection::Output::default();
    let dc_coll = h_dc.finalize_into_dirty_cd(&mut out_dc).is_err();

    println!(
        "{{\"name\":\"{}\",\"len\":{},\"plain_sha1\":\"{}\",\"sha1_checked_collision\":{},\"sha1_checked_safe_hash\":\"{}\",\"sha1dc_crate_collision\":{},\"sha1dc_crate_safe_hash\":\"{}\"}}",
        name, data.len(), plain, chk_coll, chk_hash, dc_coll, hex(&out_dc)
    );
}

fn verify_c2sp_note() -> bool {
    let b64 = |s: &str| -> Vec<u8> {
        let mut out = Vec::new();
        let (mut buf, mut bits) = (0u32, 0u8);
        for c in s.bytes() {
            if c == b'=' { break; }
            let v = match c { b'A'..=b'Z' => c - b'A', b'a'..=b'z' => c - b'a' + 26, b'0'..=b'9' => c - b'0' + 52, b'+' => 62, b'/' => 63, _ => panic!("bad b64") } as u32;
            buf = (buf << 6) | v;
            bits += 6;
            if bits >= 8 { bits -= 8; out.push(((buf >> bits) & 0xFF) as u8); }
        }
        out
    };
    let vk = b64("AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k");
    assert_eq!(vk.len(), 33);
    assert_eq!(vk[0], 0x01);
    let pk = ed25519_compact::PublicKey::from_slice(&vk[1..]).unwrap();
    let sig_raw = b64("Uw2QOkn8srV1yJGh2VYRlL1Tnagv1YEq6TfXppzi2ONncAlTgK7Ztg1ERYNZXsYjOBH3mFXmRKuwHjG1Yu72IneyaQM=");
    assert_eq!(&sig_raw[0..4], &[0x53, 0x0d, 0x90, 0x3a]);
    let sig = ed25519_compact::Signature::from_slice(&sig_raw[4..]).unwrap();
    pk.verify(b"This is an example message.\n", &sig).is_ok()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (s1, s2, m1, m2) = (unhex(&args[1]), unhex(&args[2]), unhex(&args[3]), unhex(&args[4]));
    let git_blob = |p: &[u8]| -> Vec<u8> { let mut v = format!("blob {}\0", p.len()).into_bytes(); v.extend_from_slice(p); v };

    println!("[");
    check_vec("raw_shattered_1", &s1); println!(",");
    check_vec("raw_shattered_2", &s2); println!(",");
    check_vec("raw_shambles_1", &m1); println!(",");
    check_vec("raw_shambles_2", &m2); println!(",");
    check_vec("git_blob_shattered_1", &git_blob(&s1)); println!(",");
    check_vec("git_blob_shattered_2", &git_blob(&s2)); println!(",");
    check_vec("git_blob_shambles_1", &git_blob(&m1)); println!(",");
    check_vec("git_blob_shambles_2", &git_blob(&m2)); println!(",");

    let buf = vec![0x5au8; 64 * 1024 * 1024];
    let t0 = Instant::now();
    { use sha1::Digest as _; std::hint::black_box(sha1::Sha1::digest(&buf)); }
    let dt_plain = t0.elapsed().as_secs_f64();

    let t1 = Instant::now();
    { let mut h = sha1_checked::Sha1::default(); sha1_checked::Digest::update(&mut h, &buf); std::hint::black_box(h.try_finalize()); }
    let dt_chk = t1.elapsed().as_secs_f64();

    let t2 = Instant::now();
    { let mut h = sha1collisiondetection::Sha1CD::default(); h.update(&buf); let mut o = sha1collisiondetection::Output::default(); let _ = std::hint::black_box(h.finalize_into_dirty_cd(&mut o)); }
    let dt_dc = t2.elapsed().as_secs_f64();

    println!(
        "{{\"throughput_mib_s\":{{\"sha1\":{:.1},\"sha1_checked\":{:.1},\"sha1collisiondetection\":{:.1}}},\"c2sp_note_verified\":{}}}",
        64.0 / dt_plain, 64.0 / dt_chk, 64.0 / dt_dc, verify_c2sp_note()
    );
    println!("]");
}
'''


def build_pack_v2(blob_payload: bytes) -> bytes:
    buf = bytearray(b"PACK")
    buf.extend(struct.pack(">II", 2, 1))
    sz = len(blob_payload)
    b0 = (3 << 4) | (sz & 0x0F)
    sz >>= 4
    if sz:
        b0 |= 0x80
    buf.append(b0)
    while sz:
        nxt = sz & 0x7F
        sz >>= 7
        if sz:
            nxt |= 0x80
        buf.append(nxt)
    buf.extend(zlib.compress(blob_payload))
    buf.extend(hashlib.sha1(buf).digest())
    return bytes(buf)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--skip-rust", action="store_true", help="Skip Rust compilation/throughput test")
    args = ap.parse_args()

    s1, s2 = bytes.fromhex(SHATTERED_1_HEX), bytes.fromhex(SHATTERED_2_HEX)
    m1, m2 = bytes.fromhex(SHAMBLES_1_HEX), bytes.fromhex(SHAMBLES_2_HEX)
    assert hashlib.sha1(s1).hexdigest() == hashlib.sha1(s2).hexdigest() == "f92d74e3874587aaf443d1db961d4e26dde13e9c"
    assert hashlib.sha1(m1).hexdigest() == hashlib.sha1(m2).hexdigest() == "8ac60ba76f1999a1ab70223f225aefdc78d4ddc0"

    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        repo = base / "bare.git"
        repo.mkdir()
        subprocess.run(["git", "init", "--bare"], cwd=repo, capture_output=True, check=True)

        git_results = {}
        for name, data in (("shattered_1", s1), ("shattered_2", s2), ("shambles_1", m1), ("shambles_2", m2)):
            ho = subprocess.run(["git", f"--git-dir={repo}", "hash-object", "--stdin"], input=data, capture_output=True)
            pk = build_pack_v2(data)
            pk_path = base / f"{name}.pack"
            pk_path.write_bytes(pk)
            ip = subprocess.run(["git", f"--git-dir={repo}", "index-pack", "--strict", str(pk_path)], capture_output=True)
            uo = subprocess.run(["git", f"--git-dir={repo}", "unpack-objects", "--strict"], input=pk, capture_output=True)
            git_results[name] = {
                "hash_object_rc": ho.returncode,
                "git_blob_oid": ho.stdout.decode().strip(),
                "index_pack_rc": ip.returncode,
                "unpack_objects_rc": uo.returncode,
            }

        rust_results = None
        if not args.skip_rust:
            proj = base / "rust_probe"
            (proj / "src").mkdir(parents=True)
            (proj / "Cargo.toml").write_text(
                '[package]\nname = "sha1dc_c2sp_probe"\nversion = "0.1.0"\nedition = "2021"\n\n'
                "[dependencies]\n"
                'sha1 = { version = "0.10", default-features = false }\n'
                'sha1-checked = { version = "0.10", default-features = false }\n'
                'sha1collisiondetection = { version = "0.4", default-features = false }\n'
                'ed25519-compact = { version = "2.6", default-features = false }\n'
            )
            (proj / "src" / "main.rs").write_text(RUST_MAIN)
            subprocess.run(["cargo", "build", "--release"], cwd=proj, capture_output=True, check=True)
            rr = subprocess.run(
                [str(proj / "target" / "release" / "sha1dc_c2sp_probe"), SHATTERED_1_HEX, SHATTERED_2_HEX, SHAMBLES_1_HEX, SHAMBLES_2_HEX],
                cwd=proj,
                capture_output=True,
                text=True,
                check=True,
            )
            rust_results = json.loads(rr.stdout)

        print(json.dumps({"git_cli": git_results, "rust": rust_results}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
