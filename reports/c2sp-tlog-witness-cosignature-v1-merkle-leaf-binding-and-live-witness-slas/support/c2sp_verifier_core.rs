//! Zero-dependency pure-Rust C2SP tlog-checkpoint / cosignature/v1 / RFC 6962 verifier core.
//!
//! Enforces `#![forbid(unsafe_code)]`. Verifies:
//! - Strict canonical RFC 4648 base64 (Section 3.5)
//! - C2SP signed-note parsing, key_id = SHA-256(name || 0x0A || sig_type || pubkey)[:4]
//! - C2SP 3-line checkpoint parsing with mandatory Line 4+ extension rejection
//! - M-of-N witness cosignature/v1 (0x04) payload construction + timestamp freshness window
//! - RFC 6962 Merkle Tree Hash (0x00 leaf / 0x01 node), inclusion proofs, consistency proofs
//! - Contiguous delta-range release-epoch monotonicity & skipped-epoch un-revocation rejection
//!
//! Signature verification is parameterized by the `Ed25519Verifier` trait so callers can bind
//! a vetted RFC 8032 implementation (e.g., `ed25519-dalek`, `aws-lc-rs`, or `ring`) without
//! altering the protocol verification TCB.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

pub const SIG_TYPE_ED25519_LOG: u8 = 0x01;
pub const SIG_TYPE_ED25519_COSIG_V1: u8 = 0x04;

pub const EMPTY_TREE_HASH: [u8; 32] = [
    0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
    0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55,
];

pub trait Ed25519Verifier {
    fn verify(&self, pubkey: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool;
}

// ---------------------------------------------------------------------------
// Minimal FIPS 180-4 SHA-256 (zero external crates)
// ---------------------------------------------------------------------------

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let total_len: u64 = parts.iter().map(|p| p.len() as u64).sum();
    let mut buf = Vec::with_capacity(total_len as usize + 72);
    for p in parts {
        buf.extend_from_slice(p);
    }
    buf.push(0x80);
    while (buf.len() % 64) != 56 {
        buf.push(0);
    }
    buf.extend_from_slice(&(total_len * 8).to_be_bytes());
    for chunk in buf.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (slot, val) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(val);
        }
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

// ---------------------------------------------------------------------------
// Strict Canonical RFC 4648 Base64 (Section 3.5)
// ---------------------------------------------------------------------------

fn b64_val(b: u8) -> Result<u8, &'static str> {
    match b {
        b'A'..=b'Z' => Ok(b - b'A'),
        b'a'..=b'z' => Ok(b - b'a' + 26),
        b'0'..=b'9' => Ok(b - b'0' + 52),
        b'+' => Ok(62),
        b'/' => Ok(63),
        _ => Err("invalid base64 byte"),
    }
}

pub fn b64_decode_strict(s: &str) -> Result<Vec<u8>, &'static str> {
    let bytes = s.as_bytes();
    if bytes.is_empty() || (bytes.len() % 4) != 0 {
        return Err("invalid base64 length");
    }
    let mut out = Vec::with_capacity((bytes.len() / 4) * 3);
    for (ci, chunk) in bytes.chunks_exact(4).enumerate() {
        let is_last = (ci + 1) * 4 == bytes.len();
        let v0 = b64_val(chunk[0])?;
        let v1 = b64_val(chunk[1])?;
        if chunk[2] == b'=' {
            if !is_last || chunk[3] != b'=' || (v1 & 0x0f) != 0 {
                return Err("non-canonical base64 padding");
            }
            out.push((v0 << 2) | (v1 >> 4));
        } else if chunk[3] == b'=' {
            if !is_last {
                return Err("mid-stream base64 padding");
            }
            let v2 = b64_val(chunk[2])?;
            if (v2 & 0x03) != 0 {
                return Err("non-canonical base64 trailing bits");
            }
            out.push((v0 << 2) | (v1 >> 4));
            out.push((v1 << 4) | (v2 >> 2));
        } else {
            let v2 = b64_val(chunk[2])?;
            let v3 = b64_val(chunk[3])?;
            out.push((v0 << 2) | (v1 >> 4));
            out.push((v1 << 4) | (v2 >> 2));
            out.push((v2 << 6) | v3);
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// RFC 6962 Merkle Tree Primitives (Leaf 0x00, Node 0x01)
// ---------------------------------------------------------------------------

pub fn hash_leaf(data: &[u8]) -> [u8; 32] {
    sha256(&[&[0x00], data])
}

pub fn hash_children(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    sha256(&[&[0x01], left, right])
}

pub fn verify_inclusion(
    leaf_data: &[u8],
    index: u64,
    tree_size: u64,
    proof: &[[u8; 32]],
    expected_root: &[u8; 32],
) -> bool {
    if tree_size == 0 || index >= tree_size {
        return false;
    }
    let mut fn_ = index;
    let mut sn = tree_size - 1;
    let mut r = hash_leaf(leaf_data);
    for p in proof {
        if sn == 0 {
            return false;
        }
        if (fn_ & 1) == 1 || fn_ == sn {
            r = hash_children(p, &r);
            while (fn_ & 1) == 0 && fn_ != 0 {
                fn_ >>= 1;
                sn >>= 1;
            }
        } else {
            r = hash_children(&r, p);
        }
        fn_ >>= 1;
        sn >>= 1;
    }
    sn == 0 && &r == expected_root
}

pub fn verify_consistency(
    first: u64,
    first_hash: &[u8; 32],
    second: u64,
    second_hash: &[u8; 32],
    proof: &[[u8; 32]],
) -> bool {
    if second < first {
        return false;
    }
    if first == 0 {
        return proof.is_empty() && first_hash == &EMPTY_TREE_HASH;
    }
    if first == second {
        return proof.is_empty() && first_hash == second_hash;
    }
    if proof.is_empty() {
        return false;
    }
    let mut fn_ = first - 1;
    let mut sn = second - 1;
    while (fn_ & 1) == 1 {
        fn_ >>= 1;
        sn >>= 1;
    }
    let (mut fr, mut sr, rest) = if first.is_power_of_two() {
        (*first_hash, *first_hash, proof)
    } else {
        (proof[0], proof[0], &proof[1..])
    };
    for c in rest {
        if sn == 0 {
            return false;
        }
        if (fn_ & 1) == 1 || fn_ == sn {
            fr = hash_children(c, &fr);
            sr = hash_children(c, &sr);
            while (fn_ & 1) == 0 && fn_ != 0 {
                fn_ >>= 1;
                sn >>= 1;
            }
        } else {
            sr = hash_children(&sr, c);
        }
        fn_ >>= 1;
        sn >>= 1;
    }
    sn == 0 && &fr == first_hash && &sr == second_hash
}

// ---------------------------------------------------------------------------
// C2SP Signed Notes, VKeys, Checkpoints, and Witness Cosignature/v1
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VKey {
    pub name: String,
    pub key_id: [u8; 4],
    pub sig_type: u8,
    pub pubkey: [u8; 32],
}

pub fn c2sp_key_id(name: &str, sig_type: u8, pubkey: &[u8]) -> [u8; 4] {
    let digest = sha256(&[name.as_bytes(), &[0x0a, sig_type], pubkey]);
    [digest[0], digest[1], digest[2], digest[3]]
}

pub fn parse_vkey(s: &str) -> Result<VKey, &'static str> {
    let mut parts = s.split('+');
    let name = parts.next().ok_or("missing key name")?;
    let kid_hex = parts.next().ok_or("missing key id")?;
    let payload_b64 = parts.next().ok_or("missing key payload")?;
    if parts.next().is_some() || name.is_empty() || kid_hex.len() != 8 {
        return Err("malformed vkey");
    }
    if name.chars().any(|c| c.is_whitespace() || (c as u32) < 0x20) {
        return Err("invalid characters in key name");
    }
    let mut key_id = [0u8; 4];
    for i in 0..4 {
        key_id[i] = u8::from_str_radix(&kid_hex[2 * i..2 * i + 2], 16).map_err(|_| "bad hex")?;
    }
    let payload = b64_decode_strict(payload_b64)?;
    if payload.len() != 33 {
        return Err("expected 1-byte sig_type + 32-byte Ed25519 key");
    }
    let sig_type = payload[0];
    let mut pubkey = [0u8; 32];
    pubkey.copy_from_slice(&payload[1..]);
    if c2sp_key_id(name, sig_type, &pubkey) != key_id {
        return Err("vkey key_id digest mismatch");
    }
    Ok(VKey { name: name.to_string(), key_id, sig_type, pubkey })
}

#[derive(Clone, Debug)]
pub struct VerifiedCheckpoint {
    pub origin: String,
    pub tree_size: u64,
    pub root_hash: [u8; 32],
    pub witness_timestamps: Vec<(String, u64)>,
}

pub fn verify_checkpoint_note<V: Ed25519Verifier>(
    raw: &str,
    log_key: &VKey,
    witness_keys: &[VKey],
    quorum_m: usize,
    auditor_now: u64,
    max_age_secs: u64,
    max_skew_secs: u64,
    verifier: &V,
) -> Result<VerifiedCheckpoint, &'static str> {
    if raw.bytes().any(|b| b < 0x20 && b != b'\n') {
        return Err("forbidden ASCII control character");
    }
    let split = raw.rfind("\n\n").ok_or("missing note/signature separator")?;
    let body = &raw[..split + 1];
    let sig_block = &raw[split + 2..];
    if !sig_block.ends_with('\n') {
        return Err("signature block missing trailing newline");
    }
    let lines: Vec<&str> = body[..body.len() - 1].split('\n').collect();
    if lines.len() != 3 {
        return Err("checkpoint must have exactly 3 lines (Line 4+ extensions forbidden)");
    }
    let origin = lines[0];
    if origin != log_key.name {
        return Err("checkpoint origin mismatch");
    }
    let size_s = lines[1];
    if size_s.is_empty() || (size_s.len() > 1 && size_s.starts_with('0')) {
        return Err("non-canonical decimal tree size");
    }
    let tree_size: u64 = size_s.parse().map_err(|_| "invalid tree size")?;
    let root_vec = b64_decode_strict(lines[2])?;
    if root_vec.len() != 32 {
        return Err("root hash must be 32 bytes");
    }
    let mut root_hash = [0u8; 32];
    root_hash.copy_from_slice(&root_vec);

    let mut seen_pairs: BTreeSet<(&str, [u8; 4])> = BTreeSet::new();
    let mut seen_witnesses: BTreeSet<&str> = BTreeSet::new();
    let mut log_ok = false;
    let mut witness_timestamps = Vec::new();

    for line in sig_block.lines() {
        let rest = line.strip_prefix("\u{2014} ").ok_or("malformed signature prefix")?;
        let (kname, sig_b64) = rest.split_once(' ').ok_or("missing space in signature line")?;
        let sig_raw = b64_decode_strict(sig_b64)?;
        if sig_raw.len() < 5 {
            return Err("signature too short");
        }
        let kid = [sig_raw[0], sig_raw[1], sig_raw[2], sig_raw[3]];
        if !seen_pairs.insert((kname, kid)) {
            return Err("duplicate (key_name, key_id) signature");
        }
        let sig_body = &sig_raw[4..];
        if kname == log_key.name && kid == log_key.key_id {
            if sig_body.len() != 64 {
                return Err("bad Ed25519 log signature length");
            }
            let mut s = [0u8; 64];
            s.copy_from_slice(sig_body);
            if !verifier.verify(&log_key.pubkey, body.as_bytes(), &s) {
                return Err("log signature verification failed");
            }
            log_ok = true;
        } else if let Some(wk) = witness_keys.iter().find(|w| w.name == kname && w.key_id == kid) {
            if wk.sig_type != SIG_TYPE_ED25519_COSIG_V1 || sig_body.len() != 72 {
                return Err("bad cosignature/v1 payload length");
            }
            let ts = u64::from_be_bytes(sig_body[0..8].try_into().unwrap());
            let mut s = [0u8; 64];
            s.copy_from_slice(&sig_body[8..72]);
            let msg = format!("cosignature/v1\ntime {ts}\n{body}");
            if !verifier.verify(&wk.pubkey, msg.as_bytes(), &s) {
                return Err("witness cosignature verification failed");
            }
            if ts > auditor_now.saturating_add(max_skew_secs) {
                return Err("witness timestamp exceeds future skew bound");
            }
            if auditor_now > ts && (auditor_now - ts) > max_age_secs {
                return Err("witness timestamp is stale");
            }
            if seen_witnesses.insert(kname) {
                witness_timestamps.push((kname.to_string(), ts));
            }
        }
    }
    if !log_ok {
        return Err("missing verified log signature");
    }
    if witness_timestamps.len() < quorum_m {
        return Err("witness quorum not met");
    }
    Ok(VerifiedCheckpoint {
        origin: origin.to_string(),
        tree_size,
        root_hash,
        witness_timestamps,
    })
}

// ---------------------------------------------------------------------------
// Contiguous Delta-Range Release-Epoch Monotonicity Enforcement
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct EpochLeafSummary {
    pub index: u64,
    pub epoch: u64,
    pub min_valid_epoch: u64,
    pub revoked_epochs: BTreeSet<u64>,
    pub raw_leaf_bytes: Vec<u8>,
    pub inclusion_proof: Vec<[u8; 32]>,
}

#[derive(Clone, Debug)]
pub struct VerifierState {
    pub tree_size: u64,
    pub root_hash: [u8; 32],
    pub max_epoch: u64,
    pub min_valid_epoch: u64,
    pub revoked_epochs: BTreeSet<u64>,
}

pub fn advance_epoch_state(
    prev: &VerifierState,
    new_size: u64,
    new_root: &[u8; 32],
    cproof: &[[u8; 32]],
    delta_leaves: &[EpochLeafSummary],
) -> Result<VerifierState, &'static str> {
    if !verify_consistency(prev.tree_size, &prev.root_hash, new_size, new_root, cproof) {
        return Err("consistency proof failed");
    }
    let expected_len = (new_size - prev.tree_size) as usize;
    if delta_leaves.len() != expected_len {
        return Err("delta_leaves does not cover exact contiguous [old_size, new_size)");
    }
    let mut max_epoch = prev.max_epoch;
    let mut min_valid = prev.min_valid_epoch;
    let mut revoked = prev.revoked_epochs.clone();

    for (offset, leaf) in delta_leaves.iter().enumerate() {
        let idx = prev.tree_size + offset as u64;
        if leaf.index != idx {
            return Err("delta_leaves index discontinuity");
        }
        if !verify_inclusion(&leaf.raw_leaf_bytes, idx, new_size, &leaf.inclusion_proof, new_root) {
            return Err("leaf inclusion proof failed");
        }
        if leaf.epoch <= max_epoch {
            return Err("non-monotonic epoch");
        }
        if leaf.min_valid_epoch < min_valid {
            return Err("min_valid_epoch rollback detected");
        }
        if !revoked.is_subset(&leaf.revoked_epochs) {
            return Err("skipped-epoch un-revocation detected");
        }
        max_epoch = leaf.epoch;
        min_valid = leaf.min_valid_epoch;
        revoked = leaf.revoked_epochs.clone();
    }
    Ok(VerifierState {
        tree_size: new_size,
        root_hash: *new_root,
        max_epoch,
        min_valid_epoch: min_valid,
        revoked_epochs: revoked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    struct AcceptAllMock;
    impl Ed25519Verifier for AcceptAllMock {
        fn verify(&self, _pubkey: &[u8; 32], _msg: &[u8], _sig: &[u8; 64]) -> bool {
            true
        }
    }

    #[test]
    fn official_c2sp_vkey_and_empty_hash() {
        assert_eq!(sha256(&[b""]), EMPTY_TREE_HASH);
        let vk = parse_vkey("example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k")
            .expect("official C2SP signed-note.md vkey must parse");
        assert_eq!(vk.name, "example.com/foo");
        assert_eq!(vk.key_id, [0x53, 0x0d, 0x90, 0x3a]);
        assert_eq!(vk.sig_type, SIG_TYPE_ED25519_LOG);
    }

    #[test]
    fn merkle_inclusion_consistency_and_unrevocation_detection() {
        let l0 = b"{\"epoch\":1,\"min_valid_epoch\":1,\"revoked_epochs\":[]}";
        let l1 = b"{\"epoch\":2,\"min_valid_epoch\":1,\"revoked_epochs\":[1]}";
        let l2 = b"{\"epoch\":3,\"min_valid_epoch\":1,\"revoked_epochs\":[]}";
        let h0 = hash_leaf(l0);
        let h1 = hash_leaf(l1);
        let h2 = hash_leaf(l2);
        let r1 = h0;
        let r2 = hash_children(&h0, &h1);
        let r3 = hash_children(&r2, &h2);
        assert!(verify_inclusion(l0, 0, 3, &[h1, h2], &r3));
        assert!(verify_inclusion(l1, 1, 3, &[h0, h2], &r3));
        assert!(verify_inclusion(l2, 2, 3, &[r2], &r3));
        assert!(verify_consistency(1, &r1, 3, &r3, &[h1, h2]));
        assert!(!verify_consistency(1, &h1, 3, &r3, &[h1, h2]));

        let s1 = VerifierState {
            tree_size: 1,
            root_hash: r1,
            max_epoch: 1,
            min_valid_epoch: 1,
            revoked_epochs: BTreeSet::new(),
        };
        let delta = vec![
            EpochLeafSummary {
                index: 1,
                epoch: 2,
                min_valid_epoch: 1,
                revoked_epochs: BTreeSet::from([1]),
                raw_leaf_bytes: l1.to_vec(),
                inclusion_proof: vec![h0, h2],
            },
            EpochLeafSummary {
                index: 2,
                epoch: 3,
                min_valid_epoch: 1,
                revoked_epochs: BTreeSet::new(),
                raw_leaf_bytes: l2.to_vec(),
                inclusion_proof: vec![r2],
            },
        ];
        let err = advance_epoch_state(&s1, 3, &r3, &[h1, h2], &delta).unwrap_err();
        assert_eq!(err, "skipped-epoch un-revocation detected");
    }

    #[test]
    fn line4_extension_rejected() {
        let log_vk = parse_vkey("example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k").unwrap();
        let fake_sig_raw = [0x53u8, 0x0d, 0x90, 0x3a]
            .into_iter()
            .chain([0u8; 64])
            .collect::<Vec<_>>();
        let mut b64 = String::new();
        const TAB: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        for chunk in fake_sig_raw.chunks(3) {
            let b0 = chunk[0] as usize;
            let b1 = *chunk.get(1).unwrap_or(&0) as usize;
            let b2 = *chunk.get(2).unwrap_or(&0) as usize;
            b64.push(TAB[b0 >> 2] as char);
            b64.push(TAB[((b0 & 3) << 4) | (b1 >> 4)] as char);
            b64.push(if chunk.len() > 1 { TAB[((b1 & 0xf) << 2) | (b2 >> 6)] as char } else { '=' });
            b64.push(if chunk.len() > 2 { TAB[b2 & 0x3f] as char } else { '=' });
        }
        let note_with_ext = format!(
            "example.com/foo\n0\n47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=\nforged-line-4\n\n\u{2014} example.com/foo {b64}\n"
        );
        let err = verify_checkpoint_note(&note_with_ext, &log_vk, &[], 0, 1000, 3600, 300, &AcceptAllMock).unwrap_err();
        assert!(err.contains("Line 4+"));
    }
}
