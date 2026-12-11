#!/usr/bin/env python3
"""C2SP tlog-checkpoint / cosignature/v1 / RFC 6962 release-epoch verifier probe.

Exercises:
  1. Exact C2SP signed-note key_id derivation (0x01 log Ed25519, 0x04 witness cosignature/v1)
     and canonical RFC 4648 base64 + vkey validation (including the official C2SP/C2SP vector).
  2. RFC 6962 Merkle Tree Hash (0x00 leaf / 0x01 node), inclusion proof, and consistency proof.
  3. M-of-N witness cosignature/v1 verification with timestamp freshness window enforcement.
  4. Release-epoch leaf binding + full delta-range monotonicity & cumulative revocation check.
  5. Negative controls:
     - NC1: Line-4 extension split-view forgery under a compliant C2SP witness (Ed25519 & ML-DSA-44 model).
     - NC2: Skipped-epoch un-revocation (pairwise check fooled, full delta-range verifier catches).
     - NC3: min_valid_epoch rollback across skipped epoch.
     - NC4: Stale / future witness timestamp outside freshness window.
     - NC5: Insufficient witness quorum (< M-of-N) and duplicate witness signature replay.
     - NC6: Non-canonical base64 signature padding and tampered Merkle leaf bytes.
"""

from __future__ import annotations

import base64
import hashlib
import json
import struct
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple

from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)
from cryptography.hazmat.primitives.serialization import (
    Encoding,
    PublicFormat,
)

SIG_TYPE_ED25519_LOG = 0x01
SIG_TYPE_ED25519_COSIG_V1 = 0x04


# ---------------------------------------------------------------------------
# Canonical RFC 4648 base64 (Section 3.5)
# ---------------------------------------------------------------------------

def b64_encode(data: bytes) -> str:
    return base64.b64encode(data).decode("ascii")


def b64_decode_strict(s: str) -> bytes:
    raw = base64.b64decode(s.encode("ascii"), validate=True)
    if base64.b64encode(raw).decode("ascii") != s:
        raise ValueError("non-canonical RFC 4648 base64 encoding")
    return raw


# ---------------------------------------------------------------------------
# RFC 6962 Merkle Tree, Inclusion Proofs, Consistency Proofs
# ---------------------------------------------------------------------------

EMPTY_TREE_HASH = hashlib.sha256(b"").digest()


def hash_leaf(data: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + data).digest()


def hash_children(left: bytes, right: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left + right).digest()


def largest_power_of_two_less_than(n: int) -> int:
    assert n > 1
    return 1 << ((n - 1).bit_length() - 1)


def mth_from_hashes(leaf_hashes: Sequence[bytes]) -> bytes:
    n = len(leaf_hashes)
    if n == 0:
        return EMPTY_TREE_HASH
    if n == 1:
        return leaf_hashes[0]
    k = largest_power_of_two_less_than(n)
    return hash_children(mth_from_hashes(leaf_hashes[:k]), mth_from_hashes(leaf_hashes[k:]))


def inclusion_proof(leaf_hashes: Sequence[bytes], index: int) -> List[bytes]:
    n = len(leaf_hashes)
    if not (0 <= index < n):
        raise ValueError("index out of range")
    if n == 1:
        return []
    k = largest_power_of_two_less_than(n)
    if index < k:
        return inclusion_proof(leaf_hashes[:k], index) + [mth_from_hashes(leaf_hashes[k:])]
    return inclusion_proof(leaf_hashes[k:], index - k) + [mth_from_hashes(leaf_hashes[:k])]


def verify_inclusion(
    leaf_data: bytes,
    index: int,
    tree_size: int,
    proof: Sequence[bytes],
    expected_root: bytes,
) -> bool:
    if tree_size == 0 or not (0 <= index < tree_size):
        return False
    fn = index
    sn = tree_size - 1
    r = hash_leaf(leaf_data)
    for p in proof:
        if len(p) != 32:
            return False
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            r = hash_children(p, r)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            r = hash_children(r, p)
        fn >>= 1
        sn >>= 1
    return sn == 0 and r == expected_root


def _subproof(m: int, leaf_hashes: Sequence[bytes], b: bool) -> List[bytes]:
    n = len(leaf_hashes)
    if m == n:
        return [] if b else [mth_from_hashes(leaf_hashes)]
    k = largest_power_of_two_less_than(n)
    if m <= k:
        return _subproof(m, leaf_hashes[:k], b) + [mth_from_hashes(leaf_hashes[k:])]
    return _subproof(m - k, leaf_hashes[k:], False) + [mth_from_hashes(leaf_hashes[:k])]


def consistency_proof(leaf_hashes: Sequence[bytes], first: int) -> List[bytes]:
    second = len(leaf_hashes)
    if not (0 <= first <= second):
        raise ValueError("invalid tree sizes")
    if first == 0 or first == second:
        return []
    return _subproof(first, leaf_hashes, True)


def verify_consistency(
    first: int,
    first_hash: bytes,
    second: int,
    second_hash: bytes,
    proof: Sequence[bytes],
) -> bool:
    if first < 0 or second < first:
        return False
    if first == 0:
        return len(proof) == 0 and first_hash == EMPTY_TREE_HASH
    if first == second:
        return len(proof) == 0 and first_hash == second_hash
    if not proof:
        return False
    # RFC 9162 Section 2.1.4.2 / RFC 6962 Section 2.1.2 verification
    fn = first - 1
    sn = second - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    if (first & (first - 1)) == 0:
        # first is exact power of two: prepend first_hash as implicit start
        nodes = [first_hash] + list(proof)
    else:
        nodes = list(proof)
    if len(nodes[0]) != 32:
        return False
    fr = nodes[0]
    sr = nodes[0]
    for c in nodes[1:]:
        if len(c) != 32:
            return False
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            fr = hash_children(c, fr)
            sr = hash_children(c, sr)
            while (fn & 1) == 0 and fn != 0:
                fn >>= 1
                sn >>= 1
        else:
            sr = hash_children(sr, c)
        fn >>= 1
        sn >>= 1
    return sn == 0 and fr == first_hash and sr == second_hash


# ---------------------------------------------------------------------------
# C2SP Signed Notes, Key IDs, Checkpoints, and Witness Cosignature/v1
# ---------------------------------------------------------------------------

def c2sp_key_id(name: str, sig_type: int, pubkey_bytes: bytes) -> bytes:
    h = hashlib.sha256(name.encode("utf-8") + b"\x0a" + bytes([sig_type]) + pubkey_bytes).digest()
    return h[:4]


def format_vkey(name: str, sig_type: int, pubkey_bytes: bytes) -> str:
    kid = c2sp_key_id(name, sig_type, pubkey_bytes)
    return f"{name}+{kid.hex()}+{b64_encode(bytes([sig_type]) + pubkey_bytes)}"


def parse_vkey(vkey: str) -> Tuple[str, bytes, int, bytes]:
    parts = vkey.split("+")
    if len(parts) != 3:
        raise ValueError("vkey must have exactly 3 '+'-separated parts")
    name, kid_hex, payload_b64 = parts
    if not name or any(ch.isspace() or ord(ch) < 0x20 for ch in name):
        raise ValueError("invalid key name")
    kid = bytes.fromhex(kid_hex)
    if len(kid) != 4:
        raise ValueError("key id must be 4 bytes")
    payload = b64_decode_strict(payload_b64)
    if len(payload) < 2:
        raise ValueError("vkey payload too short")
    sig_type = payload[0]
    pubkey = payload[1:]
    if c2sp_key_id(name, sig_type, pubkey) != kid:
        raise ValueError("key id mismatch")
    return name, kid, sig_type, pubkey


@dataclass(frozen=True)
class KeyPair:
    name: str
    sig_type: int
    priv: Ed25519PrivateKey

    @property
    def pub_bytes(self) -> bytes:
        return self.priv.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw)

    @property
    def key_id(self) -> bytes:
        return c2sp_key_id(self.name, self.sig_type, self.pub_bytes)

    @property
    def vkey(self) -> str:
        return format_vkey(self.name, self.sig_type, self.pub_bytes)

    def sign_log_note(self, note_text: str) -> str:
        assert self.sig_type == SIG_TYPE_ED25519_LOG
        sig = self.priv.sign(note_text.encode("utf-8"))
        return f"\u2014 {self.name} {b64_encode(self.key_id + sig)}\n"

    def sign_cosignature_v1(self, note_text: str, timestamp: int) -> str:
        assert self.sig_type == SIG_TYPE_ED25519_COSIG_V1
        msg = f"cosignature/v1\ntime {timestamp}\n{note_text}".encode("utf-8")
        sig = self.priv.sign(msg)
        payload = self.key_id + struct.pack(">Q", timestamp) + sig
        return f"\u2014 {self.name} {b64_encode(payload)}\n"


def format_checkpoint_body(
    origin: str,
    tree_size: int,
    root_hash: bytes,
    extension_lines: Sequence[str] = (),
) -> str:
    lines = [origin, str(tree_size), b64_encode(root_hash)]
    lines.extend(extension_lines)
    return "\n".join(lines) + "\n"


def parse_signed_note(raw: str) -> Tuple[str, List[Tuple[str, bytes, bytes]]]:
    for ch in raw:
        if ord(ch) < 0x20 and ch != "\n":
            raise ValueError("signed note contains forbidden ASCII control char")
    idx = raw.rfind("\n\n")
    if idx < 0:
        raise ValueError("missing blank line separating note body and signatures")
    body = raw[: idx + 1]
    sig_block = raw[idx + 2 :]
    if not sig_block.endswith("\n"):
        raise ValueError("signature block must end with newline")
    sigs: List[Tuple[str, bytes, bytes]] = []
    seen_pairs: Set[Tuple[str, bytes]] = set()
    for line in sig_block.splitlines():
        if not line.startswith("\u2014 "):
            raise ValueError(f"malformed signature line: {line!r}")
        rest = line[2:]
        sp = rest.find(" ")
        if sp <= 0:
            raise ValueError("missing space between key name and signature")
        kname = rest[:sp]
        sig_b64 = rest[sp + 1 :]
        raw_sig = b64_decode_strict(sig_b64)
        if len(raw_sig) < 5:
            raise ValueError("signature too short")
        kid, sig_body = raw_sig[:4], raw_sig[4:]
        if (kname, kid) in seen_pairs:
            raise ValueError(f"duplicate (key_name, key_id) signature: {kname}")
        seen_pairs.add((kname, kid))
        sigs.append((kname, kid, sig_body))
    if not sigs:
        raise ValueError("note has zero signatures")
    return body, sigs


def parse_checkpoint_body(body: str) -> Tuple[str, int, bytes, List[str]]:
    if not body.endswith("\n"):
        raise ValueError("checkpoint body must end with newline")
    lines = body[:-1].split("\n")
    if len(lines) < 3:
        raise ValueError("checkpoint body requires at least 3 lines")
    origin, size_str, root_b64 = lines[0], lines[1], lines[2]
    if not origin:
        raise ValueError("empty origin")
    if size_str != "0" and (not size_str.isdigit() or size_str.startswith("0")):
        raise ValueError(f"invalid decimal tree size: {size_str!r}")
    tree_size = int(size_str)
    root_hash = b64_decode_strict(root_b64)
    if len(root_hash) != 32:
        raise ValueError("root hash must be 32 bytes")
    ext = lines[3:]
    if any(e == "" for e in ext):
        raise ValueError("extension lines must be non-empty")
    return origin, tree_size, root_hash, ext


# ---------------------------------------------------------------------------
# Simulated Standard C2SP Witness (matching litewitness & transparency-dev/witness)
# ---------------------------------------------------------------------------

class StandardC2SPWitness:
    """Faithfully mirrors transparency-dev/witness & litewitness add-checkpoint logic.

    Tracks ONLY (origin -> (tree_size, root_hash)), NOT extension lines!
    When old_size == known_size and new_size == known_size and new_hash == known_hash,
    it cosigns the submitted note text (including arbitrary Line 4+ extensions), matching
    tlog-witness.md:164-166, torchwood/internal/witness/witness.go:271-293, and
    transparency-dev/witness/witness/witness.go:291-334.
    """

    def __init__(self, key: KeyPair, log_vkey: str):
        self.key = key
        lname, lkid, ltype, lpub = parse_vkey(log_vkey)
        assert ltype == SIG_TYPE_ED25519_LOG
        self.log_origin = lname
        self.log_kid = lkid
        self.log_pub = Ed25519PublicKey.from_public_bytes(lpub)
        self.state: Tuple[int, bytes] = (0, EMPTY_TREE_HASH)

    def add_checkpoint(
        self,
        old_size: int,
        cproof: Sequence[bytes],
        checkpoint_note: str,
        now_ts: int,
    ) -> Tuple[int, str]:
        body, sigs = parse_signed_note(checkpoint_note)
        origin, new_size, new_hash, _ext_ignored = parse_checkpoint_body(body)
        if origin != self.log_origin:
            return 404, "unknown log"
        verified_log = False
        for kname, kid, sbytes in sigs:
            if kname == self.log_origin and kid == self.log_kid:
                try:
                    self.log_pub.verify(sbytes, body.encode("utf-8"))
                    verified_log = True
                except Exception:
                    return 403, "invalid log signature"
        if not verified_log:
            return 403, "no valid log signature"
        known_size, known_hash = self.state
        if old_size > new_size:
            return 400, "old > new"
        if old_size != known_size:
            return 409, f"{known_size}\n"
        if new_size == 0 and new_hash != EMPTY_TREE_HASH:
            return 422, "bad empty tree root"
        if old_size == 0:
            if cproof:
                return 422, "non-empty proof for old_size=0"
        else:
            if not verify_consistency(known_size, known_hash, new_size, new_hash, cproof):
                return 422, "consistency proof failed"
        self.state = (new_size, new_hash)
        return 200, self.key.sign_cosignature_v1(body, now_ts)


# ---------------------------------------------------------------------------
# Release-Epoch Record & Verifier (Strict RFC 6962 Leaf Binding + Delta Scan)
# ---------------------------------------------------------------------------

def canonical_epoch_leaf(
    epoch: int,
    git_commit: str,
    tcb_tree_sha256: str,
    oci_digests: Dict[str, str],
    min_valid_epoch: int,
    revoked_epochs: Sequence[int],
) -> bytes:
    obj = {
        "schema": "release-epoch/1",
        "epoch": epoch,
        "git_commit": git_commit,
        "tcb_tree_sha256": tcb_tree_sha256,
        "oci_digests": {k: oci_digests[k] for k in sorted(oci_digests)},
        "min_valid_epoch": min_valid_epoch,
        "revoked_epochs": sorted(set(revoked_epochs)),
    }
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("utf-8")


@dataclass
class CachedVerifierState:
    tree_size: int
    root_hash: bytes
    max_epoch: int
    min_valid_epoch: int
    revoked_epochs: Set[int]


def verify_checkpoint_with_quorum(
    checkpoint_note: str,
    log_vkey: str,
    witness_vkeys: Sequence[str],
    quorum_m: int,
    auditor_now: int,
    max_age_secs: int,
    max_skew_secs: int = 300,
    forbid_extensions: bool = True,
) -> Tuple[str, int, bytes, List[Tuple[str, int]]]:
    lname, lkid, ltype, lpub_bytes = parse_vkey(log_vkey)
    assert ltype == SIG_TYPE_ED25519_LOG
    lpub = Ed25519PublicKey.from_public_bytes(lpub_bytes)

    witness_map: Dict[Tuple[str, bytes], Ed25519PublicKey] = {}
    for wvk in witness_vkeys:
        wname, wkid, wtype, wpub_bytes = parse_vkey(wvk)
        assert wtype == SIG_TYPE_ED25519_COSIG_V1
        witness_map[(wname, wkid)] = Ed25519PublicKey.from_public_bytes(wpub_bytes)

    body, sigs = parse_signed_note(checkpoint_note)
    origin, tree_size, root_hash, ext = parse_checkpoint_body(body)
    if origin != lname:
        raise ValueError(f"origin mismatch: {origin!r} != {lname!r}")
    if forbid_extensions and ext:
        raise ValueError("checkpoint contains forbidden Line 4+ extension lines")

    log_verified = False
    verified_witnesses: List[Tuple[str, int]] = []
    seen_witness_names: Set[str] = set()

    for kname, kid, sbytes in sigs:
        if kname == lname and kid == lkid:
            lpub.verify(sbytes, body.encode("utf-8"))
            log_verified = True
        elif (kname, kid) in witness_map:
            if len(sbytes) != 8 + 64:
                raise ValueError("cosignature/v1 must be 8B timestamp + 64B Ed25519 sig")
            ts = struct.unpack(">Q", sbytes[:8])[0]
            sig = sbytes[8:]
            msg = f"cosignature/v1\ntime {ts}\n{body}".encode("utf-8")
            witness_map[(kname, kid)].verify(sig, msg)
            if ts > auditor_now + max_skew_secs:
                raise ValueError(f"witness {kname} timestamp {ts} exceeds future skew bound")
            if auditor_now - ts > max_age_secs:
                raise ValueError(f"witness {kname} timestamp {ts} is stale (age {auditor_now - ts}s > {max_age_secs}s)")
            if kname not in seen_witness_names:
                seen_witness_names.add(kname)
                verified_witnesses.append((kname, ts))

    if not log_verified:
        raise ValueError("missing verified log signature")
    if len(verified_witnesses) < quorum_m:
        raise ValueError(f"witness quorum not met: {len(verified_witnesses)} < {quorum_m}")
    return origin, tree_size, root_hash, verified_witnesses


def verify_delta_epochs(
    cached: CachedVerifierState,
    new_tree_size: int,
    new_root_hash: bytes,
    cproof: Sequence[bytes],
    delta_leaves: Sequence[Tuple[int, bytes, Sequence[bytes]]],
) -> CachedVerifierState:
    """Authenticate consistency from cached tree and EVERY newly appended leaf [old_size, new_size).

    Closing skipped-epoch un-revocation requires inspecting every index k in [cached.tree_size, new_tree_size)
    with a verified RFC 6962 inclusion proof against new_root_hash.
    """
    if not verify_consistency(
        cached.tree_size, cached.root_hash, new_tree_size, new_root_hash, cproof
    ):
        raise ValueError("RFC 6962 consistency proof failed")

    expected_indices = list(range(cached.tree_size, new_tree_size))
    provided_indices = [idx for idx, _, _ in delta_leaves]
    if provided_indices != expected_indices:
        raise ValueError(
            f"delta leaves must cover exact contiguous range [{cached.tree_size}, {new_tree_size}); "
            f"got {provided_indices}"
        )

    max_epoch = cached.max_epoch
    min_valid = cached.min_valid_epoch
    revoked = set(cached.revoked_epochs)

    for idx, leaf_bytes, iproof in delta_leaves:
        if not verify_inclusion(leaf_bytes, idx, new_tree_size, iproof, new_root_hash):
            raise ValueError(f"RFC 6962 inclusion proof failed for leaf {idx}")
        rec = json.loads(leaf_bytes.decode("utf-8"))
        if rec.get("schema") != "release-epoch/1":
            raise ValueError(f"unexpected leaf schema at {idx}")
        ep = int(rec["epoch"])
        mve = int(rec["min_valid_epoch"])
        rev = set(int(x) for x in rec["revoked_epochs"])
        if ep <= max_epoch:
            raise ValueError(f"non-monotonic epoch at leaf {idx}: {ep} <= {max_epoch}")
        if mve < min_valid:
            raise ValueError(
                f"min_valid_epoch rollback at leaf {idx}: {mve} < {min_valid}"
            )
        dropped = revoked - rev
        if dropped:
            raise ValueError(
                f"un-revocation detected at leaf {idx}: epochs {sorted(dropped)} disappeared"
            )
        max_epoch = ep
        min_valid = mve
        revoked = rev

    return CachedVerifierState(
        tree_size=new_tree_size,
        root_hash=new_root_hash,
        max_epoch=max_epoch,
        min_valid_epoch=min_valid,
        revoked_epochs=revoked,
    )


def run_all_tests() -> Dict[str, object]:
    results: Dict[str, object] = {}

    # 0. Verify official C2SP/C2SP@03649646 signed-note.md test vector (lines 181-188)
    vec_vkey = "example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k"
    vec_note = (
        "This is an example message.\n\n"
        "\u2014 example.com/foo Uw2QOkn8srV1yJGh2VYRlL1Tnagv1YEq6TfXppzi2ONncAlTgK7Ztg1ERYNZXsYjOBH3mFXmRKuwHjG1Yu72IneyaQM=\n"
    )
    vname, vkid, vtype, vpub = parse_vkey(vec_vkey)
    assert vname == "example.com/foo" and vkid.hex() == "530d903a" and vtype == 0x01
    vbody, vsigs = parse_signed_note(vec_note)
    Ed25519PublicKey.from_public_bytes(vpub).verify(vsigs[0][2], vbody.encode("utf-8"))
    results["official_c2sp_signed_note_vector"] = "PASS"

    # Build deterministic keys for reproducible test run
    log_key = KeyPair("tlog.example.org/releases", SIG_TYPE_ED25519_LOG, Ed25519PrivateKey.from_private_bytes(bytes([1] * 32)))
    w1_key = KeyPair("witness1.example.org/w", SIG_TYPE_ED25519_COSIG_V1, Ed25519PrivateKey.from_private_bytes(bytes([2] * 32)))
    w2_key = KeyPair("witness2.example.org/w", SIG_TYPE_ED25519_COSIG_V1, Ed25519PrivateKey.from_private_bytes(bytes([3] * 32)))
    w3_key = KeyPair("witness3.example.org/w", SIG_TYPE_ED25519_COSIG_V1, Ed25519PrivateKey.from_private_bytes(bytes([4] * 32)))
    witnesses = [StandardC2SPWitness(k, log_key.vkey) for k in (w1_key, w2_key, w3_key)]
    witness_vkeys = [k.vkey for k in (w1_key, w2_key, w3_key)]

    # Build a 4-epoch honest release log
    leaves: List[bytes] = []
    leaf_hashes: List[bytes] = []
    epochs_spec = [
        (1, "11" * 20, "aa" * 32, {"amd64": "sha256:" + "1a" * 32, "arm64": "sha256:" + "1b" * 32}, 1, []),
        (2, "22" * 20, "bb" * 32, {"amd64": "sha256:" + "2a" * 32, "arm64": "sha256:" + "2b" * 32}, 1, []),
        (3, "33" * 20, "cc" * 32, {"amd64": "sha256:" + "3a" * 32, "arm64": "sha256:" + "3b" * 32}, 2, [1]),
        (4, "44" * 20, "dd" * 32, {"amd64": "sha256:" + "4a" * 32, "arm64": "sha256:" + "4b" * 32}, 2, [1, 2]),
    ]
    for spec in epochs_spec:
        lb = canonical_epoch_leaf(*spec)
        leaves.append(lb)
        leaf_hashes.append(hash_leaf(lb))

    t0 = 1797000000
    # Witness tree at size 2 first
    root2 = mth_from_hashes(leaf_hashes[:2])
    body2 = format_checkpoint_body(log_key.name, 2, root2)
    cp2 = body2 + "\n" + log_key.sign_log_note(body2)
    cosigs2 = []
    for w in witnesses:
        code, resp = w.add_checkpoint(0, [], cp2, t0)
        assert code == 200, (code, resp)
        cosigs2.append(resp)
    cp2_cosigned = cp2 + "".join(cosigs2)

    # Positive test 1: cold start to size 2 (2-of-3 quorum)
    _, sz2, r2, vw2 = verify_checkpoint_with_quorum(cp2_cosigned, log_key.vkey, witness_vkeys, 2, t0 + 10, 3600)
    assert sz2 == 2 and r2 == root2 and len(vw2) == 3
    cold_state = CachedVerifierState(0, EMPTY_TREE_HASH, 0, 0, set())
    delta0_2 = [(i, leaves[i], inclusion_proof(leaf_hashes[:2], i)) for i in range(2)]
    state2 = verify_delta_epochs(cold_state, 2, root2, [], delta0_2)
    assert state2.max_epoch == 2 and state2.min_valid_epoch == 1 and state2.revoked_epochs == set()
    results["positive_cold_start_size2_3of3"] = "PASS"

    # Advance honest log from size 2 -> size 4 with consistency proof
    root4 = mth_from_hashes(leaf_hashes[:4])
    cproof_2_4 = consistency_proof(leaf_hashes[:4], 2)
    body4 = format_checkpoint_body(log_key.name, 4, root4)
    cp4 = body4 + "\n" + log_key.sign_log_note(body4)
    cosigs4 = []
    for w in witnesses[:2]:  # only 2 of 3 witnesses respond
        code, resp = w.add_checkpoint(2, cproof_2_4, cp4, t0 + 60)
        assert code == 200, (code, resp)
        cosigs4.append(resp)
    cp4_cosigned = cp4 + "".join(cosigs4)

    _, sz4, r4, vw4 = verify_checkpoint_with_quorum(cp4_cosigned, log_key.vkey, witness_vkeys, 2, t0 + 90, 3600)
    assert sz4 == 4 and r4 == root4 and len(vw4) == 2
    delta2_4 = [(i, leaves[i], inclusion_proof(leaf_hashes[:4], i)) for i in range(2, 4)]
    state4 = verify_delta_epochs(state2, 4, root4, cproof_2_4, delta2_4)
    assert state4.max_epoch == 4 and state4.min_valid_epoch == 2 and state4.revoked_epochs == {1, 2}
    results["positive_advance_2_to_4_2of3_quorum"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 1: Line-4 Extension Split-View Forgery
    # Show that BOTH compliant standard C2SP witnesses happily cosign TWO
    # conflicting Line-4 release-metadata views at the EXACT SAME (tree_size=4, root4),
    # whereas our strict verifier rejects Line-4 extensions completely!
    # -----------------------------------------------------------------------
    body4_ext_a = format_checkpoint_body(log_key.name, 4, root4, ["epoch=4 min_valid=2 revoked=1,2"])
    cp4_ext_a = body4_ext_a + "\n" + log_key.sign_log_note(body4_ext_a)
    sig_a_w1 = witnesses[0].add_checkpoint(4, [], cp4_ext_a, t0 + 120)
    sig_a_w2 = witnesses[1].add_checkpoint(4, [], cp4_ext_a, t0 + 120)
    assert sig_a_w1[0] == 200 and sig_a_w2[0] == 200

    body4_ext_b = format_checkpoint_body(log_key.name, 4, root4, ["epoch=4 min_valid=1 revoked=none"])
    cp4_ext_b = body4_ext_b + "\n" + log_key.sign_log_note(body4_ext_b)
    sig_b_w1 = witnesses[0].add_checkpoint(4, [], cp4_ext_b, t0 + 121)
    sig_b_w2 = witnesses[1].add_checkpoint(4, [], cp4_ext_b, t0 + 121)
    assert sig_b_w1[0] == 200 and sig_b_w2[0] == 200

    cp4_split_a = cp4_ext_a + sig_a_w1[1] + sig_a_w2[1]
    cp4_split_b = cp4_ext_b + sig_b_w1[1] + sig_b_w2[1]
    # Both verify cryptographically if extension lines were permitted!
    verify_checkpoint_with_quorum(cp4_split_a, log_key.vkey, witness_vkeys, 2, t0 + 130, 3600, forbid_extensions=False)
    verify_checkpoint_with_quorum(cp4_split_b, log_key.vkey, witness_vkeys, 2, t0 + 130, 3600, forbid_extensions=False)
    # Strict verifier (forbid_extensions=True) rejects both!
    try:
        verify_checkpoint_with_quorum(cp4_split_b, log_key.vkey, witness_vkeys, 2, t0 + 130, 3600, forbid_extensions=True)
        raise AssertionError("should have rejected Line 4 extension")
    except ValueError as e:
        assert "extension" in str(e)
    results["nc1_line4_split_view_demonstrated_and_blocked"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 2: Skipped-Epoch Un-Revocation Attack
    # Log appends leaf 4 (epoch 5, revokes epoch 3: revoked=[1,2,3])
    # and leaf 5 (epoch 6, SILENTLY DROPS epoch 3: revoked=[1,2]).
    # Notice pairwise(leaf 3 -> leaf 5) sees revoked {1,2} <= {1,2} (FOOLED!),
    # while verify_delta_epochs scans [4, 6) and catches un-revocation of epoch 3!
    # -----------------------------------------------------------------------
    leaf_revoke = canonical_epoch_leaf(5, "55" * 20, "ee" * 32, {"amd64": "sha256:" + "5a" * 32}, 2, [1, 2, 3])
    leaf_unrevoke = canonical_epoch_leaf(6, "66" * 20, "ff" * 32, {"amd64": "sha256:" + "6a" * 32}, 2, [1, 2])
    evil_leaves = leaves + [leaf_revoke, leaf_unrevoke]
    evil_hashes = leaf_hashes + [hash_leaf(leaf_revoke), hash_leaf(leaf_unrevoke)]
    root6 = mth_from_hashes(evil_hashes)
    cproof_4_6 = consistency_proof(evil_hashes, 4)
    assert verify_consistency(4, root4, 6, root6, cproof_4_6)

    # Pairwise naive check (only leaf 5 vs state4) is FOOLED:
    rec5 = json.loads(leaf_unrevoke.decode("utf-8"))
    naive_pairwise_accepts = (
        rec5["epoch"] > state4.max_epoch
        and rec5["min_valid_epoch"] >= state4.min_valid_epoch
        and state4.revoked_epochs.issubset(set(rec5["revoked_epochs"]))
        and verify_inclusion(leaf_unrevoke, 5, 6, inclusion_proof(evil_hashes, 5), root6)
    )
    assert naive_pairwise_accepts is True

    # Full delta verifier catches un-revocation at leaf 5:
    delta4_6 = [(i, evil_leaves[i], inclusion_proof(evil_hashes, i)) for i in range(4, 6)]
    try:
        verify_delta_epochs(state4, 6, root6, cproof_4_6, delta4_6)
        raise AssertionError("should have caught skipped-epoch un-revocation")
    except ValueError as e:
        assert "un-revocation" in str(e) and "[3]" in str(e)
    results["nc2_skipped_epoch_unrevocation_caught"] = "PASS (naive pairwise fooled=True, delta verifier caught epoch [3])"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 3: min_valid_epoch Rollback Across Skipped Epoch
    # -----------------------------------------------------------------------
    leaf_raise_mve = canonical_epoch_leaf(5, "55" * 20, "ee" * 32, {"amd64": "sha256:" + "5a" * 32}, 5, [1, 2])
    leaf_lower_mve = canonical_epoch_leaf(6, "66" * 20, "ff" * 32, {"amd64": "sha256:" + "6a" * 32}, 2, [1, 2])
    mve_leaves = leaves + [leaf_raise_mve, leaf_lower_mve]
    mve_hashes = leaf_hashes + [hash_leaf(leaf_raise_mve), hash_leaf(leaf_lower_mve)]
    root6_mve = mth_from_hashes(mve_hashes)
    cproof_4_6_mve = consistency_proof(mve_hashes, 4)
    delta4_6_mve = [(i, mve_leaves[i], inclusion_proof(mve_hashes, i)) for i in range(4, 6)]
    try:
        verify_delta_epochs(state4, 6, root6_mve, cproof_4_6_mve, delta4_6_mve)
        raise AssertionError("should have caught min_valid_epoch rollback")
    except ValueError as e:
        assert "min_valid_epoch rollback" in str(e)
    results["nc3_skipped_epoch_min_valid_rollback_caught"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 4: Stale & Future Witness Timestamps
    # -----------------------------------------------------------------------
    for label, now_check, expected_substr in [
        ("stale", t0 + 60 + 3601, "stale"),
        ("future", t0 + 60 - 301, "future skew"),
    ]:
        try:
            verify_checkpoint_with_quorum(cp4_cosigned, log_key.vkey, witness_vkeys, 2, now_check, 3600)
            raise AssertionError(f"should have rejected {label} timestamp")
        except ValueError as e:
            assert expected_substr in str(e)
    results["nc4_timestamp_freshness_window"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 5: Insufficient Quorum & Duplicate Witness Replay
    # -----------------------------------------------------------------------
    cp4_only_one = cp4 + cosigs4[0]
    try:
        verify_checkpoint_with_quorum(cp4_only_one, log_key.vkey, witness_vkeys, 2, t0 + 90, 3600)
        raise AssertionError("should have rejected 1-of-3 quorum")
    except ValueError as e:
        assert "quorum not met" in str(e)

    cp4_dup = cp4 + cosigs4[0] + cosigs4[0]
    try:
        verify_checkpoint_with_quorum(cp4_dup, log_key.vkey, witness_vkeys, 2, t0 + 90, 3600)
        raise AssertionError("should have rejected duplicate (key_name, key_id)")
    except ValueError as e:
        assert "duplicate" in str(e)
    results["nc5_quorum_and_duplicate_replay_blocked"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 6: Non-Canonical Base64 & Tampered Leaf Bytes
    # -----------------------------------------------------------------------
    # Flip an unused padding bit in base64 (RFC 4648 Section 3.5 non-canonical)
    bad_root_b64 = b64_encode(root4)
    # 32 bytes -> 44 chars ending with '='; last data char before '=' has 2 unused low bits
    alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    c_idx = alphabet.index(bad_root_b64[-2])
    flipped = alphabet[c_idx ^ 1]
    non_canon_b64 = bad_root_b64[:-2] + flipped + "="
    try:
        b64_decode_strict(non_canon_b64)
        raise AssertionError("should have rejected non-canonical base64")
    except ValueError as e:
        assert "non-canonical" in str(e)

    tampered_leaf = leaves[3].replace(b"4444", b"4445")
    assert not verify_inclusion(tampered_leaf, 3, 4, inclusion_proof(leaf_hashes[:4], 3), root4)
    results["nc6_non_canonical_b64_and_tampered_leaf"] = "PASS"

    # -----------------------------------------------------------------------
    # NEGATIVE CONTROL 7: Witness rejects non-extending split-view tree root (HTTP 422)
    # -----------------------------------------------------------------------
    alt_leaves = list(leaves[:3]) + [tampered_leaf]
    alt_root4 = mth_from_hashes([hash_leaf(x) for x in alt_leaves])
    alt_body4 = format_checkpoint_body(log_key.name, 4, alt_root4)
    alt_cp4 = alt_body4 + "\n" + log_key.sign_log_note(alt_body4)
    code_split, msg_split = witnesses[0].add_checkpoint(4, [], alt_cp4, t0 + 200)
    assert code_split == 422, (code_split, msg_split)
    results["nc7_witness_rejects_merkle_split_view_422"] = "PASS"

    return results


if __name__ == "__main__":
    res = run_all_tests()
    print(json.dumps(res, indent=2))
