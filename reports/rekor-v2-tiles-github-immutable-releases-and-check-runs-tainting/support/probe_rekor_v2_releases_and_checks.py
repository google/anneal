#!/usr/bin/env python3
"""Offline and optional live revalidation probe for:
  1. C2SP tlog-tiles wire geometry and unindexed scan vs. indexed proof cost;
  2. Sigstore SigningConfig v0.2 (Rekor v1 default vs. Rekor v2 opt-in);
  3. Live Sigstore bundle.v0.3 specimens (cosign v3.1.6, actions/attest-build-provenance,
     and GitHub Immutable Release release/v0.2 attestations);
  4. Optional --live read-only GitHub REST/GraphQL probes (requires `gh`).
"""

from __future__ import annotations

import argparse
import base64
import json
import math
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

TILE_WIDTH = 256
HASH_BYTES = 32
FULL_HASH_TILE_BYTES = TILE_WIDTH * HASH_BYTES  # 8,192 B
REKOR_V1_ORIGIN_RE = re.compile(r"^.+ - [0-9]+$")


def encode_tile_index(n: int) -> str:
    """Encode non-negative tile index N per C2SP tlog-tiles (x001/x234/067)."""
    if n < 0:
        raise ValueError("tile index must be non-negative")
    parts: list[str] = []
    rem = n
    while True:
        parts.append(f"{rem % 1000:03d}")
        rem //= 1000
        if rem == 0:
            break
    parts.reverse()
    return "/".join(
        (f"x{p}" if idx < len(parts) - 1 else p) for idx, p in enumerate(parts)
    )


def partial_tile_width(tree_size: int, level: int) -> int:
    """Return partial tile width W in [0, 255] at level L for tree size S."""
    return (tree_size // (TILE_WIDTH**level)) % TILE_WIDTH


def tile_scan_metrics(tree_size: int, avg_entry_bytes: int = 2560, gzip_ratio: float = 0.6) -> dict[str, Any]:
    """Compute exact C2SP tlog-tiles request and byte bounds for tree_size."""
    if tree_size <= 0:
        raise ValueError("tree_size must be positive")
    full_entry_tiles, rem = divmod(tree_size, TILE_WIDTH)
    entry_tile_gets = full_entry_tiles + (1 if rem else 0)
    raw_bytes = tree_size * avg_entry_bytes + tree_size * 2  # + uint16 length prefix per entry
    gzip_bytes = int(raw_bytes * gzip_ratio)
    # Inclusion proof from tiles given a known logIndex: at most ceil(log_256(N)) hash tiles
    max_levels = max(1, math.ceil(math.log(tree_size, TILE_WIDTH))) if tree_size > 1 else 1
    max_proof_hashes = math.ceil(math.log2(tree_size)) if tree_size > 1 else 0
    return {
        "tree_size": tree_size,
        "entry_bundle_gets_full_scan": entry_tile_gets,
        "full_scan_raw_gib": round(raw_bytes / (1024**3), 3),
        "full_scan_gzip_gib": round(gzip_bytes / (1024**3), 3),
        "indexed_hash_tile_gets_max": max_levels,
        "indexed_hash_tile_bytes_max": max_levels * FULL_HASH_TILE_BYTES,
        "embedded_proof_hashes_max": max_proof_hashes,
        "embedded_proof_bytes_max": max_proof_hashes * HASH_BYTES,
    }


def check_c2sp_tlog_tiles_geometry() -> None:
    # Verify C2SP tlog-tiles spec worked examples:
    assert encode_tile_index(0) == "000"
    assert encode_tile_index(1234067) == "x001/x234/067"
    # Tree of size 70,000: 273 full L0 + partial L0 width 112, 1 full L1 + partial L1 width 17, partial L2 width 1
    assert 70000 // 256 == 273 and partial_tile_width(70000, 0) == 112
    assert (70000 // (256**2)) == 1 and partial_tile_width(70000, 1) == 17
    assert partial_tile_width(70000, 2) == 1
    # Tree of size 256: 1 full L0 (no partial L0) + partial L1 width 1
    assert partial_tile_width(256, 0) == 0 and partial_tile_width(256, 1) == 1
    assert FULL_HASH_TILE_BYTES == 8192

    for n, expected_max_tiles in (
        (1_000_000, 3),
        (10_000_000, 3),
        (100_000_000, 4),
        (4_338_885_554, 5),  # > 256^4 = 4,294,967,296
    ):
        m = tile_scan_metrics(n)
        assert m["entry_bundle_gets_full_scan"] == math.ceil(n / 256)
        assert m["indexed_hash_tile_gets_max"] == expected_max_tiles


def classify_bundle_tlog(bundle: dict[str, Any]) -> dict[str, Any]:
    """Structural anti-downgrade check mirroring sigstore-go pkg/verify/tlog.go."""
    vm = bundle.get("verificationMaterial", {})
    tlogs = vm.get("tlogEntries", [])
    tsas = vm.get("timestampVerificationData", {}).get("rfc3161Timestamps", [])

    seen_pairs: set[tuple[str, str]] = set()
    entries_summary = []
    has_observer_timestamp = len(tsas) > 0

    for entry in tlogs:
        log_id = entry.get("logId", {}).get("keyId", "")
        log_index = str(entry.get("logIndex", ""))
        pair = (log_id, log_index)
        assert pair not in seen_pairs, f"duplicate (logId, logIndex): {pair}"
        seen_pairs.add(pair)

        kv = entry.get("kindVersion", {})
        kind, version = kv.get("kind", ""), kv.get("version", "")
        is_v2 = version == "0.0.2" and kind in ("hashedrekord", "dsse")
        has_promise = bool(entry.get("inclusionPromise", {}).get("signedEntryTimestamp"))
        proof = entry.get("inclusionProof") or {}
        checkpoint_env = proof.get("checkpoint", {}).get("envelope", "")
        has_proof = bool(checkpoint_env)
        origin = checkpoint_env.splitlines()[0] if checkpoint_env else ""
        has_v1_sth = bool(REKOR_V1_ORIGIN_RE.match(origin))

        assert has_promise or has_proof, "tlog entry missing both inclusionPromise and inclusionProof"
        if is_v2:
            assert has_proof, "Rekor v2 entry must include an inclusionProof"
            assert not has_promise, "Rekor v2 tiled log entries do not carry inclusionPromise SETs"
            assert not has_v1_sth, "Rekor v2 checkpoint origin must not match Rekor v1 numeric-tree-ID format"
            assert len(tsas) >= 1, "Rekor v2 short-lived-cert bundles require >=1 RFC 3161 TSA timestamp"
        if has_promise:
            has_observer_timestamp = True

        entries_summary.append(
            {
                "kindVersion": f"{kind}/{version}",
                "is_v2": is_v2,
                "logIndex": log_index,
                "has_promise": has_promise,
                "has_proof": has_proof,
                "origin": origin,
                "has_v1_sth": has_v1_sth,
            }
        )

    return {
        "mediaType": bundle.get("mediaType"),
        "content_kind": "dsseEnvelope" if "dsseEnvelope" in bundle else "messageSignature",
        "n_tlogs": len(tlogs),
        "n_tsas": len(tsas),
        "has_observer_timestamp": has_observer_timestamp,
        "entries": entries_summary,
    }


def check_fixtures(fixtures_dir: Path) -> None:
    # 1. SigningConfig v0.2 default vs. Rekor v2 opt-in
    sc_default = json.loads((fixtures_dir / "signing_config.v0.2.json").read_text(encoding="utf-8"))
    sc_v2 = json.loads((fixtures_dir / "signing_config_rekor_v2.v0.2.json").read_text(encoding="utf-8"))

    assert sc_default["mediaType"] == "application/vnd.dev.sigstore.signingconfig.v0.2+json"
    default_rekor = [(s["url"], s["majorApiVersion"]) for s in sc_default["rekorTlogUrls"]]
    assert default_rekor == [("https://rekor.sigstore.dev", 1)], f"unexpected default rekor: {default_rekor}"
    assert sc_default["tsaUrls"][0]["url"] == "https://timestamp.sigstore.dev/api/v1/timestamp"

    v2_rekor = [(s["url"], s["majorApiVersion"]) for s in sc_v2["rekorTlogUrls"]]
    assert ("https://log2025-1.rekor.sigstore.dev", 2) in v2_rekor
    assert ("https://rekor.sigstore.dev", 1) in v2_rekor

    # 2. cosign v3.1.6 live bundle specimen (Rekor v1 + RFC 3161 TSA)
    cosign_bundle = json.loads((fixtures_dir / "cosign_v316_bundle.json").read_text(encoding="utf-8"))
    cosign_info = classify_bundle_tlog(cosign_bundle)
    assert cosign_info["mediaType"] == "application/vnd.dev.sigstore.bundle.v0.3+json"
    assert cosign_info["content_kind"] == "messageSignature"
    assert cosign_info["n_tlogs"] == 1 and cosign_info["n_tsas"] == 1
    assert cosign_info["entries"][0]["kindVersion"] == "hashedrekord/0.0.1"
    assert cosign_info["entries"][0]["has_promise"] is True
    assert cosign_info["entries"][0]["has_v1_sth"] is True

    # 3. actions/attest-build-provenance live specimen on sigstore/rekor-tiles@v2.4.10 (Rekor v1, 0 TSA)
    slsa_att = json.loads((fixtures_dir / "rekor_tiles_v2410_slsa_att.json").read_text(encoding="utf-8"))
    assert len(slsa_att["attestations"]) == 1
    a0 = slsa_att["attestations"][0]
    assert a0["initiator"] == "user"
    slsa_info = classify_bundle_tlog(a0["bundle"])
    assert slsa_info["content_kind"] == "dsseEnvelope"
    assert slsa_info["n_tlogs"] == 1 and slsa_info["n_tsas"] == 0
    assert slsa_info["entries"][0]["kindVersion"] == "dsse/0.0.1"
    assert int(slsa_info["entries"][0]["logIndex"]) == 4338885553

    # 4. GitHub Immutable Release release/v0.2 specimen on sigstore/cosign@v3.1.6
    rel_att = json.loads((fixtures_dir / "cosign_v316_release_v02_att.json").read_text(encoding="utf-8"))
    assert len(rel_att["attestations"]) == 1
    r0 = rel_att["attestations"][0]
    assert r0["initiator"] == "github"
    rel_info = classify_bundle_tlog(r0["bundle"])
    assert rel_info["n_tlogs"] == 0 and rel_info["n_tsas"] == 1
    payload = json.loads(base64.b64decode(r0["bundle"]["dsseEnvelope"]["payload"]).decode("utf-8"))
    assert payload["predicateType"] == "https://in-toto.io/attestation/release/v0.2"
    subjects = payload["subject"]
    assert len(subjects) == 84
    assert subjects[0]["uri"] == "pkg:github/sigstore/cosign@v3.1.6"
    assert list(subjects[0]["digest"].keys()) == ["sha1"]
    assert all("sha256" in s["digest"] for s in subjects[1:])
    assert not any("archive/refs/tags" in s.get("name", "") for s in subjects)


def run_live_checks() -> None:
    # 1. Verify GitHub Immutable Release flag on astral-sh/uv@0.13.14 via REST + GraphQL
    rel_out = subprocess.check_output(
        ["gh", "api", "repos/astral-sh/uv/releases/tags/0.13.14"], text=True
    )
    rel = json.loads(rel_out)
    assert rel["immutable"] is True and rel["draft"] is False

    gql_out = subprocess.check_output(
        [
            "gh",
            "api",
            "graphql",
            "-f",
            'query=query { repository(owner: "astral-sh", name: "uv") { release(tagName: "0.13.14") { immutable isDraft isPrerelease } } }',
        ],
        text=True,
    )
    gql = json.loads(gql_out)["data"]["repository"]["release"]
    assert gql["immutable"] is True and gql["isDraft"] is False

    # 2. Verify live GitHub Actions check runs carry app.id == 15368 ("github-actions")
    cr_out = subprocess.check_output(
        [
            "gh",
            "api",
            "repos/astral-sh/uv/commits/4cfccfead462cb297673f397d565449fd187d2e2/check-runs?per_page=5",
        ],
        text=True,
    )
    runs = json.loads(cr_out)["check_runs"]
    assert runs and any(r["app"]["id"] == 15368 and r["app"]["slug"] == "github-actions" for r in runs)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="Also run read-only GitHub REST/GraphQL probes via gh")
    args = parser.parse_args(argv)

    fixtures_dir = Path(__file__).resolve().parent / "fixtures"
    check_c2sp_tlog_tiles_geometry()
    check_fixtures(fixtures_dir)
    if args.live:
        run_live_checks()
    print("[PASS] C2SP tlog-tiles math, SigningConfig v0.2/v2, bundle.v0.3 specimens, and release/v0.2 checks passed"
          + (" (+ live gh probes)" if args.live else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
