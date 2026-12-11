#!/usr/bin/env python3
"""Offline and optional live verifier for Sigstore v0.3 bundles, Fulcio OIDs (.1.1-.1.24),
trusted_root.json Rekor v1/v2/TSA entries, and GitHub org/repo ruleset API visibility.

Usage:
  python3 -B probe_github_sigstore_and_trustpub.py
  python3 -B probe_github_sigstore_and_trustpub.py --live
"""

import argparse
import base64
import json
import pathlib
import subprocess
import sys


EXPECTED_FULCIO_OIDS = {
    "1.3.6.1.4.1.57264.1.1": ("Issuer (deprecated)", False),
    "1.3.6.1.4.1.57264.1.2": ("GitHub Workflow Trigger (deprecated)", False),
    "1.3.6.1.4.1.57264.1.3": ("GitHub Workflow SHA (deprecated)", False),
    "1.3.6.1.4.1.57264.1.4": ("GitHub Workflow Name (deprecated)", False),
    "1.3.6.1.4.1.57264.1.5": ("GitHub Workflow Repository (deprecated)", False),
    "1.3.6.1.4.1.57264.1.6": ("GitHub Workflow Ref (deprecated)", False),
    "1.3.6.1.4.1.57264.1.8": ("Issuer (V2)", True),
    "1.3.6.1.4.1.57264.1.9": ("Build Signer URI", True),
    "1.3.6.1.4.1.57264.1.10": ("Build Signer Digest", True),
    "1.3.6.1.4.1.57264.1.11": ("Runner Environment", True),
    "1.3.6.1.4.1.57264.1.12": ("Source Repository URI", True),
    "1.3.6.1.4.1.57264.1.13": ("Source Repository Digest", True),
    "1.3.6.1.4.1.57264.1.14": ("Source Repository Ref", True),
    "1.3.6.1.4.1.57264.1.15": ("Source Repository Identifier", True),
    "1.3.6.1.4.1.57264.1.16": ("Source Repository Owner URI", True),
    "1.3.6.1.4.1.57264.1.17": ("Source Repository Owner Identifier", True),
    "1.3.6.1.4.1.57264.1.18": ("Build Config URI", True),
    "1.3.6.1.4.1.57264.1.19": ("Build Config Digest", True),
    "1.3.6.1.4.1.57264.1.20": ("Build Trigger", True),
    "1.3.6.1.4.1.57264.1.21": ("Run Invocation URI", True),
    "1.3.6.1.4.1.57264.1.22": ("Source Repository Visibility At Signing", True),
    "1.3.6.1.4.1.57264.1.23": ("Deployment Environment", True),
    "1.3.6.1.4.1.57264.1.24": ("Token Subject", True),
}


def read_tlv(data: bytes, pos: int):
    tag = data[pos]
    pos += 1
    length = data[pos]
    pos += 1
    if length & 0x80:
        n = length & 0x7F
        length = int.from_bytes(data[pos : pos + n], "big")
        pos += n
    return tag, data[pos : pos + length], pos + length


def decode_oid(raw: bytes) -> str:
    out = [raw[0] // 40, raw[0] % 40]
    val = 0
    for b in raw[1:]:
        val = (val << 7) | (b & 0x7F)
        if not (b & 0x80):
            out.append(val)
            val = 0
    return ".".join(map(str, out))


def extract_fulcio_extensions(der_bytes: bytes) -> dict:
    _, cert_val, _ = read_tlv(der_bytes, 0)
    _, tbs_val, _ = read_tlv(cert_val, 0)
    pos = 0
    found = {}
    while pos < len(tbs_val):
        tag, val, pos = read_tlv(tbs_val, pos)
        if tag == 0xA3:
            _, seq_val, _ = read_tlv(val, 0)
            epos = 0
            while epos < len(seq_val):
                _, ext_val, epos = read_tlv(seq_val, epos)
                p2 = 0
                _, v_oid, p2 = read_tlv(ext_val, p2)
                oid = decode_oid(v_oid)
                t_next, v_next, p2 = read_tlv(ext_val, p2)
                if t_next == 0x01:
                    t_next, v_next, p2 = read_tlv(ext_val, p2)
                if oid.startswith("1.3.6.1.4.1.57264."):
                    is_der_utf8 = False
                    decoded = v_next.decode("utf-8", errors="replace")
                    if v_next and v_next[0] == 0x0C:
                        it, iv, ipos = read_tlv(v_next, 0)
                        if it == 0x0C and ipos == len(v_next):
                            is_der_utf8 = True
                            decoded = iv.decode("utf-8", errors="replace")
                    found[oid] = {
                        "der_utf8string": is_der_utf8,
                        "first_byte": f"0x{v_next[0]:02x}" if v_next else None,
                        "value": decoded,
                    }
    return found


def verify_uv_fixture(fixture_path: pathlib.Path) -> dict:
    data = json.loads(fixture_path.read_text(encoding="utf-8"))
    atts = data["attestations"]
    assert len(atts) == 2, f"expected 2 attestations, got {len(atts)}"

    # Attestation #0: GitHub internal release/v0.2 attestation
    gh_att = atts[0]
    assert gh_att["initiator"] == "github"
    gh_b = gh_att["bundle"]
    assert gh_b["mediaType"] == "application/vnd.dev.sigstore.bundle.v0.3+json"
    gh_vm = gh_b["verificationMaterial"]
    assert not gh_vm.get("tlogEntries"), "GitHub internal release bundle should have 0 tlogEntries"
    assert len(gh_vm["timestampVerificationData"]["rfc3161Timestamps"]) == 1
    gh_der = base64.b64decode(gh_vm["certificate"]["rawBytes"])
    gh_oids = extract_fulcio_extensions(gh_der)
    assert len(gh_oids) == 0, f"expected 0 Fulcio OIDs on GitHub internal cert, got {len(gh_oids)}"
    gh_stmt = json.loads(base64.b64decode(gh_b["dsseEnvelope"]["payload"]))
    assert gh_stmt["predicateType"] == "https://in-toto.io/attestation/release/v0.2"

    # Attestation #1: Public Good Fulcio SLSA v1 provenance attestation
    user_att = atts[1]
    assert user_att["initiator"] == "user"
    u_b = user_att["bundle"]
    assert u_b["mediaType"] == "application/vnd.dev.sigstore.bundle.v0.3+json"
    u_vm = u_b["verificationMaterial"]
    assert len(u_vm["tlogEntries"]) == 1
    tle = u_vm["tlogEntries"][0]
    assert tle["kindVersion"] == {"kind": "dsse", "version": "0.0.1"}
    assert tle.get("inclusionPromise") and tle.get("inclusionProof", {}).get("checkpoint")
    u_der = base64.b64decode(u_vm["certificate"]["rawBytes"])
    u_oids = extract_fulcio_extensions(u_der)
    assert set(u_oids.keys()) == set(EXPECTED_FULCIO_OIDS.keys()), (
        f"OID set mismatch: missing={set(EXPECTED_FULCIO_OIDS) - set(u_oids)}, "
        f"extra={set(u_oids) - set(EXPECTED_FULCIO_OIDS)}"
    )
    for oid, (_, expect_utf8) in EXPECTED_FULCIO_OIDS.items():
        actual = u_oids[oid]["der_utf8string"]
        assert actual == expect_utf8, f"OID {oid} der_utf8string={actual}, expected {expect_utf8}"

    # Verify exact authoritative disambiguation of .1.10, .1.13, .1.14, .1.16, .1.19, .1.23, .1.24
    sha = "4cfccfead462cb297673f397d565449fd187d2e2"
    assert u_oids["1.3.6.1.4.1.57264.1.10"]["value"] == sha
    assert u_oids["1.3.6.1.4.1.57264.1.13"]["value"] == sha
    assert u_oids["1.3.6.1.4.1.57264.1.14"]["value"] == "refs/heads/main"
    assert u_oids["1.3.6.1.4.1.57264.1.16"]["value"] == "https://github.com/astral-sh"
    assert u_oids["1.3.6.1.4.1.57264.1.19"]["value"] == sha
    assert u_oids["1.3.6.1.4.1.57264.1.20"]["value"] == "workflow_dispatch"
    assert u_oids["1.3.6.1.4.1.57264.1.21"]["value"].endswith("/attempts/3")
    assert u_oids["1.3.6.1.4.1.57264.1.23"]["value"] == "release"
    assert u_oids["1.3.6.1.4.1.57264.1.24"]["value"] == "repo:astral-sh/uv:environment:release"

    return {
        "github_cert_fulcio_oids": len(gh_oids),
        "public_good_cert_fulcio_oids": len(u_oids),
        "rekor_kind": tle["kindVersion"],
        "deployment_environment": u_oids["1.3.6.1.4.1.57264.1.23"]["value"],
    }


def verify_trusted_root_fixture(tr_path: pathlib.Path) -> dict:
    objs = [json.loads(line) for line in tr_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    assert len(objs) == 2, f"expected 2 trusted roots (Sigstore Public Good + GitHub), got {len(objs)}"
    pg, gh = objs[0], objs[1]
    tlogs = {t["baseUrl"]: t for t in pg["tlogs"]}
    assert "https://rekor.sigstore.dev" in tlogs
    assert tlogs["https://rekor.sigstore.dev"]["publicKey"]["keyDetails"] == "PKIX_ECDSA_P256_SHA_256"
    assert "https://log2025-1.rekor.sigstore.dev" in tlogs
    assert tlogs["https://log2025-1.rekor.sigstore.dev"]["publicKey"]["keyDetails"] == "PKIX_ED25519"
    assert len(pg["timestampAuthorities"]) == 1
    assert pg["timestampAuthorities"][0]["uri"] == "https://timestamp.sigstore.dev/api/v1/timestamp"
    assert len(gh.get("tlogs", [])) == 0
    assert len(gh.get("ctlogs", [])) == 0
    assert len(gh["certificateAuthorities"]) == 7
    assert len(gh["timestampAuthorities"]) == 7
    return {
        "public_good_tlogs": sorted(tlogs.keys()),
        "public_good_tsa": pg["timestampAuthorities"][0]["uri"],
        "github_internal_cas": len(gh["certificateAuthorities"]),
        "github_internal_tsas": len(gh["timestampAuthorities"]),
    }


def probe_live(org: str, repo: str) -> dict:
    unauth_org = subprocess.run(
        ["curl", "-sS", "-o", "/dev/null", "-w", "%{http_code}", "-H", "Accept: application/vnd.github+json", f"https://api.github.com/orgs/{org}/rulesets"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    unauth_repo = subprocess.run(
        ["curl", "-sS", "-o", "/dev/null", "-w", "%{http_code}", "-H", "Accept: application/vnd.github+json", f"https://api.github.com/repos/{repo}/rulesets"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    assert unauth_org in ("401", "403", "404"), f"unexpected unauth /orgs/{org}/rulesets status: {unauth_org}"
    assert unauth_repo == "200", f"unexpected unauth /repos/{repo}/rulesets status: {unauth_repo}"
    return {"unauth_org_rulesets_http": unauth_org, "unauth_repo_rulesets_http": unauth_repo}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixtures-dir", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent / "fixtures")
    ap.add_argument("--live", action="store_true", help="Also run read-only live GitHub REST visibility checks")
    ap.add_argument("--org", default="google")
    ap.add_argument("--repo", default="google/zerocopy")
    args = ap.parse_args()

    out = {
        "uv_multi_attestation": verify_uv_fixture(args.fixtures_dir / "uv_0_13_14_attestations.json"),
        "trusted_root": verify_trusted_root_fixture(args.fixtures_dir / "gh_trusted_root.jsonl"),
    }
    if args.live:
        out["live_api"] = probe_live(args.org, args.repo)
    print(json.dumps(out, indent=2))
    print("[PASS] Verified Sigstore v0.3 multi-attestation bundles, Fulcio OID .1.1-.1.24 encodings, and Rekor v1/v2 + TSA trusted roots.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
