#!/usr/bin/env python3
"""Zero-dependency ASN.1 DER X.509 Fulcio OID decoder and fixture verifier.

Decodes Fulcio PEN 1.3.6.1.4.1.57264.1.* extensions and SAN URIs from the
preserved live GitHub Actions Sigstore leaf certificates in
`support/fixtures/live_fulcio_certificates.json` (or an arbitrary Sigstore
bundle JSON / DER certificate passed via `--bundle`). Optionally re-checks
GitHub REST API auditability status codes when `--live` is supplied.
"""

from __future__ import annotations

import argparse
import base64
import json
import subprocess
import sys
from pathlib import Path

FULCIO_PEN = "1.3.6.1.4.1.57264."

TARGET_OIDS = (
    ".1.6",
    ".1.9",
    ".1.10",
    ".1.13",
    ".1.14",
    ".1.15",
    ".1.17",
    ".1.18",
    ".1.19",
    ".1.20",
    ".1.23",
)


def read_tlv(data: bytes, pos: int) -> tuple[int, bytes, int]:
    tag = data[pos]
    pos += 1
    length = data[pos]
    pos += 1
    if length & 0x80:
        num_octets = length & 0x7F
        length = int.from_bytes(data[pos : pos + num_octets], "big")
        pos += num_octets
    end = pos + length
    return tag, data[pos:end], end


def decode_oid(raw: bytes) -> str:
    first = raw[0]
    arcs = [first // 40, first % 40]
    acc = 0
    for byte in raw[1:]:
        acc = (acc << 7) | (byte & 0x7F)
        if not (byte & 0x80):
            arcs.append(acc)
            acc = 0
    return ".".join(str(x) for x in arcs)


def decode_fulcio_cert(der_bytes: bytes) -> tuple[list[str], dict[str, tuple[str, str]]]:
    _, cert_seq, _ = read_tlv(der_bytes, 0)
    _, tbs_seq, _ = read_tlv(cert_seq, 0)
    pos = 0
    san_uris: list[str] = []
    oids: dict[str, tuple[str, str]] = {}

    while pos < len(tbs_seq):
        tag, val, pos = read_tlv(tbs_seq, pos)
        if tag != 0xA3:  # [3] EXPLICIT Extensions
            continue
        _, exts_seq, _ = read_tlv(val, 0)
        epos = 0
        while epos < len(exts_seq):
            _, ext_seq, epos = read_tlv(exts_seq, epos)
            p = 0
            _, oid_raw, p = read_tlv(ext_seq, p)
            oid = decode_oid(oid_raw)
            t, v, p = read_tlv(ext_seq, p)
            if t == 0x01:  # BOOLEAN critical
                _, v, p = read_tlv(ext_seq, p)
            if oid == "2.5.29.17":  # SubjectAltName
                _, gnames, _ = read_tlv(v, 0)
                gp = 0
                while gp < len(gnames):
                    gt, gv, gp = read_tlv(gnames, gp)
                    if gt == 0x86:  # uniformResourceIdentifier [6]
                        san_uris.append(gv.decode("utf-8", errors="replace"))
            elif oid.startswith(FULCIO_PEN):
                suffix = "." + oid[len(FULCIO_PEN) :]
                if len(v) >= 2 and v[0] == 0x0C:
                    _, utf8_bytes, endp = read_tlv(v, 0)
                    if endp == len(v):
                        oids[suffix] = ("UTF8String", utf8_bytes.decode("utf-8", errors="replace"))
                        continue
                oids[suffix] = ("raw", v.decode("utf-8", errors="replace"))
    return san_uris, oids


def verify_fixtures(fixture_path: Path) -> bool:
    data = json.loads(fixture_path.read_text(encoding="utf-8"))
    specimens = data["specimens"]
    by_label: dict[str, dict[str, tuple[str, str]]] = {}

    for spec in specimens:
        der = base64.b64decode(spec["leaf_certificate_der_base64"])
        sans, oids = decode_fulcio_cert(der)
        by_label[spec["label"]] = oids
        print(f"=== {spec['label']} ({spec['repository']}@{spec['release_tag']} :: {spec['asset']}) ===")
        print(f"  SAN : {sans}")
        for k in TARGET_OIDS:
            val = oids.get(k)
            print(f"  {k:5s}: {val}")

    # Assert key invariants across the 5 preserved live specimens
    jq = by_label["push_tag_with_env"]
    assert jq[".1.6"] == ("raw", "refs/tags/jq-1.8.2")
    assert jq[".1.14"] == ("UTF8String", "refs/tags/jq-1.8.2")
    assert jq[".1.20"] == ("UTF8String", "push")
    assert jq[".1.23"] == ("UTF8String", "release")
    assert jq[".1.10"][1] == jq[".1.13"][1] == jq[".1.19"][1]

    uv = by_label["workflow_dispatch_main_with_env"]
    assert uv[".1.6"] == ("raw", "refs/heads/main")
    assert uv[".1.14"] == ("UTF8String", "refs/heads/main")
    assert uv[".1.20"] == ("UTF8String", "workflow_dispatch")
    assert uv[".1.23"] == ("UTF8String", "release")

    wt = by_label["push_main_no_env"]
    assert wt[".1.6"] == ("raw", "refs/heads/main")
    assert wt[".1.14"] == ("UTF8String", "refs/heads/main")
    assert wt[".1.20"] == ("UTF8String", "push")
    assert ".1.23" not in wt

    bx = by_label["cross_repo_workflow_call_from_tag_push"]
    assert bx[".1.14"] == ("UTF8String", "refs/tags/v0.39.1")
    assert bx[".1.9"][1].startswith("https://github.com/docker/github-builder/")
    assert bx[".1.18"][1].startswith("https://github.com/docker/buildx/")
    assert bx[".1.10"][1] != bx[".1.13"][1]
    assert bx[".1.13"][1] == bx[".1.19"][1]
    assert bx[".1.15"] == ("UTF8String", "177210627")
    assert bx[".1.17"] == ("UTF8String", "5429470")

    cb = by_label["same_repo_workflow_call"]
    assert cb[".1.9"][1] != cb[".1.18"][1]
    assert cb[".1.10"][1] == cb[".1.13"][1] == cb[".1.19"][1]
    return True


def check_live_rest() -> None:
    for ep in ("orgs/google/rulesets", "repos/google/zerocopy/rulesets", "repos/google/zerocopy/rules/branches/main"):
        r = subprocess.run(["gh", "api", "-i", ep], capture_output=True, text=True)
        status = (r.stdout.splitlines() or r.stderr.splitlines() or [""])[0]
        print(f"[LIVE gh api] GET /{ep} -> {status}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, help="Decode a single Sigstore bundle JSON file")
    parser.add_argument("--live", action="store_true", help="Run live gh api checks for ruleset visibility")
    args = parser.parse_args(argv)

    if args.bundle:
        bundle = json.loads(args.bundle.read_text(encoding="utf-8"))
        vm = bundle.get("verificationMaterial") or {}
        cert_b64 = (vm.get("certificate") or {}).get("rawBytes") or vm["x509CertificateChain"]["certificates"][0]["rawBytes"]
        sans, oids = decode_fulcio_cert(base64.b64decode(cert_b64))
        print(json.dumps({"san_uris": sans, "fulcio_oids": oids}, indent=2))
        return 0

    fixture_path = Path(__file__).resolve().parent / "fixtures" / "live_fulcio_certificates.json"
    verify_fixtures(fixture_path)
    if args.live:
        check_live_rest()
    print("[PASS] All 5 live Fulcio X.509 certificate fixtures decoded and verified.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
