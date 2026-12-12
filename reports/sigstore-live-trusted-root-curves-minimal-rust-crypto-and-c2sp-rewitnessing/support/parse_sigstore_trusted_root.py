#!/usr/bin/env python3
"""Standalone census parser for Sigstore & GitHub `trusted_root.json` files.

Requires only Python 3.9+ and `openssl` in PATH. Inspects every certificate in
`certificateAuthorities` and `timestampAuthorities`, and every SPKI public key
in `ctlogs` and `tlogs`, reporting key algorithms, NIST curves, signature
algorithms, Basic Constraints, validity windows, SHA-256 digests, and exact
`logId` derivation (`SHA-256(SPKI)` vs C2SP signed-note key-ID preimage hash).

Usage:
    python3 support/parse_sigstore_trusted_root.py \
        support/fixtures/sigstore_public_good_trusted_root.json \
        support/fixtures/github_attestations_trusted_root.json
"""

from __future__ import annotations

import base64
import hashlib
import json
import pathlib
import subprocess
import sys
from urllib.parse import urlparse


def inspect_cert_der(der_bytes: bytes) -> dict:
    proc = subprocess.run(
        ["openssl", "x509", "-inform", "DER", "-noout", "-text"],
        input=der_bytes,
        capture_output=True,
        check=True,
    )
    lines = proc.stdout.decode("utf-8", errors="replace").splitlines()
    info: dict[str, object] = {
        "sha256": hashlib.sha256(der_bytes).hexdigest(),
        "der_bytes": len(der_bytes),
    }
    expect_bc = False
    for raw_line in lines:
        s = raw_line.strip()
        if expect_bc:
            info["basic_constraints"] = s
            expect_bc = False
            continue
        if s.startswith("X509v3 Basic Constraints:"):
            expect_bc = True
        elif s.startswith("Issuer:") and "issuer" not in info:
            info["issuer"] = s[len("Issuer:") :].strip()
        elif s.startswith("Subject:") and "subject" not in info:
            info["subject"] = s[len("Subject:") :].strip()
        elif s.startswith("Not Before:") and "not_before" not in info:
            info["not_before"] = s[len("Not Before:") :].strip()
        elif s.startswith("Not After :") and "not_after" not in info:
            info["not_after"] = s[len("Not After :") :].strip()
        elif s.startswith("Signature Algorithm:") and "sig_alg" not in info:
            info["sig_alg"] = s[len("Signature Algorithm:") :].strip()
        elif s.startswith("Public Key Algorithm:") and "pub_alg" not in info:
            info["pub_alg"] = s[len("Public Key Algorithm:") :].strip()
        elif s.startswith("Public-Key:") and "key_bits" not in info:
            info["key_bits"] = s[len("Public-Key:") :].strip()
        elif s.startswith("ASN1 OID:") and "curve_oid" not in info:
            info["curve_oid"] = s[len("ASN1 OID:") :].strip()
        elif s.startswith("NIST CURVE:") and "nist_curve" not in info:
            info["nist_curve"] = s[len("NIST CURVE:") :].strip()
    return info


def inspect_spki_der(der_bytes: bytes, base_url: str, expected_log_id_hex: str) -> dict:
    proc = subprocess.run(
        ["openssl", "pkey", "-pubin", "-inform", "DER", "-noout", "-text"],
        input=der_bytes,
        capture_output=True,
        check=True,
    )
    lines = proc.stdout.decode("utf-8", errors="replace").splitlines()
    spki_sha256 = hashlib.sha256(der_bytes).hexdigest()
    origin = urlparse(base_url).netloc or base_url
    c2sp_ed25519_preimage_sha256 = None
    if len(der_bytes) == 44 and der_bytes[:12] == bytes.fromhex("302a300506032b6570032100"):
        raw32 = der_bytes[12:]
        preimage = origin.encode("utf-8") + b"\n\x01" + raw32
        c2sp_ed25519_preimage_sha256 = hashlib.sha256(preimage).hexdigest()

    if expected_log_id_hex == spki_sha256:
        log_id_formula = "SHA-256(SPKI)"
    elif c2sp_ed25519_preimage_sha256 and expected_log_id_hex == c2sp_ed25519_preimage_sha256:
        log_id_formula = "SHA-256(origin || 0x0A || 0x01 || raw_ed25519_pubkey)"
    else:
        log_id_formula = "other"

    info: dict[str, object] = {
        "spki_sha256": spki_sha256,
        "der_bytes": len(der_bytes),
        "header": lines[0].strip() if lines else "",
        "log_id_formula": log_id_formula,
    }
    for raw_line in lines:
        s = raw_line.strip()
        if s.startswith("ASN1 OID:"):
            info["curve_oid"] = s[len("ASN1 OID:") :].strip()
        elif s.startswith("NIST CURVE:"):
            info["nist_curve"] = s[len("NIST CURVE:") :].strip()
    return info


def census_file(path: pathlib.Path) -> dict:
    raw_bytes = path.read_bytes()
    doc = json.loads(raw_bytes.decode("utf-8"))
    summary: dict[str, object] = {
        "file": path.name,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "mediaType": doc.get("mediaType"),
        "sections": {},
    }
    curves_seen: set[str] = set()
    sig_algs_seen: set[str] = set()

    for section in ("certificateAuthorities", "timestampAuthorities"):
        out_entries = []
        for idx, entry in enumerate(doc.get(section, [])):
            certs_out = []
            for cidx, cert in enumerate(entry.get("certChain", {}).get("certificates", [])):
                der = base64.b64decode(cert["rawBytes"])
                ci = inspect_cert_der(der)
                curves_seen.add(str(ci.get("nist_curve") or ci.get("curve_oid") or ci.get("pub_alg")))
                sig_algs_seen.add(str(ci.get("sig_alg")))
                certs_out.append({"index": cidx, **ci})
            out_entries.append(
                {
                    "index": idx,
                    "uri": entry.get("uri"),
                    "validFor": entry.get("validFor", {}),
                    "chain_len": len(certs_out),
                    "certs": certs_out,
                }
            )
        summary["sections"][section] = out_entries

    for section in ("ctlogs", "tlogs"):
        out_entries = []
        for idx, entry in enumerate(doc.get(section, [])):
            pk = entry.get("publicKey", {})
            der = base64.b64decode(pk["rawBytes"])
            lid = base64.b64decode(entry["logId"]["keyId"]).hex()
            si = inspect_spki_der(der, entry.get("baseUrl", ""), lid)
            curves_seen.add(str(si.get("nist_curve") or pk.get("keyDetails")))
            out_entries.append(
                {
                    "index": idx,
                    "baseUrl": entry.get("baseUrl"),
                    "hashAlgorithm": entry.get("hashAlgorithm"),
                    "keyDetails": pk.get("keyDetails"),
                    "validFor": pk.get("validFor", {}),
                    "logId": lid,
                    **si,
                }
            )
        summary["sections"][section] = out_entries

    summary["distinct_curves_or_key_types"] = sorted(curves_seen)
    summary["distinct_cert_sig_algs"] = sorted(sig_algs_seen)
    return summary


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("usage: parse_sigstore_trusted_root.py <trusted_root.json> [...]", file=sys.stderr)
        return 2
    out = [census_file(pathlib.Path(arg)) for arg in argv[1:]]
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
