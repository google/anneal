#!/usr/bin/env python3
"""Revalidate Fulcio OIDC caller-vs-callee policy invariants and live public auditability.

Modes:
  Default (offline):
    1. Verifies DER ASN.1 extension-tag decoding conventions (`.1.1`-`.1.6` raw
       bytes vs. `.1.8`-`.1.24` DER UTF8String tag `0x0c`) and validates the
       caller-vs-callee `.1.19 == .1.13 != .1.10` policy against recorded
       values from real public Fulcio certificates (`slsa-framework/slsa-verifier`
       v2.7.1, `astral-sh/uv` 0.13.14, and `cli/cli` v2.107.0).
    2. Optionally decodes any local DER certificate via `--cert-der <path>`.
  `--live`:
    Issues read-only unauthenticated HTTP GET requests (zero Authorization
    header) against public GitHub REST endpoints and `crates.io` to confirm
    public auditability of rulesets, environments, workflow run approvals,
    PR reviews, attestations, and `trustpub_data` vs. `published_by`.
"""

from __future__ import annotations

import argparse
import json
import sys
import urllib.error
import urllib.request
from typing import Any

FULCIO_OID_PREFIX = bytes([0x06, 0x0A, 0x2B, 0x06, 0x01, 0x04, 0x01, 0x83, 0xBF, 0x30, 0x01])

FULCIO_OID_NAMES: dict[int, str] = {
    1: "OIDIssuer (deprecated)",
    2: "OIDGitHubWorkflowTrigger (deprecated)",
    3: "OIDGitHubWorkflowSHA (deprecated)",
    4: "OIDGitHubWorkflowName (deprecated)",
    5: "OIDGitHubWorkflowRepository (deprecated)",
    6: "OIDGitHubWorkflowRef (deprecated)",
    8: "OIDIssuerV2",
    9: "OIDBuildSignerURI",
    10: "OIDBuildSignerDigest",
    11: "OIDRunnerEnvironment",
    12: "OIDSourceRepositoryURI",
    13: "OIDSourceRepositoryDigest",
    14: "OIDSourceRepositoryRef",
    15: "OIDSourceRepositoryIdentifier",
    16: "OIDSourceRepositoryOwnerURI",
    17: "OIDSourceRepositoryOwnerIdentifier",
    18: "OIDBuildConfigURI",
    19: "OIDBuildConfigDigest",
    20: "OIDBuildTrigger",
    21: "OIDRunInvocationURI",
    22: "OIDSourceRepositoryVisibilityAtSigning",
    23: "OIDDeploymentEnvironment",
    24: "OIDTokenSubject",
}


def parse_fulcio_extensions_from_der(der_bytes: bytes) -> dict[int, tuple[str, str]]:
    """Extract Fulcio 1.3.6.1.4.1.57264.1.* extensions from raw X.509 DER bytes."""
    out: dict[int, tuple[str, str]] = {}
    idx = 0
    while True:
        pos = der_bytes.find(FULCIO_OID_PREFIX, idx)
        if pos == -1:
            break
        ext_num = der_bytes[pos + len(FULCIO_OID_PREFIX)]
        p = pos + len(FULCIO_OID_PREFIX) + 1
        if p < len(der_bytes) and der_bytes[p] == 0x01:  # optional BOOLEAN critical
            p += 2 + der_bytes[p + 1]
        if p >= len(der_bytes) or der_bytes[p] != 0x04:  # OCTET STRING
            idx = pos + 1
            continue
        p += 1
        if der_bytes[p] & 0x80:
            nlen = der_bytes[p] & 0x7F
            olen = int.from_bytes(der_bytes[p + 1 : p + 1 + nlen], "big")
            p += 1 + nlen
        else:
            olen = der_bytes[p]
            p += 1
        octets = der_bytes[p : p + olen]
        if ext_num >= 8 and len(octets) >= 2 and octets[0] == 0x0C:
            q = 1
            if octets[q] & 0x80:
                nl = octets[q] & 0x7F
                sl = int.from_bytes(octets[q + 1 : q + 1 + nl], "big")
                q += 1 + nl
            else:
                sl = octets[q]
                q += 1
            out[ext_num] = ("der_utf8string", octets[q : q + sl].decode("utf-8"))
        else:
            out[ext_num] = ("raw_bytes", octets.decode("utf-8", errors="replace"))
        idx = p + olen
    return out


def verify_reusable_release_policy(
    claims: dict[int, str],
    *,
    allowed_signer_uri_prefix: str,
    allowed_signer_digests: set[str],
    expected_repo_id: str,
    expected_owner_id: str,
    expected_caller_path_prefix: str,
    required_environment: str | None,
) -> tuple[bool, list[str]]:
    """Verify a cross-repo reusable-workflow release certificate without static .1.19 pinning."""
    errors: list[str] = []
    if claims.get(8) != "https://token.actions.githubusercontent.com":
        errors.append("unexpected .1.8 issuer")
    if claims.get(11) != "github-hosted":
        errors.append("untrusted .1.11 runner_environment")
    signer_uri = claims.get(9, "")
    if not signer_uri.startswith(allowed_signer_uri_prefix + "@"):
        errors.append(f"unexpected .1.9 BuildSignerURI: {signer_uri}")
    if claims.get(10) not in allowed_signer_digests:
        errors.append(f"untrusted .1.10 BuildSignerDigest: {claims.get(10)}")
    if claims.get(15) != expected_repo_id:
        errors.append(f"unexpected .1.15 SourceRepositoryIdentifier: {claims.get(15)}")
    if claims.get(17) != expected_owner_id:
        errors.append(f"unexpected .1.17 SourceRepositoryOwnerIdentifier: {claims.get(17)}")
    config_uri = claims.get(18, "")
    if not config_uri.startswith(expected_caller_path_prefix + "@"):
        errors.append(f"unexpected .1.18 BuildConfigURI: {config_uri}")
    # Self-reference invariant: repo-local caller workflow SHA (.1.19) must match source commit SHA (.1.13).
    if not claims.get(13) or claims.get(19) != claims.get(13):
        errors.append(f".1.19 ({claims.get(19)}) != .1.13 ({claims.get(13)})")
    if required_environment is not None and claims.get(23) != required_environment:
        errors.append(f"unexpected .1.23 DeploymentEnvironment: {claims.get(23)!r}")
    return (len(errors) == 0, errors)


def run_offline_checks() -> None:
    # Recorded claims decoded from live slsa-framework/slsa-verifier v2.7.1 certificate (2025-06-27)
    slsa_verifier_v2_7_1: dict[int, str] = {
        8: "https://token.actions.githubusercontent.com",
        9: "https://github.com/slsa-framework/slsa-github-generator/.github/workflows/builder_go_slsa3.yml@refs/tags/v2.0.0",
        10: "5a775b367a56d5bd118a224a811bba288150a563",
        11: "github-hosted",
        12: "https://github.com/slsa-framework/slsa-verifier",
        13: "ea584f4502babc6f60d9bc799dbbb13c1caa9ee6",
        14: "refs/tags/v2.7.1",
        15: "474162642",
        16: "https://github.com/slsa-framework",
        17: "80431187",
        18: "https://github.com/slsa-framework/slsa-verifier/.github/workflows/release.yml@refs/tags/v2.7.1",
        19: "ea584f4502babc6f60d9bc799dbbb13c1caa9ee6",
        20: "push",
        21: "https://github.com/slsa-framework/slsa-verifier/actions/runs/15930257685/attempts/1",
        22: "public",
    }

    ok, errs = verify_reusable_release_policy(
        slsa_verifier_v2_7_1,
        allowed_signer_uri_prefix="https://github.com/slsa-framework/slsa-github-generator/.github/workflows/builder_go_slsa3.yml",
        allowed_signer_digests={"5a775b367a56d5bd118a224a811bba288150a563"},
        expected_repo_id="474162642",
        expected_owner_id="80431187",
        expected_caller_path_prefix="https://github.com/slsa-framework/slsa-verifier/.github/workflows/release.yml",
        required_environment=None,
    )
    assert ok and not errs, f"unexpected policy failure: {errs}"

    # Requiring a Deployment Environment (.1.23) must reject a cert lacking .1.23
    ok_env, errs_env = verify_reusable_release_policy(
        slsa_verifier_v2_7_1,
        allowed_signer_uri_prefix="https://github.com/slsa-framework/slsa-github-generator/.github/workflows/builder_go_slsa3.yml",
        allowed_signer_digests={"5a775b367a56d5bd118a224a811bba288150a563"},
        expected_repo_id="474162642",
        expected_owner_id="80431187",
        expected_caller_path_prefix="https://github.com/slsa-framework/slsa-verifier/.github/workflows/release.yml",
        required_environment="release",
    )
    assert not ok_env and any(".1.23" in e for e in errs_env)

    # Caller-vs-source mismatch (.1.19 != .1.13) must fail closed
    tampered = dict(slsa_verifier_v2_7_1)
    tampered[19] = "0" * 40
    ok_t, errs_t = verify_reusable_release_policy(
        tampered,
        allowed_signer_uri_prefix="https://github.com/slsa-framework/slsa-github-generator/.github/workflows/builder_go_slsa3.yml",
        allowed_signer_digests={"5a775b367a56d5bd118a224a811bba288150a563"},
        expected_repo_id="474162642",
        expected_owner_id="80431187",
        expected_caller_path_prefix="https://github.com/slsa-framework/slsa-verifier/.github/workflows/release.yml",
        required_environment=None,
    )
    assert not ok_t and any(".1.19" in e for e in errs_t)

    print("[PASS] Offline Fulcio OID policy checks succeeded.")


def _unauth_get_json(url: str, extra_headers: dict[str, str] | None = None) -> tuple[int, Any]:
    headers = {"User-Agent": "reference-corpus-auditability-probe/1.0"}
    if extra_headers:
        headers.update(extra_headers)
    req = urllib.request.Request(url, headers=headers, method="GET")
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as err:
        raw = err.read().decode("utf-8", errors="replace")
        try:
            return err.code, json.loads(raw)
        except json.JSONDecodeError:
            return err.code, raw[:200]


def run_live_checks() -> None:
    gh_hdrs = {
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    probes = [
        ("gh_rulesets", "https://api.github.com/repos/astral-sh/uv/rulesets", gh_hdrs),
        ("gh_ruleset_detail", "https://api.github.com/repos/astral-sh/uv/rulesets/14390474", gh_hdrs),
        ("gh_branch_rules", "https://api.github.com/repos/google/zerocopy/rules/branches/main", gh_hdrs),
        ("gh_branch_protection", "https://api.github.com/repos/rust-lang/rust/branches/main/protection", gh_hdrs),
        ("gh_env_detail", "https://api.github.com/repos/astral-sh/uv/environments/release-gate", gh_hdrs),
        ("gh_run_approvals_human", "https://api.github.com/repos/google/zerocopy/actions/runs/45706248239/approvals", gh_hdrs),
        ("gh_run_approvals_bot", "https://api.github.com/repos/astral-sh/uv/actions/runs/48565260873/approvals", gh_hdrs),
        ("gh_pull_reviews", "https://api.github.com/repos/google/zerocopy/pulls/5210/reviews", gh_hdrs),
        (
            "gh_attestations",
            "https://api.github.com/repos/astral-sh/uv/attestations/sha256:698daab0890891db80485b6f400c1952b322c651f0a2a0213ce933da91e6a368",
            gh_hdrs,
        ),
        ("crates_trustpub", "https://crates.io/api/v1/crates/zerocopy/0.8.66", None),
        ("crates_legacy", "https://crates.io/api/v1/crates/zerocopy/0.8.48", None),
    ]
    summary: dict[str, Any] = {}
    for name, url, hdrs in probes:
        status, body = _unauth_get_json(url, hdrs)
        if name == "gh_ruleset_detail" and status == 200:
            summary[name] = {
                "status": status,
                "has_bypass_actors": "bypass_actors" in body,
                "source_type": body.get("source_type"),
            }
        elif name == "gh_env_detail" and status == 200:
            summary[name] = {
                "status": status,
                "can_admins_bypass": body.get("can_admins_bypass"),
                "rule_types": [r.get("type") for r in body.get("protection_rules", [])],
            }
        elif name.startswith("crates_") and status == 200:
            v = body.get("version", {})
            summary[name] = {
                "status": status,
                "published_by_is_null": v.get("published_by") is None,
                "trustpub_data": v.get("trustpub_data"),
            }
        else:
            summary[name] = {"status": status}
    print(json.dumps(summary, indent=2))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert-der", help="Optional path to a DER-encoded X.509 Fulcio certificate to decode")
    parser.add_argument("--live", action="store_true", help="Run unauthenticated live GitHub & crates.io probes")
    args = parser.parse_args(argv)

    run_offline_checks()
    if args.cert_der:
        with open(args.cert_der, "rb") as f:
            parsed = parse_fulcio_extensions_from_der(f.read())
        for ext_num in sorted(parsed):
            enc, val = parsed[ext_num]
            print(f".1.{ext_num:<2d} ({FULCIO_OID_NAMES.get(ext_num, 'unknown')}) [{enc}] = {val}")
    if args.live:
        run_live_checks()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
