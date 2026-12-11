#!/usr/bin/env python3
"""Revalidation probe for static.rust-lang.org nightly retention (2020-2026).

Checks channel-rust-nightly.toml (+ .sha256, .asc) and rustc, rustc-dev, cargo
.tar.xz (+ .sha256, .asc) archives for x86_64-unknown-linux-gnu and
aarch64-unknown-linux-gnu using read-only HTTP GET/HEAD requests.
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor

SAMPLED_DATES = [
    "2020-01-15",
    "2020-07-15",
    "2021-01-15",
    "2021-07-15",
    "2022-01-15",
    "2022-07-15",
    "2023-01-15",
    "2023-07-15",
    "2024-01-15",
    "2024-07-15",
    "2025-01-15",
    "2025-07-15",
    "2026-01-15",
    "2026-11-25",
]
TARGETS = ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")
COMPONENTS = ("rustc", "rustc-dev", "cargo")


def http_req(url: str, method: str = "HEAD", timeout: int = 25) -> tuple[int, dict[str, str], bytes]:
    req = urllib.request.Request(url, method=method, headers={"User-Agent": "rust-nightly-retention-probe/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read() if method == "GET" else b""
            return resp.status, {k.lower(): v for k, v in resp.headers.items()}, body
    except urllib.error.HTTPError as err:
        return err.code, {k.lower(): v for k, v in err.headers.items()}, b""
    except Exception as err:  # noqa: BLE001
        return -1, {"error": str(err)}, b""


def probe_date(date_str: str) -> dict:
    base = f"https://static.rust-lang.org/dist/{date_str}/channel-rust-nightly.toml"
    st_manifest, _, data = http_req(base, method="GET", timeout=30)
    st_sha, _, _ = http_req(base + ".sha256", method="HEAD")
    st_asc, _, _ = http_req(base + ".asc", method="HEAD")
    out: dict = {
        "date": date_str,
        "manifest_http": st_manifest,
        "manifest_sha256_http": st_sha,
        "manifest_asc_http": st_asc,
        "components": {},
    }
    if st_manifest != 200:
        return out

    manifest = tomllib.loads(data.decode("utf-8"))
    out["rustc_version"] = manifest.get("pkg", {}).get("rustc", {}).get("version")
    for comp in COMPONENTS:
        out["components"][comp] = {}
        target_map = manifest.get("pkg", {}).get(comp, {}).get("target", {})
        for triple in TARGETS:
            t = target_map.get(triple, {})
            xz_url = t.get("xz_url")
            entry: dict = {
                "available": bool(t.get("available", False)),
                "xz_url": xz_url,
                "xz_hash_prefix": (t.get("xz_hash") or "")[:12],
            }
            if xz_url:
                st_xz, hdrs, _ = http_req(xz_url, method="HEAD")
                st_xsha, _, _ = http_req(xz_url + ".sha256", method="HEAD")
                st_xasc, _, _ = http_req(xz_url + ".asc", method="HEAD")
                entry["xz_http"] = st_xz
                entry["xz_bytes"] = int(hdrs.get("content-length", -1))
                entry["xz_sha256_http"] = st_xsha
                entry["xz_asc_http"] = st_xasc
            out["components"][comp][triple] = entry
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dates", nargs="*", default=SAMPLED_DATES, help="Nightly YYYY-MM-DD dates to probe")
    ap.add_argument("--json", action="store_true", help="Emit full JSON output")
    args = ap.parse_args()

    with ThreadPoolExecutor(max_workers=6) as pool:
        results = list(pool.map(probe_date, args.dates))

    total_checks = 0
    passed_checks = 0
    for rec in results:
        for k in ("manifest_http", "manifest_sha256_http", "manifest_asc_http"):
            total_checks += 1
            if rec.get(k) == 200:
                passed_checks += 1
        for comp in COMPONENTS:
            for triple in TARGETS:
                e = rec.get("components", {}).get(comp, {}).get(triple, {})
                for k in ("xz_http", "xz_sha256_http", "xz_asc_http"):
                    total_checks += 1
                    if e.get(k) == 200:
                        passed_checks += 1

    if args.json:
        print(json.dumps({"passed": passed_checks, "total": total_checks, "results": results}, indent=2))
    else:
        print(f"Nightly retention checks: {passed_checks}/{total_checks} HTTP 200 across {len(results)} dates")
    return 0 if passed_checks == total_checks else 1


if __name__ == "__main__":
    raise SystemExit(main())
