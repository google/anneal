#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Scaffold a new Zone-2 benchmark suite, adapter, coverage rule, and test."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tomllib

_REPO_ROOT = Path(__file__).resolve().parent.parent
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_fast_manifest_hygiene as cfm  # noqa: E402
import perf_tracking  # noqa: E402

_SUITE_ID_RE = re.compile(r"^[a-z][a-z0-9_]{1,48}$")
_PREFIX_RE = re.compile(r"^[a-z][a-z0-9_]{1,32}$")
_CONTROL_CHAR_RE = re.compile(r"[\x00-\x1f\x7f]")
_VALID_CADENCES = frozenset({"pr_fast", "main", "nightly"})


def _render_adapter_py(suite_id: str, prefix: str) -> str:
    return f'''#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Zone-2 benchmark adapter for `{suite_id}`."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time
from typing import Any

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent.parent
_CI_DIR = _REPO_ROOT / "ci"
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import perf_tracking  # noqa: E402


def _measure_smoke(repo_root: Path) -> dict[str, Any]:
    t0 = time.monotonic()
    meas = perf_tracking.run_measured_subprocess(
        [sys.executable, "-I", "-B", "-c", "print(sum(range(1000)))"],
        cwd=repo_root,
        timeout=30.0,
        time_bin=Path("/usr/bin/time"),
    )
    if meas.returncode != 0:
        raise RuntimeError(
            f"{suite_id} smoke probe failed (rc={{meas.returncode}}): {{meas.stderr}}"
        )
    elapsed_ms = round((time.monotonic() - t0) * 1000.0, 3)
    return {{
        "schema": "anneal-bench-adapter-output/v1",
        "metrics": {{
            "{prefix}.smoke.work_ir": 1000,
            "{prefix}.smoke.maxrss_kib": max(1, int(meas.maxrss_kib)),
            "{prefix}.smoke.wall_ms": elapsed_ms,
        }},
        "receipt_ref": {{
            "provenance_tag": "real_measurement",
            "rss_method": meas.rss_method,
            "smoke": True,
            "suite": "{suite_id}",
        }},
    }}


def _measure_full(repo_root: Path) -> dict[str, Any]:
    # Extend with the real crate/tool workload and deterministic counters.
    out = _measure_smoke(repo_root)
    out["receipt_ref"]["smoke"] = False
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-json", type=Path, default=None, help="Output JSON path")
    ap.add_argument("--anneal-root", type=Path, default=_REPO_ROOT)
    ap.add_argument("--smoke", action="store_true", help="Fast <30s smoke check")
    args = ap.parse_args(argv)
    repo_root = args.anneal_root.resolve()
    payload = _measure_smoke(repo_root) if args.smoke else _measure_full(repo_root)
    text = json.dumps(payload, indent=2, sort_keys=True) + "\\n"
    if args.out_json is not None:
        perf_tracking.ensure_not_symlink(args.out_json, "out-json")
        perf_tracking._atomic_write_text(args.out_json, text)
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


def _toml_str(value: str) -> str:
    """Return `value` as an escaped TOML basic string (JSON escapes are valid TOML)."""
    if _CONTROL_CHAR_RE.search(value):
        raise ValueError(f"control characters are not allowed: {value!r}")
    return json.dumps(value, ensure_ascii=False)


def _format_suite_toml(
    *,
    suite_id: str,
    title: str,
    subsystem: str,
    cadences: list[str],
    adapter_val: str,
    prefix: str,
    smoke_supported: bool,
) -> str:
    cad_str = ", ".join(f'"{c}"' for c in cadences)
    lines = [
        f"\n[suites.{suite_id}]",
        f"title = {_toml_str(title)}",
        f'subsystem = "{subsystem}"',
        'zone = "z2-public"',
        f"cadence = [{cad_str}]",
        f'adapter = "{adapter_val}"',
        f"smoke_supported = {'true' if smoke_supported else 'false'}",
    ]
    if smoke_supported:
        lines.append('smoke_args = ["--smoke"]')
    lines.extend([
        f'metric_prefixes = ["{prefix}."]',
        "",
        f"  [[suites.{suite_id}.metric_templates]]",
        f'  pattern = "{prefix}.*_ir"',
        '  unit = "instructions"',
        '  direction = "lower_is_better"',
        "  deterministic = true",
        '  signal_class = "deterministic_counter"',
        '  display_tier = "primary"',
        f'  group = "{prefix}.ir"',
        "",
        f"  [[suites.{suite_id}.metric_templates]]",
        f'  pattern = "{prefix}.*_kib"',
        '  unit = "KiB"',
        '  direction = "lower_is_better"',
        "  deterministic = false",
        '  signal_class = "low_variance_memory"',
        '  display_tier = "primary"',
        f'  group = "{prefix}.rss"',
        "",
        f"  [[suites.{suite_id}.metric_templates]]",
        f'  pattern = "{prefix}.*_ms"',
        '  unit = "ms"',
        '  direction = "lower_is_better"',
        "  deterministic = false",
        '  signal_class = "noisy_wall_clock"',
        '  display_tier = "secondary"',
        f'  group = "{prefix}.wall"',
        "",
    ])
    return "\n".join(lines)


def _register_in_coverage_map(
    cov_path: Path,
    *,
    suite_id: str,
    path_globs: list[str],
) -> None:
    text = cov_path.read_text(encoding="utf-8")
    if path_globs:
        pg_lines = "\n".join(f"  {_toml_str(g)}," for g in path_globs)
        block = (
            f"\n[[subsystem_rules]]\n"
            f'id = "{suite_id}"\n'
            f"path_globs = [\n{pg_lines}\n]\n"
            f'covered_by_suites = ["{suite_id}"]\n'
            f"trigger_on_new_source_module_loc = 450\n"
        )
        cov_path.write_text(text.rstrip() + "\n" + block, encoding="utf-8")


def _register_in_test_bench_suites(test_path: Path, suite_id: str) -> None:
    if not test_path.is_file():
        return
    text = test_path.read_text(encoding="utf-8")
    marker = "SCAFFOLDED_SUITES: tuple[str, ...] = ("
    idx = text.find(marker)
    if idx < 0:
        return
    end = text.find(")", idx + len(marker))
    if end < 0:
        return
    inner = text[idx + len(marker) : end]
    if f'"{suite_id}"' in inner:
        return
    sep = "\n" if not inner.strip() or inner.endswith("\n") else "\n"
    updated = (
        text[:end]
        + ("" if inner.endswith("\n") else sep)
        + f'    "{suite_id}",\n'
        + text[end:]
    )
    test_path.write_text(updated, encoding="utf-8")


def scaffold_suite(
    *,
    repo_root: Path,
    suite_id: str,
    subsystem: str,
    cadences: list[str],
    zone: str,
    adapter: str,
    metric_prefix: str | None = None,
    title: str | None = None,
    path_globs: list[str] | None = None,
) -> Path | None:
    """Register `[suites.<suite_id>]`, adapter, coverage rule, and test."""
    if not _SUITE_ID_RE.fullmatch(suite_id):
        raise ValueError(f"invalid suite id `{suite_id}`")
    if zone != "z2-public":
        raise ValueError(f"zone must be `z2-public` in google/anneal, got `{zone}`")
    if not cadences:
        raise ValueError("at least one cadence is required")
    for c in cadences:
        if c not in _VALID_CADENCES:
            raise ValueError(f"invalid cadence `{c}`; expected {sorted(_VALID_CADENCES)}")
    prefix = metric_prefix or suite_id
    if not _PREFIX_RE.fullmatch(prefix):
        raise ValueError(f"invalid metric prefix `{prefix}`")
    for pg in path_globs or ():
        if "{" in pg or "}" in pg:
            raise ValueError(f"brace globs forbidden: `{pg}`")
        if not pg or _CONTROL_CHAR_RE.search(pg):
            raise ValueError(f"path glob must be non-empty without control characters: {pg!r}")
    if title is not None and _CONTROL_CHAR_RE.search(title):
        raise ValueError(f"title must not contain control characters: {title!r}")

    suites_path = repo_root / "ci" / "bench" / "suites.toml"
    cov_path = repo_root / "ci" / "bench" / "coverage_map.toml"
    test_suites_path = repo_root / "ci" / "test_bench_suites.py"
    suites_cfg = perf_tracking.load_suites_manifest(suites_path)
    if subsystem not in suites_cfg.get("subsystems", {}):
        known = sorted(suites_cfg.get("subsystems", {}))
        raise ValueError(f"unknown subsystem `{subsystem}`; valid: {known}")
    if suite_id in suites_cfg.get("suites", {}):
        raise ValueError(f"suite `{suite_id}` already exists in ci/bench/suites.toml")

    snapshots: dict[Path, str] = {
        suites_path: suites_path.read_text(encoding="utf-8"),
    }
    if cov_path.is_file():
        snapshots[cov_path] = cov_path.read_text(encoding="utf-8")
    if test_suites_path.is_file():
        snapshots[test_suites_path] = test_suites_path.read_text(encoding="utf-8")

    adapter_path: Path | None = None
    created_adapter = False
    if adapter == "exec":
        rel_adapter = f"ci/bench/adapters/{suite_id}.py"
        adapter_path = repo_root / rel_adapter
        if adapter_path.exists():
            raise ValueError(f"adapter already exists: {rel_adapter}")
        adapter_val = f"exec:python3 -I -B {rel_adapter}"
        smoke_supported = True
    elif adapter == "manual:external":
        adapter_val = adapter
        smoke_supported = False
    else:
        raise ValueError("adapter must be `exec` or `manual:external`")

    suite_title = title or suite_id.replace("_", " ").title()
    stanza = _format_suite_toml(
        suite_id=suite_id,
        title=suite_title,
        subsystem=subsystem,
        cadences=cadences,
        adapter_val=adapter_val,
        prefix=prefix,
        smoke_supported=smoke_supported,
    )

    try:
        if adapter_path is not None:
            adapter_path.parent.mkdir(parents=True, exist_ok=True)
            adapter_path.write_text(
                _render_adapter_py(suite_id, prefix), encoding="utf-8"
            )
            adapter_path.chmod(0o755)
            created_adapter = True

        suites_path.write_text(
            snapshots[suites_path].rstrip() + "\n" + stanza, encoding="utf-8"
        )
        perf_tracking.load_suites_manifest(suites_path)

        if cov_path.is_file() and path_globs:
            _register_in_coverage_map(cov_path, suite_id=suite_id, path_globs=path_globs)

        if smoke_supported:
            _register_in_test_bench_suites(test_suites_path, suite_id)

        # Include untracked (non-ignored) files so freshly created, not-yet
        # `git add`-ed crates satisfy the live-glob check.
        errs = cfm.check_bench_integrity(repo_root, include_untracked=True)
        if errs:
            raise RuntimeError(f"bench integrity check reported errors: {errs}")
    except Exception:
        for path, orig_text in snapshots.items():
            path.write_text(orig_text, encoding="utf-8")
        if created_adapter and adapter_path is not None and adapter_path.exists():
            adapter_path.unlink()
        raise
    return adapter_path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p_add = sub.add_parser("add", help="Scaffold a new benchmark suite")
    p_add.add_argument("suite_id", help="Snake-case suite id (e.g. my_tool)")
    p_add.add_argument("--subsystem", required=True, help="Subsystem id in ci/bench/suites.toml")
    p_add.add_argument(
        "--cadence",
        action="append",
        default=[],
        help="Cadence tag (`pr_fast`, `main`, `nightly`); comma or repeated",
    )
    p_add.add_argument("--zone", default="z2-public", help="Privacy zone (z2-public)")
    p_add.add_argument(
        "--adapter",
        default="exec",
        choices=("exec", "manual:external"),
        help="Adapter type",
    )
    p_add.add_argument("--metric-prefix", default=None, help="Metric id prefix")
    p_add.add_argument("--title", default=None, help="Human-readable suite title")
    p_add.add_argument(
        "--path-glob",
        action="append",
        dest="path_globs",
        default=[],
        help="Optional POSIX/PathSpec glob to register in ci/bench/coverage_map.toml",
    )
    p_add.add_argument("--repo-root", type=Path, default=_REPO_ROOT)

    args = ap.parse_args(argv)
    if args.cmd == "add":
        raw_cads = args.cadence or ["main"]
        cadences: list[str] = []
        for item in raw_cads:
            for part in item.split(","):
                p = part.strip()
                if p and p not in cadences:
                    cadences.append(p)
        adapter_path = scaffold_suite(
            repo_root=args.repo_root.resolve(),
            suite_id=args.suite_id,
            subsystem=args.subsystem,
            cadences=cadences,
            zone=args.zone,
            adapter=args.adapter,
            metric_prefix=args.metric_prefix,
            title=args.title,
            path_globs=args.path_globs,
        )
        print(f"Scaffolded suite `{args.suite_id}` under `{args.repo_root}`")
        if adapter_path is not None:
            print(f"Adapter: {adapter_path}")
            print(
                f"Verify: python3 -I -B ci/perf_tracking.py collect "
                f"--suite {args.suite_id} --smoke "
                "--render-preview /tmp/bench-preview"
            )
        else:
            print(
                "Verify: python3 -I -B "
                "ci/check_fast_manifest_hygiene.py --bench-only"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
