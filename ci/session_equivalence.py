#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Verdict-equivalence gate across isolated and batch/session `cargo-anneal` runs.

Runs a baseline `cargo-anneal` binary in isolated mode and a candidate
`cargo-anneal` binary in one or more pluggable execution modes (`isolated`,
`batch`, and future Phase 2 modes via `--mode`), normalizes timing and
path-only receipt fields, and asserts identical accept/reject outcomes and
canonical JSON claim fields for every target unit.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import difflib
import json
from pathlib import Path
import re
import sys
import tempfile
import time
from typing import Any, Callable, Sequence

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib  # noqa: E402
import verify_zerocopy  # noqa: E402

SUPPORTED_MODES: tuple[str, ...] = ("isolated", "batch")

# Schema-known volatile keys stripped before canonical JSON claim comparison:
# - Root (`_ROOT_VOLATILE_KEYS`): run-local `artifacts` destination path,
#   timing objects (`timing_ms`, `timingMs`), and `elapsed_ms`.
# - Direct `audit` children (`_AUDIT_VOLATILE_KEYS`): `timing_ms`, `timingMs`,
#   and `elapsed_ms`.
#
# Stripping only currently emitted volatile fields at explicit schema locations
# (never speculative future keys or recursive key-name suffix matching)
# guarantees that nested `audit.sources[].artifacts` `.olean` SHA-256 digests,
# user-named Lean modules inside data-keyed maps such as
# `audit.moduleIdentities` (e.g. `Proof.Helper_ms` or `Spec.ParamsMs`), and any
# newly introduced receipt fields remain strictly compared until explicitly
# reviewed.
_ROOT_VOLATILE_KEYS: frozenset[str] = frozenset(
    {
        "artifacts",
        "timing_ms",
        "timingMs",
        "elapsed_ms",
    }
)

_AUDIT_VOLATILE_KEYS: frozenset[str] = frozenset(
    {
        "timing_ms",
        "timingMs",
        "elapsed_ms",
    }
)


def is_volatile_key(key: str, path: tuple[str, ...] = ()) -> bool:
    """Return True if `key` at receipt `path` is a schema-known volatile field."""
    if path == ():
        return key in _ROOT_VOLATILE_KEYS
    if path == ("audit",):
        return key in _AUDIT_VOLATILE_KEYS
    return False


def _normalize_at(value: Any, path: tuple[str, ...]) -> Any:
    if isinstance(value, dict):
        return {
            k: _normalize_at(v, path + (k,))
            for k, v in sorted(value.items())
            if not is_volatile_key(k, path)
        }
    if isinstance(value, list):
        return [_normalize_at(item, path + ("[]",)) for item in value]
    return value


def normalize_receipt(value: Any) -> Any:
    """Strip schema-known volatile receipt fields while preserving all data maps."""
    return _normalize_at(value, ())


def canonical_json(value: Any) -> str:
    """Serialize `value` as deterministic sorted-key JSON."""
    return json.dumps(value, sort_keys=True, indent=2)


@dataclass(frozen=True)
class TargetUnit:
    unit_id: str
    request_path: Path
    cwd: Path


@dataclass(frozen=True)
class UnitRunResult:
    unit_id: str
    exit_code: int
    receipt: dict[str, Any]
    wall_seconds: float
    timing_sidecar: dict[str, Any] | None = None


_SAFE_UNIT_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]*$")


def validate_unit_id(unit_id: str) -> str:
    """Reject unit IDs that cannot be used safely as flat output filenames."""
    if not _SAFE_UNIT_ID_RE.match(unit_id) or ".." in unit_id:
        raise ValueError(
            f"invalid unit id {unit_id!r}: must match {_SAFE_UNIT_ID_RE.pattern} "
            "without '..'"
        )
    return unit_id


def parse_request_arg(raw: str) -> TargetUnit:
    """Parse `<id>=<path/to/request.json>` or `<path/to/request.json>`."""
    if "=" in raw:
        unit_id, raw_path = raw.split("=", 1)
        unit_id = validate_unit_id(unit_id.strip())
        path = Path(raw_path).resolve(strict=True)
    else:
        path = Path(raw).resolve(strict=True)
        unit_id = validate_unit_id(path.parent.name or path.stem)
    if not path.is_file():
        raise ValueError(f"request path is not a regular file: {path}")
    return TargetUnit(unit_id=unit_id, request_path=path, cwd=path.parent)


def collect_targets(
    *,
    anneal_root: Path,
    include_scalar: bool,
    zerocopy_proofs_dir: Path | None,
    zerocopy_src_dir: Path | None,
    selected_zerocopy_units: Sequence[str],
    extra_requests: Sequence[str],
) -> list[TargetUnit]:
    """Assemble the ordered list of target verification units."""
    targets: list[TargetUnit] = []
    seen_ids: set[str] = set()

    def _add(unit: TargetUnit) -> None:
        validate_unit_id(unit.unit_id)
        if unit.unit_id in seen_ids:
            raise ValueError(f"duplicate target unit id: {unit.unit_id!r}")
        seen_ids.add(unit.unit_id)
        targets.append(unit)

    if include_scalar:
        scalar_req = (
            anneal_root / "trusted/cargo-anneal/assets/scalar/request.json"
        ).resolve(strict=True)
        _add(
            TargetUnit(
                unit_id="scalar",
                request_path=scalar_req,
                cwd=scalar_req.parent,
            )
        )

    if zerocopy_proofs_dir is not None:
        if zerocopy_src_dir is None:
            raise ValueError(
                "--zerocopy-src-dir is required when --zerocopy-proofs-dir is set"
            )
        discovered = verify_zerocopy.discover_units(
            zerocopy_proofs_dir.resolve(strict=True),
            zerocopy_src_dir.resolve(strict=True),
            selected_units=list(selected_zerocopy_units) or None,
        )
        for unit_dir, _req in discovered:
            _add(
                TargetUnit(
                    unit_id=unit_dir.name,
                    request_path=(unit_dir / "request.json").resolve(strict=True),
                    cwd=unit_dir.resolve(strict=True),
                )
            )

    for raw in extra_requests:
        _add(parse_request_arg(raw))

    if not targets:
        raise ValueError(
            "no target units selected; pass --scalar, --zerocopy-proofs-dir, "
            "or --request <id>=<path>"
        )
    return targets


def run_isolated_mode(
    *,
    cli: Path,
    targets: Sequence[TargetUnit],
    work_dir: Path,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    timeout: float = 600.0,
    extra_flags: Sequence[str] = (),
    collect_sidecar: bool = False,
    runner: Callable[..., Any] | None = None,
) -> tuple[dict[str, UnitRunResult], float]:
    """Run every target in its own isolated `cargo-anneal verify` process."""
    suite_start = time.monotonic()
    results: dict[str, UnitRunResult] = {}
    sidecars_dir = work_dir / "sidecars"
    if collect_sidecar:
        sidecars_dir.mkdir(parents=True, exist_ok=True)
    for target in targets:
        started = time.monotonic()
        sidecar_path = sidecars_dir / f"{target.unit_id}.timing.json"
        flags = list(extra_flags)
        if collect_sidecar:
            flags.extend(["--timing-sidecar-out", str(sidecar_path.resolve())])
        proc, receipt = anneal_ci_lib.run_cargo_anneal_verify(
            cli=cli,
            request_path=target.request_path,
            cwd=target.cwd,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            extra_flags=flags,
            timeout=timeout,
            runner=runner,
            log_prefix=work_dir / target.unit_id,
            label=f"isolated:{target.unit_id}",
        )
        elapsed = round(time.monotonic() - started, 3)
        sidecar = (
            anneal_ci_lib.load_strict_json_object(
                sidecar_path, f"timing sidecar {target.unit_id}"
            )
            if collect_sidecar and sidecar_path.is_file()
            else None
        )
        results[target.unit_id] = UnitRunResult(
            unit_id=target.unit_id,
            exit_code=proc.returncode,
            receipt=receipt,
            wall_seconds=elapsed,
            timing_sidecar=sidecar,
        )
    return results, round(time.monotonic() - suite_start, 3)


def run_batch_mode(
    *,
    cli: Path,
    targets: Sequence[TargetUnit],
    work_dir: Path,
    batch_jobs: int = 1,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    timeout: float = 600.0,
    extra_flags: Sequence[str] = (),
    runner: Callable[..., Any] | None = None,
) -> tuple[dict[str, UnitRunResult], float]:
    """Run all targets inside one `cargo-anneal verify --batch` process."""
    receipts_dir = work_dir / "receipts"
    sidecars_dir = work_dir / "sidecars"
    receipts_dir.mkdir(parents=True, exist_ok=True)
    sidecars_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = work_dir / "batch-manifest.json"
    manifest = {
        "schema_version": 1,
        "units": [
            {
                "id": target.unit_id,
                "request": str(target.request_path),
                "receipt_out": str(
                    (receipts_dir / f"{target.unit_id}.receipt.json").resolve()
                ),
                "timing_sidecar_out": str(
                    (sidecars_dir / f"{target.unit_id}.timing.json").resolve()
                ),
            }
            for target in targets
        ],
    }
    anneal_ci_lib.atomic_write_text(
        manifest_path, json.dumps(manifest, indent=2) + "\n"
    )
    suite_start = time.monotonic()
    batch_timeout = max(timeout, timeout * max(1, len(targets)))
    proc, batch_summary = anneal_ci_lib.run_cargo_anneal_verify_batch(
        cli=cli,
        batch_manifest=manifest_path,
        cwd=work_dir,
        batch_jobs=batch_jobs,
        capture=capture,
        sysroot=sysroot,
        lean=lean,
        extra_flags=extra_flags,
        timeout=batch_timeout,
        runner=runner,
        log_prefix=work_dir / "batch",
        label="batch",
    )
    total_wall = round(time.monotonic() - suite_start, 3)
    by_id = anneal_ci_lib.validate_batch_summary(
        proc,
        batch_summary,
        [t.unit_id for t in targets],
        require_all_passed=False,
    )
    results: dict[str, UnitRunResult] = {}
    for target in targets:
        entry = by_id[target.unit_id]
        unit_rc = entry["exit_code"]
        embedded_receipt = entry["receipt"]
        is_synthetic_batch_error = (
            isinstance(embedded_receipt, dict)
            and embedded_receipt.get("phase") == "batch"
            and unit_rc == 2
        )
        receipt_path = receipts_dir / f"{target.unit_id}.receipt.json"
        if is_synthetic_batch_error and not receipt_path.is_file():
            receipt = embedded_receipt
        else:
            if not receipt_path.is_file():
                raise RuntimeError(
                    f"batch unit {target.unit_id}: missing on-disk receipt "
                    f"{receipt_path}"
                )
            receipt = anneal_ci_lib.load_strict_json_object(
                receipt_path, f"batch receipt {target.unit_id}"
            )
            if canonical_json(receipt) != canonical_json(embedded_receipt):
                raise RuntimeError(
                    f"batch unit {target.unit_id}: on-disk receipt_out differs "
                    f"from batch summary embedded receipt"
                )
        sidecar_path = sidecars_dir / f"{target.unit_id}.timing.json"
        sidecar = (
            anneal_ci_lib.load_strict_json_object(
                sidecar_path, f"batch timing sidecar {target.unit_id}"
            )
            if sidecar_path.is_file()
            else None
        )
        total_ms = receipt.get("timing_ms", {}).get("total", 0)
        unit_wall = (
            round(total_ms / 1000.0, 3)
            if isinstance(total_ms, (int, float))
            else 0.0
        )
        results[target.unit_id] = UnitRunResult(
            unit_id=target.unit_id,
            exit_code=unit_rc,
            receipt=receipt,
            wall_seconds=unit_wall,
            timing_sidecar=sidecar,
        )
    return results, total_wall


def compare_unit_results(
    base: UnitRunResult,
    candidate: UnitRunResult,
    *,
    mode_label: str,
) -> list[str]:
    """Compare normalized receipts and exit codes; return list of mismatches."""
    mismatches: list[str] = []
    if (
        type(base.exit_code) is not int
        or type(candidate.exit_code) is not int
        or base.exit_code != candidate.exit_code
    ):
        mismatches.append(
            f"{base.unit_id} ({mode_label}): exit code mismatch "
            f"(base={base.exit_code!r}, candidate={candidate.exit_code!r})"
        )
    base_norm = normalize_receipt(base.receipt)
    cand_norm = normalize_receipt(candidate.receipt)
    if not anneal_ci_lib.is_exact_int(
        base.exit_code, 0
    ) or not anneal_ci_lib.is_exact_int(candidate.exit_code, 0):
        if base_norm.get("status") != cand_norm.get("status"):
            mismatches.append(
                f"{base.unit_id} ({mode_label}): rejection status mismatch "
                f"(base={base_norm.get('status')!r}, candidate={cand_norm.get('status')!r})"
            )
        if base_norm.get("phase") != cand_norm.get("phase"):
            mismatches.append(
                f"{base.unit_id} ({mode_label}): rejection phase mismatch "
                f"(base={base_norm.get('phase')!r}, candidate={cand_norm.get('phase')!r})"
            )
    base_json = canonical_json(base_norm)
    cand_json = canonical_json(cand_norm)
    if base_json != cand_json:
        diff = "".join(
            difflib.unified_diff(
                base_json.splitlines(keepends=True),
                cand_json.splitlines(keepends=True),
                fromfile=f"base/{base.unit_id}.json",
                tofile=f"candidate-{mode_label}/{candidate.unit_id}.json",
                n=2,
            )
        )
        mismatches.append(
            f"{base.unit_id} ({mode_label}): normalized receipt mismatch:\n{diff}"
        )
    return mismatches


def run_equivalence(
    *,
    base_cli: Path,
    candidate_cli: Path,
    targets: Sequence[TargetUnit],
    modes: Sequence[str],
    batch_jobs: int = 1,
    capture: Path | None = None,
    sysroot: Path | None = None,
    lean: Path | None = None,
    timeout: float = 600.0,
    extra_flags: Sequence[str] = (),
    runner: Callable[..., Any] | None = None,
) -> dict[str, Any]:
    """Run base vs candidate across `modes` and return the equivalence report."""
    for mode in modes:
        if mode not in SUPPORTED_MODES:
            raise ValueError(
                f"unsupported mode {mode!r}; expected one of {SUPPORTED_MODES}"
            )
    with tempfile.TemporaryDirectory(prefix="anneal-session-eq-") as tmp:
        root = Path(tmp)
        base_results, base_wall = run_isolated_mode(
            cli=base_cli,
            targets=targets,
            work_dir=root / "base-isolated",
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            timeout=timeout,
            extra_flags=extra_flags,
            collect_sidecar=False,
            runner=runner,
        )
        mode_reports: dict[str, Any] = {}
        all_mismatches: list[str] = []
        for mode in modes:
            if mode == "isolated":
                cand_results, cand_wall = run_isolated_mode(
                    cli=candidate_cli,
                    targets=targets,
                    work_dir=root / "candidate-isolated",
                    capture=capture,
                    sysroot=sysroot,
                    lean=lean,
                    timeout=timeout,
                    extra_flags=extra_flags,
                    collect_sidecar=True,
                    runner=runner,
                )
            elif mode == "batch":
                cand_results, cand_wall = run_batch_mode(
                    cli=candidate_cli,
                    targets=targets,
                    work_dir=root / "candidate-batch",
                    batch_jobs=batch_jobs,
                    capture=capture,
                    sysroot=sysroot,
                    lean=lean,
                    timeout=timeout,
                    extra_flags=extra_flags,
                    runner=runner,
                )
            else:
                raise AssertionError(f"unhandled mode: {mode}")

            mode_mismatches: list[str] = []
            unit_summaries: dict[str, Any] = {}
            for target in targets:
                uid = target.unit_id
                errs = compare_unit_results(
                    base_results[uid], cand_results[uid], mode_label=mode
                )
                mode_mismatches.extend(errs)
                unit_summaries[uid] = {
                    "base_exit_code": base_results[uid].exit_code,
                    "candidate_exit_code": cand_results[uid].exit_code,
                    "base_status": base_results[uid].receipt.get("status"),
                    "candidate_status": cand_results[uid].receipt.get("status"),
                    "equivalent": not errs,
                    "base_wall_seconds": base_results[uid].wall_seconds,
                    "candidate_wall_seconds": cand_results[uid].wall_seconds,
                    "timing_sidecar": cand_results[uid].timing_sidecar,
                }
            all_mismatches.extend(mode_mismatches)
            mode_reports[mode] = {
                "equivalent": not mode_mismatches,
                "candidate_wall_seconds": cand_wall,
                "wall_delta_seconds": round(cand_wall - base_wall, 3),
                "mismatches": mode_mismatches,
                "units": unit_summaries,
            }

        return {
            "schema_version": 1,
            "equivalent": not all_mismatches,
            "unit_count": len(targets),
            "base_wall_seconds": base_wall,
            "modes": mode_reports,
            "mismatches": all_mismatches,
        }


def main(argv: Sequence[str] | None = None) -> int:
    anneal_root = anneal_ci_lib.default_anneal_root(__file__)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--base-cli",
        type=Path,
        required=True,
        help="Path to baseline `cargo-anneal` binary",
    )
    parser.add_argument(
        "--candidate-cli",
        type=Path,
        help="Path to candidate `cargo-anneal` binary (defaults to --base-cli)",
    )
    parser.add_argument(
        "--mode",
        action="append",
        dest="modes",
        choices=SUPPORTED_MODES,
        help="Candidate mode to compare against base isolated (repeatable; default: isolated, batch)",
    )
    parser.add_argument(
        "--batch-jobs",
        type=int,
        default=1,
        help="Concurrency passed to `--batch-jobs` in batch mode (default: 1)",
    )
    parser.add_argument(
        "--scalar",
        action="store_true",
        help="Include `trusted/cargo-anneal/assets/scalar/request.json`",
    )
    parser.add_argument(
        "--zerocopy-proofs-dir",
        type=Path,
        help="Path to `zerocopy/proofs` directory",
    )
    parser.add_argument(
        "--zerocopy-src-dir",
        type=Path,
        help="Path to `zerocopy/src` directory",
    )
    parser.add_argument(
        "--unit",
        action="append",
        default=[],
        help="Restrict zerocopy discovery to named unit(s) (repeatable)",
    )
    parser.add_argument(
        "--request",
        action="append",
        default=[],
        help="Additional request `<id>=<path>` or `<path>` (repeatable)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=600.0,
        help="Per-unit timeout in seconds (default: 600)",
    )
    parser.add_argument(
        "--out",
        type=Path,
        help="Optional path to write the JSON equivalence report",
    )
    for name in ("capture", "sysroot", "lean"):
        parser.add_argument(f"--{name}", type=Path)

    args = parser.parse_args(argv)
    anneal_ci_lib.resolve_cli_tools(
        anneal_root,
        args,
        names=("capture", "sysroot", "lean"),
    )
    base_cli = args.base_cli.resolve(strict=True)
    candidate_cli = (args.candidate_cli or base_cli).resolve(strict=True)
    modes = tuple(args.modes) if args.modes else ("isolated", "batch")

    targets = collect_targets(
        anneal_root=anneal_root,
        include_scalar=args.scalar,
        zerocopy_proofs_dir=args.zerocopy_proofs_dir,
        zerocopy_src_dir=args.zerocopy_src_dir,
        selected_zerocopy_units=args.unit,
        extra_requests=args.request,
    )
    report = run_equivalence(
        base_cli=base_cli,
        candidate_cli=candidate_cli,
        targets=targets,
        modes=modes,
        batch_jobs=args.batch_jobs,
        capture=args.capture.resolve(strict=True) if args.capture else None,
        sysroot=args.sysroot.resolve(strict=True) if args.sysroot else None,
        lean=args.lean.resolve(strict=True) if args.lean else None,
        timeout=args.timeout,
    )
    rendered = json.dumps(report, indent=2) + "\n"
    if args.out is not None:
        anneal_ci_lib.atomic_write_text(args.out, rendered)
    print(rendered, end="")
    return 0 if report["equivalent"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
