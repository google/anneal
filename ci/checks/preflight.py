#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-0 preflight check driver: PR hygiene, manifest/pins validation, docs/AGENTS/skills sync."""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run Stage-0 preflight checks.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--plan", type=pathlib.Path, default=None)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--validate-only", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def is_target_repo(work_dir: pathlib.Path) -> bool:
    return (work_dir / "ci/checks.toml").is_file() or (work_dir / "trusted").is_dir()


def check_manifest_syntax(work_dir: pathlib.Path) -> list[str]:
    """Validate `ci/checks.v2.toml` / `ci/checks.toml` + `ci/pins/*.toml` (or clean-room `manifest/` fallback)."""
    errors: list[str] = []
    if (work_dir / "ci/checks.v2.toml").is_file():
        checks_rel = "ci/checks.v2.toml"
        pin_rels = ("ci/pins/rust-stable.toml", "ci/pins/rustfmt-nightly.toml")
        json_pins = ("ci/pins/zerocopy-dogfood.json",)
    elif (work_dir / "ci/checks.toml").is_file():
        checks_rel = "ci/checks.toml"
        pin_rels = ("ci/pins/rust-stable.toml", "ci/pins/rustfmt-nightly.toml")
        json_pins = ("ci/pins/zerocopy-dogfood.json",)
    elif (work_dir / "manifest/checks.toml").is_file():
        checks_rel = "manifest/checks.toml"
        pin_rels = ("manifest/pins/rust-stable.toml", "manifest/pins/rustfmt-nightly.toml")
        json_pins = ()
    else:
        return ["missing CI manifest: neither ci/checks.v2.toml, ci/checks.toml, nor manifest/checks.toml exists"]

    for rel in (checks_rel, *pin_rels):
        p = work_dir / rel
        if not p.is_file():
            errors.append(f"missing required manifest/pin file: {rel}")
            continue
        try:
            _common.verify_regular_file(p)
            data = tomllib.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError, tomllib.TOMLDecodeError) as exc:
            errors.append(f"{rel}: {exc}")
            continue
        if rel == checks_rel:
            if data.get("schema_version") != 2:
                errors.append(f"{rel}: expected schema_version = 2")
            if not data.get("checks"):
                errors.append(f"{rel}: checks table must not be empty")
        elif rel.endswith("rust-stable.toml") and not data.get("stable"):
            errors.append(f"{rel}: missing `stable` toolchain version")
        elif rel.endswith("rustfmt-nightly.toml") and not data.get("nightly"):
            errors.append(f"{rel}: missing `nightly` toolchain version")

    for rel in json_pins:
        p = work_dir / rel
        if p.is_file():
            try:
                _common.verify_regular_file(p)
                json.loads(p.read_text(encoding="utf-8"))
            except (OSError, ValueError, json.JSONDecodeError) as exc:
                errors.append(f"{rel}: {exc}")
    return errors


def check_docs_agents_skills(work_dir: pathlib.Path) -> list[str]:
    """Fast drift checks on AGENTS/CLAUDE/skills assets when present."""
    errors: list[str] = []
    for rel in ("AGENTS.md", "CLAUDE.md"):
        p = work_dir / rel
        if p.is_file() and p.stat().st_size == 0:
            errors.append(f"{rel}: must not be empty")
    return errors


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work = args.work_dir
    this_script = str(pathlib.Path(__file__).resolve())
    steps: list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]] = [
        ("manifest-and-pins-validate", ["python3", "-I", "-B", this_script, "--work-dir", str(work), "--validate-only"], work, None),
    ]
    if is_target_repo(work):
        steps.append(("pr-hygiene", ["python3", "-I", "-B", str(work / "ci/check_pr_hygiene.py")], work, None))
        for label, rel in (
            ("skills-and-docs-sync", "ci/check_skills_and_docs.py"),
            ("docs-and-skills-sync", "ci/check_docs_and_skills_sync.py"),
            ("verify-docs-and-skills-sync", "ci/verify/check_docs_and_skills_sync.py"),
            ("agents-sync", "ci/check_agents_sync.py"),
        ):
            script = work / rel
            if script.is_file():
                steps.append((label, ["python3", "-I", "-B", str(script)], work, None))
    else:
        contamination = work / "tools/check_cleanroom_contamination.py"
        if contamination.is_file():
            steps.append(("contamination-lint", ["python3", "-I", "-B", str(contamination)], work, None))
    return steps


def summarize_plan_annotations(plan_path: pathlib.Path | None) -> dict[str, object]:
    if plan_path is None or not plan_path.is_file():
        return {}
    _common.verify_regular_file(plan_path)
    data = json.loads(plan_path.read_text(encoding="utf-8"))
    return {k: data[k] for k in ("tcb_approved", "external_fork", "missing_approvals") if k in data}


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.validate_only:
        errs = check_manifest_syntax(args.work_dir) + check_docs_agents_skills(args.work_dir)
        if errs:
            for err in errs:
                print(f"[preflight] {err}", file=sys.stderr)
            return 1
        return 0
    steps = build_steps(args)
    if not steps:
        print("[preflight] refusing vacuous 0-step execution", file=sys.stderr)
        return 1
    if args.dry_run:
        return _common.run_steps("preflight", steps, dry_run=True, meta_path=args.meta_out)
    extra = summarize_plan_annotations(args.plan)
    if extra:
        print(f"::notice title=preflight-policy::{json.dumps(extra, sort_keys=True)}")
    return _common.run_steps("preflight", steps, dry_run=False, meta_path=args.meta_out)


if __name__ == "__main__":
    raise SystemExit(main())
