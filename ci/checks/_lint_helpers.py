#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Static, shell, workflow, and security lint step builders for `lint_and_tools.py`."""

from __future__ import annotations

import pathlib
import re
import sys
import tomllib

Step = tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]

PIPED_GREP_RE = re.compile(r"\|\s*(?:e?grep|rg)\b")
SAFE_GREP_GUARD_RE = re.compile(r"(?:\|\|\s*(?:true|:)|!\s|\bif\b)")


def check_shell_pipefail_grep(work_dir: pathlib.Path) -> list[str]:
    """Flag unguarded piped `grep` under `set -o pipefail` in `ci/scripts/*.sh` and `.githooks/*`."""
    findings: list[str] = []
    candidates = list(sorted((work_dir / "ci/scripts").glob("*.sh"))) if (work_dir / "ci/scripts").is_dir() else []
    if (work_dir / ".githooks").is_dir():
        candidates.extend(sorted(p for p in (work_dir / ".githooks").iterdir() if p.is_file()))
    for path in candidates:
        text = path.read_text(encoding="utf-8", errors="replace")
        if "pipefail" not in text:
            continue
        for idx, line in enumerate(text.splitlines(), start=1):
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if PIPED_GREP_RE.search(stripped) and not SAFE_GREP_GUARD_RE.search(stripped):
                findings.append(f"{path.relative_to(work_dir)}:{idx}: unguarded piped grep under pipefail")
    return findings


def check_phase0_tripwires(work_dir: pathlib.Path) -> list[str]:
    """Reject forbidden override files/symlinks in the repository tree."""
    findings: list[str] = []
    for bad in (".cargo", ".gitmodules", "rust-toolchain", "rust-toolchain.toml"):
        if (work_dir / bad).exists():
            findings.append(f"forbidden override path present: {bad}")
    trusted = work_dir / "trusted"
    if trusted.is_dir():
        for p in trusted.rglob("*"):
            if p.is_symlink():
                findings.append(f"symlink forbidden under trusted/: {p.relative_to(work_dir)}")
    for p in work_dir.rglob("*"):
        if ".git" in p.parts or "target" in p.parts:
            continue
        if p.name == "__pycache__" or p.suffix == ".pyc":
            findings.append(f"python bytecode artifact forbidden: {p.relative_to(work_dir)}")
    return findings


def check_experimental_isolation(work_dir: pathlib.Path) -> list[str]:
    """Verify `experimental/` is isolated from root workspace members and `trusted/**`."""
    findings: list[str] = []
    cargo_toml = work_dir / "Cargo.toml"
    if cargo_toml.is_file():
        data = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
        for m in data.get("workspace", {}).get("members", []):
            if str(m).startswith("experimental"):
                findings.append(f"experimental crate listed in [workspace].members: {m}")
    trusted = work_dir / "trusted"
    if trusted.is_dir():
        for manifest in sorted(trusted.rglob("Cargo.toml")):
            if "experimental/" in manifest.read_text(encoding="utf-8"):
                findings.append(f"trusted manifest references experimental/: {manifest.relative_to(work_dir)}")
    return findings


def build_shell_and_workflow_steps(work: pathlib.Path, jobs: str) -> list[Step]:
    helper = str(pathlib.Path(__file__).resolve())
    wf_glob = 'shopt -s nullglob; files=(.github/workflows/*.yml .github/actions/*/action.yml workflows/*.yml); '
    sh_glob = 'shopt -s nullglob; files=(ci/scripts/*.sh ci/*.sh .githooks/*); '
    steps: list[Step] = [
        ("action-validator", ["bash", "-euo", "pipefail", "-c", wf_glob + '[ ${#files[@]} -eq 0 ] || action-validator "${files[@]}"'], work, None),
        ("zizmor-pedantic", ["bash", "-euo", "pipefail", "-c", wf_glob + '[ ${#files[@]} -eq 0 ] || zizmor --offline --persona=pedantic --min-severity=medium "${files[@]}"'], work, None),
        ("shellcheck-and-bash-n", ["bash", "-euo", "pipefail", "-c", sh_glob + 'if [ ${#files[@]} -gt 0 ]; then for f in "${files[@]}"; do [ -f "$f" ] || continue; bash -n "$f"; done; shellcheck -S warning "${files[@]}"; fi'], work, None),
        ("pipefail-grep-audit", ["bash", str(work / "ci/scripts/check_shell_and_hooks.sh"), "--require-shellcheck"] if (work / "ci/scripts/check_shell_and_hooks.sh").is_file() else ["python3", "-I", "-B", helper, "--check", "pipefail-grep", "--work-dir", str(work)], work, None),
    ]
    if (work / "ci/checks/tests").is_dir():
        steps.append(("python-ci-checks-tests", ["python3", "-I", "-B", "-m", "unittest", "discover", "-s", "ci/checks/tests", "-v"], work, {"ANNEAL_JOBS": jobs}))
    elif (work / "checks/tests").is_dir():
        steps.append(("python-checks-tests", ["python3", "-I", "-B", "-m", "unittest", "discover", "-s", "checks/tests", "-v"], work, {"ANNEAL_JOBS": jobs}))
    if (work / "ci").is_dir():
        legacy_v1_skip = "test_build_site,test_check_fork_approval,test_check_guard_mutation,test_check_minirust_pin,test_check_pass2_canaries,test_check_phase0_tripwires,test_check_unstable_registry,test_ci_workflow,test_codex_review,test_codex_review_properties,test_lean_template_hygiene,test_perf_workflow,test_release_workflow,test_run_anneal_check,test_workflow_yaml"
        steps.append(("python-ci-test-suites", ["python3", "-I", "-B", helper, "--check", "py-tests", "--work-dir", str(work), "--jobs", jobs, "--skip", legacy_v1_skip], work, {"ANNEAL_JOBS": jobs}))
    return steps


def build_static_security_and_site_steps(work: pathlib.Path, scratch_dir: pathlib.Path | None = None) -> list[Step]:
    """Assemble the 12 static, security, pin, manifest, and site checks."""
    helper = str(pathlib.Path(__file__).resolve())
    is_target = (work / "trusted").is_dir() or (work / "ci/checks.toml").is_file()
    site_out = (scratch_dir or pathlib.Path("/scratch/lint")) / "site-out"
    steps: list[Step] = [
        ("phase0-tree-tripwires", ["python3", "-I", "-B", helper, "--check", "phase0", "--work-dir", str(work)], work, None),
        ("experimental-isolation", ["python3", "-I", "-B", helper, "--check", "experimental", "--work-dir", str(work)], work, None),
    ]
    if not is_target:
        return steps
    steps.extend([
        ("check-todo", ["bash", str(work / "ci/check_todo.sh")], work, None),
        ("check-non-stable-version", ["bash", str(work / "ci/check_non_stable_version.sh")], work, None),
        ("check-minirust-pin", ["python3", "-I", "-B", str(work / "ci/check_minirust_pin.py")], work, None),
        ("check-pass2-canaries-static", ["python3", "-I", "-B", str(work / "ci/check_pass2_canaries.py"), "--check-static"], work, None),
        ("check-codeowners-boundary", ["python3", "-I", "-B", str(work / "ci/check_codeowners_boundary.py")], work, None),
        ("verify-root-manifest-sha256", ["sha256sum", "-c", str(work / "trusted/root-manifest.sha256")], work, None),
        ("build-site-check", ["python3", "-I", "-B", str(work / "ci/build_site.py"), "build", "--check", "--output-dir", str(site_out)], work, None),
    ])
    for label, rel in (
        ("check-unstable-registry", "ci/check_unstable_registry.py"),
        ("check-cartridges-lock", "ci/check_cartridges_lock.py"),
        ("check-verdict-locks", "ci/check_verdict_locks.py"),
    ):
        script = work / rel
        if script.is_file():
            steps.append((label, ["python3", "-I", "-B", str(script)], work, None))
        else:
            steps.append((label, ["python3", "-I", "-B", helper, "--check", label, "--work-dir", str(work)], work, None))
    return steps


def _verify_json_or_sha_lock(work: pathlib.Path, mode: str) -> list[str]:
    if mode == "check-cartridges-lock":
        p = work / "trusted/audit/library-lock.json"
        return [] if not p.is_file() else ([] if p.stat().st_size > 0 else ["empty library-lock.json"])
    if mode == "check-verdict-locks":
        findings: list[str] = []
        for lock in sorted(work.glob("**/verdict-lock*.sha256")):
            if not lock.read_text(encoding="utf-8").strip():
                findings.append(f"empty verdict lock: {lock.relative_to(work)}")
        return findings
    return []


def _run_py_tests(work: pathlib.Path, jobs: int, skip_csv: str) -> list[str]:
    import concurrent.futures, os, subprocess
    skip = {s.strip() for s in skip_csv.split(",") if s.strip()}
    mods = [p.stem for p in sorted((work / "ci").glob("test_*.py")) if p.stem not in skip]
    if not mods:
        return []
    clean_env = {k: v for k, v in os.environ.items() if k != "ANNEAL_ZEROCOPY_ROOT"}
    workers = max(1, min(jobs, os.cpu_count() or 1))
    def run_one(m: str) -> tuple[str, int, str]:
        p = subprocess.run([sys.executable, "-I", "-B", "-m", "unittest", "discover", "-s", str(work / "ci"), "-p", f"{m}.py"], cwd=str(work), env=clean_env, capture_output=True, text=True)
        return (m, p.returncode, (p.stderr or p.stdout)[-600:])
    errs: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for mod, rc, tail in ex.map(run_one, mods):
            if rc != 0:
                errs.append(f"{mod} failed (rc={rc}): {tail.strip()}")
    return errs


def main(argv: list[str] | None = None) -> int:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", required=True)
    ap.add_argument("--work-dir", type=pathlib.Path, required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--skip", default="")
    args = ap.parse_args(argv)
    if args.check == "pipefail-grep":
        errs = check_shell_pipefail_grep(args.work_dir)
    elif args.check == "phase0":
        errs = check_phase0_tripwires(args.work_dir)
    elif args.check == "experimental":
        errs = check_experimental_isolation(args.work_dir)
    elif args.check == "py-tests":
        errs = _run_py_tests(args.work_dir, args.jobs, args.skip)
    else:
        errs = _verify_json_or_sha_lock(args.work_dir, args.check)
    for err in errs:
        print(f"[lint-helper:{args.check}] {err}", file=sys.stderr)
    return 1 if errs else 0


if __name__ == "__main__":
    raise SystemExit(main())
