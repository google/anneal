#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Verify Anneal Lean modules against pinned compatibility Lean toolchains.

Compiles `trusted/lean/`, `theory/`, `trusted/audit/SpecPreflight.lean`, and
`trusted/audit/TrustedBoundary.lean` in topological DAG order using a bounded
worker pool with content-addressed `.olean` caching (rejecting `sorry`
diagnostics across all compiles), then audits every compiled `Trusted.*` and
`Anneal.*` module `.olean`/`.olean.server`/`.olean.private` artifact for zero
`sorryAx` references, zero `Trusted.*` `._unsafe_rec` auxiliaries, and zero
unexpected `unsafe` declarations. Optionally runs an end-to-end
`cargo-anneal verify --allow-unpinned-lean` canary when requested.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = REPO_ROOT / "ci/lean-compat-toolchains.txt"
AUDIT_FILES = (
    "trusted/audit/SpecPreflight.lean",
    "trusted/audit/TrustedBoundary.lean",
)
# Match the canonical real-build Lean flags (`trusted/cargo-anneal/src/stage.rs`
# and `ci/prebuild_bundled_oleans.py`) so compatibility builds enforce the same
# memory cap, determinism, and kernel checking settings.
CANONICAL_COMPILE_FLAGS = (
    "-j1",
    "-M2048",
    "-t0",
    "-DElab.async=false",
    "-Ddebug.skipKernelTC=false",
)

TOOLCHAIN_ID_RE = re.compile(r"^[A-Za-z0-9_./:-]+$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
ALLOWED_URL_PREFIX = "https://github.com/leanprover/"
ALLOWED_ARCHIVE_SUFFIXES = (".tar.zst", ".tar.gz")
IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\b"
)

# Inline Lean audit script executed once over all compiled `.olean` artifacts
# (including `.olean.server` and `.olean.private` module parts) via
# `readModuleData` / `readModuleDataParts` (fast, no environment replay).
OLEAN_HYGIENE_LEAN = r"""
import Lean
open Lean

def isCtorIdxImplName : Name → Bool
  | .str (.str _ "ctorIdx") "_impl" => true
  | _ => false

def main (args : List String) : IO Unit := do
  let mut sorryCount : Nat := 0
  let mut trustedUnsafeRec : Nat := 0
  let mut unexpectedUnsafe : Array String := #[]
  for pathStr in args do
    let path := System.FilePath.mk pathStr
    let (mainData, _) ← readModuleData path
    let parts : Array ModuleData ←
      if mainData.isModule then
        let sPath := OLeanLevel.server.adjustFileName path
        let pPath := OLeanLevel.private.adjustFileName path
        let loaded ← readModuleDataParts #[path, sPath, pPath]
        pure (loaded.map Prod.fst)
      else
        pure #[mainData]
    let isTrusted := (pathStr.splitOn "/Trusted/").length > 1 || pathStr.endsWith "/Trusted.olean"
    let mut seenSorry : NameSet := {}
    let mut seenTrustedRec : NameSet := {}
    let mut seenUnexpected : NameSet := {}
    for data in parts do
      for ci in data.constants do
        if isTrusted && (Compiler.isUnsafeRecName? ci.name).isSome &&
            !seenTrustedRec.contains ci.name then
          seenTrustedRec := seenTrustedRec.insert ci.name
          trustedUnsafeRec := trustedUnsafeRec + 1
          IO.eprintln s!"FORBIDDEN Trusted _unsafe_rec: {ci.name} in {pathStr}"
        let isErasedModuleUnsafeRec :=
          data.isModule && (ci matches .axiomInfo _) &&
            (Compiler.isUnsafeRecName? ci.name).isSome
        if ci.isUnsafe && !isCtorIdxImplName ci.name && !isErasedModuleUnsafeRec &&
            !seenUnexpected.contains ci.name then
          seenUnexpected := seenUnexpected.insert ci.name
          unexpectedUnsafe := unexpectedUnsafe.push s!"{ci.name} ({pathStr})"
        if !seenSorry.contains ci.name then
          let mut hasSorry := false
          for c in ci.type.getUsedConstants do
            if c == `sorryAx then hasSorry := true
          if let some val := ci.value? true then
            for c in val.getUsedConstants do
              if c == `sorryAx then hasSorry := true
          if hasSorry then
            seenSorry := seenSorry.insert ci.name
            sorryCount := sorryCount + 1
            IO.eprintln s!"FORBIDDEN sorryAx in {ci.name} ({pathStr})"
  let failed := sorryCount > 0 || trustedUnsafeRec > 0 || !unexpectedUnsafe.isEmpty
  let status := if failed then "compat_hygiene_failed" else "compat_hygiene_ok"
  IO.println s!"{status}: modules={args.length} sorry={sorryCount} trusted_unsafe_rec={trustedUnsafeRec} unexpected_unsafe={unexpectedUnsafe.size}"
  if failed then
    for u in unexpectedUnsafe do
      IO.eprintln s!"FORBIDDEN unexpected unsafe: {u}"
    IO.Process.exit 1
"""


@dataclass(frozen=True)
class ToolchainSpec:
    toolchain_id: str
    url: str
    sha256: str


def parse_toolchain_manifest(path: Path) -> list[ToolchainSpec]:
    """Parse and validate `ci/lean-compat-toolchains.txt`."""
    specs: list[ToolchainSpec] = []
    seen_ids: set[str] = set()
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 3:
            raise ValueError(
                f"{path}:{lineno}: expected 3 fields (<id> <url> <sha256>), got {len(parts)}"
            )
        tc_id, url, digest = parts
        if not TOOLCHAIN_ID_RE.fullmatch(tc_id):
            raise ValueError(f"{path}:{lineno}: invalid toolchain id `{tc_id}`")
        if tc_id in seen_ids:
            raise ValueError(f"{path}:{lineno}: duplicate toolchain id `{tc_id}`")
        if not url.startswith(ALLOWED_URL_PREFIX) or not url.endswith(ALLOWED_ARCHIVE_SUFFIXES):
            raise ValueError(
                f"{path}:{lineno}: tarball URL must start with `{ALLOWED_URL_PREFIX}` "
                f"and end with {ALLOWED_ARCHIVE_SUFFIXES}: `{url}`"
            )
        if not SHA256_RE.fullmatch(digest):
            raise ValueError(f"{path}:{lineno}: invalid 64-hex sha256 `{digest}`")
        seen_ids.add(tc_id)
        specs.append(ToolchainSpec(toolchain_id=tc_id, url=url, sha256=digest))
    if not specs:
        raise ValueError(f"{path}: manifest contains no compatibility toolchains")
    return specs


def strip_lean_comments(source: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if depth == 0:
            if source.startswith("/-", i):
                depth = 1
                i += 2
            elif source.startswith("--", i):
                nl = source.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
            else:
                out.append(source[i])
                i += 1
        else:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def parse_imports(source: str) -> list[str]:
    """Return all imported Lean module names in source order."""
    imports: list[str] = []
    for line in strip_lean_comments(source).splitlines():
        m = IMPORT_LINE_RE.match(line)
        if m:
            imports.append(m.group(1))
    return imports


def discover_modules(repo_root: Path) -> dict[str, Path]:
    """Discover all `Trusted.*` and `Anneal.*` Lean modules."""
    modules: dict[str, Path] = {}
    roots = (
        repo_root / "trusted/lean",
        repo_root / "theory",
    )
    for root in roots:
        if not root.is_dir():
            continue
        for lean_file in sorted(root.rglob("*.lean")):
            rel = lean_file.relative_to(root)
            parts = rel.with_suffix("").parts
            if not parts or parts[0] not in ("Trusted", "Anneal"):
                continue
            mod = ".".join(parts)
            if mod in modules:
                raise ValueError(f"duplicate Lean module `{mod}`: {modules[mod]} and {lean_file}")
            modules[mod] = lean_file
    return modules


def build_dependency_graph(
    modules: dict[str, Path],
) -> tuple[dict[str, list[str]], list[str]]:
    """Build local module dependency adjacency lists and a topological order."""
    deps: dict[str, list[str]] = {}
    for mod, path in sorted(modules.items()):
        raw_imports = parse_imports(path.read_text(encoding="utf-8"))
        local_deps = sorted({imp for imp in raw_imports if imp in modules})
        deps[mod] = local_deps

    # Kahn's algorithm for deterministic topological order + cycle detection.
    in_deg = {mod: len(d) for mod, d in deps.items()}
    rdeps: dict[str, list[str]] = {mod: [] for mod in modules}
    for mod, dlist in deps.items():
        for d in dlist:
            rdeps[d].append(mod)

    ready = sorted(mod for mod, deg in in_deg.items() if deg == 0)
    order: list[str] = []
    while ready:
        cur = ready.pop(0)
        order.append(cur)
        for nxt in rdeps[cur]:
            in_deg[nxt] -= 1
            if in_deg[nxt] == 0:
                ready.append(nxt)
                ready.sort()
    if len(order) != len(modules):
        remaining = sorted(set(modules) - set(order))
        raise ValueError(f"cyclic Lean module imports detected: {remaining[:10]}")
    return deps, order


def compute_build_keys(
    lean_version: str,
    modules: dict[str, Path],
    deps: dict[str, list[str]],
    order: list[str],
    compile_flags: tuple[str, ...] = CANONICAL_COMPILE_FLAGS,
) -> dict[str, str]:
    """Compute transitive content-addressed build keys for every module."""
    flags_blob = "\0".join(compile_flags).encode("utf-8")
    keys: dict[str, str] = {}
    for mod in order:
        h = hashlib.sha256()
        h.update(lean_version.encode("utf-8"))
        h.update(b"\0")
        h.update(flags_blob)
        h.update(b"\0")
        h.update(mod.encode("utf-8"))
        h.update(b"\0")
        h.update(modules[mod].read_bytes())
        for d in deps[mod]:
            h.update(b"\0dep:")
            h.update(d.encode("utf-8"))
            h.update(b"=")
            h.update(keys[d].encode("ascii"))
        keys[mod] = h.hexdigest()
    return keys


def _validate_tar_members(names: list[str]) -> None:
    """Reject archive paths containing traversal or absolute roots."""
    for name in names:
        p = PurePosixPath(name)
        if p.is_absolute() or ".." in p.parts:
            raise ValueError(f"unsafe archive member path: {name!r}")


def _extract_archive_safe(archive_path: Path, dest_dir: Path) -> Path:
    """Safely extract `.tar.zst` or `.tar.gz` and return the toolchain root."""
    if archive_path.name.endswith(".tar.zst"):
        list_cmd = ["tar", "--zstd", "-tf", str(archive_path)]
        listing = subprocess.check_output(list_cmd, text=True)
        _validate_tar_members(listing.splitlines())
        subprocess.run(
            ["tar", "--zstd", "-xf", str(archive_path), "-C", str(dest_dir)],
            check=True,
        )
    else:
        with tarfile.open(archive_path, "r:gz") as tf:
            _validate_tar_members(tf.getnames())
            tf.extractall(dest_dir, filter="data")

    # Reject any extracted symlink escaping dest_dir.
    dest_resolved = dest_dir.resolve()
    for root, dirs, files in os.walk(dest_resolved):
        for entry in list(dirs) + list(files):
            p = Path(root) / entry
            if p.is_symlink():
                target = p.resolve()
                if not target.is_relative_to(dest_resolved):
                    raise ValueError(f"extracted symlink escapes root: {p} -> {target}")

    lean_bins = list(dest_resolved.glob("*/bin/lean"))
    if (dest_resolved / "bin/lean").is_file():
        return dest_resolved
    if len(lean_bins) == 1:
        return lean_bins[0].parent.parent
    raise RuntimeError(f"could not locate single bin/lean inside extracted archive {archive_path}")


def ensure_toolchain(spec: ToolchainSpec, cache_dir: Path) -> Path:
    """Resolve or download + SHA-256-verify the pinned Lean toolchain binary."""
    tc_dir = cache_dir / "toolchains" / spec.sha256[:16]
    lean_bin = tc_dir / "bin/lean"
    if lean_bin.is_file():
        return lean_bin

    (cache_dir / "toolchains").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lean-compat-dl-", dir=cache_dir / "toolchains") as td:
        tmp = Path(td)
        archive_name = spec.url.rsplit("/", 1)[-1]
        archive_path = tmp / archive_name
        print(f"Downloading {spec.toolchain_id} from {spec.url} ...", flush=True)
        hasher = hashlib.sha256()
        with urllib.request.urlopen(spec.url, timeout=180) as resp, archive_path.open("wb") as out:
            while True:
                chunk = resp.read(1024 * 1024)
                if not chunk:
                    break
                hasher.update(chunk)
                out.write(chunk)
        actual = hasher.hexdigest()
        if actual != spec.sha256:
            raise RuntimeError(
                f"SHA-256 mismatch for {spec.toolchain_id}: expected {spec.sha256}, got {actual}"
            )
        extract_dir = tmp / "extract"
        extract_dir.mkdir()
        extracted_root = _extract_archive_safe(archive_path, extract_dir)
        if tc_dir.exists():
            shutil.rmtree(tc_dir)
        shutil.move(str(extracted_root), str(tc_dir))
    if not lean_bin.is_file():
        raise RuntimeError(f"missing {lean_bin} after extracting {spec.toolchain_id}")
    return lean_bin


def _olean_path(olean_dir: Path, mod: str) -> Path:
    return olean_dir.joinpath(*mod.split(".")).with_suffix(".olean")


def _compile_one_lean(
    lean_bin: Path,
    src: Path,
    src_root: Path,
    out_olean: Path,
    olean_dir: Path,
    extra_env: dict[str, str],
) -> tuple[float, str]:
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.update(extra_env)
    env["LEAN_PATH"] = str(olean_dir)
    t0 = time.monotonic()
    res = subprocess.run(
        [
            str(lean_bin),
            *CANONICAL_COMPILE_FLAGS,
            "--root",
            str(src_root),
            "-o",
            str(out_olean),
            str(src),
        ],
        cwd=src_root,
        env=env,
        text=True,
        capture_output=True,
    )
    elapsed = time.monotonic() - t0
    combined = (res.stdout + "\n" + res.stderr).strip()
    has_sorry_diag = (
        "declaration uses 'sorry'" in combined or "declaration uses `sorry`" in combined
    )
    if res.returncode != 0 or has_sorry_diag:
        for suffix in ("", ".server", ".private"):
            cand = Path(f"{out_olean}{suffix}")
            if cand.exists():
                cand.unlink()
        if res.returncode != 0:
            raise RuntimeError(f"Lean compile failed for {src} (rc={res.returncode}):\n{combined}")
        raise RuntimeError(f"Lean compile reported sorry for {src}:\n{combined}")
    return elapsed, (res.stdout + res.stderr).strip()


def compile_dag_cached(
    lean_bin: Path,
    lean_version: str,
    repo_root: Path,
    olean_dir: Path,
    jobs: int,
) -> tuple[list[Path], int, int]:
    """Compile `trusted/lean/` + `theory/` with content-addressed caching."""
    modules = discover_modules(repo_root)
    deps, order = build_dependency_graph(modules)
    keys = compute_build_keys(lean_version, modules, deps, order)

    olean_dir.mkdir(parents=True, exist_ok=True)
    manifest_path = olean_dir / "compat-manifest.json"
    cached_keys: dict[str, str] = {}
    if manifest_path.is_file():
        try:
            cached_keys = json.loads(manifest_path.read_text(encoding="utf-8"))
        except Exception:
            cached_keys = {}

    # Prune stale `.olean*` entries for removed modules; retain audit keys.
    valid_keys = set(modules) | set(AUDIT_FILES)
    stale_mods = [m for m in list(cached_keys) if m not in valid_keys]
    for m in stale_mods:
        p = _olean_path(olean_dir, m)
        for suffix in ("", ".server", ".private"):
            cand = Path(f"{p}{suffix}")
            if cand.exists():
                cand.unlink()
        cached_keys.pop(m, None)

    rdeps: dict[str, list[str]] = {m: [] for m in modules}
    remaining_deps = {m: len(d) for m, d in deps.items()}
    for m, dlist in deps.items():
        for d in dlist:
            rdeps[d].append(m)

    rebuilt = 0
    hits = 0
    done: set[str] = set()
    ready = sorted(m for m, deg in remaining_deps.items() if deg == 0)
    in_flight: dict[Future[tuple[float, str]], str] = {}

    def _is_hit(mod: str) -> bool:
        return cached_keys.get(mod) == keys[mod] and _olean_path(olean_dir, mod).is_file()

    def _save_manifest() -> None:
        tmp_manifest = olean_dir / "compat-manifest.json.tmp"
        tmp_manifest.write_text(
            json.dumps(cached_keys, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        tmp_manifest.replace(manifest_path)

    def _src_root_for(mod: str) -> Path:
        return repo_root / ("trusted/lean" if mod.startswith("Trusted.") or mod == "Trusted" else "theory")

    try:
        with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
            while len(done) < len(modules):
                # Drain all immediately ready cache hits first.
                progressed = True
                while progressed:
                    progressed = False
                    still_ready: list[str] = []
                    for mod in ready:
                        if _is_hit(mod):
                            hits += 1
                            done.add(mod)
                            progressed = True
                            for nxt in rdeps[mod]:
                                remaining_deps[nxt] -= 1
                                if remaining_deps[nxt] == 0:
                                    still_ready.append(nxt)
                        else:
                            still_ready.append(mod)
                    ready = sorted(still_ready)

                while ready and len(in_flight) < max(1, jobs):
                    mod = ready.pop(0)
                    if _is_hit(mod):
                        hits += 1
                        done.add(mod)
                        for nxt in rdeps[mod]:
                            remaining_deps[nxt] -= 1
                            if remaining_deps[nxt] == 0:
                                ready.append(nxt)
                                ready.sort()
                        continue
                    # Invalidate prior cache key before overwriting `.olean*`
                    # so sibling in-flight compiles cannot leave a stale key on
                    # failure.
                    cached_keys.pop(mod, None)
                    fut = pool.submit(
                        _compile_one_lean,
                        lean_bin,
                        modules[mod],
                        _src_root_for(mod),
                        _olean_path(olean_dir, mod),
                        olean_dir,
                        {},
                    )
                    in_flight[fut] = mod

                if not in_flight:
                    if len(done) < len(modules):
                        raise RuntimeError("DAG scheduler stalled with unfinished modules")
                    break

                completed, _ = wait(in_flight, return_when=FIRST_COMPLETED)
                for fut in completed:
                    mod = in_flight.pop(fut)
                    elapsed, warn = fut.result()
                    rebuilt += 1
                    cached_keys[mod] = keys[mod]
                    done.add(mod)
                    if warn:
                        print(f"[warn] {mod}: {warn}", flush=True)
                    if rebuilt % 25 == 0 or rebuilt == 1:
                        print(
                            f"  compiled {len(done)}/{len(modules)} "
                            f"(rebuilt={rebuilt}, cached={hits}, last={mod} {elapsed:.1f}s)",
                            flush=True,
                        )
                    for nxt in rdeps[mod]:
                        remaining_deps[nxt] -= 1
                        if remaining_deps[nxt] == 0:
                            ready.append(nxt)
                            ready.sort()

        # Compile standalone audit scripts (TrustedBoundary, SpecPreflight).
        audit_dir = olean_dir / "_audit"
        audit_dir.mkdir(parents=True, exist_ok=True)
        for rel in AUDIT_FILES:
            src = repo_root / rel
            if not src.is_file():
                raise RuntimeError(f"missing expected audit file: {src}")
            flags_blob = "\0".join(CANONICAL_COMPILE_FLAGS).encode("utf-8")
            audit_key = hashlib.sha256(
                lean_version.encode("utf-8")
                + b"\0"
                + flags_blob
                + b"\0"
                + rel.encode("utf-8")
                + b"\0"
                + src.read_bytes()
            ).hexdigest()
            out_olean = audit_dir / (src.stem + ".olean")
            if cached_keys.get(rel) == audit_key and out_olean.is_file():
                hits += 1
            else:
                cached_keys.pop(rel, None)
                elapsed, warn = _compile_one_lean(lean_bin, src, src.parent, out_olean, olean_dir, {})
                rebuilt += 1
                cached_keys[rel] = audit_key
                if warn:
                    print(f"[warn] {rel}: {warn}", flush=True)
                print(f"  compiled {rel} ({elapsed:.1f}s)", flush=True)
    finally:
        _save_manifest()

    oleans = [_olean_path(olean_dir, mod) for mod in order]
    return oleans, rebuilt, hits


def check_olean_hygiene(lean_bin: Path, olean_dir: Path, oleans: list[Path]) -> None:
    """Verify 0 sorryAx, 0 Trusted ._unsafe_rec, and 0 unexpected unsafe decls."""
    with tempfile.TemporaryDirectory(prefix="lean-compat-hygiene-") as td:
        script = Path(td) / "CheckHygiene.lean"
        script.write_text(OLEAN_HYGIENE_LEAN, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(olean_dir)
        res = subprocess.run(
            [str(lean_bin), "--run", str(script), *[str(p) for p in oleans]],
            env=env,
            text=True,
            capture_output=True,
        )
        if res.stdout:
            print(res.stdout.strip(), flush=True)
        if res.stderr:
            print(res.stderr.strip(), file=sys.stderr, flush=True)
        if res.returncode != 0:
            detail = (res.stderr or res.stdout or "").strip()
            raise RuntimeError(f"compat olean hygiene check failed (rc={res.returncode}): {detail}")


def run_e2e_canary(
    repo_root: Path,
    lean_bin: Path,
    cargo_anneal: Path,
    capture_bin: Path,
    rustc_sysroot: Path,
    cache_dir: Path,
) -> None:
    """Run one real end-to-end `cargo-anneal verify --allow-unpinned-lean` canary."""
    fix = repo_root / "tests/cargo-anneal/tests/fixtures/profile_v2_overflow"
    with tempfile.TemporaryDirectory(prefix="lean-compat-e2e-") as td:
        t = Path(td)
        src = t / "src"
        src.mkdir()
        shutil.copy(fix / "lib.rs", src / "lib.rs")
        lean_dir = t / "lean"
        lean_dir.mkdir()
        shutil.copy(fix / "StepLemmas.lean", lean_dir / "StepLemmas.lean")
        shutil.copy(fix / "GuardedSpec.lean", lean_dir / "Spec.lean")
        shutil.copy(fix / "GuardedProof.lean", lean_dir / "Proof.lean")
        req = {
            "schema_version": 1,
            "compilation": {
                "source_root": str(src),
                "crate_root": "lib.rs",
                "crate_name": "overflow_fixture",
                "edition": "2021",
                "target": "x86_64-unknown-linux-gnu",
                "overflow_checks": True,
                "source_files": ["lib.rs"],
            },
            "scope": {"kind": "selected_unit", "roots": ["guarded_add_u8"]},
            "proof": {
                "source_root": str(lean_dir),
                "specification": "Spec.specs",
                "theorem": "Proof.verify",
                "sources": [
                    {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                    {"module": "StepLemmas", "path": "StepLemmas.lean", "role": "proof"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"},
                ],
            },
        }
        req_path = t / "req.json"
        req_path.write_text(json.dumps(req, indent=2), encoding="utf-8")
        xdg = cache_dir / "e2e-xdg"
        xdg.mkdir(parents=True, exist_ok=True)
        env = os.environ.copy()
        env["XDG_CACHE_HOME"] = str(xdg)
        res = subprocess.run(
            [
                str(cargo_anneal),
                "verify",
                "--format",
                "json",
                "--allow-unpinned-lean",
                "--capture",
                str(capture_bin),
                "--lean",
                str(lean_bin),
                "--sysroot",
                str(rustc_sysroot),
                "--request",
                str(req_path),
                "--artifacts",
                str(t / "artifacts"),
            ],
            cwd=repo_root,
            env=env,
            text=True,
            capture_output=True,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"E2E canary failed (rc={res.returncode}):\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
            )
        receipt = json.loads(res.stdout)
        status = receipt.get("status")
        audit = receipt.get("audit", {})
        if status not in ("selected_unit_verified", "tainted_selected_unit_verified") or audit.get("exactType") is not True:
            raise RuntimeError(
                f"E2E canary unexpected receipt: status={status!r}, "
                f"exactType={audit.get('exactType')!r}, auditMode={audit.get('auditMode')!r}"
            )
        print(
            f"e2e_canary_ok: status={status} auditMode={audit.get('auditMode')} "
            f"expectedConeDeclarations={audit.get('expectedConeDeclarations')}",
            flush=True,
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--lean", type=Path, default=None, help="Explicit lean binary override")
    parser.add_argument("--jobs", type=int, default=max(1, min(os.cpu_count() or 2, 4)))
    parser.add_argument(
        "--fetch-only",
        action="store_true",
        help="Download and verify pinned toolchains without compiling",
    )
    parser.add_argument("--e2e-canary", action="store_true")
    parser.add_argument("--cargo-anneal", type=Path, default=None)
    parser.add_argument("--capture", type=Path, default=None)
    parser.add_argument("--sysroot", type=Path, default=None)
    args = parser.parse_args(argv)

    specs = parse_toolchain_manifest(args.manifest)
    targets: list[tuple[str, Path, str]] = []
    if args.lean is not None:
        targets.append(("explicit", args.lean, "explicit"))
    else:
        for spec in specs:
            lean_bin = ensure_toolchain(spec, args.cache_dir)
            targets.append((spec.toolchain_id, lean_bin, spec.sha256[:16]))

    if args.fetch_only:
        for tc_id, lean_bin, _ in targets:
            ver = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
            print(f"=== Ready compat toolchain {tc_id}: {ver} ===", flush=True)
        return 0

    for tc_id, lean_bin, tc_key in targets:
        t0 = time.monotonic()
        ver = subprocess.check_output([str(lean_bin), "--version"], text=True).strip()
        print(f"=== Checking compat toolchain {tc_id}: {ver} ===", flush=True)
        olean_dir = args.cache_dir / "oleans" / tc_key
        oleans, rebuilt, hits = compile_dag_cached(
            lean_bin=lean_bin,
            lean_version=ver,
            repo_root=REPO_ROOT,
            olean_dir=olean_dir,
            jobs=args.jobs,
        )
        check_olean_hygiene(lean_bin, olean_dir, oleans)
        if args.e2e_canary:
            if not (args.cargo_anneal and args.capture and args.sysroot):
                raise ValueError("--e2e-canary requires --cargo-anneal, --capture, and --sysroot")
            run_e2e_canary(
                REPO_ROOT, lean_bin, args.cargo_anneal, args.capture, args.sysroot, args.cache_dir
            )
        print(
            f"=== PASS {tc_id}: modules={len(oleans)}+{len(AUDIT_FILES)} "
            f"rebuilt={rebuilt} cached={hits} wall={time.monotonic() - t0:.1f}s ===",
            flush=True,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
