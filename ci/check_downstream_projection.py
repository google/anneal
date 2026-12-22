#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Check standalone downstream packaging readiness for Anneal source trees.

Validates:
1. `trusted/root-manifest.sha256` matches non-symlink regular files and digests,
   with zero symlinks under `trusted/`, `theory/`, or build configs.
2. `Cargo.toml` excludes the incubator directory and has zero Cargo `path` deps
   (direct, target, workspace, patch, replace, or transitive) escaping the root
   or entering the incubator.
3. Stripping the incubator preserves invariants and optionally passes isolated
   offline `--no-default-features` `cargo check`.
"""

from __future__ import annotations

import argparse
import glob
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from typing import Any

INCUBATOR_DIR = "experimental"
DEP_TABLES = ("dependencies", "dev-dependencies", "dev_dependencies",
              "build-dependencies", "build_dependencies")
TARGET_SECS = ("bin", "example", "test", "bench")
SKIP_TOP = frozenset({
    ".cargo", ".git", ".lake", "rust-toolchain", "rust-toolchain.toml",
    "target", INCUBATOR_DIR,
})
PB_SUFFIXES = frozenset({"olean", "olean.server", "olean.private"})
PB_TOP_KEYS = frozenset({"schema_version", "entries"})
PB_ENTRY_KEYS = frozenset({
    "kind", "module", "lean_sha256", "sysroot_manifest_sha256",
    "source_sha256", "is_module", "flags", "imports", "parts",
})
PB_IMP_KEYS = frozenset({
    "module", "is_exported", "import_all", "is_meta",
    "part_sha256s", "transitive_sha256",
})
PB_PART_KEYS = frozenset({"suffix", "path", "sha256"})
OLEAN_V2_MAGIC = b"olean\x02"
MANIFEST_RE = re.compile(r"^([0-9a-f]{64}) ([ *])(.+)$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def _clean_rel_path(rel_str: str) -> PurePosixPath | None:
    if (
        not rel_str or "\x00" in rel_str or "\\" in rel_str
        or "\r" in rel_str or "\n" in rel_str
        or rel_str.startswith("/") or rel_str.endswith("/")
    ):
        return None
    segs = rel_str.split("/")
    if any(not s or s in (".", "..") or ":" in s for s in segs):
        return None
    p = PurePosixPath(rel_str)
    if p.is_absolute() or p.parts != tuple(segs):
        return None
    return p


def _walk_no_symlinks(
    root: Path, rel_parts: tuple[str, ...], label: str, findings: list[str]
) -> Path | None:
    cur = root
    for part in rel_parts:
        cur = cur / part
        if cur.is_symlink():
            findings.append(
                f"{label} traverses symlink: {cur.relative_to(root).as_posix()}"
            )
            return None
    try:
        if cur.exists() and not cur.resolve().is_relative_to(root.resolve()):
            findings.append(f"{label} resolves outside root")
            return None
    except OSError as exc:
        findings.append(f"{label} resolve failed: {exc}")
        return None
    return cur


def _verify_sha256_file(
    root: Path, rel: PurePosixPath, expected: str, label: str,
    *, magic: bytes | None = None,
) -> str | None:
    findings: list[str] = []
    target = _walk_no_symlinks(root, rel.parts, label, findings)
    if target is None:
        return findings[0]
    if target.is_symlink() or not target.is_file():
        return f"{label} missing or symlinked: {rel.as_posix()}"
    try:
        h = hashlib.sha256()
        head = b""
        with target.open("rb") as f:
            while chunk := f.read(1024 * 1024):
                if magic is not None and len(head) < len(magic):
                    head += chunk[: len(magic) - len(head)]
                h.update(chunk)
        actual = h.hexdigest()
    except OSError as exc:
        return f"cannot read {label} {rel.as_posix()}: {exc}"
    if actual != expected:
        return (
            f"{label} SHA-256 mismatch {rel.as_posix()}: "
            f"{actual} != {expected}"
        )
    if magic is not None and not head.startswith(magic):
        return f"{label} invalid olean v2 header: {rel.as_posix()}"
    return None


def _check_tree_no_symlinks(
    tree: Path, root: Path, label: str, findings: list[str]
) -> None:
    if tree.is_symlink():
        findings.append(f"symlink forbidden at root: {label}")
        return
    if not tree.exists():
        return
    try:
        for cur, dirs, files in os.walk(tree, followlinks=False):
            for name in sorted(dirs) + sorted(files):
                p = Path(cur) / name
                if p.is_symlink():
                    rel = p.relative_to(root).as_posix()
                    findings.append(f"symlink forbidden in {label}: {rel}")
    except OSError as exc:
        findings.append(f"failed walking {label}: {exc}")


def check_root_manifest(repo_root: Path) -> list[str]:
    """Validate `trusted/root-manifest.sha256` and symlink hygiene."""
    if (repo_root / "trusted").is_symlink():
        return ["symlink forbidden at root: trusted"]
    manifest = repo_root / "trusted" / "root-manifest.sha256"
    if manifest.is_symlink() or not manifest.is_file():
        return ["missing regular manifest file: trusted/root-manifest.sha256"]

    findings: list[str] = []
    for name in ("trusted", "theory", ".config"):
        _check_tree_no_symlinks(repo_root / name, repo_root, name, findings)
    for top in ("Cargo.toml", "Cargo.lock", ".cargo", "rust-toolchain",
                "rust-toolchain.toml"):
        if (repo_root / top).is_symlink():
            findings.append(f"symlink forbidden at root: {top}")

    try:
        # Match Rust `cargo_boundary.rs`: decode raw bytes with no newline
        # translation, split on `\n` only, and reject any `\r`.
        lines = manifest.read_bytes().decode("utf-8").split("\n")
    except (OSError, UnicodeDecodeError) as exc:
        return [*findings, f"cannot read root-manifest: {exc}"]

    seen: set[str] = set()
    valid = 0
    for idx, raw in enumerate(lines, start=1):
        if raw == "":
            continue
        if "\r" in raw:
            findings.append(f"malformed root-manifest line {idx}: {raw!r}")
            continue
        if raw.startswith("#"):
            continue
        m = MANIFEST_RE.fullmatch(raw)
        if m is None:
            findings.append(f"malformed root-manifest line {idx}: {raw}")
            continue
        expected, rel_str = m.group(1), m.group(3)
        rel = _clean_rel_path(rel_str)
        if rel is None or rel.as_posix() in seen:
            findings.append(f"unsafe or duplicate manifest path: {rel_str}")
            continue
        seen.add(rel.as_posix())
        err = _verify_sha256_file(repo_root, rel, expected, "manifest target")
        if err:
            findings.append(err)
            if "SHA-256 mismatch" not in err:
                continue
        valid += 1
    if valid == 0:
        findings.append("root-manifest contains zero checksum entries")
    return findings


def _check_contained_dir(
    root_abs: Path, cand: Path, label: str, raw: str, findings: list[str]
) -> Path | None:
    if not cand.is_relative_to(root_abs):
        findings.append(f"{label} escapes root: {raw}")
        return None
    rel = cand.relative_to(root_abs)
    if rel.parts[:1] == (INCUBATOR_DIR,):
        findings.append(f"{label} enters incubator: {raw}")
        return None
    return _walk_no_symlinks(root_abs, rel.parts, label, findings)


def _check_manifest_path_spec(
    root_abs: Path, base_dir: Path, label: str, raw: str, findings: list[str]
) -> Path | None:
    """Resolve a Cargo manifest `path` without collapsing intermediate symlinks."""
    if not raw or "\x00" in raw or "\\" in raw or ":" in raw or raw.startswith("/"):
        findings.append(f"{label} must use a clean relative POSIX path: {raw!r}")
        return None
    cur = Path(os.path.normpath(base_dir))
    for part in PurePosixPath(raw).parts:
        if part in ("", "."):
            continue
        if part == "..":
            cur = cur.parent
            if not cur.is_relative_to(root_abs):
                findings.append(f"{label} escapes root: {raw}")
                return None
            continue
        cur = cur / part
        if cur.is_symlink():
            try:
                disp = cur.relative_to(root_abs).as_posix()
            except ValueError:
                disp = raw
            findings.append(f"{label} traverses symlink: {disp}")
            return None
    return _check_contained_dir(
        root_abs, Path(os.path.normpath(cur)), label, raw, findings
    )


def _iter_manifest_path_specs(
    manifest: dict[str, Any], pkg_dir: Path, root_abs: Path, *, is_root: bool
) -> list[tuple[str, Path, str, bool]]:
    specs: list[tuple[str, Path, str, bool]] = []

    def collect(prefix: str, tbl: Any, base: Path) -> None:
        if isinstance(tbl, dict):
            for name, spec in tbl.items():
                if isinstance(spec, dict) and "path" in spec:
                    specs.append((f"{prefix}.{name}", base,
                                  str(spec["path"]), True))

    for k in DEP_TABLES:
        collect(k, manifest.get(k), pkg_dir)
    if isinstance(manifest.get("target"), dict):
        for cfg_name, cfg_tbl in manifest["target"].items():
            if isinstance(cfg_tbl, dict):
                for k in DEP_TABLES:
                    collect(f"target.{cfg_name}.{k}", cfg_tbl.get(k), pkg_dir)
    if is_root and isinstance(manifest.get("workspace"), dict):
        collect("workspace.dependencies",
                manifest["workspace"].get("dependencies"), root_abs)
    if isinstance(manifest.get("patch"), dict):
        for reg_name, reg_tbl in manifest["patch"].items():
            collect(f"patch.{reg_name}", reg_tbl, pkg_dir)
    collect("replace", manifest.get("replace"), pkg_dir)
    pkg, lib = manifest.get("package"), manifest.get("lib")
    if isinstance(pkg, dict) and isinstance(pkg.get("build"), str):
        specs.append(("package.build", pkg_dir, pkg["build"], False))
    if isinstance(lib, dict) and isinstance(lib.get("path"), str):
        specs.append(("lib.path", pkg_dir, lib["path"], False))
    for sec in TARGET_SECS:
        if isinstance(arr := manifest.get(sec), list):
            for i, it in enumerate(arr):
                if isinstance(it, dict) and isinstance(it.get("path"), str):
                    specs.append((f"{sec}[{i}].path", pkg_dir,
                                  it["path"], False))
    return specs


def _expand_members(
    root_abs: Path, members: list[Any], excludes: list[str], findings: list[str]
) -> list[tuple[Path, str]]:
    out, seen = [], set()
    for raw in members:
        if (
            not isinstance(raw, str) or not raw or raw.startswith("/")
            or "\\" in raw or ".." in PurePosixPath(raw).parts
        ):
            findings.append(f"invalid or escaping workspace member: {raw!r}")
            continue
        is_glob = glob.has_magic(raw)
        cands = (
            [p for p in sorted(root_abs.glob(raw)) if p.is_dir()]
            if is_glob else [Path(os.path.normpath(root_abs / raw))]
        )
        if is_glob and not cands:
            findings.append(f"workspace member glob matched zero dirs: {raw}")
            continue
        for cand in cands:
            c_norm = Path(os.path.normpath(cand))
            if not c_norm.is_relative_to(root_abs):
                findings.append(f"workspace member escapes root: {raw}")
                continue
            rel = c_norm.relative_to(root_abs).as_posix()
            if is_glob and any(
                rel == ex or rel.startswith(f"{ex}/")
                for e in excludes
                if (ex := e.strip().rstrip("/"))
            ):
                continue
            safe = _check_contained_dir(
                root_abs, c_norm, "workspace member", raw, findings,
            )
            if safe is not None and safe not in seen:
                seen.add(safe)
                out.append((safe, rel))
    return out


def _load_toml(
    path: Path, label: str, findings: list[str]
) -> dict[str, Any] | None:
    try:
        return tomllib.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        findings.append(f"cannot parse {label}: {exc}")
        return None


def check_workspace_projection(repo_root: Path) -> list[str]:
    """Validate `Cargo.toml` exclusion and non-escaping `path` deps."""
    findings: list[str] = []
    try:
        root_abs = repo_root.resolve()
    except OSError as exc:
        return [f"cannot resolve repository root {repo_root}: {exc}"]
    root_toml = root_abs / "Cargo.toml"
    if root_toml.is_symlink() or not root_toml.is_file():
        return ["missing regular Cargo.toml"]
    if (cfg := _load_toml(root_toml, "root Cargo.toml", findings)) is None:
        return findings
    ws = cfg.get("workspace")
    if not isinstance(ws, dict):
        return ["Cargo.toml missing [workspace] table"]
    raw_ex = ws.get("exclude") or []
    excludes = [str(e) for e in raw_ex] if isinstance(raw_ex, list) else []
    if INCUBATOR_DIR not in excludes:
        findings.append(f"workspace.exclude missing {INCUBATOR_DIR!r}")

    raw_m = ws.get("members") or []
    member_dirs: list[tuple[Path, str]] = []
    if not isinstance(raw_m, list) or not raw_m:
        findings.append("Cargo.toml workspace.members is empty")
    else:
        member_dirs = _expand_members(root_abs, raw_m, excludes, findings)

    queue: list[tuple[Path, str, bool]] = [(root_abs, "<workspace>", True)]
    for m_dir, rel in member_dirs:
        mt = m_dir / "Cargo.toml"
        if mt.is_symlink() or not mt.is_file():
            findings.append(f"missing member Cargo.toml: {rel}/Cargo.toml")
        else:
            queue.append((m_dir, rel, False))

    visited: set[Path] = set()
    while queue:
        pkg_dir, label, is_root = queue.pop(0)
        toml_p = pkg_dir / "Cargo.toml"
        if toml_p in visited:
            continue
        visited.add(toml_p)
        m_cfg = cfg if is_root else _load_toml(
            toml_p, f"{label}/Cargo.toml", findings
        )
        if m_cfg is None:
            continue
        for dep_lbl, base_dir, raw_path, is_dep in _iter_manifest_path_specs(
            m_cfg, pkg_dir, root_abs, is_root=is_root
        ):
            safe = _check_manifest_path_spec(
                root_abs, base_dir, f"{label} {dep_lbl}", raw_path, findings
            )
            if safe is None or not is_dep:
                continue
            dep_toml = safe / "Cargo.toml"
            if dep_toml.is_symlink():
                findings.append(f"{label} {dep_lbl} Cargo.toml is a symlink")
            elif dep_toml.is_file() and dep_toml not in visited:
                rel_d = safe.relative_to(root_abs).as_posix()
                queue.append((safe, rel_d, False))
    return findings


def _is_hex64(v: Any) -> bool:
    return isinstance(v, str) and HEX64_RE.fullmatch(v) is not None


def _validate_pb_import(mod: str, imp: Any) -> str | None:
    if not isinstance(imp, dict) or set(imp) != PB_IMP_KEYS:
        return f"prebuilt import for {mod} invalid schema keys"
    flags = ("is_exported", "import_all", "is_meta")
    if (
        not isinstance(imp["module"], str) or not imp["module"]
        or any(type(imp[k]) is not bool for k in flags)
    ):
        return f"prebuilt import for {mod} invalid bool or module"
    ps = imp["part_sha256s"]
    if not isinstance(ps, list) or not all(_is_hex64(s) for s in ps) or not (
        _is_hex64(imp["transitive_sha256"])
    ):
        return f"prebuilt import for {mod} invalid sha256"
    return None


def _validate_pb_part(pb_dir: Path, mod: str, part: Any) -> str | None:
    if not isinstance(part, dict) or set(part) != PB_PART_KEYS:
        return f"prebuilt part for {mod} invalid schema"
    suf, rel_s, sha = part["suffix"], part["path"], part["sha256"]
    if suf not in PB_SUFFIXES or not _is_hex64(sha):
        return f"prebuilt part for {mod} invalid suffix or sha256"
    if not isinstance(rel_s, str) or (rel := _clean_rel_path(rel_s)) is None:
        return f"prebuilt part for {mod} unsafe path: {rel_s!r}"
    return _verify_sha256_file(pb_dir, rel, sha, f"prebuilt {mod}",
                               magic=OLEAN_V2_MAGIC)


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate key {k!r}")
        out[k] = v
    return out


def check_split_prebuilt_layout(
    prebuilt_dir: Path, *, repo_root: Path | None = None
) -> list[str]:
    """Validate structural manifest, digests, v2 magic, and symlink layout.

    Runtime host permissions, sticky-parent ownership, and broad temp-root
    checks remain enforced by `olean_cache.rs` at verification time.
    """
    if prebuilt_dir.is_symlink() or not prebuilt_dir.is_dir():
        return [f"prebuilt dir must be a non-symlink directory: {prebuilt_dir}"]
    if repo_root is not None:
        rs = (Path(os.path.abspath(repo_root)), repo_root.resolve())
        ps = (Path(os.path.abspath(prebuilt_dir)), prebuilt_dir.resolve())
        if any(pp.is_relative_to(rp) or rp.is_relative_to(pp)
               for rp in rs for pp in ps):
            return [f"prebuilt dir overlaps checkout: {prebuilt_dir}"]
    findings: list[str] = []
    _check_tree_no_symlinks(prebuilt_dir, prebuilt_dir, "prebuilt", findings)
    if findings:
        return findings
    manifest = prebuilt_dir / "manifest.json"
    if manifest.is_symlink() or not manifest.is_file():
        return [f"prebuilt manifest is missing or symlinked: {manifest}"]
    try:
        parsed = json.loads(
            manifest.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_keys,
        )
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        return [f"invalid prebuilt manifest JSON: {exc}"]
    if (
        not isinstance(parsed, dict) or set(parsed) != PB_TOP_KEYS
        or parsed["schema_version"] != 2
        or not isinstance(entries := parsed["entries"], list) or not entries
    ):
        return ["prebuilt manifest needs schema_version 2 and non-empty list"]
    seen_entries: set[tuple[str, str]] = set()
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict) or set(entry) != PB_ENTRY_KEYS:
            return [f"prebuilt manifest entry[{idx}] invalid keys"]
        kind, mod = entry["kind"], entry["module"]
        if (
            kind not in ("inspector", "module")
            or not isinstance(mod, str) or not mod
            or type(entry["is_module"]) is not bool
            or not isinstance(entry["flags"], list)
            or not all(isinstance(f, str) for f in entry["flags"])
            or not isinstance(entry["imports"], list)
            or not isinstance(parts := entry["parts"], list)
            or any(not _is_hex64(entry[k]) for k in (
                "lean_sha256", "sysroot_manifest_sha256", "source_sha256"))
        ):
            return [f"prebuilt manifest entry[{idx}] invalid key-input fields"]
        if (kind, mod) in seen_entries:
            return [f"prebuilt manifest duplicate entry for {kind} `{mod}`"]
        seen_entries.add((kind, mod))
        for imp in entry["imports"]:
            if err := _validate_pb_import(mod, imp):
                return [err]
        seen_suffixes: set[str] = set()
        for part in parts:
            if err := _validate_pb_part(prebuilt_dir, mod, part):
                return [err]
            suf = part["suffix"]
            if suf in seen_suffixes:
                return [f"prebuilt part for {mod} duplicate suffix: {suf}"]
            seen_suffixes.add(suf)
        if "olean" not in seen_suffixes:
            return [f"prebuilt manifest entry {mod} missing primary olean part"]
    return []


def project_without_incubator(src_root: Path, dst_root: Path) -> None:
    """Copy tracked `src_root` omitting incubator and build outputs."""
    dst_root.mkdir(parents=True, exist_ok=True)
    if (src_root / ".git").exists():
        ls = subprocess.run(["git", "-C", str(src_root), "ls-files", "-z"],
                            capture_output=True)
        if ls.returncode == 0:
            for raw in ls.stdout.decode("utf-8").split("\0"):
                if not raw:
                    continue
                p = PurePosixPath(raw)
                if p.parts[0] in SKIP_TOP:
                    continue
                s, d = src_root / p, dst_root / p
                d.parent.mkdir(parents=True, exist_ok=True)
                if s.is_symlink() or s.is_file():
                    shutil.copy2(s, d, follow_symlinks=False)
            return
    for child in sorted(src_root.iterdir()):
        if child.name in SKIP_TOP:
            continue
        dst = dst_root / child.name
        if child.is_dir() and not child.is_symlink():
            shutil.copytree(
                child, dst, symlinks=True,
                ignore=shutil.ignore_patterns(".git", "target", ".lake"),
            )
        else:
            shutil.copy2(child, dst, follow_symlinks=False)


def _check_ambient_cargo_overrides(projected: Path, ch: Path) -> list[str]:
    """Fail closed if ancestors of `projected` hold Cargo/rustup overrides."""
    findings: list[str] = []
    ch_norm = Path(os.path.normpath(ch))
    roots = list(dict.fromkeys(
        anc for base in (Path(os.path.abspath(projected)), projected.resolve())
        for anc in (base, *base.parents)
    ))
    for anc in roots:
        dc = anc / ".cargo"
        if Path(os.path.normpath(dc)) != ch_norm:
            if dc.is_symlink():
                findings.append(f"symlinked ambient .cargo override: {dc}")
            for name in ("config", "config.toml"):
                if (cand := dc / name).exists() or cand.is_symlink():
                    findings.append(f"ambient Cargo config override: {cand}")
        for tc in ("rust-toolchain", "rust-toolchain.toml"):
            if (tc_p := anc / tc).exists() or tc_p.is_symlink():
                findings.append(f"ambient rust-toolchain override: {tc_p}")
    for name in ("config", "config.toml"):
        if (cand := ch_norm / name).exists() or cand.is_symlink():
            findings.append(f"ambient CARGO_HOME config: {cand}")
    return findings


def _run_cargo_check(
    projected: Path, td: Path, findings: list[str]
) -> dict[str, Any]:
    ch = Path(os.environ.get("CARGO_HOME") or str(Path.home() / ".cargo"))
    rh = os.environ.get("RUSTUP_HOME") or str(Path.home() / ".rustup")
    if overrides := _check_ambient_cargo_overrides(projected, ch):
        findings.extend(overrides)
        return {}
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": str(td / "empty_home"),
        "CARGO_HOME": str(ch),
        "RUSTUP_HOME": rh,
        "CARGO_TARGET_DIR": str(td / "target"),
    }
    (td / "empty_home").mkdir(parents=True, exist_ok=True)
    cmd = [
        "cargo", "check", "--locked", "--offline", "--no-default-features",
        "-p", "cargo-anneal", "-p", "anneal-audit",
    ]
    try:
        proc = subprocess.run(
            cmd, cwd=projected, env=env, capture_output=True, text=True,
            timeout=600,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        findings.append(f"projected cargo check error: {exc}")
        return {}
    if proc.returncode != 0:
        findings.append(f"projected cargo check failed: rc={proc.returncode}")
    return {"no_default_features_check": {
        "rc": proc.returncode, "stderr_tail": proc.stderr.strip()[-600:],
    }}


def run_check(
    repo_root: Path, *, verify_no_default_features: bool = False
) -> dict[str, Any]:
    """Run all standalone projection checks and return structured report."""
    findings = (check_root_manifest(repo_root)
                + check_workspace_projection(repo_root))
    base_seen, cargo_checks = set(findings), {}
    with tempfile.TemporaryDirectory(prefix="anneal-downstream-") as td_s:
        td, projected = Path(td_s), Path(td_s) / "projected"
        try:
            project_without_incubator(repo_root, projected)
        except (OSError, shutil.Error) as exc:
            findings.append(f"projection copy failed: {exc}")
        else:
            if (projected / INCUBATOR_DIR).exists():
                findings.append(f"projected tree has {INCUBATOR_DIR}")
            proj = (check_root_manifest(projected)
                    + check_workspace_projection(projected))
            findings.extend([f"projected: {m}" for m in proj
                             if m not in base_seen])
        if verify_no_default_features and not findings:
            cargo_checks = _run_cargo_check(projected, td, findings)
    return {
        "schema": "anneal-downstream-projection/v1", "ok": not findings,
        "finding_count": len(findings), "findings": findings,
        "cargo_checks": cargo_checks,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path,
                    default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--prebuilt-dir", type=Path, default=None)
    ap.add_argument("--verify-no-default-features", action="store_true")
    ap.add_argument("--json", action="store_true")
    opts = ap.parse_args(argv)
    rep = run_check(opts.repo_root.resolve(),
                    verify_no_default_features=opts.verify_no_default_features)
    if opts.prebuilt_dir is not None:
        rep["findings"].extend(
            check_split_prebuilt_layout(
                opts.prebuilt_dir, repo_root=opts.repo_root.resolve()
            )
        )
        rep["finding_count"] = len(rep["findings"])
        rep["ok"] = rep["finding_count"] == 0
    if opts.json:
        print(json.dumps(rep, indent=2))
    elif rep["ok"]:
        print("downstream-projection: OK")
    else:
        for item in rep["findings"]:
            print(f"downstream-projection ERROR: {item}", file=sys.stderr)
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
