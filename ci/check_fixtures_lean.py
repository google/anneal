#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Standalone parallel Lean proof checker for cargo-anneal fixtures.

Discovers downstream proof fixtures under
`tests/cargo-anneal/tests/fixtures/**/Proof.lean` (plus named companion proofs
such as `GuardedProof.lean`, `WrappingProof.lean`, `DropProof.lean`, and
`ExecutionProof.lean`), validates `--prebuilt-dir` fail-closed or invokes
`ci/prebuild_bundled_oleans.py`, stages each fixture's `Captured.lean` (+ shard
modules when sharded), `Spec.lean`, `Expected.lean`, helper modules, and proof
module, and elaborates every fixture's Lean module DAG in parallel across
`--jobs N` under pinned Lean flags:

  `-j1 -t0 -DwarningAsError=true -DElab.async=false -Ddebug.skipKernelTC=false`

Note: this tool checks Lean elaboration of fixture DAGs only and does not run
`anneal-audit` completeness or axiom checks (`cargo-anneal verify` or
`anneal-audit` performs full boundary auditing). Exits `0` when all executed
fixtures compile cleanly, `1` on any fixture elaboration or capture failure
(including missing external sources under `--strict-external`), and `2` on
invalid arguments, invalid `--prebuilt-dir`, or missing toolchain prerequisites.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any

# `python3 -I` omits the script's directory from `sys.path`.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_ci_lib import (  # noqa: E402
    default_anneal_root,
    discover_tools,
    load_strict_json_object,
    reject_duplicate_json_keys,
    sha256_bytes,
    sha256_file,
)
from check_taxonomy_lockstep import (  # noqa: E402
    LEAN_BLOCK_RE,
    LEAN_TOK_RE,
    _strip_comments_and_strings,
)
from prebuild_bundled_oleans import (  # noqa: E402
    CACHE_FORMAT_VERSION,
    CANONICAL_COMPILE_FLAGS,
    OLEAN_PARTS,
    SHA256_HEX_RE,
    _ENTRY_KEYS,
    _IMPORT_EDGE_KEYS,
    _MANIFEST_KEYS,
    _PART_KEYS,
    _is_safe_rel_path,
    _open_nofollow_dir_fd,
    _open_nofollow_file_under,
    _read_nofollow_bytes_under,
    _stage_verified_part,
    canonical_compile_flags_for,
    collect_sysroot_artifacts,
    compute_sysroot_manifest,
    compute_transitive_module_sha256,
    load_inspector_sources,
    load_theory_module_sources,
    load_trusted_module_sources,
    parse_and_verify_library_lock,
    parse_trusted_boundary_imports,
    prebuild,
    source_starts_with_module_keyword,
)

_CACHE_WRITE_LOCK = threading.Lock()
CAPTURE_META_FILENAME = "capture_meta.json"
SCHEMA = "anneal-fixtures-lean/v1"
FIXTURES_REL = Path("tests/cargo-anneal/tests/fixtures")
DEFAULT_LEAN_MEMORY_MB = 2048
SHARD_MIN_BODIES = 20
SHARD_MAX_BODIES = 20
SHARD_MAX_AST_NODES = 2500

LEAN_COMPILE_FLAGS: tuple[str, ...] = (
    "-j1",
    "-t0",
    "-DwarningAsError=true",
    "-DElab.async=false",
    "-Ddebug.skipKernelTC=false",
)

EXPECTED_LICENSE_HEADER = (
    "-- Copyright 2026 The Fuchsia Authors\n"
    "--\n"
    "-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, "
    "Version 2.0\n"
    "-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, "
    "or the MIT\n"
    "-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, "
    "at your option.\n"
    "-- This file may not be copied, modified, or distributed except "
    "according to\n"
    "-- those terms.\n\n"
)

IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
    re.MULTILINE,
)

ZEROCOPY_SOURCE_FILES: tuple[str, ...] = (
    "anneal_hints.rs",
    "byte_slice.rs",
    "byteorder.rs",
    "deprecated.rs",
    "error.rs",
    "impls.rs",
    "layout.rs",
    "lib.rs",
    "macros.rs",
    "pointer/inner.rs",
    "pointer/invariant.rs",
    "pointer/mod.rs",
    "pointer/ptr.rs",
    "pointer/transmute.rs",
    "ref.rs",
    "split_at.rs",
    "util/macro_util.rs",
    "util/macros.rs",
    "util/mod.rs",
    "wrappers.rs",
)


@dataclass(frozen=True)
class FixtureSpec:
    fixture_id: str
    proof_rel: str
    spec_rel: str
    spec_module: str
    spec_decl: str
    proof_module: str
    helper_rels: tuple[str, ...]
    crate_name: str
    crate_root: str
    source_files: tuple[str, ...]
    edition: str
    panic: str
    overflow_checks: bool
    scope_kind: str  # "crate" | "selected_unit"
    roots: tuple[str, ...] = ()
    instantiations: tuple[dict[str, Any], ...] = ()
    cfg: tuple[str, ...] = ()
    env: tuple[tuple[str, str], ...] = ()
    source_kind: str = "local"  # "local" | "zerocopy" | "starnix"
    spec_modules: tuple[str, ...] = ()


# Explicit compilation metadata overrides for fixtures that differ from
# `edition = "2021"`, `panic = "unwind"`, `scope = "crate"`, `lib.rs`.
_FIXTURE_OVERRIDES: dict[str, dict[str, Any]] = {
    "mir_wp_stability_api/v1_sysroot": {"crate_name": "v1_sysroot_demo"},
    "mir_wp_stability_api/v2_calls": {
        "crate_name": "v2_calls_demo",
        "panic": "abort",
    },
    "mir_wp_stability_api/v2_values": {"crate_name": "v2_values_demo"},
    "profile_v2_alloc": {"crate_name": "alloc_demo", "panic": "abort"},
    "profile_v2_arrays": {
        "crate_name": "profile_v2_arrays",
        "scope_kind": "selected_unit",
        "roots": (
            "pack_le_rev",
            "repeat_unsize_len",
            "tag_eq",
            "matches_pattern",
        ),
    },
    "profile_v2_box_clone": {"crate_name": "box_clone_demo"},
    "profile_v2_callne_shard": {"crate_name": "profile_v2_callne_shard"},
    "profile_v2_core_contracts": {
        "crate_name": "profile_v2_core_contracts",
        "edition": "2024",
    },
    "profile_v2_drop_glue": {
        "crate_name": "drop_glue_demo",
        "panic": "abort",
    },
    "profile_v2_eq_ordering": {
        "crate_name": "default_eq_ordering_demo",
        "panic": "abort",
    },
    "profile_v2_fieldless_enum": {
        "crate_name": "fieldless_enum_demo",
        "panic": "abort",
    },
    "profile_v2_heap_struct": {
        "crate_name": "heap_struct_demo",
        "panic": "abort",
    },
    "profile_v2_memory_id": {
        "crate_name": "memory_id_demo",
        "panic": "abort",
        "scope_kind": "selected_unit",
        "roots": ("MemoryId::id",),
    },
    "profile_v2_moved_enum_discr": {
        "crate_name": "moved_enum_discr_demo",
        "panic": "abort",
    },
    "profile_v2_overflow/GuardedProof": {
        "spec_name": "GuardedSpec.lean",
        "helper_names": ("StepLemmas.lean",),
        "crate_name": "overflow_demo",
        "panic": "abort",
        "overflow_checks": True,
        "scope_kind": "selected_unit",
        "roots": ("guarded_add_u8",),
    },
    "profile_v2_overflow/WrappingProof": {
        "spec_name": "WrappingSpec.lean",
        "helper_names": ("StepLemmas.lean",),
        "crate_name": "overflow_demo",
        "panic": "abort",
        "overflow_checks": False,
        "scope_kind": "selected_unit",
        "roots": ("buggy_add_u8", "zero_pair"),
    },
    "profile_v2_panic_abort": {
        "crate_name": "panic_abort_demo",
        "panic": "abort",
    },
    "profile_v2_payload_enum": {
        "crate_name": "payload_enum_demo",
        "panic": "abort",
    },
    "profile_v2_raw_ptr": {"crate_name": "raw_ptr_demo"},
    "profile_v2_rec_struct_aggregate": {
        "crate_name": "rec_struct_demo",
        "panic": "abort",
    },
    "profile_v2_ref_eq": {"crate_name": "ref_eq_demo"},
    "profile_v2_rodata_zst": {"crate_name": "rodata_zst_demo"},
    "profile_v2_slice_struct_copy": {
        "crate_name": "slice_struct_copy_demo",
        "panic": "abort",
    },
    "profile_v2_structs_index_drop": {"crate_name": "profile_v2_structs"},
    "profile_v2_structs_index_drop/DropProof": {
        "spec_name": "DropSpec.lean",
        "crate_root": "drop.rs",
        "source_files": ("drop.rs",),
        "crate_name": "profile_v2_drop",
        "panic": "abort",
        "scope_kind": "selected_unit",
        "instantiations": ({"path": "first", "args": ["u8"]},),
    },
    "profile_v2_sysroot_arith": {
        "crate_name": "sysroot_arith_demo",
        "panic": "abort",
    },
    "profile_v2_try": {"crate_name": "try_demo", "panic": "abort"},
    "profile_v2_unit_aggregate": {
        "crate_name": "unit_agg_demo",
        "panic": "abort",
    },
    "profile_v2_vec_enum": {"crate_name": "vec_enum_demo", "panic": "abort"},
    "profile_v2_zerocopy": {
        "crate_name": "zerocopy",
        "source_kind": "zerocopy",
        "source_files": ZEROCOPY_SOURCE_FILES,
        "cfg": ("no_zerocopy_allocator_api_1_100_0",),
        "env": (("CARGO_PKG_VERSION", "0.8.64"),),
        "scope_kind": "selected_unit",
        "roots": (
            "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        ),
    },
}


@dataclass
class FixtureResult:
    fixture_id: str
    proof_rel: str
    status: str  # "PASS" | "FAIL" | "SKIP"
    elapsed_sec: float
    capture_cached: bool
    capture_sec: float
    lean_sec: float
    compiled_modules: list[str]
    message: str = ""

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


def _starnix_fixture_spec(
    repo_root: Path,
    proof_path: Path,
) -> FixtureSpec:
    fix_root = repo_root / FIXTURES_REL
    starnix_dir = fix_root / "starnix"
    req = json.loads((starnix_dir / "request.json").read_text(encoding="utf-8"))
    comp = req["compilation"]
    scope = req["scope"]
    all_proof_lean = sorted(p for p in proof_path.parent.glob("*.lean"))
    is_exec = proof_path.name == "ExecutionProof.lean"
    proof_module = proof_path.stem
    if is_exec:
        spec_name = "ExecutionSpec.lean"
        spec_module = "ExecutionSpec"
        spec_decl = "ExecutionSpec.specs"
        excluded = {
            "ExecutionProof.lean",
            "ExecutionSpec.lean",
            "Proof.lean",
            "Spec.lean",
            "ProductionClaims.lean",
            "ProductionEndpoints.lean",
        }
        fid = "starnix/proof/ExecutionProof"
    elif proof_path.name == "Proof.lean":
        spec_name = "Spec.lean"
        spec_module = "Spec"
        spec_decl = "Spec.specs"
        excluded = {
            "ExecutionProof.lean",
            "ExecutionSpec.lean",
            "Proof.lean",
            "Spec.lean",
        }
        fid = "starnix/proof"
    else:
        spec_name = "Spec.lean"
        spec_module = "Spec"
        spec_decl = "Spec.specs"
        excluded = {
            proof_path.name,
            "ExecutionProof.lean",
            "ExecutionSpec.lean",
            "Proof.lean",
            "Spec.lean",
        }
        fid = f"starnix/proof/{proof_path.stem}"
    helpers = tuple(
        p.relative_to(fix_root).as_posix()
        for p in all_proof_lean
        if p.name not in excluded
    )
    proof_cfg = req.get("proof") or {}
    raw_spec_mods = [
        str(s["module"])
        for s in (proof_cfg.get("sources") or [])
        if isinstance(s, dict)
        and s.get("role") == "specification"
        and isinstance(s.get("module"), str)
    ]
    if is_exec and "ExecutionSpec" not in raw_spec_mods:
        raw_spec_mods.append("ExecutionSpec")
    if spec_module not in raw_spec_mods:
        raw_spec_mods.append(spec_module)
    return FixtureSpec(
        fixture_id=fid,
        proof_rel=proof_path.relative_to(fix_root).as_posix(),
        spec_rel=proof_path.with_name(spec_name).relative_to(fix_root).as_posix(),
        spec_module=spec_module,
        spec_decl=spec_decl,
        proof_module=proof_module,
        helper_rels=helpers,
        crate_name=str(comp["crate_name"]),
        crate_root=str(comp["crate_root"]),
        source_files=tuple(comp["source_files"]),
        edition=str(comp["edition"]),
        panic=str(comp.get("panic") or "unwind"),
        overflow_checks=bool(comp.get("overflow_checks", False)),
        scope_kind=str(scope["kind"]),
        roots=tuple(scope.get("roots") or ()),
        instantiations=tuple(scope.get("instantiations") or ()),
        cfg=tuple(comp.get("cfg") or ()),
        env=tuple((str(k), str(v)) for k, v in (comp.get("env") or {}).items()),
        source_kind="starnix",
        spec_modules=tuple(raw_spec_mods),
    )


def discover_fixtures(
    repo_root: Path,
    *,
    proof_glob: str = "**/*Proof.lean",
    filters: tuple[str, ...] = (),
) -> list[FixtureSpec]:
    """Discover downstream fixtures and pair each proof with capture config."""
    fix_root = repo_root / FIXTURES_REL
    if not fix_root.is_dir():
        raise FileNotFoundError(f"fixtures directory missing: {fix_root}")

    candidates = sorted(
        p for p in fix_root.rglob("*.lean")
        if fnmatch.fnmatch(p.relative_to(fix_root).as_posix(), proof_glob)
        or fnmatch.fnmatch(p.name, proof_glob)
    )
    specs: list[FixtureSpec] = []
    for proof_path in candidates:
        rel = proof_path.relative_to(fix_root).as_posix()
        if rel.startswith("starnix/proof/"):
            spec = _starnix_fixture_spec(repo_root, proof_path)
        else:
            parent_rel = proof_path.parent.relative_to(fix_root).as_posix()
            if proof_path.name == "Proof.lean":
                fid = parent_rel
            else:
                fid = f"{parent_rel}/{proof_path.stem}"
            ov = _FIXTURE_OVERRIDES.get(fid, {})
            spec_name = str(ov.get("spec_name") or "Spec.lean")
            spec_path = proof_path.with_name(spec_name)
            if not spec_path.is_file():
                raise RuntimeError(
                    f"fixture `{fid}` missing spec file {spec_path}"
                )
            helper_names = tuple(ov.get("helper_names") or ())
            helper_rels = tuple(
                proof_path.with_name(hn).relative_to(fix_root).as_posix()
                for hn in helper_names
            )
            default_crate = re.sub(
                r"[^A-Za-z0-9_]", "_", parent_rel
            ).strip("_")
            spec = FixtureSpec(
                fixture_id=fid,
                proof_rel=rel,
                spec_rel=spec_path.relative_to(fix_root).as_posix(),
                spec_module="Spec",
                spec_decl="Spec.specs",
                proof_module="Proof",
                helper_rels=helper_rels,
                crate_name=str(ov.get("crate_name") or default_crate),
                crate_root=str(ov.get("crate_root") or "lib.rs"),
                source_files=tuple(ov.get("source_files") or ("lib.rs",)),
                edition=str(ov.get("edition") or "2021"),
                panic=str(ov.get("panic") or "unwind"),
                overflow_checks=bool(ov.get("overflow_checks", False)),
                scope_kind=str(ov.get("scope_kind") or "crate"),
                roots=tuple(ov.get("roots") or ()),
                instantiations=tuple(ov.get("instantiations") or ()),
                cfg=tuple(ov.get("cfg") or ()),
                env=tuple(ov.get("env") or ()),
                source_kind=str(ov.get("source_kind") or "local"),
                spec_modules=("Spec",),
            )

        if filters and not any(
            flt in spec.fixture_id or fnmatch.fnmatch(spec.fixture_id, flt)
            for flt in filters
        ):
            continue
        specs.append(spec)
    return specs


def _resolve_zerocopy_src(
    repo_root: Path,
    explicit: Path | None,
) -> Path | None:
    if explicit is not None:
        src = (
            explicit / "src"
            if (explicit / "src" / "lib.rs").is_file()
            else explicit
        )
        if (src / "lib.rs").is_file() and (src / "byte_slice.rs").is_file():
            return src.resolve()
        raise RuntimeError(
            f"invalid --zerocopy-root {explicit}: expected lib.rs and "
            "byte_slice.rs"
        )
    cands: list[Path] = []
    env_zc = os.environ.get("ANNEAL_ZEROCOPY_ROOT", "").strip()
    if env_zc:
        cands.append(Path(env_zc))
    cands.extend([
        Path("/opt/zerocopy-dogfood/zerocopy"),
        repo_root.parent / "zerocopy",
    ])
    for cand in cands:
        src = cand / "src" if (cand / "src" / "lib.rs").is_file() else cand
        if (src / "lib.rs").is_file() and (src / "byte_slice.rs").is_file():
            return src.resolve()
    return None


def _is_valid_starnix_src(
    cand: Path,
    expected_hashes: dict[str, str],
) -> bool:
    if not cand.is_dir():
        return False
    return all(
        (cand / name).is_file()
        and sha256_file(cand / name) == expected_sha
        for name, expected_sha in expected_hashes.items()
    )


def _resolve_starnix_src(
    repo_root: Path,
    explicit: Path | None,
) -> Path | None:
    pin_path = repo_root / FIXTURES_REL / "starnix" / "source.json"
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    expected_hashes: dict[str, str] = pin["files"]
    if explicit is not None:
        if _is_valid_starnix_src(explicit, expected_hashes):
            return explicit.resolve()
        raise RuntimeError(
            f"invalid --starnix-source-dir {explicit}: missing pinned files "
            "or SHA-256 mismatch against starnix/source.json"
        )
    cands: list[Path] = []
    env_st = os.environ.get("ANNEAL_STARNIX_SOURCE_DIR", "").strip()
    if env_st:
        cands.append(Path(env_st))
    cands.append(Path("/opt/starnix-ebpf-src"))
    for cand in cands:
        if _is_valid_starnix_src(cand, expected_hashes):
            return cand.resolve()
    return None


def render_expected_lean(
    *,
    profile_version: int,
    scope_kind: str,
    spec_module: str,
    spec_decl: str,
    captured_bytes: bytes,
    spec_bytes: bytes,
) -> str:
    """Render `Expected.lean` matching `cargo-anneal::verify`."""
    if profile_version == 2:
        root_name = "CrateTheoremV2" if scope_kind == "crate" else "UnitTheoremV2"
        crate_ctor_ty = "CrateV2"
    else:
        root_name = "CrateTheorem" if scope_kind == "crate" else "UnitTheorem"
        crate_ctor_ty = "Crate"

    expected_is_module = (
        source_starts_with_module_keyword(captured_bytes)
        and source_starts_with_module_keyword(spec_bytes)
    )
    claim = (
        f"_root_.Trusted.MirSemantics.{root_name} "
        f"(_root_.Trusted.MirSemantics.{crate_ctor_ty}.mk "
        f"_root_.Captured.program _root_.{spec_decl})"
    )
    if expected_is_module:
        return (
            f"{EXPECTED_LICENSE_HEADER}"
            "module\nprelude\n"
            "public import Trusted.MirSemantics\n"
            "public import Captured\n"
            f"public import {spec_module}\n\n"
            "@[expose] public section\n\n"
            "namespace Expected\n"
            f"def claim : Prop := {claim}\n"
            "end Expected\n\nend\n"
        )
    return (
        f"{EXPECTED_LICENSE_HEADER}"
        "prelude\n"
        "import Trusted.MirSemantics\n"
        "import Captured\n"
        f"import {spec_module}\n\n"
        "namespace Expected\n"
        f"def claim : Prop := {claim}\n"
        "end Expected\n"
    )


def _cache_entry_tool_matches(
    cached_dir: Path,
    *,
    capture_sha: str | None,
    sysroot_id: str | None,
) -> bool:
    """Validate capture cache metadata and tool identity when supplied."""
    if cached_dir.is_symlink() or not cached_dir.is_dir():
        return False
    meta_bytes = _read_nofollow_bytes_under(cached_dir, CAPTURE_META_FILENAME)
    if meta_bytes is None:
        return False
    try:
        meta = json.loads(
            meta_bytes.decode("utf-8"),
            object_pairs_hook=reject_duplicate_json_keys,
        )
    except (UnicodeDecodeError, ValueError):
        return False
    if (
        not isinstance(meta, dict)
        or meta.get("schema") != "anneal-capture-cache/v1"
    ):
        return False
    if capture_sha is not None and meta.get("capture_sha256") != capture_sha:
        return False
    if sysroot_id is not None and meta.get("sysroot") != sysroot_id:
        return False
    return True


def _copy_capture_tree_nofollow(src_dir: Path, dst_dir: Path) -> None:
    """Copy a cached capture directory strictly without following symlinks."""
    if src_dir.is_symlink() or not src_dir.is_dir():
        raise RuntimeError(f"capture cache entry must not be a symlink: {src_dir}")
    root_fd = _open_nofollow_dir_fd(src_dir, (), create=False)
    if root_fd is None:
        raise RuntimeError(
            f"capture cache entry symlink or unreadable: {src_dir}"
        )
    os.close(root_fd)
    dst_dir.mkdir(parents=True, exist_ok=True)
    for dirpath, dirnames, filenames in os.walk(src_dir, followlinks=False):
        dp = Path(dirpath)
        for name in sorted(dirnames):
            child = dp / name
            if child.is_symlink():
                raise RuntimeError(
                    f"symlink forbidden in capture cache: {child}"
                )
        for name in sorted(filenames):
            child = dp / name
            if child.is_symlink() or not child.is_file():
                raise RuntimeError(
                    f"symlink or non-regular file in capture cache: {child}"
                )
            rel = child.relative_to(src_dir).as_posix()
            fd = _open_nofollow_file_under(src_dir, rel)
            if fd is None:
                raise RuntimeError(
                    f"failed opening capture cache file safely: {child}"
                )
            try:
                with os.fdopen(fd, "rb") as src_fh:
                    target = dst_dir / rel
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("wb") as dst_fh:
                        shutil.copyfileobj(src_fh, dst_fh)
            except OSError as exc:
                raise RuntimeError(
                    f"failed copying capture cache file {child}: {exc}"
                ) from exc


def _default_capture_target() -> str:
    """Return host-appropriate rustc target triple for MIR capture."""
    arch = platform.machine().lower()
    if arch in ("arm64", "aarch64"):
        return "aarch64-unknown-linux-gnu"
    return "x86_64-unknown-linux-gnu"


def _lean_version_matches(lean_ver: str, pinned_tag: str) -> bool:
    """Return True iff `lean --version` matches the exact pinned version."""
    first_line = lean_ver.splitlines()[0] if lean_ver else ""
    return bool(
        re.search(
            rf"^Lean\s*\(\s*version\s+{re.escape(pinned_tag)}(?:[,\s)]|$)",
            first_line,
        )
    )


def _validate_and_stage_prebuilt_dir(
    prebuilt_dir: Path,
    stage_dir: Path,
    *,
    anneal_root: Path,
    lean_bin: Path,
    lean_prefix: Path,
    jobs: int,
) -> Path:
    """Verify `--prebuilt-dir` fail-closed and stage verified `.olean`s."""
    pb_abs = Path(os.path.abspath(prebuilt_dir))
    if prebuilt_dir.is_symlink() or pb_abs.is_symlink() or not pb_abs.is_dir():
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: must be a regular "
            "non-symlink directory"
        )
    pb_fd = _open_nofollow_dir_fd(pb_abs, (), create=False)
    if pb_fd is None:
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: symlink or unreadable "
            "directory"
        )
    os.close(pb_fd)
    lib_fd = _open_nofollow_dir_fd(pb_abs, ("lib",), create=False)
    if lib_fd is None:
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: missing or symlinked lib/"
        )
    os.close(lib_fd)

    manifest_bytes = _read_nofollow_bytes_under(pb_abs, "manifest.json")
    if manifest_bytes is None:
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: missing, symlinked, or "
            "oversized manifest.json"
        )
    try:
        manifest = json.loads(
            manifest_bytes.decode("utf-8"),
            object_pairs_hook=reject_duplicate_json_keys,
        )
    except (UnicodeDecodeError, ValueError) as exc:
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: invalid manifest.json: "
            f"{exc}"
        ) from exc
    if (
        not isinstance(manifest, dict)
        or set(manifest.keys()) != _MANIFEST_KEYS
        or type(manifest.get("schema_version")) is not int
        or manifest["schema_version"] != CACHE_FORMAT_VERSION
        or not isinstance(manifest.get("entries"), list)
    ):
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: unsupported manifest "
            "schema"
        )

    lean_sha256 = sha256_file(lean_bin)
    foundation_lock = load_strict_json_object(
        anneal_root / "trusted/lean/foundation-lock.json",
        "foundation-lock.json",
    )
    parse_and_verify_library_lock(
        anneal_root / "trusted/audit/library-lock.json",
        lean_prefix,
        jobs,
    )
    foundation_graph: dict[str, list[dict[str, Any]]] = dict(
        foundation_lock["graph"]
    )
    foundation_mods = set(foundation_lock["modules"].keys())
    sysroot_manifest_sha256, path_shas = compute_sysroot_manifest(
        lean_prefix / "lib/lean", jobs
    )
    _, foundation_part_shas = collect_sysroot_artifacts(
        lean_prefix / "lib/lean", foundation_mods, path_shas
    )

    bundled_sources: dict[str, Path] = {}
    bundled_sources.update(load_trusted_module_sources(anneal_root))
    bundled_sources.update(load_theory_module_sources(anneal_root))
    inspector_sources = load_inspector_sources(anneal_root)

    expected_inspectors = set(inspector_sources.keys())
    expected_modules = set(bundled_sources.keys())
    seen_inspectors: set[str] = set()
    seen_modules: set[str] = set()
    expected_lib_rels: set[str] = set()
    module_part_shas: dict[str, list[str]] = {}
    module_entries: dict[str, dict[str, Any]] = {}
    inspector_part_shas: dict[str, list[str]] = {}
    inspector_entries: dict[str, dict[str, Any]] = {}

    for entry in manifest["entries"]:
        if not isinstance(entry, dict) or set(entry.keys()) != _ENTRY_KEYS:
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: malformed entry"
            )
        kind = entry.get("kind")
        mod = entry.get("module")
        if not isinstance(mod, str) or not mod:
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: invalid module name"
            )
        flags = entry.get("flags")
        if (
            entry.get("lean_sha256") != lean_sha256
            or entry.get("sysroot_manifest_sha256") != sysroot_manifest_sha256
            or type(entry.get("is_module")) is not bool
            or not isinstance(flags, list)
            or not all(isinstance(f, str) for f in flags)
            or flags != canonical_compile_flags_for(kind, mod)
        ):
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: Lean/sysroot/flag "
                f"mismatch for {mod}"
            )
        parts = entry.get("parts")
        if not isinstance(parts, list) or not parts:
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: missing parts for {mod}"
            )

        if kind == "inspector":
            if mod not in expected_inspectors or mod in seen_inspectors:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: unexpected or "
                    f"duplicate inspector {mod}"
                )
            seen_inspectors.add(mod)
            src_bytes = inspector_sources[mod].read_bytes()
            imports = entry.get("imports")
            if (
                entry.get("source_sha256") != sha256_bytes(src_bytes)
                or entry.get("is_module")
                is not source_starts_with_module_keyword(src_bytes)
                or not isinstance(imports, list)
                or len(parts) != 1
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: inspector "
                    f"source digest mismatch for {mod}"
                )
            part = parts[0]
            expected_part_path = f"{mod.replace('.', '/')}.olean"
            if (
                not isinstance(part, dict)
                or set(part.keys()) != _PART_KEYS
                or part.get("suffix") != "olean"
                or part.get("path") != expected_part_path
                or not _is_safe_rel_path(expected_part_path)
                or not isinstance(part.get("sha256"), str)
                or not SHA256_HEX_RE.match(part["sha256"])
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: malformed "
                    f"inspector part for {mod}"
                )
            if not _stage_verified_part(
                pb_abs,
                part["path"],
                stage_dir,
                part["sha256"],
                require_olean_v2=True,
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: symlink, "
                    f"corrupt header, or SHA-256 mismatch for {part['path']}"
                )
            inspector_part_shas[mod] = [part["sha256"]]
            inspector_entries[mod] = entry
        elif kind == "module":
            if mod not in expected_modules or mod in seen_modules:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: unexpected or "
                    f"duplicate module {mod}"
                )
            seen_modules.add(mod)
            src_bytes = bundled_sources[mod].read_bytes()
            if (
                entry.get("source_sha256") != sha256_bytes(src_bytes)
                or entry.get("is_module")
                is not source_starts_with_module_keyword(src_bytes)
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: stale or "
                    f"mismatched source digest for {mod}"
                )
            rel_stem = f"lib/{mod.replace('.', '/')}"
            part_shas: list[str] = []
            last_rank = -1
            for idx, part in enumerate(parts):
                if not isinstance(part, dict) or set(part.keys()) != _PART_KEYS:
                    raise RuntimeError(
                        f"invalid --prebuilt-dir {prebuilt_dir}: malformed "
                        f"part for {mod}"
                    )
                suffix = part.get("suffix")
                rel_path = part.get("path")
                want_sha = part.get("sha256")
                if (
                    not isinstance(suffix, str)
                    or suffix not in OLEAN_PARTS
                    or not isinstance(rel_path, str)
                    or rel_path != f"{rel_stem}.{suffix}"
                    or not _is_safe_rel_path(rel_path)
                    or not isinstance(want_sha, str)
                    or not SHA256_HEX_RE.match(want_sha)
                ):
                    raise RuntimeError(
                        f"invalid --prebuilt-dir {prebuilt_dir}: invalid "
                        f"part metadata for {mod}"
                    )
                rank = OLEAN_PARTS.index(suffix)
                if (idx == 0 and rank != 0) or rank <= last_rank:
                    raise RuntimeError(
                        f"invalid --prebuilt-dir {prebuilt_dir}: invalid "
                        f"part ordering for {mod}"
                    )
                last_rank = rank
                if not _stage_verified_part(
                    pb_abs,
                    rel_path,
                    stage_dir,
                    want_sha,
                    require_olean_v2=(suffix == "olean"),
                ):
                    raise RuntimeError(
                        f"invalid --prebuilt-dir {prebuilt_dir}: symlink, "
                        f"corrupt header, or SHA-256 mismatch for {rel_path}"
                    )
                expected_lib_rels.add(rel_path)
                part_shas.append(want_sha)
            module_part_shas[mod] = part_shas
            module_entries[mod] = entry
        else:
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: unknown entry kind "
                f"{kind!r}"
            )

    if seen_inspectors != expected_inspectors or seen_modules != expected_modules:
        missing_mods = sorted(expected_modules - seen_modules)
        missing_ins = sorted(expected_inspectors - seen_inspectors)
        raise RuntimeError(
            f"invalid --prebuilt-dir {prebuilt_dir}: missing manifest "
            f"entries (modules={missing_mods}, inspectors={missing_ins})"
        )

    ins_graph: dict[str, list[dict[str, Any]]] = {}
    ins_trans_memo: dict[str, str] = {}
    for ins_mod, ins_src in inspector_sources.items():
        ins_entry = inspector_entries[ins_mod]
        expected_deps = (
            []
            if ins_mod == "SpecPreflight"
            else parse_trusted_boundary_imports(ins_src.read_bytes())
        )
        ins_imports = ins_entry["imports"]
        if len(ins_imports) != len(expected_deps):
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: inspector import "
                f"mismatch for {ins_mod}"
            )
        ins_edges: list[dict[str, Any]] = []
        for edge, dep in zip(ins_imports, expected_deps):
            if (
                not isinstance(edge, dict)
                or set(edge.keys()) != _IMPORT_EDGE_KEYS
                or edge.get("module") != dep
                or edge.get("is_exported") is not True
                or edge.get("import_all") is not False
                or edge.get("is_meta") is not False
                or dep not in inspector_part_shas
                or dep not in ins_graph
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: invalid inspector "
                    f"import edge for {ins_mod} -> {dep}"
                )
            part_shas_field = edge.get("part_sha256s")
            trans_sha = edge.get("transitive_sha256")
            if (
                not isinstance(part_shas_field, list)
                or not part_shas_field
                or not all(
                    isinstance(s, str) and SHA256_HEX_RE.match(s)
                    for s in part_shas_field
                )
                or not isinstance(trans_sha, str)
                or not SHA256_HEX_RE.match(trans_sha)
                or [s.lower() for s in part_shas_field]
                != [s.lower() for s in inspector_part_shas[dep]]
                or trans_sha.lower()
                != compute_transitive_module_sha256(
                    dep, inspector_part_shas, ins_graph, ins_trans_memo, set()
                )
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: inspector Merkle "
                    f"digest mismatch for {ins_mod} -> {dep}"
                )
            ins_edges.append(
                {
                    "module": dep,
                    "isExported": True,
                    "importAll": False,
                    "isMeta": False,
                }
            )
        ins_graph[ins_mod] = ins_edges

    cached_graph: dict[str, list[dict[str, Any]]] = dict(foundation_graph)
    all_part_shas: dict[str, list[str]] = dict(foundation_part_shas)
    all_part_shas.update(module_part_shas)
    for mod, entry in module_entries.items():
        imports = entry.get("imports")
        if not isinstance(imports, list):
            raise RuntimeError(
                f"invalid --prebuilt-dir {prebuilt_dir}: invalid imports for "
                f"{mod}"
            )
        graph_edges: list[dict[str, Any]] = []
        for edge in imports:
            if (
                not isinstance(edge, dict)
                or set(edge.keys()) != _IMPORT_EDGE_KEYS
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: malformed import "
                    f"edge for {mod}"
                )
            dep = edge.get("module")
            part_shas_field = edge.get("part_sha256s")
            trans_sha = edge.get("transitive_sha256")
            if (
                not isinstance(dep, str)
                or not dep
                or type(edge.get("is_exported")) is not bool
                or type(edge.get("import_all")) is not bool
                or type(edge.get("is_meta")) is not bool
                or not isinstance(part_shas_field, list)
                or not part_shas_field
                or not all(
                    isinstance(s, str) and SHA256_HEX_RE.match(s)
                    for s in part_shas_field
                )
                or not isinstance(trans_sha, str)
                or not SHA256_HEX_RE.match(trans_sha)
            ):
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: malformed import "
                    f"metadata for {mod} -> {dep}"
                )
            graph_edges.append({
                "module": dep,
                "isExported": edge["is_exported"],
                "importAll": edge["import_all"],
                "isMeta": edge["is_meta"],
            })
        cached_graph[mod] = graph_edges

    transitive_memo: dict[str, str] = {}
    for mod, entry in module_entries.items():
        for edge in entry["imports"]:
            dep = edge["module"]
            if dep not in all_part_shas or dep not in cached_graph:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: unresolved "
                    f"import {mod} -> {dep}"
                )
            if [s.lower() for s in edge["part_sha256s"]] != [
                s.lower() for s in all_part_shas[dep]
            ]:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: import part "
                    f"digest mismatch for {mod} -> {dep}"
                )
            expected_trans = compute_transitive_module_sha256(
                dep, all_part_shas, cached_graph, transitive_memo, set()
            )
            if edge["transitive_sha256"].lower() != expected_trans:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: transitive "
                    f"import digest mismatch for {mod} -> {dep}"
                )

    pb_lib = pb_abs / "lib"
    for dirpath, dirnames, filenames in os.walk(pb_lib, followlinks=False):
        dp = Path(dirpath)
        for name in sorted(dirnames):
            child = dp / name
            if child.is_symlink():
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: symlink "
                    f"directory forbidden in lib/: {child}"
                )
        for name in sorted(filenames):
            child = dp / name
            if child.is_symlink() or not child.is_file():
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: symlink or "
                    f"non-regular file forbidden in lib/: {child}"
                )
            rel = f"lib/{child.relative_to(pb_lib).as_posix()}"
            if rel not in expected_lib_rels:
                raise RuntimeError(
                    f"invalid --prebuilt-dir {prebuilt_dir}: unmanifested "
                    f"artifact in lib/: {rel}"
                )

    staged_lib = stage_dir / "lib"
    staged_lib.mkdir(parents=True, exist_ok=True)
    return staged_lib


def _stage_and_capture(
    *,
    spec: FixtureSpec,
    rust_src_dir: Path,
    work_dir: Path,
    capture_bin: Path | None,
    capture_sha: str | None,
    sysroot: Path | None,
    sysroot_id: str | None,
    capture_cache_dir: Path | None,
    no_capture: bool,
) -> tuple[Path, bool, float]:
    """Ensure `capture_out/{capture.json,Captured.lean,Captured/...}` exist."""
    rust_stage = work_dir / "rust"
    rust_stage.mkdir(parents=True, exist_ok=True)
    file_hashes: dict[str, str] = {}
    for rel in spec.source_files:
        src = rust_src_dir / rel
        if not src.is_file():
            raise RuntimeError(f"missing Rust source {src}")
        dst = rust_stage / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        data = src.read_bytes()
        dst.write_bytes(data)
        file_hashes[rel] = sha256_bytes(data)

    # Key purely on source inputs and capture flags so `--no-capture` hits
    # cached entries even when `--capture` / `--sysroot` are omitted; validate
    # tool identity separately via `capture_meta.json` when tools are present.
    key_payload = json.dumps(
        {
            "crate_name": spec.crate_name,
            "crate_root": spec.crate_root,
            "edition": spec.edition,
            "panic": spec.panic,
            "overflow_checks": spec.overflow_checks,
            "scope_kind": spec.scope_kind,
            "roots": spec.roots,
            "instantiations": spec.instantiations,
            "cfg": spec.cfg,
            "env": spec.env,
            "files": file_hashes,
            "shard": [SHARD_MIN_BODIES, SHARD_MAX_BODIES, SHARD_MAX_AST_NODES],
        },
        sort_keys=True,
    ).encode("utf-8")
    input_key = sha256_bytes(key_payload)

    cap_out = work_dir / "capture"
    cache_stale = False
    if capture_cache_dir is not None:
        if capture_cache_dir.is_symlink():
            raise RuntimeError(
                "--capture-cache-dir must not be a symlink: "
                f"{capture_cache_dir}"
            )
        cached_dir = capture_cache_dir / input_key
        with _CACHE_WRITE_LOCK:
            if cached_dir.is_symlink():
                raise RuntimeError(
                    "capture cache entry must not be a symlink: "
                    f"{cached_dir}"
                )
            has_artifacts = (
                not (cached_dir / "Captured.lean").is_symlink()
                and (cached_dir / "Captured.lean").is_file()
                and not (cached_dir / "capture.json").is_symlink()
                and (cached_dir / "capture.json").is_file()
            )
            if has_artifacts:
                if _cache_entry_tool_matches(
                    cached_dir,
                    capture_sha=capture_sha,
                    sysroot_id=sysroot_id,
                ):
                    _copy_capture_tree_nofollow(cached_dir, cap_out)
                    return cap_out, True, 0.0
                cache_stale = True

    if no_capture:
        if cache_stale:
            raise RuntimeError(
                "capture cache entry tool identity mismatch under --no-capture"
            )
        raise RuntimeError(
            "capture cache miss under --no-capture (no pre-captured Captured.lean)"
        )
    if capture_bin is None or sysroot is None:
        raise RuntimeError(
            "cannot run MIR capture: missing --capture / --sysroot"
        )

    cmd: list[str] = [
        str(capture_bin),
        "capture",
        "--source-root",
        str(rust_stage),
        "--crate-root",
        str(rust_stage / spec.crate_root),
        "--crate-name",
        spec.crate_name,
        "--crate-type",
        "lib",
        "--panic",
        spec.panic,
        "--edition",
        spec.edition,
        "--target",
        _default_capture_target(),
        "--sysroot",
        str(sysroot),
        "--out-dir",
        str(cap_out),
    ]
    if spec.scope_kind == "crate":
        cmd.extend(["--scope", "crate"])
    else:
        for r in spec.roots:
            cmd.extend(["--select", r])
        for inst in spec.instantiations:
            cmd.extend(["--instantiate", json.dumps(inst, sort_keys=True)])
    for c in spec.cfg:
        cmd.append(f"--cfg={c}")
    for k, v in spec.env:
        cmd.append(f"--env={k}={v}")
    for rel in spec.source_files:
        cmd.extend(["--source-file", str(rust_stage / rel)])
    if spec.overflow_checks:
        cmd.append("--overflow-checks")
    cmd.extend([
        "--allow-foreign-exports",
        "--shard-min-bodies",
        str(SHARD_MIN_BODIES),
        "--shard-max-bodies",
        str(SHARD_MAX_BODIES),
        "--shard-max-ast-nodes",
        str(SHARD_MAX_AST_NODES),
    ])

    env = {
        "PATH": "/usr/bin:/bin",
        "LD_LIBRARY_PATH": str(sysroot / "lib"),
    }
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(rust_stage),
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=300.0,
        check=False,
    )
    cap_sec = time.monotonic() - t0
    if proc.returncode != 0:
        detail = "\n".join(
            part.strip()
            for part in (proc.stdout, proc.stderr)
            if part and part.strip()
        )[:1000]
        raise RuntimeError(f"capture failed (rc={proc.returncode}): {detail}")

    if capture_cache_dir is not None:
        capture_cache_dir.mkdir(parents=True, exist_ok=True)
        cached_dir = capture_cache_dir / input_key
        tmp_dst = Path(
            tempfile.mkdtemp(
                prefix=f".tmp-{input_key}-",
                dir=str(capture_cache_dir),
            )
        )
        try:
            shutil.copytree(cap_out, tmp_dst, dirs_exist_ok=True)
            meta = {
                "schema": "anneal-capture-cache/v1",
                "capture_sha256": capture_sha,
                "sysroot": sysroot_id,
            }
            (tmp_dst / CAPTURE_META_FILENAME).write_text(
                json.dumps(meta, indent=2, sort_keys=True),
                encoding="utf-8",
            )
            with _CACHE_WRITE_LOCK:
                already_valid = (
                    (cached_dir / "Captured.lean").is_file()
                    and (cached_dir / "capture.json").is_file()
                    and _cache_entry_tool_matches(
                        cached_dir,
                        capture_sha=capture_sha,
                        sysroot_id=sysroot_id,
                    )
                )
                if not already_valid:
                    stale_tmp: Path | None = None
                    if cached_dir.exists():
                        stale_tmp = Path(
                            tempfile.mkdtemp(
                                prefix=f".stale-{input_key}-",
                                dir=str(capture_cache_dir),
                            )
                        )
                        stale_tmp.rmdir()
                        os.replace(cached_dir, stale_tmp)
                    try:
                        os.replace(tmp_dst, cached_dir)
                    finally:
                        if stale_tmp is not None and stale_tmp.exists():
                            shutil.rmtree(stale_tmp, ignore_errors=True)
        except OSError:
            pass
        finally:
            if tmp_dst.exists():
                shutil.rmtree(tmp_dst, ignore_errors=True)
    return cap_out, False, cap_sec


def _parse_local_imports(
    src_text: str,
    local_modules: set[str],
) -> list[str]:
    clean = _strip_comments_and_strings(
        src_text, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
    )
    deps: list[str] = []
    for m in IMPORT_LINE_RE.finditer(clean):
        mod = m.group(1)
        if mod in local_modules and mod not in deps:
            deps.append(mod)
    return deps


def _topo_sort_modules(
    modules: dict[str, Path],
) -> list[str]:
    srcs = {
        mod: path.read_text(encoding="utf-8")
        for mod, path in modules.items()
    }
    local_set = set(modules.keys())
    deps = {
        mod: _parse_local_imports(txt, local_set)
        for mod, txt in srcs.items()
    }
    order: list[str] = []
    visiting: set[str] = set()
    visited: set[str] = set()

    def visit(mod: str) -> None:
        if mod in visited:
            return
        if mod in visiting:
            raise RuntimeError(f"cyclic Lean imports involving {mod}")
        visiting.add(mod)
        for d in sorted(deps[mod]):
            visit(d)
        visiting.remove(mod)
        visited.add(mod)
        order.append(mod)

    for mod in sorted(modules.keys()):
        visit(mod)
    return order


def compile_lean_module(
    *,
    lean_bin: Path,
    lean_root: Path,
    src_path: Path,
    out_olean: Path,
    lean_path: str,
    mem_mb: int,
    disable_auto_implicit: bool = False,
) -> None:
    """Compile one Lean module under canonical pinned verification flags."""
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(lean_bin),
        LEAN_COMPILE_FLAGS[0],
        f"-M{mem_mb}",
        *LEAN_COMPILE_FLAGS[1:],
    ]
    if disable_auto_implicit:
        cmd.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"])
    cmd.extend([
        "-R",
        str(lean_root),
        "-o",
        str(out_olean),
        str(src_path),
    ])
    env: dict[str, str] = {}
    for k in ("LEAN_SYSROOT", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        if k in os.environ:
            env[k] = os.environ[k]
    env["PATH"] = os.environ.get("PATH", "/usr/bin:/bin")
    env["LEAN_PATH"] = lean_path
    proc = subprocess.run(
        cmd,
        cwd=str(lean_root),
        env=env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=300.0,
        check=False,
    )
    if proc.returncode != 0:
        msg = "\n".join(
            part.strip()
            for part in (proc.stdout, proc.stderr)
            if part and part.strip()
        )[:1500]
        raise RuntimeError(
            f"lean compile failed for {src_path.name} (rc={proc.returncode}): "
            f"{msg}"
        )


def run_single_fixture(
    *,
    spec: FixtureSpec,
    repo_root: Path,
    lean_bin: Path,
    lean_sysroot_lib: Path,
    prebuilt_lib_dir: Path,
    capture_bin: Path | None,
    capture_sha: str | None,
    sysroot: Path | None,
    sysroot_id: str | None,
    zerocopy_src: Path | None,
    starnix_src: Path | None,
    capture_cache_dir: Path | None,
    no_capture: bool,
    strict_external: bool,
    mem_mb: int,
) -> FixtureResult:
    """Capture, stage, and Lean-compile one fixture DAG."""
    t_total = time.monotonic()
    fix_root = repo_root / FIXTURES_REL

    if spec.source_kind == "zerocopy":
        if zerocopy_src is None:
            status = "FAIL" if strict_external else "SKIP"
            return FixtureResult(
                fixture_id=spec.fixture_id,
                proof_rel=spec.proof_rel,
                status=status,
                elapsed_sec=round(time.monotonic() - t_total, 3),
                capture_cached=False,
                capture_sec=0.0,
                lean_sec=0.0,
                compiled_modules=[],
                message=(
                    "missing zerocopy source root "
                    "(set ANNEAL_ZEROCOPY_ROOT or pass --zerocopy-root)"
                ),
            )
        rust_src_dir = zerocopy_src
    elif spec.source_kind == "starnix":
        if starnix_src is None:
            status = "FAIL" if strict_external else "SKIP"
            return FixtureResult(
                fixture_id=spec.fixture_id,
                proof_rel=spec.proof_rel,
                status=status,
                elapsed_sec=round(time.monotonic() - t_total, 3),
                capture_cached=False,
                capture_sec=0.0,
                lean_sec=0.0,
                compiled_modules=[],
                message=(
                    "missing starnix source root "
                    "(set ANNEAL_STARNIX_SOURCE_DIR or pass --starnix-source-dir)"
                ),
            )
        rust_src_dir = starnix_src
    else:
        rust_src_dir = (fix_root / spec.proof_rel).parent

    with tempfile.TemporaryDirectory(
        prefix=f"anneal-fix-{spec.crate_name}-"
    ) as td:
        work = Path(td)
        lean_dir = work / "lean"
        lean_dir.mkdir(parents=True)

        try:
            cap_out, cap_cached, cap_sec = _stage_and_capture(
                spec=spec,
                rust_src_dir=rust_src_dir,
                work_dir=work,
                capture_bin=capture_bin,
                capture_sha=capture_sha,
                sysroot=sysroot,
                sysroot_id=sysroot_id,
                capture_cache_dir=capture_cache_dir,
                no_capture=no_capture,
            )
            cap_json = json.loads(
                (cap_out / "capture.json").read_text(encoding="utf-8")
            )
            profile_ver = int(cap_json["program"]["mir_profile_version"])

            # Stage `Captured.lean` and any `Captured/Shard_*.lean` modules.
            staged_mods: dict[str, Path] = {}
            captured_src = cap_out / "Captured.lean"
            captured_dst = lean_dir / "Captured.lean"
            captured_bytes = captured_src.read_bytes()
            captured_dst.write_bytes(captured_bytes)
            staged_mods["Captured"] = captured_dst

            cap_shard_dir = cap_out / "Captured"
            if cap_shard_dir.is_dir():
                dst_shard_dir = lean_dir / "Captured"
                dst_shard_dir.mkdir(parents=True, exist_ok=True)
                for shard_file in sorted(cap_shard_dir.glob("Shard_*.lean")):
                    sdst = dst_shard_dir / shard_file.name
                    shutil.copyfile(shard_file, sdst)
                    staged_mods[f"Captured.{shard_file.stem}"] = sdst

            # Stage spec, helper modules, Expected.lean, and proof module.
            spec_src = fix_root / spec.spec_rel
            spec_dst = lean_dir / f"{spec.spec_module}.lean"
            spec_bytes = spec_src.read_bytes()
            spec_dst.write_bytes(spec_bytes)
            staged_mods[spec.spec_module] = spec_dst

            for hrel in spec.helper_rels:
                hsrc = fix_root / hrel
                hmod = hsrc.stem
                hdst = lean_dir / f"{hmod}.lean"
                shutil.copyfile(hsrc, hdst)
                staged_mods[hmod] = hdst

            expected_text = render_expected_lean(
                profile_version=profile_ver,
                scope_kind=spec.scope_kind,
                spec_module=spec.spec_module,
                spec_decl=spec.spec_decl,
                captured_bytes=captured_bytes,
                spec_bytes=spec_bytes,
            )
            expected_dst = lean_dir / "Expected.lean"
            expected_dst.write_text(expected_text, encoding="utf-8")
            staged_mods["Expected"] = expected_dst

            proof_src = fix_root / spec.proof_rel
            proof_dst = lean_dir / f"{spec.proof_module}.lean"
            shutil.copyfile(proof_src, proof_dst)
            staged_mods[spec.proof_module] = proof_dst

            compile_order = _topo_sort_modules(staged_mods)
            lean_path = os.pathsep.join([
                str(lean_dir),
                str(prebuilt_lib_dir),
                str(lean_sysroot_lib),
            ])
            spec_mod_set = set(spec.spec_modules) or {spec.spec_module}
            t_lean = time.monotonic()
            for mod in compile_order:
                src_f = staged_mods[mod]
                out_ol = lean_dir / f"{mod.replace('.', '/')}.olean"
                compile_lean_module(
                    lean_bin=lean_bin,
                    lean_root=lean_dir,
                    src_path=src_f,
                    out_olean=out_ol,
                    lean_path=lean_path,
                    mem_mb=mem_mb,
                    disable_auto_implicit=(mod in spec_mod_set),
                )
            lean_sec = time.monotonic() - t_lean
            return FixtureResult(
                fixture_id=spec.fixture_id,
                proof_rel=spec.proof_rel,
                status="PASS",
                elapsed_sec=round(time.monotonic() - t_total, 3),
                capture_cached=cap_cached,
                capture_sec=round(cap_sec, 3),
                lean_sec=round(lean_sec, 3),
                compiled_modules=compile_order,
            )
        except Exception as exc:
            return FixtureResult(
                fixture_id=spec.fixture_id,
                proof_rel=spec.proof_rel,
                status="FAIL",
                elapsed_sec=round(time.monotonic() - t_total, 3),
                capture_cached=False,
                capture_sec=0.0,
                lean_sec=0.0,
                compiled_modules=[],
                message=str(exc),
            )


def run_fixtures(
    *,
    repo_root: Path,
    prebuilt_dir: Path | None = None,
    lean_bin: Path | None = None,
    capture_bin: Path | None = None,
    sysroot: Path | None = None,
    zerocopy_root: Path | None = None,
    starnix_source_dir: Path | None = None,
    cache_dir: Path | None = None,
    capture_cache_dir: Path | None = None,
    jobs: int = 4,
    proof_glob: str = "**/*Proof.lean",
    filters: tuple[str, ...] = (),
    no_capture: bool = False,
    strict_external: bool = False,
    mem_mb: int = DEFAULT_LEAN_MEMORY_MB,
) -> tuple[int, dict[str, Any]]:
    """Run all matched fixtures and return `(exit_code, json_report)`."""
    t_wall = time.monotonic()
    root = repo_root.resolve()
    tools = discover_tools(root, capture=capture_bin, sysroot=sysroot, lean=lean_bin)
    resolved_lean = tools["lean"]
    if resolved_lean is None or not resolved_lean.is_file():
        raise RuntimeError(
            "could not find Lean 4.35 executable; pass --lean <path>"
        )

    ver_proc = subprocess.run(
        [str(resolved_lean), "--version"],
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
        check=True,
    )
    lean_ver = ver_proc.stdout.strip()
    expected_tc = (
        (root / "trusted/lean/lean-toolchain")
        .read_text(encoding="utf-8")
        .strip()
    )
    pinned_tag = expected_tc.split(":", 1)[-1].lstrip("v")
    if not _lean_version_matches(lean_ver, pinned_tag):
        raise RuntimeError(
            f"Lean version mismatch: got {lean_ver!r}, expected {expected_tc!r}"
        )

    prefix_proc = subprocess.run(
        [str(resolved_lean), "--print-prefix"],
        capture_output=True,
        text=True,
        stdin=subprocess.DEVNULL,
        check=True,
    )
    lean_prefix = Path(prefix_proc.stdout.strip()).resolve()
    lean_sysroot_lib = lean_prefix / "lib/lean"

    resolved_capture = tools["capture"]
    resolved_sysroot = tools["sysroot"]
    if not no_capture and (resolved_capture is None or resolved_sysroot is None):
        raise RuntimeError(
            "missing capture toolchain (`--capture` / `--sysroot`); "
            "build anneal-rustc-capture or pass --no-capture with "
            "--capture-cache-dir"
        )
    if no_capture and capture_cache_dir is None:
        raise RuntimeError("--no-capture requires --capture-cache-dir")
    # In `--no-capture` mode, validate only the tool identities the caller
    # actually supplied (falling back to cache entries keyed purely by input
    # hashes when `--capture` / `--sysroot` are omitted).
    capture_sha = (
        sha256_file(resolved_capture)
        if resolved_capture is not None and (not no_capture or capture_bin is not None)
        else None
    )
    sysroot_id = (
        str(resolved_sysroot.resolve())
        if resolved_sysroot is not None and (not no_capture or sysroot is not None)
        else None
    )

    if no_capture and (capture_sha is None or sysroot_id is None):
        print(
            "[check-fixtures-lean] warning: --no-capture without --capture/"
            "--sysroot skips capture tool identity verification",
            file=sys.stderr,
        )

    fixtures = discover_fixtures(root, proof_glob=proof_glob, filters=filters)
    if not fixtures:
        raise RuntimeError(
            f"no fixtures matched glob={proof_glob!r} filters={filters!r}"
        )

    need_zc = zerocopy_root is not None or any(
        f.source_kind == "zerocopy" for f in fixtures
    )
    need_st = starnix_source_dir is not None or any(
        f.source_kind == "starnix" for f in fixtures
    )
    zc_src = _resolve_zerocopy_src(root, zerocopy_root) if need_zc else None
    st_src = (
        _resolve_starnix_src(root, starnix_source_dir) if need_st else None
    )

    cache_abs: Path | None = None
    if cache_dir is not None:
        cache_abs = Path(os.path.abspath(cache_dir))
        if cache_dir.is_symlink() or cache_abs.is_symlink():
            raise RuntimeError(
                f"invalid --cache-dir {cache_dir}: must not be a symlink"
            )
    cap_cache_abs: Path | None = None
    if capture_cache_dir is not None:
        cap_cache_abs = Path(os.path.abspath(capture_cache_dir))
        if capture_cache_dir.is_symlink() or cap_cache_abs.is_symlink():
            raise RuntimeError(
                f"invalid --capture-cache-dir {capture_cache_dir}: "
                "must not be a symlink"
            )

    with tempfile.TemporaryDirectory(prefix="anneal-fixtures-prebuilt-") as td:
        t_pre = time.monotonic()
        if prebuilt_dir is not None:
            stage_pb = Path(td) / "staged_prebuilt"
            stage_pb.mkdir(parents=True, exist_ok=True)
            prebuilt_lib_dir = _validate_and_stage_prebuilt_dir(
                prebuilt_dir,
                stage_pb,
                anneal_root=root,
                lean_bin=resolved_lean,
                lean_prefix=lean_prefix,
                jobs=max(1, jobs),
            )
            used_prebuilt_cache = True
        else:
            pb_dir = Path(td) / "prebuilt"
            prebuild(
                anneal_root=root,
                lean_bin=resolved_lean,
                lean_exec=resolved_lean,
                lean_prefix=lean_prefix,
                output_dir=pb_dir,
                jobs=max(1, jobs),
                cache_dir=cache_abs,
                checkout_roots=(root,),
            )
            prebuilt_lib_dir = pb_dir / "lib"
            used_prebuilt_cache = False
        prebuild_sec = round(time.monotonic() - t_pre, 3)

        results_by_id: dict[str, FixtureResult] = {}
        with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
            futs = {
                pool.submit(
                    run_single_fixture,
                    spec=spec,
                    repo_root=root,
                    lean_bin=resolved_lean,
                    lean_sysroot_lib=lean_sysroot_lib,
                    prebuilt_lib_dir=prebuilt_lib_dir,
                    capture_bin=resolved_capture,
                    capture_sha=capture_sha,
                    sysroot=resolved_sysroot,
                    sysroot_id=sysroot_id,
                    zerocopy_src=zc_src,
                    starnix_src=st_src,
                    capture_cache_dir=cap_cache_abs,
                    no_capture=no_capture,
                    strict_external=strict_external,
                    mem_mb=mem_mb,
                ): spec.fixture_id
                for spec in fixtures
            }
            for fut in as_completed(futs):
                fid = futs[fut]
                results_by_id[fid] = fut.result()

    ordered_results = [results_by_id[s.fixture_id] for s in fixtures]
    passed = sum(1 for r in ordered_results if r.status == "PASS")
    failed = sum(1 for r in ordered_results if r.status == "FAIL")
    skipped = sum(1 for r in ordered_results if r.status == "SKIP")
    total_sec = round(time.monotonic() - t_wall, 3)

    report = {
        "schema": SCHEMA,
        "ok": failed == 0,
        "repo_root": str(root),
        "lean": str(resolved_lean),
        "lean_version": lean_ver,
        "flags": list(LEAN_COMPILE_FLAGS),
        "prebuilt_dir": str(prebuilt_dir) if prebuilt_dir else "auto",
        "prebuilt_reused": used_prebuilt_cache,
        "prebuild_sec": prebuild_sec,
        "jobs": max(1, jobs),
        "counts": {
            "total": len(ordered_results),
            "passed": passed,
            "failed": failed,
            "skipped": skipped,
        },
        "total_wall_sec": total_sec,
        "results": [r.to_json() for r in ordered_results],
    }
    return (0 if failed == 0 else 1), report


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="check_fixtures_lean.py",
        description=__doc__.split("\n\n", 1)[0],
    )
    p.add_argument(
        "--repo-root",
        type=Path,
        default=default_anneal_root(__file__),
        help="Anneal repository root.",
    )
    p.add_argument(
        "--prebuilt-dir",
        type=Path,
        default=None,
        help="Directory holding prebuilt bundled .olean artifacts.",
    )
    p.add_argument(
        "--cache-dir",
        type=Path,
        default=None,
        help="Optional prebuild_bundled_oleans cache dir when --prebuilt-dir "
        "is omitted.",
    )
    p.add_argument(
        "--lean",
        type=Path,
        default=None,
        help="Path to pinned Lean 4.35 executable.",
    )
    p.add_argument(
        "--capture",
        type=Path,
        default=None,
        help="Path to anneal-rustc-capture executable.",
    )
    p.add_argument(
        "--sysroot",
        type=Path,
        default=None,
        help="Path to pinned nightly rustc sysroot.",
    )
    p.add_argument(
        "--zerocopy-root",
        type=Path,
        default=None,
        help="Optional zerocopy repo or src root for profile_v2_zerocopy.",
    )
    p.add_argument(
        "--starnix-source-dir",
        type=Path,
        default=None,
        help="Optional SHA-pinned starnix eBPF source directory.",
    )
    p.add_argument(
        "--capture-cache-dir",
        type=Path,
        default=None,
        help="Optional cache directory for captured MIR Lean outputs.",
    )
    p.add_argument(
        "--no-capture",
        action="store_true",
        help="Require every capture output to hit --capture-cache-dir.",
    )
    p.add_argument(
        "--strict-external",
        action="store_true",
        help="Fail instead of SKIP when external zerocopy/starnix sources are "
        "absent.",
    )
    p.add_argument(
        "--jobs",
        "-j",
        type=int,
        default=max(1, min(os.cpu_count() or 1, 16)),
        help="Parallel worker count.",
    )
    p.add_argument(
        "--lean-memory-mb",
        type=int,
        default=DEFAULT_LEAN_MEMORY_MB,
        help="Per-invocation Lean memory limit in MB (default: 2048).",
    )
    p.add_argument(
        "--proof-glob",
        default="**/*Proof.lean",
        help="Relative filename/path pattern (default: **/*Proof.lean).",
    )
    p.add_argument(
        "--filter",
        dest="filters",
        action="append",
        default=[],
        help="Substring or glob filter on fixture_id (repeatable).",
    )
    p.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON report to stdout.",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        rc, report = run_fixtures(
            repo_root=args.repo_root,
            prebuilt_dir=args.prebuilt_dir,
            lean_bin=args.lean,
            capture_bin=args.capture,
            sysroot=args.sysroot,
            zerocopy_root=args.zerocopy_root,
            starnix_source_dir=args.starnix_source_dir,
            cache_dir=args.cache_dir,
            capture_cache_dir=args.capture_cache_dir,
            jobs=args.jobs,
            proof_glob=args.proof_glob,
            filters=tuple(args.filters),
            no_capture=bool(args.no_capture),
            strict_external=bool(args.strict_external),
            mem_mb=args.lean_memory_mb,
        )
    except Exception as exc:
        if args.json:
            print(json.dumps({"schema": SCHEMA, "ok": False, "error": str(exc)}))
        else:
            print(f"[check-fixtures-lean] error: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
        return rc

    c = report["counts"]
    for res in report["results"]:
        msg = f" -- {res['message']}" if res["message"] else ""
        cache_tag = " [cap-hit]" if res["capture_cached"] else ""
        print(
            f"[{res['status']}] {res['fixture_id']} "
            f"({res['elapsed_sec']:.2f}s; cap={res['capture_sec']:.2f}s"
            f"{cache_tag}, lean={res['lean_sec']:.2f}s){msg}"
        )
    print(
        f"[check-fixtures-lean] total={c['total']} passed={c['passed']} "
        f"failed={c['failed']} skipped={c['skipped']} "
        f"prebuild={report['prebuild_sec']:.2f}s "
        f"wall={report['total_wall_sec']:.2f}s"
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
