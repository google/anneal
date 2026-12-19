#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Direct-`lean` Merkle-DAG `.olean` builder for Sub-Sandbox 3 (`anneal-bundled-oleans-v1`)."""

from __future__ import annotations

import argparse, hashlib, json, os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402

IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
OLEAN_SUFFIXES = (".olean", ".olean.server", ".olean.private")


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Build bundled Lean oleans directly via `lean` (no lake).")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--output-dir", type=pathlib.Path, required=True)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/oleans"))
    ap.add_argument("--lean", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--mem-mib", type=int, default=_common.PASS1_MEM_LIMIT_MIB)
    ap.add_argument("--base-cache-dir", type=pathlib.Path, default=None)
    return ap.parse_args(argv)


def discover_modules(work_dir: pathlib.Path) -> dict[str, tuple[pathlib.Path, pathlib.Path, str]]:
    """Return `{module_name: (src_path, root_dir, out_subdir)}` for Trusted*, audit, and 121 theory modules."""
    mods: dict[str, tuple[pathlib.Path, pathlib.Path, str]] = {}
    lean_root = work_dir / "trusted/lean"
    if (lean_root / "Trusted.lean").is_file():
        mods["Trusted"] = (lean_root / "Trusted.lean", lean_root, "lib")
    if (lean_root / "Trusted").is_dir():
        for src in sorted((lean_root / "Trusted").rglob("*.lean")):
            mods[".".join(src.relative_to(lean_root).with_suffix("").parts)] = (src, lean_root, "lib")
    audit_root = work_dir / "trusted/audit"
    for name in ("TrustedBoundary", "SpecPreflight"):
        if (src := audit_root / f"{name}.lean").is_file():
            mods[name] = (src, audit_root, "lib")
    manifest_path, theory_root = work_dir / "theory/bundle-manifest.json", work_dir / "theory"
    if manifest_path.is_file():
        raw = json.loads(manifest_path.read_text(encoding="utf-8"))
        for entry in (raw.get("modules", raw) if isinstance(raw, dict) else raw):
            if isinstance(entry, str):
                mod = entry[:-5].replace("/", ".") if entry.endswith(".lean") else entry
                rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
            else:
                raw_path = entry.get("path")
                mod = str(entry.get("module") or entry.get("name") or "")
                if not mod and raw_path:
                    p = pathlib.Path(raw_path)
                    rel_mod = p.relative_to("theory") if p.parts[:1] == ("theory",) else p
                    mod = ".".join(rel_mod.with_suffix("").parts)
                rel = pathlib.Path(raw_path) if raw_path else pathlib.Path(*mod.split(".")).with_suffix(".lean")
            src = work_dir / rel if (work_dir / rel).is_file() else theory_root / rel
            if src.is_file():
                mods[mod] = (src, theory_root, "theory-lib")
    return mods


def build_dag_waves(mods: dict[str, tuple[pathlib.Path, pathlib.Path, str]]) -> tuple[list[list[str]], dict[str, list[str]]]:
    deps = {m: sorted({d for d in IMPORT_RE.findall(src.read_text(encoding="utf-8")) if d in mods and d != m}) for m, (src, _, _) in mods.items()}
    remaining, waves, done = set(mods.keys()), [], set()
    while remaining:
        ready = sorted(m for m in remaining if all(d in done for d in deps[m]))
        if not ready:
            raise ValueError(f"cyclic Lean import graph among: {sorted(remaining)}")
        waves.append(ready)
        done.update(ready)
        remaining.difference_update(ready)
    return waves, deps


def load_base_cache(base_cache_dir: pathlib.Path | None, unpack_dir: pathlib.Path) -> tuple[pathlib.Path | None, dict[str, dict[str, object]]]:
    if base_cache_dir is None or not base_cache_dir.exists():
        return None, {}
    cache_root, archive = base_cache_dir, base_cache_dir / "bundled-oleans.tar.zst"
    if not (cache_root / "manifest.json").is_file() and archive.is_file():
        unpack_dir.mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(unpack_dir)], check=True)
        cache_root = unpack_dir
    if not (mf := cache_root / "manifest.json").is_file():
        return None, {}
    data = json.loads(mf.read_text(encoding="utf-8"))
    return (cache_root, data.get("modules", {})) if data.get("schema_version") == 2 else (None, {})


def try_reuse(mod: str, merkle: str, cache_root: pathlib.Path | None, cache_mods: dict[str, dict[str, object]], stage: pathlib.Path) -> dict[str, str] | None:
    if cache_root is None or mod not in cache_mods:
        return None
    entry = cache_mods[mod]
    artifacts = entry.get("artifacts", {})
    if entry.get("merkle_sha256") != merkle or not isinstance(artifacts, dict) or not artifacts:
        return None
    verified: dict[str, str] = {}
    for rel, expected_sha in artifacts.items():
        src = cache_root / rel
        if not src.is_file():
            return None
        try:
            _common.verify_regular_file(src, str(expected_sha))
        except (OSError, ValueError):
            return None
        dst = stage / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        verified[rel] = str(expected_sha)
    return verified


def compile_module(lean_bin: pathlib.Path, mem_mib: int, stage: pathlib.Path, mod: str, src: pathlib.Path, root_dir: pathlib.Path, out_subdir: str) -> dict[str, str]:
    rel_stem = pathlib.Path(*mod.split("."))
    out_olean = stage / out_subdir / rel_stem.with_suffix(".olean")
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": f"{stage / 'lib'}:{stage / 'theory-lib'}"}
    subprocess.run([str(lean_bin), f"-M{mem_mib}", f"--root={root_dir}", "-o", str(out_olean), str(src)], env=env, check=True)
    emitted = {
        cand.relative_to(stage).as_posix(): _common.verify_regular_file(cand)
        for suf in OLEAN_SUFFIXES
        if (cand := stage / out_subdir / (rel_stem.as_posix() + suf)).is_file()
    }
    if not emitted:
        raise RuntimeError(f"lean produced no .olean output for module {mod}")
    return emitted


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    stage = args.scratch_dir / "stage"
    if stage.exists():
        shutil.rmtree(stage)
    prebuild = args.work_dir / "ci/prebuild_bundled_oleans.py"
    if prebuild.is_file() and (args.work_dir / "trusted/cargo-anneal/src/trusted_bundle.rs").is_file():
        stage.mkdir(parents=True, exist_ok=True)
        cmd = [sys.executable, "-I", "-B", str(prebuild), "--anneal-root", str(args.work_dir), "--lean-bin", str(args.lean), "--output-dir", str(stage), "--jobs", str(max(1, args.workers))]
        if args.base_cache_dir is not None and args.base_cache_dir.is_dir():
            cmd.extend(["--base-cache-dir", str(args.base_cache_dir)])
        subprocess.run(cmd, check=True)
        args.output_dir.mkdir(parents=True, exist_ok=True)
        subprocess.run(["tar", "--sort=name", "--mtime=UTC 1970-01-01", "--owner=0", "--group=0", "--numeric-owner", "--use-compress-program=zstd -T0 -3", "-cf", str(args.output_dir / "bundled-oleans.tar.zst"), "-C", str(stage), "."], check=True)
        return 0
    tc_file = args.work_dir / "trusted/lean/lean-toolchain"
    lean_ver = tc_file.read_text(encoding="utf-8").strip() if tc_file.is_file() else "unknown"
    mods = discover_modules(args.work_dir)
    if not mods:
        print("[ws-build:oleans] no Lean modules discovered", file=sys.stderr)
        return 1
    waves, deps = build_dag_waves(mods)
    (stage / "lib").mkdir(parents=True, exist_ok=True)
    (stage / "theory-lib").mkdir(parents=True, exist_ok=True)
    cache_root, cache_mods = load_base_cache(args.base_cache_dir, args.scratch_dir / "base-cache-unpacked")

    merkle_map: dict[str, str] = {}
    manifest_mods: dict[str, object] = {}
    reused = 0
    for wave in waves:
        to_compile: list[tuple[str, str, str]] = []
        for mod in wave:
            src_sha = _common.verify_regular_file(mods[mod][0])
            merkle = hashlib.sha256(json.dumps([lean_ver, mod, src_sha, [[d, merkle_map[d]] for d in deps[mod]]], separators=(",", ":")).encode()).hexdigest()
            merkle_map[mod] = merkle
            if (hit := try_reuse(mod, merkle, cache_root, cache_mods, stage)) is not None:
                reused += 1
                manifest_mods[mod] = {"merkle_sha256": merkle, "source_sha256": src_sha, "deps": deps[mod], "artifacts": hit}
            else:
                to_compile.append((mod, merkle, src_sha))
        if to_compile:
            with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
                futs = {pool.submit(compile_module, args.lean, args.mem_mib, stage, m, *mods[m]): (m, mk, ss) for m, mk, ss in to_compile}
                for fut, (m, mk, ss) in futs.items():
                    manifest_mods[m] = {"merkle_sha256": mk, "source_sha256": ss, "deps": deps[m], "artifacts": fut.result()}

    (stage / "manifest.json").write_text(
        json.dumps({"schema_version": 2, "lean_version": lean_ver, "module_count": len(manifest_mods), "reused_count": reused, "modules": manifest_mods}, sort_keys=True, indent=2) + "\n",
        encoding="utf-8",
    )
    args.output_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["tar", "--sort=name", "--mtime=UTC 1970-01-01", "--owner=0", "--group=0", "--numeric-owner", "--use-compress-program=zstd -T0 -3", "-cf", str(args.output_dir / "bundled-oleans.tar.zst"), "-C", str(stage), "lib", "theory-lib", "manifest.json"],
        check=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
