#!/usr/bin/env python3
"""Standalone revalidation probe for Lean 4 Mode-B minimal sysroot floor,
bit-for-bit .olean/leanexport determinism, and static/dynamic libgmp linkage.

Usage example:
  python3 probe_sysroot_floor_and_determinism.py \
    --lean-sysroot /path/to/lean-v4.35.0 \
    --trusted-lean /path/to/trusted/lean \
    --spec /path/to/Spec.lean --spec-module Spec --spec-export-root Spec.specs
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


RUNTIME_FILES = (
    "bin/lean",
    "lib/lean/libleanshared.so",
    "lib/lean/libleanshared_1.so",
    "lib/lean/libleanshared_2.so",
    "lib/lean/libInit_shared.so",
)


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], env: dict[str, str] | None = None, runner: str | None = None) -> subprocess.CompletedProcess[str]:
    full = ([runner] if runner else []) + cmd
    return subprocess.run(full, env=env, capture_output=True, text=True)


def deps_json_batch(lean: Path, files: list[Path], roots: list[Path], runner: str | None) -> dict[str, list[dict]]:
    edges: dict[str, list[dict]] = {}
    for i in range(0, len(files), 100):
        chunk = files[i : i + 100]
        res = run_cmd([str(lean), "--deps-json"] + [str(p) for p in chunk], runner=runner)
        if res.returncode != 0:
            raise RuntimeError(f"lean --deps-json failed: {res.stderr}")
        data = json.loads(res.stdout)
        for p, item in zip(chunk, data["imports"]):
            mod = None
            for r in roots:
                try:
                    mod = ".".join(p.relative_to(r).with_suffix("").parts)
                    break
                except ValueError:
                    pass
            if mod:
                edges[mod] = (item.get("result") or {}).get("imports", [])
    return edges


def transitive_closure(seeds: list[str], edges: dict[str, list[dict]]) -> list[str]:
    vis: set[str] = set()
    stack = list(seeds)
    while stack:
        m = stack.pop()
        if m in vis:
            continue
        vis.add(m)
        for imp in edges.get(m, []):
            dep = imp["module"]
            if dep not in vis:
                stack.append(dep)
    return sorted(vis)


def audit_libgmp(sysroot: Path) -> dict:
    shared = sysroot / "lib/lean/libleanshared.so"
    lean_bin = sysroot / "bin/lean"
    out = {}
    for label, target in (("lean", lean_bin), ("libleanshared.so", shared)):
        if not target.exists():
            continue
        re_out = subprocess.run(["readelf", "-d", str(target)], capture_output=True, text=True)
        needed = [l.strip() for l in re_out.stdout.splitlines() if "(NEEDED)" in l]
        nm_out = subprocess.run(["nm", "-D", str(target)], capture_output=True, text=True)
        gmp_defs = sum(1 for l in nm_out.stdout.splitlines() if " __gmp" in l and " U " not in l)
        gmp_undefs = sum(1 for l in nm_out.stdout.splitlines() if " U __gmp" in l)
        out[label] = {
            "bytes": target.stat().st_size,
            "needed_libgmp": any("libgmp" in l for l in needed),
            "needed": needed,
            "defined_gmp_dynsyms": gmp_defs,
            "undef_gmp_dynsyms": gmp_undefs,
        }
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Revalidate Lean 4 Mode-B sysroot floor, determinism, and libgmp linkage.")
    ap.add_argument("--lean-sysroot", type=Path, required=True)
    ap.add_argument("--trusted-lean", type=Path, required=True)
    ap.add_argument("--spec", type=Path, required=True)
    ap.add_argument("--spec-module", default="Spec")
    ap.add_argument("--spec-export-root", default="Spec.specs")
    ap.add_argument("--runner", default=None, help="Optional wrapper binary for lean/leanexport invocations.")
    args = ap.parse_args()

    sysroot = args.lean_sysroot.resolve()
    lean = sysroot / "bin/lean"
    leanexport = sysroot / "bin/leanexport"
    trusted = args.trusted_lean.resolve()
    src_init = sysroot / "src/lean"

    init_files = sorted([p for p in (src_init / "Init").rglob("*.lean")] + [src_init / "Init.lean"])
    trusted_files = sorted((trusted / "Trusted").rglob("*.lean"))
    init_edges = deps_json_batch(lean, init_files, [src_init], args.runner)
    trusted_edges = deps_json_batch(lean, trusted_files, [trusted], args.runner)
    all_edges = {**init_edges, **trusted_edges}

    spec_deps_res = run_cmd([str(lean), "--deps-json", str(args.spec)], runner=args.runner)
    spec_imports = json.loads(spec_deps_res.stdout)["imports"][0]["result"]["imports"]
    all_edges[args.spec_module] = spec_imports

    closure = transitive_closure([args.spec_module], all_edges)
    init_mods = [m for m in closure if m == "Init" or m.startswith("Init.")]
    trusted_mods = [m for m in closure if m.startswith("Trusted.")]

    # Topological order for Trusted modules
    t_order, vis = [], set()
    def dfs(m: str) -> None:
        if m in vis or m not in trusted_mods:
            return
        vis.add(m)
        for imp in trusted_edges.get(m, []):
            dfs(imp["module"])
        t_order.append(m)
    for m in trusted_mods:
        dfs(m)

    with tempfile.TemporaryDirectory(prefix="mode_b_probe_") as td:
        tmp = Path(td)
        pruned = tmp / "pruned_sysroot"
        for rf in RUNTIME_FILES:
            dst = pruned / rf
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(sysroot / rf, dst)
        olean_exts = [".olean", ".olean.server", ".olean.private"]
        ir_exts = [".ir.sig", ".ir"]
        init_bytes = 0
        init_file_count = 0
        for m in init_mods:
            rel = Path("lib/lean") / Path(*m.split("."))
            for ext in olean_exts + ir_exts:
                src = sysroot / (str(rel) + ext)
                if src.exists():
                    dst = pruned / (str(rel) + ext)
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(src, dst)
                    init_bytes += src.stat().st_size
                    init_file_count += 1

        def write_setup(setup_p: Path, mod: str, is_mod: bool, direct_imps: list[dict], tlib: Path) -> None:
            deps = transitive_closure([i["module"] for i in direct_imps], all_edges)
            import_arts = {}
            for d in deps:
                base = (tlib if d.startswith("Trusted.") else (pruned / "lib/lean")) / Path(*d.split("."))
                oleans = [str(Path(str(base) + e)) for e in olean_exts if Path(str(base) + e).exists()]
                irs = [str(Path(str(base) + e)) for e in ir_exts if Path(str(base) + e).exists()]
                import_arts[d] = [oleans, irs]
            setup_p.write_text(json.dumps({
                "name": mod, "isModule": is_mod, "imports": direct_imps,
                "importArts": import_arts, "dynlibs": [], "plugins": [], "options": {},
            }), encoding="utf-8")

        env = os.environ.copy()
        env["LEAN_SYSROOT"] = str(pruned)
        env["LEAN_PATH"] = ""
        plean = pruned / "bin/lean"

        # 1. Prove isolated pruned-sysroot compilation of Trusted + Spec
        tlib = tmp / "tlib"
        sdir = tmp / "setups"
        tlib.mkdir()
        sdir.mkdir()
        for m in t_order:
            src = trusted / Path(*m.split(".")).with_suffix(".lean")
            is_mod = any(l.strip() == "module" for l in src.read_text(encoding="utf-8").splitlines()[:20])
            sp = sdir / f"{m}.setup.json"
            write_setup(sp, m, is_mod, trusted_edges[m], tlib)
            out_o = tlib / Path(*m.split(".")).with_suffix(".olean")
            out_o.parent.mkdir(parents=True, exist_ok=True)
            r = run_cmd([str(plean), "-j1", "-DElab.async=false", "--setup", str(sp), "-o", str(out_o), str(src)], env=env, runner=args.runner)
            if r.returncode != 0:
                raise RuntimeError(f"Pruned Trusted build failed on {m}: {r.stdout} {r.stderr}")

        spec_is_mod = any(l.strip() == "module" for l in args.spec.read_text(encoding="utf-8").splitlines()[:20])

        # 2. Prove bit-for-bit determinism across two distinct directories & -j1 vs default concurrency
        det_hashes = {}
        for tag, dname, flags in (
            ("dirA_j1_sync", "a", ["-j1", "-DElab.async=false"]),
            ("dirB_j1_sync", "longer_checkout_dir_b", ["-j1", "-DElab.async=false"]),
            ("dirA_defJ_sync", "a_def", ["-DElab.async=false"]),
        ):
            work = tmp / dname
            work.mkdir()
            spec_copy = work / args.spec.name
            shutil.copy2(args.spec, spec_copy)
            sp = work / "spec.setup.json"
            write_setup(sp, args.spec_module, spec_is_mod, spec_imports, tlib)
            out_o = work / (args.spec_module.replace(".", "/") + ".olean")
            out_o.parent.mkdir(parents=True, exist_ok=True)
            r = run_cmd([str(plean)] + flags + ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--setup", str(sp), "-o", str(out_o), str(spec_copy)], env=env, runner=args.runner)
            if r.returncode != 0:
                raise RuntimeError(f"Spec compile failed ({tag}): {r.stdout} {r.stderr}")
            h = {"olean_sha256": sha256(out_o)}
            if leanexport.exists():
                exp_env = os.environ.copy()
                exp_env["LEAN_SYSROOT"] = str(sysroot)
                exp_env["LEAN_PATH"] = f"{work}:{tlib}"
                er = run_cmd([str(leanexport), args.spec_module, "--", args.spec_export_root], env=exp_env, runner=args.runner)
                if er.returncode == 0:
                    h["ndjson_sha256"] = hashlib.sha256(er.stdout.encode("utf-8")).hexdigest()
            det_hashes[tag] = h

        report = {
            "init_closure_modules": len(init_mods),
            "init_total_modules": len(init_files),
            "trusted_closure_modules": len(trusted_mods),
            "pruned_init_files": init_file_count,
            "pruned_init_raw_bytes": init_bytes,
            "pruned_compile_verified": True,
            "determinism": det_hashes,
            "olean_bit_for_bit_identical": len({v["olean_sha256"] for v in det_hashes.values()}) == 1,
            "ndjson_bit_for_bit_identical": len({v.get("ndjson_sha256") for v in det_hashes.values()}) == 1,
            "libgmp_audit": audit_libgmp(sysroot),
        }
        print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
