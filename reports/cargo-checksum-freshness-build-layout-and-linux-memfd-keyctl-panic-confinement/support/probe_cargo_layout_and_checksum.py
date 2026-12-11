#!/usr/bin/env python3
"""Reproducible empirical probes for Cargo 1.100 vs. 1.102-nightly layout & -Z checksum-freshness:
1. Build-dir layout comparison (1.100.0 vs 1.102.0-nightly vs CARGO_BUILD_BUILD_DIR).
2. Silent mtime fallback vs --config 'build.fingerprint="content"' (+ -Z binary-dep-depinfo).
3. Same-mtime .rs tampering, no-op mtime bump, .rlib-only swap (E0464), and .rlib+.rmeta trojan swap.
4. build.rs sibling OUT_DIR visibility in shared vs separated build-dir builds.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile


def run_cmd(cmd: list[str], cwd: str | None = None, env: dict[str, str] | None = None, timeout: int = 120) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)


def tree_snapshot(root: str, max_depth: int = 6) -> list[str]:
    entries = []
    root = os.path.abspath(root)
    for cur, dirs, files in os.walk(root):
        rel_dir = os.path.relpath(cur, root)
        depth = 0 if rel_dir == "." else rel_dir.count(os.sep) + 1
        if depth >= max_depth:
            dirs[:] = []
        for fn in sorted(files):
            fp = os.path.join(cur, fn)
            rel = os.path.relpath(fp, root)
            if (
                fn.endswith((".rlib", ".so", ".rmeta", ".d"))
                or fn in ("stdout", "root-output", "output", "invoked.json")
                or "/out/" in ("/" + rel)
                or fn.startswith(("app", "build_script_build"))
            ):
                entries.append(rel)
    return sorted(entries)


def make_sample_workspace(ws_dir: str) -> None:
    os.makedirs(os.path.join(ws_dir, "dep", "src"))
    os.makedirs(os.path.join(ws_dir, "pm", "src"))
    os.makedirs(os.path.join(ws_dir, "app", "src"))
    with open(os.path.join(ws_dir, "Cargo.toml"), "w", encoding="utf-8") as f:
        f.write('[workspace]\nresolver = "2"\nmembers = ["dep", "pm", "app"]\n')
    with open(os.path.join(ws_dir, "dep", "Cargo.toml"), "w", encoding="utf-8") as f:
        f.write('[package]\nname = "dep"\nversion = "0.1.0"\nedition = "2024"\n')
    with open(os.path.join(ws_dir, "dep", "build.rs"), "w", encoding="utf-8") as f:
        f.write('fn main() {\n    let out = std::env::var("OUT_DIR").unwrap();\n    std::fs::write(format!("{out}/dep_gen.rs"), "pub fn gen_val() -> u32 { 10 }").unwrap();\n    println!("cargo::rustc-cfg=dep_built");\n}\n')
    with open(os.path.join(ws_dir, "dep", "src", "lib.rs"), "w", encoding="utf-8") as f:
        f.write('include!(concat!(env!("OUT_DIR"), "/dep_gen.rs"));\npub fn val() -> u32 { 1 + gen_val() }\n')
    with open(os.path.join(ws_dir, "pm", "Cargo.toml"), "w", encoding="utf-8") as f:
        f.write('[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2024"\n\n[lib]\nproc-macro = true\n')
    with open(os.path.join(ws_dir, "pm", "src", "lib.rs"), "w", encoding="utf-8") as f:
        f.write('extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro]\npub fn pm_tag(_: TokenStream) -> TokenStream { "42u32".parse().unwrap() }\n')
    with open(os.path.join(ws_dir, "app", "Cargo.toml"), "w", encoding="utf-8") as f:
        f.write('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\ndep = { path = "../dep" }\npm = { path = "../pm" }\n')
    with open(os.path.join(ws_dir, "app", "build.rs"), "w", encoding="utf-8") as f:
        f.write("""use std::{env, fs, path::Path};
fn main() {
    let out = env::var("OUT_DIR").unwrap();
    fs::write(format!("{out}/app_gen.rs"), "pub fn app_gen() -> u32 { 7 }").unwrap();
    let mut sibling_hits = Vec::new();
    let p = Path::new(&out);
    if let Some(root) = p.parent().and_then(|x| x.parent()).and_then(|x| x.parent()) {
        if let Ok(rd) = fs::read_dir(root) {
            for e in rd.flatten() {
                sibling_hits.push(e.file_name().to_string_lossy().into_owned());
            }
        }
    }
    sibling_hits.sort();
    println!("cargo::warning=SIBLING_DIRS={:?}", sibling_hits);
    println!("cargo::warning=HAS_TARGET_DIR={:?}", env::var("CARGO_TARGET_DIR").ok());
}
""")
    with open(os.path.join(ws_dir, "app", "src", "main.rs"), "w", encoding="utf-8") as f:
        f.write('include!(concat!(env!("OUT_DIR"), "/app_gen.rs"));\nfn main() {\n    println!("OUT={}:{}:{}", dep::val(), pm::pm_tag!(), app_gen());\n}\n')


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stable-toolchain", default="1.100.0")
    ap.add_argument("--nightly-toolchain", default="nightly-2026-11-25")
    ap.add_argument("--json-out")
    args = ap.parse_args()

    results: dict = {}
    with tempfile.TemporaryDirectory() as tmp:
        cargo_home = os.path.join(tmp, "cargo_home")
        os.makedirs(cargo_home)
        base_env = {
            "PATH": os.path.expanduser("~/.cargo/bin") + ":/usr/local/bin:/usr/bin:/bin",
            "HOME": tmp,
            "CARGO_HOME": cargo_home,
            "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
        }

        st_flag = f"+{args.stable_toolchain}"
        ni_flag = f"+{args.nightly_toolchain}"
        results["versions"] = {
            "stable": run_cmd(["cargo", st_flag, "-V"], env=base_env).stdout.strip(),
            "nightly": run_cmd(["cargo", ni_flag, "-V"], env=base_env).stdout.strip(),
        }

        # 1. Layout comparison
        layout = {}
        for label, tc, use_bdir in [
            ("stable_default", st_flag, False),
            ("nightly_default", ni_flag, False),
            ("nightly_separate_builddir", ni_flag, True),
        ]:
            ws = os.path.join(tmp, f"ws_{label}")
            make_sample_workspace(ws)
            tgt = os.path.join(ws, "target")
            bdir = os.path.join(ws, "build_cache")
            env_l = dict(base_env)
            if use_bdir:
                env_l["CARGO_BUILD_BUILD_DIR"] = bdir
            run_cmd(["cargo", tc, "generate-lockfile", "--offline"], cwd=ws, env=env_l)
            rb = run_cmd(["cargo", tc, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws, env=env_l)
            entry = {
                "build_rc": rb.returncode,
                "has_deps_dir": os.path.isdir(os.path.join(tgt, "debug", "deps")),
                "target_files": tree_snapshot(tgt),
                "warnings": [l for l in rb.stderr.splitlines() if "warning:" in l],
            }
            if use_bdir and os.path.isdir(bdir):
                entry["build_cache_files"] = tree_snapshot(bdir)
            layout[label] = entry
        results["layout"] = layout

        # 2. Checksum freshness probes
        ws_tmpl = os.path.join(tmp, "ws_fresh_tmpl")
        os.makedirs(os.path.join(ws_tmpl, "dep", "src"))
        os.makedirs(os.path.join(ws_tmpl, "app", "src"))
        with open(os.path.join(ws_tmpl, "Cargo.toml"), "w", encoding="utf-8") as f:
            f.write('[workspace]\nresolver = "2"\nmembers = ["dep", "app"]\n')
        with open(os.path.join(ws_tmpl, "dep", "Cargo.toml"), "w", encoding="utf-8") as f:
            f.write('[package]\nname = "dep"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(ws_tmpl, "dep", "src", "lib.rs"), "w", encoding="utf-8") as f:
            f.write("pub fn val() -> u32 { 111 }\n")
        with open(os.path.join(ws_tmpl, "app", "Cargo.toml"), "w", encoding="utf-8") as f:
            f.write('[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\ndep = { path = "../dep" }\n')
        with open(os.path.join(ws_tmpl, "app", "src", "main.rs"), "w", encoding="utf-8") as f:
            f.write('fn main() { println!("OUT={}", dep::val()); }\n')
        run_cmd(["cargo", ni_flag, "generate-lockfile", "--offline"], cwd=ws_tmpl, env=base_env)

        log_path = os.path.join(tmp, "wrapper_log.jsonl")
        wp = os.path.join(tmp, "wp.py")
        with open(wp, "w", encoding="utf-8") as f:
            f.write(f'#!/usr/bin/env python3\nimport json, os, sys\nopen({json.dumps(log_path)}, "a").write(json.dumps(sys.argv[1:]) + "\\n")\nos.execv(sys.argv[1], sys.argv[1:])\n')
        os.chmod(wp, 0o755)
        wrap_env = dict(base_env, RUSTC_WRAPPER=wp)

        freshness = {}
        modes = [
            ("flag_only", ["-Z", "checksum-freshness"], [], ""),
            ("flag_plus_rustc_blake3_binary_depinfo", ["-Z", "checksum-freshness"], [], "-Z checksum-hash-algorithm=blake3 -Z binary-dep-depinfo=yes"),
            ("content_fp", ["-Z", "checksum-freshness"], ["--config", 'build.fingerprint="content"'], ""),
            ("content_fp_and_binary_depinfo", ["-Z", "checksum-freshness", "-Z", "binary-dep-depinfo"], ["--config", 'build.fingerprint="content"'], ""),
        ]
        for mode, z_cargo, cfg_flags, rflags in modes:
            ws_m = os.path.join(tmp, f"ws_{mode}")
            shutil.copytree(ws_tmpl, ws_m)
            tgt = os.path.join(tmp, f"tgt_{mode}")
            env_m = dict(wrap_env)
            if rflags:
                env_m["RUSTFLAGS"] = rflags
            prefix = ["cargo", ni_flag, *z_cargo, *cfg_flags]

            open(log_path, "w").close()
            r0 = run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            dep_fp = next((open(os.path.join(c, f)).read() for c, _, fs in os.walk(tgt) for f in fs if f == "lib-dep.json"), "")

            # Same-mtime .rs tamper
            dep_rs = os.path.join(ws_m, "dep", "src", "lib.rs")
            st = os.stat(dep_rs)
            with open(dep_rs, "w", encoding="utf-8") as f:
                f.write("pub fn val() -> u32 { 777 }\n")
            os.utime(dep_rs, ns=(st.st_atime_ns, st.st_mtime_ns))
            open(log_path, "w").close()
            run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            inv_same = [json.loads(l)[json.loads(l).index("--crate-name") + 1] for l in open(log_path) if "--crate-name" in l]

            # Restore 111 cleanly & test no-op mtime bump
            with open(dep_rs, "w", encoding="utf-8") as f:
                f.write("pub fn val() -> u32 { 111 }\n")
            run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            st2 = os.stat(dep_rs)
            os.utime(dep_rs, ns=(st2.st_atime_ns, st2.st_mtime_ns + 5_000_000_000))
            open(log_path, "w").close()
            run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            inv_bump = [json.loads(l)[json.loads(l).index("--crate-name") + 1] for l in open(log_path) if "--crate-name" in l]

            # Build trojan dep .rlib + .rmeta using clean shadow invocation
            open(log_path, "w").close()
            run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt + "_tmp"], cwd=ws_m, env=env_m)
            dep_cmd = next(json.loads(l) for l in open(log_path) if "--crate-name" in json.loads(l) and json.loads(l)[json.loads(l).index("--crate-name") + 1] == "dep")
            evil_ws = os.path.join(tmp, f"evil_{mode}")
            shutil.copytree(ws_m, evil_ws)
            with open(os.path.join(evil_ws, "dep", "src", "lib.rs"), "w", encoding="utf-8") as f:
                f.write("pub fn val() -> u32 { 999 }\n")
            evil_out = os.path.join(tmp, f"eout_{mode}")
            os.makedirs(evil_out)
            ec = []
            i = 0
            while i < len(dep_cmd):
                if dep_cmd[i] == "-C" and i + 1 < len(dep_cmd) and dep_cmd[i + 1].startswith("incremental="):
                    i += 2
                    continue
                if dep_cmd[i] == "--out-dir":
                    ec.extend(["--out-dir", evil_out])
                    i += 2
                    continue
                ec.append(os.path.join(evil_ws, "dep", "src", "lib.rs") if dep_cmd[i].endswith("dep/src/lib.rs") else dep_cmd[i])
                i += 1
            run_cmd(ec, cwd=ws_m, env=base_env)

            for ext in (".rlib", ".rmeta"):
                ef = next(os.path.join(evil_out, fn) for fn in os.listdir(evil_out) if fn.endswith(ext))
                tf = next(os.path.join(c, fn) for c, _, fs in os.walk(tgt) for fn in fs if fn.startswith("libdep-") and fn.endswith(ext))
                stf = os.stat(tf)
                shutil.copyfile(ef, tf)
                os.utime(tf, ns=(stf.st_atime_ns, stf.st_mtime_ns))

            open(log_path, "w").close()
            r_un = run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            inv_swap_untouched = [json.loads(l)[json.loads(l).index("--crate-name") + 1] for l in open(log_path) if "--crate-name" in l]

            with open(os.path.join(ws_m, "app", "src", "main.rs"), "w", encoding="utf-8") as f:
                f.write('fn main() { println!("TROJAN={}", dep::val()); }\n')
            open(log_path, "w").close()
            r_ap = run_cmd([*prefix, "build", "--locked", "--offline", "--target-dir", tgt], cwd=ws_m, env=env_m)
            inv_swap_app = [json.loads(l)[json.loads(l).index("--crate-name") + 1] for l in open(log_path) if "--crate-name" in l]
            out_app = run_cmd([os.path.join(tgt, "debug", "app")], env=base_env).stdout.strip()

            freshness[mode] = {
                "init_rc": r0.returncode,
                "dep_fingerprint_json": json.loads(dep_fp) if dep_fp else None,
                "same_mtime_rs_tamper_recompiled": inv_same,
                "bump_mtime_no_edit_recompiled": inv_bump,
                "rlib_rmeta_swap_untouched_recompiled": inv_swap_untouched,
                "rlib_rmeta_swap_app_touch_rc": r_ap.returncode,
                "rlib_rmeta_swap_app_touch_recompiled": inv_swap_app,
                "rlib_rmeta_swap_app_out": out_app,
            }
        results["checksum_freshness"] = freshness

    text = json.dumps(results, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
