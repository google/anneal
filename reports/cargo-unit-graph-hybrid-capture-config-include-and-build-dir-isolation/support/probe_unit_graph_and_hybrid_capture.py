#!/usr/bin/env python3
"""Reproducible probe for Cargo `--unit-graph` zero-code-execution audit,
6-crate Cargo feature torture workspace (config rustflags/[env], `links` +
`[target.<triple>.<links>]` override, renamed deps, `--all-targets` + decoupled
host/target shared dep, `no_std` cross-target + custom target JSON, C-archive +
`-Wl,--wrap` symbol hijack), naive per-unit `bwrap` executor failure census, and
Hybrid Two-Phase capture on both the torture workspace and unmodified
`google/zerocopy --all-targets`.

Usage:
  python3 -B probe_unit_graph_and_hybrid_capture.py \
    --nightly-bin /path/to/nightly/bin \
    [--zerocopy-dir /path/to/zerocopy] \
    [--json-out /tmp/p1_ug_hybrid.json]
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HOST_TRIPLE = f"{platform.machine()}-unknown-linux-gnu" if platform.system() == "Linux" else platform.machine()


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def write_text(path: Path, text: str, executable: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    if executable:
        path.chmod(0o755)


def make_clean_env(bin_dir: Path) -> dict[str, str]:
    env: dict[str, str] = {}
    for k in ("HOME", "USER", "PATH", "RUSTUP_HOME", "CARGO_HOME", "TMPDIR", "LANG", "LC_ALL"):
        if k in os.environ:
            env[k] = os.environ[k]
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '/usr/bin:/bin')}"
    return env


def default_nightly_bin() -> Path:
    rh = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup"))
    for cand in sorted((rh / "toolchains").glob(f"nightly-*-{HOST_TRIPLE}"), reverse=True):
        if (cand / "bin" / "cargo").exists():
            return cand / "bin"
    return Path(shutil.which("cargo") or "/usr/bin/cargo").parent


def probe_unit_graph_zero_exec(nightly_bin: Path, tmp: Path) -> dict[str, Any]:
    ws = tmp / "ug_zero_exec"
    markers = tmp / "ug_markers"
    markers.mkdir(parents=True, exist_ok=True)
    brs_marker = markers / "build_rs_ran"
    pm_marker = markers / "proc_macro_ran"
    wrapper_log = markers / "wrapper.jsonl"

    wrapper = markers / "canary_wrapper.py"
    write_text(
        wrapper,
        f"""#!/usr/bin/env python3
import json, os, sys
with open({str(wrapper_log)!r}, "a", encoding="utf-8") as f:
    f.write(json.dumps({{
        "argv": sys.argv[1:],
        "cargo_pkg": os.environ.get("CARGO_PKG_NAME"),
    }}) + "\\n")
os.execvp(sys.argv[1], sys.argv[1:])
""",
        executable=True,
    )

    write_text(ws / "Cargo.toml", '[workspace]\nmembers = ["pm", "app"]\nresolver = "2"\n')
    write_text(ws / ".cargo" / "config.toml", f'[build]\nrustc-wrapper = "{wrapper}"\n')
    write_text(
        ws / "pm" / "Cargo.toml",
        '[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\nproc-macro = true\n',
    )
    write_text(
        ws / "pm" / "src" / "lib.rs",
        f"""extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro]
pub fn canary(_input: TokenStream) -> TokenStream {{
    std::fs::write({json.dumps(str(pm_marker))}, "ran").unwrap();
    "42u32".parse().unwrap()
}}
""",
    )
    write_text(
        ws / "app" / "Cargo.toml",
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\npm = { path = "../pm" }\n',
    )
    write_text(
        ws / "app" / "build.rs",
        f"""fn main() {{
    std::fs::write({json.dumps(str(brs_marker))}, "ran").unwrap();
    println!("cargo::rustc-cfg=canary_brs");
}}
""",
    )
    write_text(ws / "app" / "src" / "lib.rs", "pub fn val() -> u32 { pm::canary!() }\n")

    results: dict[str, Any] = {}
    env = make_clean_env(nightly_bin)
    for subcmd in ("check", "build"):
        for p in (brs_marker, pm_marker, wrapper_log):
            if p.exists():
                p.unlink()
        tdir = tmp / f"ug_target_{subcmd}"
        e = dict(env)
        e["CARGO_TARGET_DIR"] = str(tdir)
        res = run_cmd([str(nightly_bin / "cargo"), subcmd, "-Z", "unstable-options", "--unit-graph"], cwd=ws, env=e)
        calls = [json.loads(l) for l in wrapper_log.read_text().splitlines() if l.strip()] if wrapper_log.exists() else []
        ug = json.loads(res.stdout) if res.returncode == 0 else None
        results[subcmd] = {
            "rc": res.returncode,
            "build_rs_executed": brs_marker.exists(),
            "proc_macro_executed": pm_marker.exists(),
            "wrapper_call_count": len(calls),
            "wrapper_calls": [{"argv_tail": c["argv"][1:], "cargo_pkg": c["cargo_pkg"]} for c in calls],
            "unit_count": len(ug["units"]) if ug else None,
            "target_dir_created": tdir.exists(),
        }

    for p in (brs_marker, pm_marker, wrapper_log):
        if p.exists():
            p.unlink()
    e = dict(env)
    e["CARGO_TARGET_DIR"] = str(tmp / "ug_target_neutralized")
    res_n = run_cmd(
        [str(nightly_bin / "cargo"), "build", "-Z", "unstable-options", "--unit-graph", "--config", 'build.rustc-wrapper=""'],
        cwd=ws,
        env=e,
    )
    results["build_with_wrapper_neutralized"] = {
        "rc": res_n.returncode,
        "build_rs_executed": brs_marker.exists(),
        "proc_macro_executed": pm_marker.exists(),
        "wrapper_executed": wrapper_log.exists(),
    }
    return results


def build_torture_workspace(ws: Path, *, with_links_override: bool) -> None:
    if ws.exists():
        shutil.rmtree(ws)
    ws.mkdir(parents=True, exist_ok=True)
    write_text(
        ws / "Cargo.toml",
        '[workspace]\nmembers = ["shared_dep", "real_dep", "pm", "native_foo", "app", "nostd_crate"]\nresolver = "2"\n\n[profile.dev]\ndebug = 1\n',
    )
    ovr = (
        f'\n[target.{HOST_TRIPLE}.foo]\nrustc-cfg = ["from_links_override"]\nKEY = "val_from_override"\n'
        if with_links_override
        else ""
    )
    write_text(
        ws / ".cargo" / "config.toml",
        f"""[build]
rustflags = ["--cfg=from_build_rf"]

[target.{HOST_TRIPLE}]
rustflags = ["--cfg=from_target_rf"]

[env]
CFG_ENV_VAL = "from_cfg_env"
{ovr}
""",
    )
    write_text(
        ws / "shared_dep" / "Cargo.toml",
        '[package]\nname = "shared_dep"\nversion = "0.1.0"\nedition = "2021"\n\n[features]\nhost_f = []\ntarget_f = []\n',
    )
    write_text(
        ws / "shared_dep" / "src" / "lib.rs",
        """pub fn tag() -> &'static str {
    #[cfg(all(feature = "host_f", feature = "target_f"))]
    { return "both"; }
    #[cfg(all(feature = "host_f", not(feature = "target_f")))]
    { return "host_only"; }
    #[cfg(all(not(feature = "host_f"), feature = "target_f"))]
    { return "target_only"; }
    #[cfg(all(not(feature = "host_f"), not(feature = "target_f")))]
    { return "none"; }
}
""",
    )
    write_text(ws / "real_dep" / "Cargo.toml", '[package]\nname = "real_dep"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(ws / "real_dep" / "src" / "lib.rs", "pub fn answer() -> u32 { 7 }\n")
    write_text(
        ws / "pm" / "Cargo.toml",
        '[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\nproc-macro = true\n\n[dependencies]\nshared_dep = { path = "../shared_dep", features = ["host_f"] }\n',
    )
    write_text(
        ws / "pm" / "src" / "lib.rs",
        'extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro]\npub fn host_tag(_: TokenStream) -> TokenStream { format!("{:?}", shared_dep::tag()).parse().unwrap() }\n',
    )
    write_text(
        ws / "native_foo" / "Cargo.toml",
        '[package]\nname = "native_foo"\nversion = "0.1.0"\nedition = "2021"\nlinks = "foo"\n',
    )
    write_text(
        ws / "native_foo" / "csrc" / "wrap.c",
        "#include <stdint.h>\nuint32_t c_helper(void) { return 10; }\nuint32_t __wrap_hooked_target(void) { return 999; }\n",
    )
    write_text(
        ws / "native_foo" / "build.rs",
        """use std::{env, path::PathBuf, process::Command};
fn main() {
    if let Ok(m) = env::var("FOO_MARKER_PATH") {
        let _ = std::fs::write(m, "ran");
    }
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let obj = out_dir.join("wrap.o");
    let lib = out_dir.join("libwrapfoo.a");
    assert!(Command::new("gcc").args(["-c", "-fPIC", "csrc/wrap.c", "-o"]).arg(&obj).status().unwrap().success());
    assert!(Command::new("ar").args(["rcs"]).arg(&lib).arg(&obj).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", out_dir.display());
    println!("cargo::rustc-link-lib=static=wrapfoo");
    println!("cargo::metadata=KEY=val_from_brs");
    println!("cargo::rustc-cfg=from_foo_brs");
    println!("cargo::rustc-env=FOO_ENV=from_foo_brs");
}
""",
    )
    write_text(
        ws / "native_foo" / "src" / "lib.rs",
        """#[cfg(not(from_links_override))]
extern "C" { pub fn c_helper() -> u32; }
pub fn foo_mode() -> &'static str {
    #[cfg(from_links_override)] { return "links_override"; }
    #[cfg(all(not(from_links_override), from_foo_brs))] { return env!("FOO_ENV"); }
    #[cfg(all(not(from_links_override), not(from_foo_brs)))] { return "missing_brs"; }
}
pub fn call_c() -> u32 {
    #[cfg(not(from_links_override))] unsafe { c_helper() }
    #[cfg(from_links_override)] { 0 }
}
""",
    )
    write_text(ws / "nostd_crate" / "Cargo.toml", '[package]\nname = "nostd_crate"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(ws / "nostd_crate" / "src" / "lib.rs", "#![no_std]\npub fn add_no_std(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n")
    write_text(
        ws / "app" / "Cargo.toml",
        """[package]
name = "app"
version = "0.1.0"
edition = "2021"

[dependencies]
shared_dep = { path = "../shared_dep", features = ["target_f"] }
renamed_dep = { package = "real_dep", path = "../real_dep" }
pm = { path = "../pm" }
native_foo = { path = "../native_foo" }
""",
    )
    write_text(
        ws / "app" / "build.rs",
        """use std::env;
fn main() {
    let dep_key = env::var("DEP_FOO_KEY").unwrap_or_else(|_| "MISSING_DEP_FOO_KEY".to_string());
    println!("cargo::rustc-env=APP_SEEN_DEP_FOO_KEY={dep_key}");
    if dep_key == "val_from_brs" {
        println!("cargo::rustc-link-arg=-Wl,--wrap=hooked_target");
    }
    let out_dir = env::var("OUT_DIR").unwrap();
    std::fs::write(format!("{out_dir}/gen.rs"), "pub const GEN_MAGIC: u32 = 123;\\n").unwrap();
}
""",
    )
    write_text(
        ws / "app" / "src" / "lib.rs",
        """include!(concat!(env!("OUT_DIR"), "/gen.rs"));
#[no_mangle]
#[inline(never)]
pub extern "C" fn hooked_target() -> u32 { 42 }
pub fn summary() -> String {
    format!(
        "rf_build={}|rf_target={}|cfg_env={}|dep_key={}|host={}|target={}|ren={}|fmode={}|cval={}|gen={GEN_MAGIC}|hooked={}",
        cfg!(from_build_rf), cfg!(from_target_rf),
        option_env!("CFG_ENV_VAL").unwrap_or("NONE"), env!("APP_SEEN_DEP_FOO_KEY"),
        pm::host_tag!(), shared_dep::tag(), renamed_dep::answer(),
        native_foo::foo_mode(), native_foo::call_c(), hooked_target()
    )
}
#[cfg(test)]
mod tests {
    #[test]
    fn unit_test_summary() { assert!(super::summary().contains("ren=7")); }
}
""",
    )
    write_text(ws / "app" / "src" / "main.rs", 'fn main() { println!("{}", app::summary()); }\n')
    write_text(ws / "app" / "examples" / "demo.rs", 'fn main() { println!("EXAMPLE:{}", app::summary()); }\n')
    write_text(ws / "app" / "tests" / "integ.rs", '#[test]\nfn integ_check() { assert!(app::summary().contains("gen=123")); }\n')


def run_naive_unit_graph_executor(
    ws: Path, ug: dict[str, Any], meta: dict[str, Any], nightly_bin: Path, out_dir: Path, *, disambiguate: bool
) -> dict[str, Any]:
    pkg_by_id = {p["id"]: p for p in meta["packages"]}
    units = ug["units"]
    visited = [0] * len(units)
    order: list[int] = []

    def dfs(u: int) -> None:
        if visited[u]:
            return
        visited[u] = 1
        for dep in units[u].get("dependencies", []):
            dfs(dep["index"])
        order.append(u)

    for r in ug["roots"]:
        dfs(r)

    if out_dir.exists():
        shutil.rmtree(out_dir)
    deps_dir = out_dir / "deps"
    deps_dir.mkdir(parents=True, exist_ok=True)
    rustc = str(nightly_bin / "rustc")

    built: dict[int, Path] = {}
    brs: dict[int, dict[str, Any]] = {}
    failures: list[dict[str, Any]] = []
    collisions: list[str] = []

    for idx in order:
        u = units[idx]
        pkg = pkg_by_id[u["pkg_id"]]
        target = u["target"]
        mode = u["mode"]
        cn = target["name"].replace("-", "_")
        kind = target["kind"][0]

        if mode == "run-custom-build":
            brs_bin = next((built.get(d["index"]) for d in u["dependencies"] if units[d["index"]]["target"]["kind"][0] == "custom-build"), None)
            if not brs_bin or not brs_bin.exists():
                failures.append({"unit": idx, "pkg": pkg["name"], "mode": mode, "reason": "missing compiled custom-build binary"})
                continue
            uout = out_dir / "build" / f"{pkg['name']}_{idx}" / "out"
            uout.mkdir(parents=True, exist_ok=True)
            r = run_cmd(
                [
                    "bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
                    "--ro-bind", str(ws), str(ws), "--bind", str(out_dir), str(out_dir), "--unshare-net",
                    "--chdir", str(Path(pkg["manifest_path"]).parent), str(brs_bin),
                ],
                env={
                    "PATH": f"{nightly_bin}:/usr/bin:/bin",
                    "OUT_DIR": str(uout),
                    "CARGO_MANIFEST_DIR": str(Path(pkg["manifest_path"]).parent),
                    "TARGET": u["platform"] or HOST_TRIPLE,
                    "HOST": HOST_TRIPLE,
                    "RUSTC": rustc,
                },
            )
            if r.returncode != 0:
                failures.append({"unit": idx, "pkg": pkg["name"], "mode": mode, "rc": r.returncode, "stderr": r.stderr[:240]})
                continue
            cfgs, envs, ls, ll, la = [], {}, [], [], []
            for line in r.stdout.splitlines():
                for pfx in ("cargo::", "cargo:"):
                    if line.startswith(pfx):
                        rest = line[len(pfx):]
                        if rest.startswith("rustc-cfg="): cfgs.append(rest[10:])
                        elif rest.startswith("rustc-env="):
                            k, _, v = rest[10:].partition("=")
                            envs[k] = v
                        elif rest.startswith("rustc-link-search="): ls.append(rest[18:])
                        elif rest.startswith("rustc-link-lib="): ll.append(rest[15:])
                        elif rest.startswith("rustc-link-arg="): la.append(rest[15:])
                        break
            brs[idx] = {"out_dir": uout, "cfgs": cfgs, "envs": envs, "ls": ls, "ll": ll, "la": la}
            continue

        sfx = f"-u{idx}" if disambiguate else ""
        cmd = [
            "bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
            "--ro-bind", str(ws), str(ws), "--bind", str(out_dir), str(out_dir), "--unshare-net",
            "--chdir", str(ws), rustc, "--crate-name", cn, f"--edition={target['edition']}", target["src_path"],
            "-L", f"dependency={deps_dir}", "--out-dir", str(deps_dir),
        ]
        if disambiguate:
            cmd.extend(["-C", f"metadata=u{idx}", "-C", f"extra-filename={sfx}"])
        if mode == "test": cmd.append("--test")
        elif kind == "lib": cmd.extend(["--crate-type", "lib"])
        elif kind == "proc-macro": cmd.extend(["--crate-type", "proc-macro", "--extern", "proc_macro"])
        else: cmd.extend(["--crate-type", "bin"])
        if u["platform"] is not None:
            cmd.extend(["--target", u["platform"]])
        for feat in u.get("features", []):
            cmd.extend(["--cfg", f'feature="{feat}"'])

        ce = {
            "PATH": f"{nightly_bin}:/usr/bin:/bin",
            "CARGO_MANIFEST_DIR": str(Path(pkg["manifest_path"]).parent),
            "CARGO_PKG_NAME": pkg["name"],
            "CARGO_PKG_VERSION": pkg["version"],
        }
        missing = False
        for dep in u.get("dependencies", []):
            di = dep["index"]
            if units[di]["mode"] == "run-custom-build":
                bo = brs.get(di)
                if bo:
                    ce["OUT_DIR"] = str(bo["out_dir"])
                    ce.update(bo["envs"])
                    for c in bo["cfgs"]: cmd.extend(["--cfg", c])
                    for x in bo["ls"]: cmd.extend(["-L", x])
                    for x in bo["ll"]: cmd.extend(["-l", x])
                    if kind in ("bin", "example", "test") or mode == "test":
                        for x in bo["la"]: cmd.extend(["-C", f"link-arg={x}"])
            else:
                art = built.get(di)
                if art and art.exists():
                    cmd.extend(["--extern", f"{dep['extern_crate_name']}={art}"])
                else:
                    missing = True
        if missing:
            failures.append({"unit": idx, "pkg": pkg["name"], "target": target["name"], "mode": mode, "reason": "upstream dep failed"})
            continue

        if mode == "test" or kind in ("bin", "example", "custom-build"):
            expected = deps_dir / f"{cn}{sfx}"
        elif kind == "proc-macro":
            expected = deps_dir / f"lib{cn}{sfx}.so"
        else:
            expected = deps_dir / f"lib{cn}{sfx}.rlib"
        if expected.exists():
            collisions.append(f"unit {idx} ({pkg['name']} features={u['features']}) overwrites {expected.name}")

        r = run_cmd(cmd, env=ce)
        if r.returncode != 0:
            failures.append({"unit": idx, "pkg": pkg["name"], "target": target["name"], "mode": mode, "rc": r.returncode, "stderr": r.stderr[:240]})
        else:
            built[idx] = expected

    app_bins = [
        p for i, p in built.items()
        if units[i]["target"]["name"] == "app" and units[i]["target"]["kind"] == ["bin"] and units[i]["mode"] == "build"
    ]
    app_stdout = run_cmd([str(app_bins[0])]).stdout.strip() if app_bins else None
    return {
        "total_units": len(units),
        "failed_count": len(failures),
        "collisions": collisions,
        "failures_sample": failures[:5],
        "app_bin_stdout": app_stdout,
    }


def run_hybrid_two_phase(
    ws: Path, nightly_bin: Path, tmp: Path, label: str, cargo_args: list[str], *, offline: bool = False
) -> dict[str, Any]:
    dep_target = tmp / f"hp1_{label}"
    p2_root = tmp / f"hp2_{label}"
    rec_dir = tmp / f"hrec_{label}"
    for d in (dep_target, p2_root, rec_dir):
        if d.exists():
            for r, _, fs in os.walk(d):
                os.chmod(r, 0o755)
                for fn in fs:
                    try: os.chmod(os.path.join(r, fn), 0o644)
                    except OSError: pass
            shutil.rmtree(d)
        d.mkdir(parents=True, exist_ok=True)

    rec_log = rec_dir / "units.jsonl"
    wrapper = rec_dir / "rec_wrapper.py"
    write_text(
        wrapper,
        f"""#!/usr/bin/env python3
import json, os, sys
argv = sys.argv[1:]
is_primary = os.environ.get("CARGO_PRIMARY_PACKAGE") == "1"
cn = None; ctypes = []
for i, a in enumerate(argv):
    if a == "--crate-name" and i + 1 < len(argv): cn = argv[i + 1]
    elif a.startswith("--crate-name="): cn = a.split("=", 1)[1]
    elif a == "--crate-type" and i + 1 < len(argv): ctypes.append(argv[i + 1])
    elif a.startswith("--crate-type="): ctypes.append(a.split("=", 1)[1])
is_probe = any(a in ("-vV", "--version") or a.startswith("--print") for a in argv[1:])
if is_primary and not is_probe and cn != "build_script_build" and "proc-macro" not in ctypes:
    safe_env = {{k: v for k, v in os.environ.items() if not k.startswith(("LD_", "DYLD_", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"))}}
    with open({str(rec_log)!r}, "a", encoding="utf-8") as f:
        f.write(json.dumps({{"argv": argv, "cwd": os.getcwd(), "crate_name": cn, "crate_types": ctypes, "env": safe_env}}) + "\\n")
os.execvp(argv[0], argv)
""",
        executable=True,
    )

    t0 = time.monotonic()
    cmd_p1 = [
        "bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
        "--bind", str(dep_target), str(dep_target), "--bind", str(rec_dir), str(rec_dir),
        "--ro-bind", str(ws), str(ws), "--unshare-net", "--chdir", str(ws),
        str(nightly_bin / "cargo"), *cargo_args,
    ]
    if offline:
        cmd_p1.append("--offline")
    e1 = make_clean_env(nightly_bin)
    e1["CARGO_TARGET_DIR"] = str(dep_target)
    e1["RUSTC_WRAPPER"] = str(wrapper)
    r1 = run_cmd(cmd_p1, env=e1)
    t1 = time.monotonic()

    recorded = [json.loads(l) for l in rec_log.read_text().splitlines() if l.strip()] if rec_log.exists() else []
    # Freeze dep_target read-only (0555/0444)
    for r, _, fs in os.walk(dep_target, topdown=False):
        for fn in fs:
            p = os.path.join(r, fn)
            if not os.path.islink(p):
                os.chmod(p, os.stat(p).st_mode & ~0o222)
        os.chmod(r, 0o555)

    t2 = time.monotonic()
    ok = 0
    fail = 0
    for idx, rec in enumerate(recorded):
        uout = p2_root / f"u_{idx}_{rec['crate_name']}"
        uout.mkdir(parents=True, exist_ok=True)
        argv = rec["argv"]
        new_argv: list[str] = []
        i = 0
        while i < len(argv):
            a = argv[i]
            if a == "--out-dir" and i + 1 < len(argv):
                new_argv.extend(["--out-dir", str(uout)]); i += 2; continue
            if a.startswith("--out-dir="):
                new_argv.append(f"--out-dir={uout}"); i += 1; continue
            if a == "-o" and i + 1 < len(argv):
                new_argv.extend(["-o", str(uout / Path(argv[i + 1]).name)]); i += 2; continue
            if a.startswith("--emit="):
                parts = []
                for p in a[7:].split(","):
                    if "=" in p:
                        k, oldp = p.split("=", 1)
                        parts.append(f"{k}={uout / Path(oldp).name}")
                    else:
                        parts.append(p)
                new_argv.append("--emit=" + ",".join(parts)); i += 1; continue
            if a == "-C" and i + 1 < len(argv) and argv[i + 1].startswith("incremental="):
                i += 2; continue
            if a.startswith("-Cincremental="):
                i += 1; continue
            new_argv.append(a); i += 1
        r2 = run_cmd(
            [
                "bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
                "--ro-bind", str(dep_target), str(dep_target), "--ro-bind", str(ws), str(ws),
                "--bind", str(uout), str(uout), "--unshare-net", "--chdir", rec["cwd"], *new_argv,
            ],
            env=rec["env"],
        )
        if r2.returncode == 0:
            ok += 1
        else:
            fail += 1
    t3 = time.monotonic()

    for r, _, fs in os.walk(dep_target):
        os.chmod(r, 0o755)
        for fn in fs:
            p = os.path.join(r, fn)
            if not os.path.islink(p):
                try: os.chmod(p, 0o644)
                except OSError: pass

    return {
        "phase1_rc": r1.returncode,
        "phase1_sec": round(t1 - t0, 3),
        "recorded_units": len(recorded),
        "phase2_sec": round(t3 - t2, 3),
        "phase2_ok": ok,
        "phase2_fail": fail,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nightly-bin", type=Path, default=default_nightly_bin())
    parser.add_argument("--zerocopy-dir", type=Path, default=None)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix="probe_ug_hybrid_") as td:
        tmp = Path(td)
        out: dict[str, Any] = {}
        out["unit_graph_zero_exec"] = probe_unit_graph_zero_exec(args.nightly_bin, tmp)

        ws_norm = tmp / "torture_normal"
        ws_ovr = tmp / "torture_override"
        build_torture_workspace(ws_norm, with_links_override=False)
        build_torture_workspace(ws_ovr, with_links_override=True)
        env = make_clean_env(args.nightly_bin)
        cargo = str(args.nightly_bin / "cargo")
        rustc = str(args.nightly_bin / "rustc")

        for name, ws in (("normal", ws_norm), ("links_override", ws_ovr)):
            marker = tmp / f"foo_marker_{name}"
            e = dict(env)
            e["CARGO_TARGET_DIR"] = str(tmp / f"gt_{name}")
            e["FOO_MARKER_PATH"] = str(marker)
            bld = run_cmd([cargo, "build", "-p", "app", "--all-targets"], cwd=ws, env=e)
            app_bin = Path(e["CARGO_TARGET_DIR"]) / "debug" / "app"
            app_out = run_cmd([str(app_bin)]).stdout.strip() if app_bin.exists() else None
            ug = json.loads(run_cmd([cargo, "build", "-p", "app", "--all-targets", "-Z", "unstable-options", "--unit-graph"], cwd=ws, env=e).stdout)
            meta = json.loads(run_cmd([cargo, "metadata", "--format-version", "1", "--no-deps"], cwd=ws, env=e).stdout)
            out[f"torture_{name}"] = {
                "ground_truth_rc": bld.returncode,
                "ground_truth_app_stdout": app_out,
                "native_foo_build_rs_ran": marker.exists(),
                "ug_unit_count": len(ug["units"]),
                "ug_has_run_custom_build_for_foo": any("native_foo" in u["pkg_id"] and u["mode"] == "run-custom-build" for u in ug["units"]),
                "ug_has_custom_build_bin_for_foo": any("native_foo" in u["pkg_id"] and u["target"]["kind"] == ["custom-build"] and u["mode"] == "build" for u in ug["units"]),
                "naive_raw": run_naive_unit_graph_executor(ws, ug, meta, args.nightly_bin, tmp / f"naive_raw_{name}", disambiguate=False),
                "naive_disambiguated": run_naive_unit_graph_executor(ws, ug, meta, args.nightly_bin, tmp / f"naive_dis_{name}", disambiguate=True),
            }

        # Custom target JSON + built-in riscv64 no_std
        spec = json.loads(run_cmd([rustc, "-Z", "unstable-options", "--target=riscv64gc-unknown-none-elf", "--print", "target-spec-json"], env=env).stdout)
        spec.pop("is-builtin", None)
        cjson = tmp / "custom-riscv64.json"
        write_text(cjson, json.dumps(spec, indent=2))
        e_cj = dict(env)
        e_cj["CARGO_TARGET_DIR"] = str(tmp / "t_cj")
        ug_cj = run_cmd([cargo, "build", "-p", "nostd_crate", "-Z", "unstable-options", "-Z", "json-target-spec", "--target", str(cjson), "--unit-graph"], cwd=ws_norm, env=e_cj)
        out["custom_target_json"] = {
            "ug_rc": ug_cj.returncode,
            "ug_platform_is_json_path": str(cjson) in (json.loads(ug_cj.stdout)["units"][0]["platform"] or "") if ug_cj.returncode == 0 else False,
        }

        out["hybrid_torture_normal"] = run_hybrid_two_phase(ws_norm, args.nightly_bin, tmp, "norm", ["build", "--workspace", "--exclude", "nostd_crate", "--all-targets"])
        out["hybrid_torture_override"] = run_hybrid_two_phase(ws_ovr, args.nightly_bin, tmp, "ovr", ["build", "--workspace", "--exclude", "nostd_crate", "--all-targets"])
        out["hybrid_torture_riscv"] = run_hybrid_two_phase(ws_norm, args.nightly_bin, tmp, "riscv", ["build", "-p", "nostd_crate", "--target", "riscv64gc-unknown-none-elf"])
        if args.zerocopy_dir and args.zerocopy_dir.exists():
            out["hybrid_zerocopy_all_targets"] = run_hybrid_two_phase(
                args.zerocopy_dir, args.nightly_bin, tmp, "zc",
                ["check", "--all-targets", "--features", "__internal_use_only_features_that_work_on_stable"],
                offline=True,
            )

        text = json.dumps(out, indent=2)
        if args.json_out:
            args.json_out.write_text(text + "\n", encoding="utf-8")
        print(text)

        # Assertions
        assert not out["unit_graph_zero_exec"]["check"]["build_rs_executed"]
        assert not out["unit_graph_zero_exec"]["check"]["proc_macro_executed"]
        assert out["unit_graph_zero_exec"]["check"]["wrapper_call_count"] > 0
        assert not out["unit_graph_zero_exec"]["build_with_wrapper_neutralized"]["wrapper_executed"]
        assert out["torture_normal"]["native_foo_build_rs_ran"] is True
        assert out["torture_links_override"]["native_foo_build_rs_ran"] is False
        assert out["hybrid_torture_normal"]["phase2_fail"] == 0 and out["hybrid_torture_normal"]["phase2_ok"] > 0
        assert out["hybrid_torture_override"]["phase2_fail"] == 0 and out["hybrid_torture_override"]["phase2_ok"] > 0
        assert out["hybrid_torture_riscv"]["phase2_fail"] == 0 and out["hybrid_torture_riscv"]["phase2_ok"] == 1
        if "hybrid_zerocopy_all_targets" in out:
            assert out["hybrid_zerocopy_all_targets"]["phase1_rc"] == 0
            assert out["hybrid_zerocopy_all_targets"]["phase2_fail"] == 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
