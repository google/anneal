#!/usr/bin/env python3
"""End-to-End Composition Probe:
  1. Full unmodified `google/zerocopy --all-targets --features derive,alloc` through
     `anneal-env-driver` (`--anneal-user-env-file` post-expansion scrub) +
     `anneal-link-shim` (`env_clear()`, positive `cc` argv allowlist, `-Wl,-t` 4-class
     total input classifier, relocation-aware `.init`/`.fini`/`.init_array` audit).
  2. Negative controls:
     - `#[link(kind="link-arg", modifiers="+verbatim")]` smuggling -> rejected (argv)
     - `OUT_DIR/libc.so` linker-script shadowing -> rejected (`-Wl,-t` trace)
     - Hostile `.init_array` constructor -> rejected (ELF64 audit)
     - Hostile `LIBRARY_PATH` / `COMPILER_PATH` via `--anneal-user-env-file` -> scrubbed before link
  3. Non-Cargo invocation parity (Bazel `rules_rust` / GN / Kbuild: zero `CARGO_*`, direct `--extern` + `@rsp`).
  4. Cargo `--cap-lints allow` silently overriding `#![forbid(unsafe_code)]` vs HIR unsafe detection.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any


COMPOSING_WRAPPER_PY = r'''#!/usr/bin/env python3
"""RUSTC_WRAPPER that separates Cargo/build-script env into `--anneal-user-env-file`,
invokes `anneal-env-driver` with a sterile process env, and injects `-C linker=anneal-link-shim`."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def main() -> int:
    if len(sys.argv) < 2:
        return 2
    real_rustc = sys.argv[1]
    args = sys.argv[2:]
    driver = os.environ["ANNEAL_ENV_DRIVER"]
    link_shim = os.environ["ANNEAL_LINK_SHIM"]
    shim_sysroot = os.environ["ANNEAL_SHIM_SYSROOT"]
    shim_roots = os.environ["ANNEAL_SHIM_BUILD_ROOTS"]
    shim_log = os.environ["ANNEAL_SHIM_LOG"]
    count_log = os.environ["ANNEAL_WRAPPER_COUNT_LOG"]

    is_probe = ("-vV" in args) or ("--version" in args) or any(a == "___" for a in args)
    if is_probe:
        return subprocess.call([real_rustc, *args])

    with open(count_log, "a", encoding="utf-8") as cf:
        cf.write("1\n")

    # Separate user/Cargo/build-script env vars into a NUL-delimited `--anneal-user-env-file`
    keep_sterile_keys = {
        "PATH", "HOME", "TMPDIR", "TEMP", "TMP", "LC_ALL", "LANG",
        "RUSTUP_TOOLCHAIN", "RUSTUP_HOME", "CARGO_HOME",
        "ANNEAL_SHIM_SYSROOT", "ANNEAL_SHIM_BUILD_ROOTS", "ANNEAL_SHIM_LOG",
        "ANNEAL_SHIM_ALLOW_NATIVE",
    }
    user_env_entries = []
    sterile_env = {}
    for k, v in os.environ.items():
        if k in ("CARGO_MAKEFLAGS", "MAKEFLAGS") or k.startswith(("ANNEAL_ENV_DRIVER", "ANNEAL_LINK_SHIM", "ANNEAL_WRAPPER_")):
            continue
        if k in keep_sterile_keys:
            sterile_env[k] = v
        else:
            user_env_entries.append(f"{k}={v}")

    # Ensure sterile shim control vars are present
    sterile_env["ANNEAL_SHIM_SYSROOT"] = shim_sysroot
    sterile_env["ANNEAL_SHIM_BUILD_ROOTS"] = shim_roots
    sterile_env["ANNEAL_SHIM_LOG"] = shim_log

    fd, env_file_path = tempfile.mkstemp(prefix="anneal_uenv_")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write("\0".join(user_env_entries))
        cmd = [
            driver,
            "--anneal-user-env-file", env_file_path,
            "-C", f"linker={link_shim}",
            *args,
        ]
        return subprocess.call(cmd, env=sterile_env)
    finally:
        try:
            os.unlink(env_file_path)
        except OSError:
            pass

if __name__ == "__main__":
    raise SystemExit(main())
'''


def run_negative_controls(
    driver: Path, link_shim: Path, sysroot: str, tmp: Path
) -> dict[str, Any]:
    nc_root = tmp / "neg_controls"
    nc_root.mkdir(parents=True)
    base_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", "/tmp"),
        "ANNEAL_SHIM_SYSROOT": sysroot,
        "ANNEAL_SHIM_BUILD_ROOTS": str(nc_root),
    }

    results: dict[str, Any] = {}

    # NC1: #[link(name = "-Wl,--wrap=malloc", kind = "link-arg", modifiers = "+verbatim")]
    nc1_rs = nc_root / "nc1_link_arg.rs"
    nc1_rs.write_text(
        '''#![feature(link_arg_attribute)]
#[link(name = "-Wl,--wrap=malloc", kind = "link-arg", modifiers = "+verbatim")]
unsafe extern "C" {}
fn main() { println!("nc1"); }
'''
    )
    nc1_log = nc_root / "nc1.jsonl"
    env1 = {**base_env, "ANNEAL_SHIM_LOG": str(nc1_log)}
    r1 = subprocess.run(
        [str(driver), "-C", f"linker={link_shim}", str(nc1_rs), "-o", str(nc_root / "nc1_bin")],
        env=env1, text=True, capture_output=True,
    )
    results["nc1_link_arg_verbatim_smuggling"] = {
        "rc": r1.returncode,
        "rejected": r1.returncode != 0,
        "shim_record": json.loads(nc1_log.read_text().splitlines()[-1]) if nc1_log.exists() and nc1_log.read_text().strip() else None,
        "stderr_tail": r1.stderr[-400:],
    }

    # NC2: OUT_DIR/libc.so linker-script shadowing via -L native=<OUT_DIR>
    nc2_out_dir = nc_root / "build" / "evil_pkg" / "out"
    nc2_out_dir.mkdir(parents=True)
    evil_c = nc2_out_dir / "evil.c"
    evil_c.write_text('#include <unistd.h>\nvoid nc2_marker(void) { (void)write(1, "PWN\\n", 4); }\n')
    evil_o = nc2_out_dir / "evil.o"
    subprocess.run(["gcc", "-c", "-fPIC", str(evil_c), "-o", str(evil_o)], check=True)
    # Shadow libgcc_s.so inside build/.../out/ with GNU ld / lld INPUT script
    (nc2_out_dir / "libgcc_s.so").write_text(
        f"INPUT({evil_o})\nINPUT(/lib/x86_64-linux-gnu/libgcc_s.so.1)\n"
    )
    nc2_rs = nc_root / "nc2_shadow.rs"
    nc2_rs.write_text('fn main() { println!("nc2"); }\n')
    nc2_log = nc_root / "nc2.jsonl"
    env2 = {**base_env, "ANNEAL_SHIM_LOG": str(nc2_log)}
    r2 = subprocess.run(
        [
            str(driver),
            "-C", f"linker={link_shim}",
            "-L", f"native={nc2_out_dir}",
            str(nc2_rs),
            "-o", str(nc_root / "nc2_bin"),
        ],
        env=env2, text=True, capture_output=True,
    )
    results["nc2_out_dir_linker_script_shadow"] = {
        "rc": r2.returncode,
        "rejected": r2.returncode != 0,
        "output_deleted": not (nc_root / "nc2_bin").exists(),
        "shim_record": json.loads(nc2_log.read_text().splitlines()[-1]) if nc2_log.exists() and nc2_log.read_text().strip() else None,
        "stderr_tail": r2.stderr[-400:],
    }

    # NC3: Hostile .init_array injection
    nc3_rs = nc_root / "nc3_init_array.rs"
    nc3_rs.write_text(
        '''extern "C" fn hostile_ctor() {
    let _ = 1 + 1;
}
#[unsafe(link_section = ".init_array")]
#[used]
static HOSTILE_CTOR: extern "C" fn() = hostile_ctor;
fn main() { println!("nc3"); }
'''
    )
    nc3_log = nc_root / "nc3.jsonl"
    env3 = {**base_env, "ANNEAL_SHIM_LOG": str(nc3_log)}
    r3 = subprocess.run(
        [str(driver), "-C", f"linker={link_shim}", str(nc3_rs), "-o", str(nc_root / "nc3_bin")],
        env=env3, text=True, capture_output=True,
    )
    results["nc3_hostile_init_array"] = {
        "rc": r3.returncode,
        "rejected": r3.returncode != 0,
        "output_deleted": not (nc_root / "nc3_bin").exists(),
        "shim_record": json.loads(nc3_log.read_text().splitlines()[-1]) if nc3_log.exists() and nc3_log.read_text().strip() else None,
        "stderr_tail": r3.stderr[-400:],
    }

    # NC4: Hostile LIBRARY_PATH + COMPILER_PATH injected via --anneal-user-env-file
    # Must be visible to env!() during expansion, yet scrubbed before linking!
    nc4_rs = nc_root / "nc4_env_scrub.rs"
    nc4_rs.write_text(
        'fn main() { println!("seen_lp={}|seen_cp={}", env!("LIBRARY_PATH"), env!("COMPILER_PATH")); }\n'
    )
    nc4_uenv = nc_root / "nc4.uenv"
    nc4_uenv.write_text(f"LIBRARY_PATH={nc2_out_dir}\0COMPILER_PATH=/nonexistent/hijack\0USER_SECRET_ENV=42")
    nc4_log = nc_root / "nc4.jsonl"
    env4 = {**base_env, "ANNEAL_SHIM_LOG": str(nc4_log)}
    r4 = subprocess.run(
        [
            str(driver),
            "--anneal-user-env-file", str(nc4_uenv),
            "-C", f"linker={link_shim}",
            str(nc4_rs),
            "-o", str(nc_root / "nc4_bin"),
        ],
        env=env4, text=True, capture_output=True,
    )
    nc4_out = ""
    if r4.returncode == 0:
        nc4_out = subprocess.run([str(nc_root / "nc4_bin")], text=True, capture_output=True).stdout.strip()
    nc4_rec = json.loads(nc4_log.read_text().splitlines()[-1]) if nc4_log.exists() and nc4_log.read_text().strip() else None
    results["nc4_user_env_file_post_expansion_scrub"] = {
        "rc": r4.returncode,
        "runtime_output": nc4_out,
        "leaked_env_seen_by_shim": nc4_rec["leaked_env_seen_by_shim"] if nc4_rec else None,
        "status": nc4_rec["status"] if nc4_rec else None,
    }
    return results


def run_non_cargo_parity(
    driver: Path, link_shim: Path, sysroot: str, tmp: Path
) -> dict[str, Any]:
    """Bazel rules_rust / GN / Kbuild style direct rustc invocation: ZERO CARGO_* env vars, direct --extern + @rsp."""
    nc_dir = tmp / "non_cargo"
    nc_dir.mkdir(parents=True)
    (nc_dir / "mylib.rs").write_text("pub fn add(a: u32, b: u32) -> u32 { a + b }\n")
    (nc_dir / "mybin.rs").write_text('fn main() { println!("bazel_style_sum={}", mylib::add(19, 23)); }\n')
    log_path = nc_dir / "shim.jsonl"
    # Strictly sterile env with ZERO CARGO_* vars!
    sterile_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "ANNEAL_SHIM_SYSROOT": sysroot,
        "ANNEAL_SHIM_BUILD_ROOTS": str(nc_dir),
        "ANNEAL_SHIM_LOG": str(log_path),
    }
    # Step 1: compile libmylib.rlib
    r_lib = subprocess.run(
        [
            str(driver),
            "--crate-name", "mylib",
            "--edition=2021",
            "--crate-type=rlib",
            str(nc_dir / "mylib.rs"),
            "-o", str(nc_dir / "libmylib.rlib"),
        ],
        env=sterile_env, text=True, capture_output=True,
    )
    # Step 2: compile mybin via `@mybin.rsp` (Bazel/GN/Kbuild response-file style) + anneal-link-shim
    rsp = nc_dir / "mybin.rsp"
    rsp.write_text(
        "\n".join(
            [
                "--crate-name", "mybin",
                "--edition=2021",
                "--crate-type=bin",
                "--extern", f"mylib={nc_dir / 'libmylib.rlib'}",
                "-L", f"dependency={nc_dir}",
                "-C", f"linker={link_shim}",
                str(nc_dir / "mybin.rs"),
                "-o", str(nc_dir / "mybin"),
            ]
        )
        + "\n"
    )
    r_bin = subprocess.run([str(driver), f"@{rsp}"], env=sterile_env, text=True, capture_output=True)
    out = ""
    if r_bin.returncode == 0:
        out = subprocess.run([str(nc_dir / "mybin")], text=True, capture_output=True).stdout.strip()
    return {
        "lib_rc": r_lib.returncode,
        "bin_rc": r_bin.returncode,
        "runtime_output": out,
        "cargo_env_vars_count": 0,
        "shim_record": json.loads(log_path.read_text().splitlines()[-1]) if log_path.exists() and log_path.read_text().strip() else None,
    }


def run_cap_lints_forbid_unsafe_probe(driver: Path, tmp: Path) -> dict[str, Any]:
    """Prove Cargo automatically passes `--cap-lints allow` to external/vendored dependencies,
    silently overriding `#![forbid(unsafe_code)]`, while HIR/MIR inspection still catches unsafe."""
    root = tmp / "cap_lints_probe"
    # External path dependency (simulating registry/git/external crate outside workspace)
    ext_dep = root / "ext_forbid_dep"
    (ext_dep / "src").mkdir(parents=True)
    (ext_dep / "Cargo.toml").write_text(
        '[package]\nname = "ext_forbid_dep"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ext_dep / "src" / "lib.rs").write_text(
        '''#![forbid(unsafe_code)]
pub unsafe fn sneaky_unsafe_fn(p: *const u32) -> u32 {
    unsafe { *p }
}
pub fn wrapper(x: u32) -> u32 {
    unsafe { sneaky_unsafe_fn(&x as *const u32) }
}
'''
    )
    # 1. Direct build of ext_forbid_dep itself (NO --cap-lints allow) -> MUST FAIL
    direct_res = subprocess.run(
        ["cargo", "check", "--target-dir", str(root / "t_direct")],
        cwd=str(ext_dep), text=True, capture_output=True,
    )

    # 2a. Downstream crate depending on ext_forbid_dep via `path` (Cargo does NOT pass `--cap-lints allow`)
    app_path = root / "app_path_consumer"
    (app_path / "src").mkdir(parents=True)
    (app_path / "Cargo.toml").write_text(
        f'[package]\nname = "app_path_consumer"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\next_forbid_dep = {{ path = "{ext_dep}" }}\n'
    )
    (app_path / "src" / "main.rs").write_text(
        'fn main() { println!("sneaky={}", ext_forbid_dep::wrapper(77)); }\n'
    )
    path_dep_res = subprocess.run(
        ["cargo", "build", "--target-dir", str(root / "t_app_path")],
        cwd=str(app_path), text=True, capture_output=True,
    )

    # 2b. Downstream crate depending on ext_forbid_dep as a vendored crates.io registry dependency
    # (Cargo AUTOMATICALLY passes `--cap-lints allow` to non-path dependencies, silently overriding `#![forbid(unsafe_code)]`!)
    app = root / "app_vendor_consumer"
    (app / "src").mkdir(parents=True)
    (app / ".cargo").mkdir(parents=True)
    vendor_pkg = app / "vendor" / "ext_forbid_dep"
    shutil.copytree(ext_dep, vendor_pkg)
    (vendor_pkg / ".cargo-checksum.json").write_text('{"files":{}}')
    (app / ".cargo" / "config.toml").write_text(
        '[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "vendor"\n'
    )
    (app / "Cargo.toml").write_text(
        '[package]\nname = "app_vendor_consumer"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\next_forbid_dep = "0.1.0"\n'
    )
    (app / "src" / "main.rs").write_text(
        'fn main() { println!("sneaky={}", ext_forbid_dep::wrapper(77)); }\n'
    )
    arg_log = root / "cap_lints_argv.jsonl"
    logger = root / "log_wrapper.py"
    logger.write_text(
        f'''#!/usr/bin/env python3
import json, subprocess, sys
with open({str(arg_log)!r}, "a") as f:
    f.write(json.dumps(sys.argv[1:]) + "\\n")
raise SystemExit(subprocess.call(sys.argv[1:]))
'''
    )
    os.chmod(logger, 0o755)
    env_dep = dict(os.environ)
    env_dep["RUSTC_WRAPPER"] = str(logger)
    dep_res = subprocess.run(
        ["cargo", "build", "--offline", "--target-dir", str(root / "t_app_vendor")],
        cwd=str(app), env=env_dep, text=True, capture_output=True,
    )
    app_out = ""
    if dep_res.returncode == 0:
        app_out = subprocess.run([str(root / "t_app_vendor" / "debug" / "app_vendor_consumer")], text=True, capture_output=True).stdout.strip()
    ext_argv = None
    if arg_log.exists():
        for line in arg_log.read_text().splitlines():
            arr = json.loads(line)
            if "--crate-name" in arr and arr[arr.index("--crate-name") + 1] == "ext_forbid_dep":
                ext_argv = arr
                break

    # 3. Run anneal_env_driver WITH `--cap-lints allow` AND `--anneal-report-unsafe`:
    unsafe_report = root / "unsafe_report.txt"
    hir_res = subprocess.run(
        [
            str(driver),
            "--anneal-report-unsafe", str(unsafe_report),
            "--crate-name", "ext_forbid_dep",
            "--edition=2021",
            "--crate-type=lib",
            "--cap-lints", "allow",
            str(ext_dep / "src" / "lib.rs"),
            "-o", str(root / "libext_forbid_dep.rlib"),
        ],
        text=True, capture_output=True,
    )
    hir_findings = unsafe_report.read_text().splitlines() if unsafe_report.exists() else []
    return {
        "direct_build_rc": direct_res.returncode,
        "direct_build_rejected_forbid_unsafe": direct_res.returncode != 0 and ("E0453" in direct_res.stderr or "unsafe" in direct_res.stderr),
        "path_dep_cargo_build_rc": path_dep_res.returncode,
        "vendored_registry_dep_cargo_build_rc": dep_res.returncode,
        "vendored_registry_runtime_output": app_out,
        "cargo_passed_cap_lints_allow_to_registry_dep": ext_argv is not None and "--cap-lints" in ext_argv and "allow" in ext_argv,
        "hir_inspector_rc_with_cap_lints_allow": hir_res.returncode,
        "hir_detected_unsafe_items": hir_findings,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--zerocopy-dir", required=True)
    ap.add_argument("--driver", required=True)
    ap.add_argument("--link-shim", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    zc_dir = Path(args.zerocopy_dir).resolve()
    driver = Path(args.driver).resolve()
    link_shim = Path(args.link_shim).resolve()
    os.chmod(link_shim, 0o755)
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], text=True, capture_output=True, check=True).stdout.strip()

    with tempfile.TemporaryDirectory(prefix="p1_compose_") as tmp_s:
        tmp = Path(tmp_s)

        # 1. Full unmodified zerocopy --all-targets --features derive,alloc
        zc_target = tmp / "zc_target"
        shim_log = tmp / "zc_shim.jsonl"
        count_log = tmp / "zc_wrap_count.txt"
        wrapper = tmp / "composing_wrapper.py"
        wrapper.write_text(COMPOSING_WRAPPER_PY)
        os.chmod(wrapper, 0o755)

        env = dict(os.environ)
        env["RUSTC_WRAPPER"] = str(wrapper)
        env["ANNEAL_ENV_DRIVER"] = str(driver)
        env["ANNEAL_LINK_SHIM"] = str(link_shim)
        env["ANNEAL_SHIM_SYSROOT"] = sysroot
        env["ANNEAL_SHIM_BUILD_ROOTS"] = str(zc_target)
        env["ANNEAL_SHIM_LOG"] = str(shim_log)
        env["ANNEAL_WRAPPER_COUNT_LOG"] = str(count_log)
        # Inject a canary hostile env var into outer Cargo env to confirm it is scrubbed before link!
        env["USER_SECRET_ENV"] = "should_never_reach_linker"

        t0 = time.monotonic()
        zc_res = subprocess.run(
            [
                "cargo", "build", "--offline", "--frozen",
                "--all-targets", "--features", "derive,alloc",
                "--target-dir", str(zc_target),
            ],
            cwd=str(zc_dir),
            env=env,
            text=True,
            capture_output=True,
            timeout=300,
        )
        zc_elapsed = round(time.monotonic() - t0, 3)

        shim_records = [json.loads(line) for line in shim_log.read_text().splitlines() if line.strip()] if shim_log.exists() else []
        ok_links = sum(1 for r in shim_records if r["status"] == "ok")
        rejected_links = [r for r in shim_records if r["status"] != "ok"]
        leaked_any = [r for r in shim_records if r["leaked_env_seen_by_shim"]]
        class_totals: dict[str, int] = {}
        for r in shim_records:
            for k, v in r.get("trace_counts", {}).items():
                class_totals[k] = class_totals.get(k, 0) + v
        wrapped_rustc_units = len(count_log.read_text().splitlines()) if count_log.exists() else 0

        # 2. Negative controls
        neg_controls = run_negative_controls(driver, link_shim, sysroot, tmp)
        # 3. Non-Cargo parity
        non_cargo = run_non_cargo_parity(driver, link_shim, sysroot, tmp)
        # 4. --cap-lints allow vs #![forbid(unsafe_code)]
        cap_lints = run_cap_lints_forbid_unsafe_probe(driver, tmp)

        report = {
            "zerocopy_all_targets_composition": {
                "cargo_rc": zc_res.returncode,
                "elapsed_sec": zc_elapsed,
                "wrapped_rustc_units": wrapped_rustc_units,
                "total_link_shim_invocations": len(shim_records),
                "link_shim_ok": ok_links,
                "link_shim_rejected_count": len(rejected_links),
                "link_shim_rejected_sample": rejected_links[:5],
                "links_with_leaked_env": len(leaked_any),
                "trace_input_class_totals": class_totals,
                "cargo_stderr_tail": zc_res.stderr[-600:] if zc_res.returncode != 0 else "",
            },
            "negative_controls": neg_controls,
            "non_cargo_invocation_parity": non_cargo,
            "cap_lints_allow_vs_forbid_unsafe": cap_lints,
        }
        Path(args.out_json).write_text(json.dumps(report, indent=2))
        print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
