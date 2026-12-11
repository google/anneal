#!/usr/bin/env python3
"""Standalone probe recording Cargo 1.102 emitted rustc and linker flag unions across all profiles and crate types."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path


def resolve_tool(arg: str | None, tool: str) -> str:
    if arg:
        return arg
    try:
        return subprocess.check_output(["rustup", "+nightly", "which", tool], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        found = shutil.which(tool)
        if not found:
            raise SystemExit(f"unable to locate {tool}; pass --{tool}")
        return found


def create_logging_wrappers(wrap_dir: Path, rustc_bin: str) -> tuple[Path, Path, Path, Path]:
    wrap_dir.mkdir(parents=True, exist_ok=True)
    rustc_log = wrap_dir / "rustc_invocations.jsonl"
    linker_log = wrap_dir / "linker_invocations.jsonl"

    rustc_wrapper = wrap_dir / "rustc_logger.py"
    rustc_wrapper.write_text(
        f"""#!/usr/bin/env python3
import json, os, sys
log_path = os.environ["PROBE_RUSTC_LOG"]
scenario = os.environ.get("PROBE_SCENARIO", "unknown")
rustc_bin = "{rustc_bin}"
args = sys.argv[2:]
argfile_samples = {{}}
for a in args:
    if a.startswith("@") and len(a) > 1:
        try:
            with open(a[1:], "r", errors="replace") as f:
                lines = f.read().splitlines()
            argfile_samples[a] = {{"line_count": len(lines), "first_5": lines[:5]}}
        except OSError as e:
            argfile_samples[a] = {{"error": str(e)}}
with open(log_path, "a") as f:
    f.write(json.dumps({{"scenario": scenario, "args": args, "argfiles": argfile_samples}}) + "\\n")
os.execv(rustc_bin, [rustc_bin] + args)
"""
    )
    rustc_wrapper.chmod(0o755)

    linker_wrapper = wrap_dir / "linker_logger.py"
    linker_wrapper.write_text(
        """#!/usr/bin/env python3
import json, os, shutil, sys
log_path = os.environ["PROBE_LINKER_LOG"]
scenario = os.environ.get("PROBE_SCENARIO", "unknown")
args = sys.argv[1:]
argfile_samples = {}
for a in args:
    if a.startswith("@") and len(a) > 1:
        try:
            with open(a[1:], "r", errors="replace") as f:
                lines = f.read().splitlines()
            argfile_samples[a] = {"line_count": len(lines), "first_5": lines[:5]}
        except OSError as e:
            argfile_samples[a] = {"error": str(e)}
with open(log_path, "a") as f:
    f.write(json.dumps({"scenario": scenario, "args": args, "argfiles": argfile_samples}) + "\\n")
cc = shutil.which("cc") or "/usr/bin/cc"
os.execv(cc, [cc] + args)
"""
    )
    linker_wrapper.chmod(0o755)
    return rustc_wrapper, linker_wrapper, rustc_log, linker_log


def normalize_pair(flag: str, val: str) -> str:
    if flag == "-C":
        if "=" in val:
            k, v = val.split("=", 1)
            if k in ("metadata", "extra-filename"):
                return f"-C {k}=<HASH>"
            if k in ("linker", "incremental"):
                return f"-C {k}=<PATH>"
            if k == "link-arg":
                if v.startswith("-Wl,--defsym=S"):
                    return "-C link-arg=-Wl,--defsym=<SYM>"
                return f"-C link-arg={v}" if v.startswith("-Wl,") else "-C link-arg=<ARG>"
            return f"-C {k}={v}"
        return f"-C {val}"
    if flag == "-L":
        return f"-L {val.split('=', 1)[0]}=<DIR>" if "=" in val else "-L <DIR>"
    if flag == "-l":
        return f"-l {val}"
    if flag == "--extern":
        if "=" in val:
            name, _ = val.split("=", 1)
            return f"--extern {name.split(':', 1)[0]}:<CRATE>=<PATH>" if ":" in name else "--extern <CRATE>=<PATH>"
        return f"--extern {val}"
    if flag in ("--out-dir", "-o", "--sysroot"):
        return f"{flag} <PATH>"
    if flag == "--crate-name":
        return f"--crate-name {val}" if val.startswith(("build_script_", "metabuild_")) else "--crate-name <NAME>"
    if flag == "--cfg":
        return '--cfg feature="<FEAT>"' if val.startswith("feature=") else (
            "--cfg <USER_CFG>" if (val.startswith("custom_") or (val.startswith("p") and "_" in val)) else f"--cfg {val}"
        )
    if flag == "--check-cfg":
        return "--check-cfg cfg(feature, ...)" if val.startswith("cfg(feature,") else (
            "--check-cfg <CFG_SPEC>" if val.startswith(("cfg(docsrs", "cfg(custom")) else f"--check-cfg {val}"
        )
    if flag == "--emit":
        return "--emit=" + ",".join(p.split("=", 1)[0] + ("=<PATH>" if "=" in p else "") for p in val.split(","))
    return f"{flag} {val}".strip()


def normalize_rustc_args(args: list[str]) -> list[str]:
    flags = []
    i = 0
    two_arg = {
        "-C", "-L", "-l", "--extern", "--cfg", "--check-cfg", "--crate-name", "--crate-type",
        "--edition", "--emit", "--out-dir", "-o", "--error-format", "--json", "--diagnostic-width",
        "--cap-lints", "--target", "--remap-path-prefix", "--sysroot", "-W", "-A", "-D", "-F",
        "--warn", "--allow", "--deny", "--forbid", "--force-warn", "-Z", "--print",
    }
    while i < len(args):
        a = args[i]
        if a in two_arg:
            flags.append(normalize_pair(a, args[i + 1] if i + 1 < len(args) else ""))
            i += 2
            continue
        if a.startswith("@"):
            flags.append("@<ARGFILE>")
        elif a.startswith("--"):
            flags.append(normalize_pair(*a.split("=", 1)) if "=" in a else a)
        elif a.startswith("-"):
            flags.append(normalize_pair(a[:2], a[2:]) if len(a) > 2 and a[:2] in ("-C", "-L", "-l", "-Z", "-W", "-A", "-D", "-F") else a)
        i += 1
    return flags


def normalize_linker_args(args: list[str]) -> list[str]:
    out = []
    i = 0
    while i < len(args):
        a = args[i]
        if a.startswith("@"):
            out.append("@<LINKER_ARGFILE>")
        elif a == "-o":
            out.append("-o <OUT>")
            i += 2
            continue
        elif a == "-L":
            out.append("-L <DIR>")
            i += 2
            continue
        elif a.startswith("-L"):
            out.append("-L<DIR>")
        elif a.startswith("-B"):
            out.append("-B<RUST_TOOLCHAIN>/.../bin/gcc-ld" if "gcc-ld" in a else "-B<DIR>")
        elif a.startswith("-Wl,--version-script="):
            out.append("-Wl,--version-script=<TMP>")
        elif a.startswith("-Wl,-rpath,"):
            out.append("-Wl,-rpath,<DIR>")
        elif a.startswith("-Wl,--defsym=S"):
            out.append("-Wl,--defsym=<SYM>")
        elif a.startswith("-"):
            out.append(a)
        elif a.endswith((".o", ".rlib", ".a", ".so")):
            out.append(f"<INPUT{Path(a).suffix}>")
        i += 1
    return out


def build_matrix_workspace(ws: Path) -> None:
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "Cargo.toml").write_text(
        '[workspace]\nresolver = "2"\nmembers = ["pm", "native_cpp", "custom_bscript", "mb_driver", "mb_consumer", "app"]\n'
    )
    (ws / "pm/src").mkdir(parents=True)
    (ws / "pm/Cargo.toml").write_text('[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2024"\n[lib]\nproc-macro = true\n')
    (ws / "pm/src/lib.rs").write_text('extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro]\npub fn answer(_: TokenStream) -> TokenStream { "42u32".parse().unwrap() }\n')

    (ws / "native_cpp/src").mkdir(parents=True)
    (ws / "native_cpp/Cargo.toml").write_text('[package]\nname = "native_cpp"\nversion = "0.1.0"\nedition = "2024"\nlinks = "foo"\n')
    (ws / "native_cpp/build.rs").write_text(
        """use std::{env, fs, path::PathBuf, process::Command};
fn main() {
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    let c_src = out.join("helper.c");
    let cpp_src = out.join("helper_cpp.cc");
    fs::write(&c_src, "int c_add(int a, int b) { return a + b; }\\n").unwrap();
    fs::write(&cpp_src, "#include <vector>\\nextern \\"C\\" int cpp_sum(int n) { std::vector<int> v(n, 2); int s = 0; for (int x : v) s += x; return s; }\\n").unwrap();
    let (c_obj, cpp_obj, lib_a) = (out.join("helper.o"), out.join("helper_cpp.o"), out.join("libnativecpp.a"));
    assert!(Command::new("gcc").args(["-c", "-fPIC"]).arg(&c_src).arg("-o").arg(&c_obj).status().unwrap().success());
    assert!(Command::new("g++").args(["-c", "-fPIC"]).arg(&cpp_src).arg("-o").arg(&cpp_obj).status().unwrap().success());
    assert!(Command::new("ar").args(["rcs"]).arg(&lib_a).arg(&c_obj).arg(&cpp_obj).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=nativecpp");
    println!("cargo::rustc-link-lib=stdc++");
    println!("cargo::metadata=CPP_TAG=from_native_cpp");
    println!("cargo::rustc-check-cfg=cfg(native_cpp_ready)");
    println!("cargo::rustc-cfg=native_cpp_ready");
    println!("cargo::rustc-env=NATIVE_CPP_ENV=ok");
}
"""
    )
    (ws / "native_cpp/src/lib.rs").write_text(
        'unsafe extern "C" { fn c_add(a: i32, b: i32) -> i32; fn cpp_sum(n: i32) -> i32; }\n'
        'pub fn call_native(x: i32) -> i32 { unsafe { c_add(x, cpp_sum(3)) } }\n'
    )

    (ws / "custom_bscript/src").mkdir(parents=True)
    (ws / "custom_bscript/Cargo.toml").write_text('[package]\nname = "custom_bscript"\nversion = "0.1.0"\nedition = "2024"\nbuild = "make.rs"\n')
    (ws / "custom_bscript/make.rs").write_text('fn main() { println!("cargo::rustc-env=CUSTOM_BS_RAN=1"); }\n')
    (ws / "custom_bscript/src/lib.rs").write_text('pub fn tag() -> &\'static str { env!("CUSTOM_BS_RAN") }\n')

    (ws / "mb_driver/src").mkdir(parents=True)
    (ws / "mb_driver/Cargo.toml").write_text('[package]\nname = "mb_driver"\nversion = "0.1.0"\nedition = "2024"\n')
    (ws / "mb_driver/src/lib.rs").write_text('pub fn metabuild() { println!("cargo::rustc-env=METABUILD_RAN=yes"); }\n')

    (ws / "mb_consumer/src").mkdir(parents=True)
    (ws / "mb_consumer/Cargo.toml").write_text(
        'cargo-features = ["metabuild"]\n[package]\nname = "mb_consumer"\nversion = "0.1.0"\nedition = "2024"\nmetabuild = ["mb_driver"]\n'
        '[build-dependencies]\nmb_driver = { path = "../mb_driver" }\n'
    )
    (ws / "mb_consumer/src/lib.rs").write_text('pub fn mb_val() -> &\'static str { env!("METABUILD_RAN") }\n')

    (ws / "app/src").mkdir(parents=True)
    (ws / "app/benches").mkdir(parents=True)
    (ws / "app/Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n'
        '[dependencies]\npm = { path = "../pm" }\nnative_cpp = { path = "../native_cpp" }\n'
        'custom_bscript = { path = "../custom_bscript" }\nmb_consumer = { path = "../mb_consumer" }\n'
        '[lints.rust]\ndead_code = "allow"\nunsafe_code = "warn"\nunreachable_pub = "deny"\n'
        'unexpected_cfgs = { level = "warn", check-cfg = [\'cfg(custom_lint_cfg)\'] }\n'
    )
    (ws / "app/build.rs").write_text('fn main() { let d = std::env::var("DEP_FOO_CPP_TAG").unwrap_or_default(); println!("cargo::rustc-env=APP_SEEN_FOO={d}"); }\n')
    (ws / "app/src/lib.rs").write_text(
        'pub fn run_all() -> i32 { let _ = (custom_bscript::tag(), mb_consumer::mb_val(), env!("APP_SEEN_FOO")); native_cpp::call_native(pm::answer!() as i32) }\n'
        '#[cfg(test)]\nmod tests { #[test] fn t() { assert_eq!(super::run_all(), 48); } }\n'
    )
    (ws / "app/src/main.rs").write_text('fn main() { println!("{}", app::run_all()); }\n')
    (ws / "app/benches/simple_bench.rs").write_text('fn main() { println!("{}", app::run_all()); }\n')


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cargo", default=None)
    ap.add_argument("--rustc", default=None)
    args = ap.parse_args()
    cargo_bin = resolve_tool(args.cargo, "cargo")
    rustc_bin = resolve_tool(args.rustc, "rustc")

    with tempfile.TemporaryDirectory(prefix="cargo1102_matrix_") as tmp:
        root = Path(tmp)
        ws = root / "ws"
        build_matrix_workspace(ws)
        rw, lw, rlog, llog = create_logging_wrappers(root / "wrappers", rustc_bin)
        tbase = root / "targets"

        def run_sc(cwd: Path, name: str, cargs: list[str]) -> int:
            env = os.environ.copy()
            for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS",
                      "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
                env.pop(k, None)
            env["RUSTC"] = rustc_bin
            env["CARGO_TARGET_DIR"] = str(tbase / name)
            env["RUSTC_WRAPPER"] = str(rw)
            env["CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER"] = str(lw)
            env["PROBE_RUSTC_LOG"] = str(rlog)
            env["PROBE_LINKER_LOG"] = str(llog)
            env["PROBE_SCENARIO"] = name
            res = subprocess.run([cargo_bin] + cargs, cwd=str(cwd), env=env, capture_output=True, text=True)
            return res.returncode

        scenarios = [
            ("dev_j8", ["build", "-j8"]),
            ("release_j8", ["build", "--release", "-j8"]),
            ("test_no_run", ["test", "--no-run", "-j8"]),
            ("bench_no_run", ["bench", "--no-run", "-j8"]),
            ("lto_true", ["build", "--release", "-j8", "--config", "profile.release.lto=true"]),
            ("lto_thin", ["build", "--release", "-j8", "--config", 'profile.release.lto="thin"']),
            ("lto_fat", ["build", "--release", "-j8", "--config", 'profile.release.lto="fat"']),
            ("lto_off", ["build", "--release", "-j8", "--config", 'profile.release.lto="off"']),
            ("panic_abort", ["build", "--release", "-j8", "--config", 'profile.release.panic="abort"']),
            ("panic_unwind", ["build", "--release", "-j8", "--config", 'profile.release.panic="unwind"']),
            ("strip_symbols", ["build", "--release", "-j8", "--config", 'profile.release.strip="symbols"']),
            ("strip_debuginfo", ["build", "--release", "-j8", "--config", 'profile.release.strip="debuginfo"']),
            ("split_debuginfo_packed", ["build", "-j8", "--config", 'profile.dev.split-debuginfo="packed"']),
            ("split_debuginfo_unpacked", ["build", "-j8", "--config", 'profile.dev.split-debuginfo="unpacked"']),
            ("codegen_units_1", ["build", "--release", "-j8", "--config", "profile.release.codegen-units=1"]),
            ("overflow_checks_true", ["build", "--release", "-j8", "--config", "profile.release.overflow-checks=true"]),
            ("overflow_checks_false", ["build", "-j8", "--config", "profile.dev.overflow-checks=false"]),
        ]

        arg_crate = root / "argfile_crate"
        (arg_crate / "src").mkdir(parents=True)
        (arg_crate / "Cargo.toml").write_text('[package]\nname = "argcrate"\nversion = "0.1.0"\nedition = "2024"\n')
        (arg_crate / "src/main.rs").write_text("fn main() {}\n")
        pad = "x" * 100
        long_cfg = root / "overlong_cfgs.toml"
        long_cfg.write_text("[build]\nrustflags = [" + ", ".join(f'"--cfg=p{i}_{pad}"' for i in range(24000)) + "]\n")
        long_lnk = root / "overlong_links.toml"
        long_lnk.write_text("[build]\nrustflags = [" + ", ".join(f'"-Clink-arg=-Wl,--defsym=S{i}={i}"' for i in range(9000)) + "]\n")

        rcs = {name: run_sc(ws, name, cargs) for name, cargs in scenarios}
        rcs["overlong_rustc_argfile_e2big"] = run_sc(arg_crate, "overlong_rustc_argfile_e2big", ["build", "--config", str(long_cfg)])
        rcs["overlong_linker_argfile"] = run_sc(arg_crate, "overlong_linker_argfile", ["build", "--config", str(long_lnk)])

        rustc_union, linker_union = set(), set()
        argfile_hits = 0
        for line in rlog.read_text().splitlines():
            rec = json.loads(line)
            if rec["argfiles"]:
                argfile_hits += 1
            rustc_union.update(normalize_rustc_args(rec["args"]))
        if llog.exists():
            for line in llog.read_text().splitlines():
                linker_union.update(normalize_linker_args(json.loads(line)["args"]))

        summary = {
            "scenarios_rc": rcs,
            "rustc_argfile_hits": argfile_hits,
            "rustc_flag_union_count": len(rustc_union),
            "rustc_flag_union": sorted(rustc_union),
            "linker_flag_union_count": len(linker_union),
            "linker_flag_union": sorted(linker_union),
        }
        print(json.dumps(summary, indent=2))
        assert all(rc == 0 for rc in rcs.values()), f"failed scenarios: {rcs}"
        assert argfile_hits >= 1, "expected E2BIG @argfile emission"
        assert "-l stdc++" in rustc_union and "-lstdc++" in linker_union
        assert "--crate-name metabuild_mb_consumer" in rustc_union
        assert "--crate-name build_script_make" in rustc_union
        assert "-C linker-plugin-lto" in rustc_union


if __name__ == "__main__":
    main()
