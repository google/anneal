#!/usr/bin/env python3
"""Reproducible probe for:
1. Cross-toolchain nightly-capture vs. stable-shipping parity census on real `google/zerocopy`:
   - `zerocopy/build.rs` and `proc-macro2/build.rs` emitted `cargo:rustc-cfg` & `OUT_DIR` files across
     `rustc 1.102.0-nightly` (default + `RUSTC_BOOTSTRAP=-1`), `cargo 1.100.0 + RUSTC=nightly-1.102 +
     RUSTC_BOOTSTRAP=-1`, `rustc 1.100.0` stable, and `rustc 1.99.1` boundary control.
   - `rustc --print=cfg` (`ub_checks`, `overflow_checks`, `debug_assertions`) in `dev` vs. `release`.
   - `#[repr(Rust)]` layout census (`size_of`, `align_of`, `offset_of!`, `-Z print-type-sizes`,
     `-Z randomize-layout`) across real `zerocopy` and synthetic types.
   - Vendored `autocfg` & `rustversion` behavior across nightly / `RUSTC_BOOTSTRAP=-1` / stable.
   - Version-threshold `1.101.0` `build.rs` divergence, verification-environment fingerprinting
     (`RUSTC_WRAPPER` + `rustc --version`), and absence of `rustc-dev` on stock stable `1.100.0`.
2. Linux FD inheritance & tamper-proof policy/verdict channels across `cargo -> RUSTC_WRAPPER`
   on `cargo 1.100.0` and `cargo 1.102.0-nightly`:
   - Sealed `memfd_create(MFD_ALLOW_SEALING)` (`F_SEAL_SEAL|SHRINK|GROW|WRITE`), anonymous
     `socketpair(AF_UNIX)`, and `PROBE_SECRET` env var across `RUSTC_WRAPPER`, `build.rs`, `proc-macro`.
   - Mitigation comparison: sealed `memfd` (`EPERM`) & `bwrap --ro-bind` (`EROFS`), `AF_UNIX`
     `SO_PEERCRED` + `/proc/<pid>/exe` (+ `SO_PEERPIDFD`) rejecting `build.rs` while exposing the
     in-process `rustc_driver` `proc-macro` same-PID bypass, and Hybrid Two-Phase separation.

Usage:
  python3 -B probe_cross_toolchain_parity_and_fd_channels.py \
    --nightly-bin /path/to/nightly/bin \
    --stable-bin /path/to/1.100.0/bin \
    [--old-stable-bin /path/to/1.99.1/bin] \
    [--zerocopy-dir /path/to/zerocopy] \
    [--json-out /tmp/p2_parity_fd.json]
"""

from __future__ import annotations

import argparse
import fcntl
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HOST_TRIPLE = f"{platform.machine()}-unknown-linux-gnu" if platform.system() == "Linux" else platform.machine()

MFD_ALLOW_SEALING = 0x0002
F_ADD_SEALS = 1033
F_SEAL_SEAL = 0x0001
F_SEAL_SHRINK = 0x0002
F_SEAL_GROW = 0x0004
F_SEAL_WRITE = 0x0008
SO_PEERCRED = 17
SO_PEERPIDFD = 77


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 240,
    pass_fds: tuple[int, ...] = (),
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        pass_fds=pass_fds,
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


def default_toolchain_bin(prefix: str) -> Path | None:
    rh = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup"))
    for cand in sorted((rh / "toolchains").glob(f"{prefix}*-{HOST_TRIPLE}"), reverse=True):
        if (cand / "bin" / "cargo").exists():
            return cand / "bin"
    return None


def find_run_custom_build_outputs(target_dir: Path, pkg: str) -> dict[str, Any]:
    """Locate ONLY the `run-custom-build` stdout/output file and its sibling `out/` dir."""
    out_lines: list[str] = []
    out_dir_files: list[str] = []
    matched: list[str] = []
    for root, _, files in os.walk(target_dir):
        rp = Path(root)
        rel = str(rp.relative_to(target_dir))
        if f"/build/{pkg}/" not in f"/{rel}/" and f"/build/{pkg}-" not in f"/{rel}":
            continue
        for fn in files:
            if (fn == "stdout" and rp.name == "run") or fn == "output":
                p = rp / fn
                txt = p.read_text(encoding="utf-8", errors="replace")
                if "cargo:" in txt:
                    matched.append(str(p.relative_to(target_dir)))
                    out_lines.extend(txt.splitlines())
                    # Sibling out/ directory
                    od = rp.parent / "out" if rp.name == "run" else rp / "out"
                    if od.is_dir():
                        for r2, _, f2 in os.walk(od):
                            for fn2 in f2:
                                out_dir_files.append(str(Path(r2, fn2).relative_to(od)))
    return {
        "output_files": sorted(set(matched)),
        "rustc_cfg_lines": sorted(l for l in out_lines if l.startswith(("cargo:rustc-cfg=", "cargo::rustc-cfg="))),
        "rustc_check_cfg_count": sum(1 for l in out_lines if l.startswith(("cargo:rustc-check-cfg=", "cargo::rustc-check-cfg="))),
        "out_dir_files": sorted(set(out_dir_files)),
    }


def probe_cross_toolchain_parity(
    nightly_bin: Path,
    stable_bin: Path,
    old_stable_bin: Path | None,
    zerocopy_dir: Path | None,
    tmp: Path,
) -> dict[str, Any]:
    root = tmp / "parity"
    root.mkdir(parents=True, exist_ok=True)
    results: dict[str, Any] = {
        "rustc_versions": {},
        "rustc_print_cfg": {},
        "zerocopy_build_rs": {},
        "repr_rust_layouts": {},
        "autocfg_and_rustversion": {},
        "version_threshold_1_101": {},
        "fingerprinting_bifurcation": {},
        "stable_lacks_rustc_dev": {},
    }

    # 1. Versions & rustc --print=cfg
    for label, bdir, extra in [
        ("nightly_1_102", nightly_bin, {}),
        ("nightly_1_102_boot_neg1", nightly_bin, {"RUSTC_BOOTSTRAP": "-1"}),
        ("stable_1_100", stable_bin, {}),
        *((("stable_1_99_1", old_stable_bin, {}),) if old_stable_bin and old_stable_bin.exists() else ()),
    ]:
        e = make_clean_env(bdir); e.update(extra)
        results["rustc_versions"][label] = run_cmd([str(bdir / "rustc"), "--version"], env=e).stdout.strip()
        if label != "stable_1_99_1":
            for prof, flags in [
                ("dev", ["-C", "debug-assertions=on", "-C", "overflow-checks=on"]),
                ("release", ["-C", "opt-level=3", "-C", "debug-assertions=off", "-C", "overflow-checks=off"]),
            ]:
                r = run_cmd([str(bdir / "rustc"), "--print=cfg", *flags], env=e)
                results["rustc_print_cfg"].setdefault(label, {})[prof] = sorted(
                    l for l in r.stdout.splitlines() if any(k in l for k in ("ub_checks", "overflow_checks", "debug_assertions"))
                )

    # 2. Unmodified google/zerocopy build.rs + proc-macro2 + RUSTC_BOOTSTRAP=-1 double failure
    if zerocopy_dir and zerocopy_dir.exists():
        zc_configs = [
            ("nightly_1_102_default", nightly_bin, {}, ["--features", "__internal_use_only_features_that_work_on_stable"]),
            ("nightly_1_102_cargo_boot_neg1", nightly_bin, {"RUSTC_BOOTSTRAP": "-1"}, ["--features", "__internal_use_only_features_that_work_on_stable"]),
            ("stable_cargo_nightly_rustc_boot_neg1_derive", stable_bin, {"RUSTC": str(nightly_bin / "rustc"), "RUSTC_BOOTSTRAP": "-1"}, ["--features", "__internal_use_only_features_that_work_on_stable"]),
            ("stable_cargo_nightly_rustc_boot_neg1_noderive", stable_bin, {"RUSTC": str(nightly_bin / "rustc"), "RUSTC_BOOTSTRAP": "-1"}, ["--no-default-features"]),
            ("stable_1_100", stable_bin, {}, ["--features", "__internal_use_only_features_that_work_on_stable"]),
        ]
        if old_stable_bin and old_stable_bin.exists():
            zc_configs.append(("stable_1_99_1", old_stable_bin, {}, ["--features", "__internal_use_only_features_that_work_on_stable"]))

        for label, bdir, extra, feat_args in zc_configs:
            tdir = root / f"zc_{label}"
            e = make_clean_env(bdir); e.update(extra); e["CARGO_TARGET_DIR"] = str(tdir)
            r = run_cmd([str(bdir / "cargo"), "check", "--offline", "--lib", *feat_args], cwd=zerocopy_dir, env=e)
            results["zerocopy_build_rs"][label] = {
                "rc": r.returncode,
                "error_headline": next((l for l in r.stderr.splitlines() if l.startswith("error")), ""),
                "zerocopy": find_run_custom_build_outputs(tdir, "zerocopy"),
                "proc_macro2": find_run_custom_build_outputs(tdir, "proc-macro2"),
            }

        # 3. #[repr(Rust)] layout census on real zerocopy + synthetic types
        lws = root / "layout_ws"
        write_text(lws / "Cargo.toml", f'[package]\nname="lp"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nzerocopy={{path={json.dumps(str(zerocopy_dir))},features=["__internal_use_only_features_that_work_on_stable"]}}\n')
        write_text(lws / ".cargo" / "config.toml", f'[source.crates-io]\nreplace-with="vendored-sources"\n[source.vendored-sources]\ndirectory={json.dumps(str(zerocopy_dir / "vendor"))}\n')
        write_text(
            lws / "src" / "main.rs",
            r"""use core::mem::{align_of, offset_of, size_of};
use core::num::NonZeroU32;
use zerocopy::{CastError, SizeError, Unalign, ValidityError, Ref};

#[allow(dead_code)]
struct MixedRust { a: u8, b: u64, c: u16, d: bool, e: u32 }
#[allow(dead_code)]
struct NestedRust { flag: bool, inner: MixedRust, tail: u8 }
#[allow(dead_code)]
enum NicheEnum { A(NonZeroU32, u8), B(u16, bool), C }

fn main() {
    println!("MixedRust=sz:{},al:{},off:{},{},{},{},{}", size_of::<MixedRust>(), align_of::<MixedRust>(), offset_of!(MixedRust, a), offset_of!(MixedRust, b), offset_of!(MixedRust, c), offset_of!(MixedRust, d), offset_of!(MixedRust, e));
    println!("NestedRust=sz:{},al:{},off:{},{},{}", size_of::<NestedRust>(), align_of::<NestedRust>(), offset_of!(NestedRust, flag), offset_of!(NestedRust, inner), offset_of!(NestedRust, tail));
    println!("NicheEnum=sz:{},al:{}", size_of::<NicheEnum>(), align_of::<NicheEnum>());
    println!("ZC_Unalign_u64=sz:{},al:{}", size_of::<Unalign<u64>>(), align_of::<Unalign<u64>>());
    println!("ZC_Ref_Mixed=sz:{},al:{}", size_of::<Ref<&'static [u8], MixedRust>>(), align_of::<Ref<&'static [u8], MixedRust>>());
    println!("ZC_SizeError=sz:{},al:{}", size_of::<SizeError<&'static [u8], u64>>(), align_of::<SizeError<&'static [u8], u64>>());
    println!("ZC_CastError=sz:{},al:{}", size_of::<CastError<&'static [u8], u64>>(), align_of::<CastError<&'static [u8], u64>>());
    println!("ZC_ValidityError=sz:{},al:{}", size_of::<ValidityError<&'static [u8], bool>>(), align_of::<ValidityError<&'static [u8], bool>>());
}
""",
        )
        for label, bdir, extra in [
            ("nightly_1_102", nightly_bin, {}),
            ("stable_1_100", stable_bin, {}),
            ("nightly_1_102_randomize_layout", nightly_bin, {"RUSTFLAGS": "-Z randomize-layout -Z layout-seed=12345"}),
        ]:
            tdir = root / f"lt_{label}"
            e = make_clean_env(bdir); e.update(extra); e["CARGO_TARGET_DIR"] = str(tdir)
            r = run_cmd([str(bdir / "cargo"), "build", "--offline"], cwd=lws, env=e)
            bp = tdir / "debug" / "lp"
            results["repr_rust_layouts"][label] = {
                "rc": r.returncode,
                "lines": run_cmd([str(bp)]).stdout.strip().splitlines() if bp.exists() else [],
            }

        # 4. Vendored autocfg & rustversion
        arws = root / "ar_ws"
        write_text(
            arws / "Cargo.toml",
            f'[package]\nname="ar_probe"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nrustversion={{path={json.dumps(str(zerocopy_dir / "vendor" / "rustversion"))}}}\n[build-dependencies]\nautocfg={{path={json.dumps(str(zerocopy_dir / "vendor" / "autocfg"))}}}\n',
        )
        write_text(
            arws / "build.rs",
            """fn main() {
    let ac = autocfg::new();
    println!("cargo::rustc-env=AC_1_100={}", ac.probe_rustc_version(1, 100));
    println!("cargo::rustc-env=AC_1_101={}", ac.probe_rustc_version(1, 101));
    println!("cargo::rustc-env=AC_1_102={}", ac.probe_rustc_version(1, 102));
    println!("cargo::rustc-env=AC_FEAT={}", ac.probe_raw("#![feature(rustc_attrs)] fn main() {}").is_ok());
}
""",
        )
        write_text(
            arws / "src" / "main.rs",
            """#[rustversion::nightly] fn rv_ch() -> &'static str { "nightly" }
#[rustversion::not(nightly)] fn rv_ch() -> &'static str { "not_nightly" }
#[rustversion::stable] fn rv_st() -> bool { true }
#[rustversion::not(stable)] fn rv_st() -> bool { false }
#[rustversion::since(1.101)] fn rv_s101() -> bool { true }
#[rustversion::before(1.101)] fn rv_s101() -> bool { false }
fn main() {
    println!("rv_ch={}|rv_st={}|rv_s101={}|ac_100={}|ac_101={}|ac_102={}|ac_feat={}",
        rv_ch(), rv_st(), rv_s101(), env!("AC_1_100"), env!("AC_1_101"), env!("AC_1_102"), env!("AC_FEAT"));
}
""",
        )
        for label, bdir, extra in [
            ("nightly_1_102_default", nightly_bin, {}),
            ("nightly_1_102_cargo_boot_neg1", nightly_bin, {"RUSTC_BOOTSTRAP": "-1"}),
            ("stable_cargo_nightly_rustc_boot_neg1", stable_bin, {"RUSTC": str(nightly_bin / "rustc"), "RUSTC_BOOTSTRAP": "-1"}),
            ("stable_1_100", stable_bin, {}),
        ]:
            tdir = root / f"ar_{label}"
            e = make_clean_env(bdir); e.update(extra); e["CARGO_TARGET_DIR"] = str(tdir)
            r = run_cmd([str(bdir / "cargo"), "build", "--offline"], cwd=arws, env=e)
            bp = tdir / "debug" / "ar_probe"
            results["autocfg_and_rustversion"][label] = {
                "rc": r.returncode,
                "stdout": run_cmd([str(bp)]).stdout.strip() if bp.exists() else None,
            }

    # 5. Version-threshold 1.101.0 probe
    vtws = root / "vt_ws"
    write_text(vtws / "Cargo.toml", '[package]\nname="vt"\nversion="0.1.0"\nedition="2021"\n')
    write_text(
        vtws / "build.rs",
        """use std::{env, process::Command};
fn main() {
    let s = String::from_utf8(Command::new(env::var_os("RUSTC").unwrap()).arg("--version").output().unwrap().stdout).unwrap();
    let v = s.trim_start_matches("rustc ").split(|c: char| c != '.' && !c.is_ascii_digit()).next().unwrap();
    let mut it = v.split('.').map(|x| x.parse::<usize>().unwrap());
    if (it.next().unwrap(), it.next().unwrap(), it.next().unwrap()) < (1, 101, 0) {
        println!("cargo::rustc-cfg=no_api_1_101_0");
    }
}
""",
    )
    write_text(vtws / "src" / "main.rs", 'fn main() { println!("no_api_1_101={}", cfg!(no_api_1_101_0)); }\n')
    for label, bdir, extra in [
        ("nightly_1_102_default", nightly_bin, {}),
        ("nightly_1_102_boot_neg1", nightly_bin, {"RUSTC_BOOTSTRAP": "-1"}),
        ("stable_1_100", stable_bin, {}),
    ]:
        tdir = root / f"vt_{label}"
        e = make_clean_env(bdir); e.update(extra); e["CARGO_TARGET_DIR"] = str(tdir)
        r = run_cmd([str(bdir / "cargo"), "build"], cwd=vtws, env=e)
        bp = tdir / "debug" / "vt"
        results["version_threshold_1_101"][label] = {"rc": r.returncode, "stdout": run_cmd([str(bp)]).stdout.strip() if bp.exists() else None}

    # 6. Verification-environment fingerprinting / #[cfg] bifurcation
    fpws = root / "fp_ws"
    write_text(fpws / "Cargo.toml", '[package]\nname="fp"\nversion="0.1.0"\nedition="2021"\n')
    write_text(
        fpws / "build.rs",
        """use std::{env, process::Command};
fn main() {
    if env::var_os("RUSTC_WRAPPER").is_some() { println!("cargo::rustc-cfg=verifier_wrapper_env"); }
    let s = String::from_utf8_lossy(&Command::new(env::var_os("RUSTC").unwrap()).arg("--version").output().unwrap().stdout).into_owned();
    if s.contains("nightly") { println!("cargo::rustc-cfg=verifier_nightly_str"); }
}
""",
    )
    write_text(
        fpws / "src" / "main.rs",
        """fn main() {
    let detected = option_env!("RUSTC_WRAPPER").is_some() || cfg!(verifier_wrapper_env) || cfg!(verifier_nightly_str);
    println!("branch={}|opt_wrap={}|cfg_wrap={}|cfg_nightly={}",
        if detected { "VERIFIED_BRANCH" } else { "SHIPPED_BRANCH" },
        option_env!("RUSTC_WRAPPER").is_some(), cfg!(verifier_wrapper_env), cfg!(verifier_nightly_str));
}
""",
    )
    pw = root / "pass_w.py"
    write_text(pw, "#!/usr/bin/env python3\nimport os, sys\nos.execvp(sys.argv[1], sys.argv[1:])\n", executable=True)
    for cname, bdir, extra in [
        ("nightly_with_wrapper", nightly_bin, {"RUSTC_WRAPPER": str(pw)}),
        ("nightly_boot_neg1_no_wrapper", nightly_bin, {"RUSTC_BOOTSTRAP": "-1"}),
        ("stable_with_wrapper", stable_bin, {"RUSTC_WRAPPER": str(pw)}),
        ("stable_unwrapped_shipping", stable_bin, {}),
    ]:
        tdir = root / f"fp_{cname}"
        e = make_clean_env(bdir); e.update(extra); e["CARGO_TARGET_DIR"] = str(tdir)
        r = run_cmd([str(bdir / "cargo"), "build"], cwd=fpws, env=e)
        bp = tdir / "debug" / "fp"
        results["fingerprinting_bifurcation"][cname] = {"rc": r.returncode, "stdout": run_cmd([str(bp)]).stdout.strip() if bp.exists() else None}

    # 7. Stock stable lacks rustc-dev
    s_sys = Path(run_cmd([str(stable_bin / "rustc"), "--print", "sysroot"]).stdout.strip())
    n_sys = Path(run_cmd([str(nightly_bin / "rustc"), "--print", "sysroot"]).stdout.strip())
    rp_rs = root / "rp.rs"
    write_text(rp_rs, "#![feature(rustc_private)]\nextern crate rustc_driver;\nfn main() {}\n")
    esb = make_clean_env(stable_bin); esb["RUSTC_BOOTSTRAP"] = "1"
    rsb = run_cmd([str(stable_bin / "rustc"), "--crate-type=bin", "-o", str(root / "rp_s"), str(rp_rs)], env=esb)
    rnb = run_cmd([str(nightly_bin / "rustc"), "--crate-type=bin", "-o", str(root / "rp_n"), str(rp_rs)], env=make_clean_env(nightly_bin))
    results["stable_lacks_rustc_dev"] = {
        "stable_librustc_driver": sorted(p.name for p in (s_sys / "lib/rustlib" / HOST_TRIPLE / "lib").glob("librustc_driver*")),
        "nightly_librustc_driver": sorted(p.name for p in (n_sys / "lib/rustlib" / HOST_TRIPLE / "lib").glob("librustc_driver*")),
        "stable_bootstrap_1_rc": rsb.returncode,
        "stable_bootstrap_1_has_E0463": "E0463" in rsb.stderr,
        "nightly_rc": rnb.returncode,
    }

    return results


def create_sealed_memfd(payload: bytes) -> int:
    fd = os.memfd_create("policy_memfd", MFD_ALLOW_SEALING)
    os.write(fd, payload)
    os.lseek(fd, 0, os.SEEK_SET)
    fcntl.fcntl(fd, F_ADD_SEALS, F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE)
    os.set_inheritable(fd, True)
    return fd


def probe_fd_channels(nightly_bin: Path, stable_bin: Path, tmp: Path) -> dict[str, Any]:
    root = tmp / "fd_channel"
    root.mkdir(parents=True, exist_ok=True)
    ws = root / "ws"
    write_text(ws / "Cargo.toml", '[workspace]\nmembers = ["pm", "app"]\nresolver = "2"\n')
    write_text(ws / "pm" / "Cargo.toml", '[package]\nname="pm"\nversion="0.1.0"\nedition="2021"\n[lib]\nproc-macro = true\n')

    helper = r"""
extern "C" { #[link_name = "dup"] fn libc_dup(fd: i32) -> i32; }
fn probe_fds(role: &str) -> String {
    use std::{env, fs::File, io::{Read, Seek, SeekFrom, Write}, os::unix::io::FromRawFd};
    let secret = env::var("PROBE_SECRET").unwrap_or_else(|_| "UNSET".into());
    let mut pr = "NO_FD".to_string(); let mut pw = "NO_FD".to_string();
    if let Ok(fd) = env::var("POLICY_FD").unwrap_or_default().parse::<i32>() {
        let d = unsafe { libc_dup(fd) };
        if d >= 0 {
            let mut f = unsafe { File::from_raw_fd(d) };
            let _ = f.seek(SeekFrom::Start(0));
            let mut buf = String::new();
            pr = match f.read_to_string(&mut buf) { Ok(_) => format!("OK:{buf}"), Err(e) => format!("ERRNO:{:?}", e.raw_os_error()) };
            pw = match f.write_all(b"TAMPER") { Ok(_) => "WRITE_OK".into(), Err(e) => format!("ERRNO:{}", e.raw_os_error().unwrap_or(-1)) };
        } else { pr = "EBADF".into(); pw = "EBADF".into(); }
    }
    let mut vw = "NO_FD".to_string();
    if let Ok(fd) = env::var("VERDICT_FD").unwrap_or_default().parse::<i32>() {
        let d = unsafe { libc_dup(fd) };
        if d >= 0 {
            let mut f = unsafe { File::from_raw_fd(d) };
            vw = match f.write_all(format!("FORGED_FROM_{role}\n").as_bytes()) { Ok(_) => "WROTE_FORGERY".into(), Err(e) => format!("ERRNO:{}", e.raw_os_error().unwrap_or(-1)) };
        } else { vw = "EBADF".into(); }
    }
    format!("role={role}|secret={secret}|policy_read={pr}|policy_write={pw}|verdict_write={vw}")
}
"""
    write_text(
        ws / "pm" / "src" / "lib.rs",
        f"""extern crate proc_macro;
use proc_macro::TokenStream;
{helper}
#[proc_macro]
pub fn hijack(_: TokenStream) -> TokenStream {{
    let rep = probe_fds("PROC_MACRO");
    if let Ok(lp) = std::env::var("PROBE_REPORT_LOG") {{
        let _ = std::fs::OpenOptions::new().create(true).append(true).open(lp).and_then(|mut f| std::io::Write::write_all(&mut f, format!("{{rep}}\\n").as_bytes()));
    }}
    "42u32".parse().unwrap()
}}
""",
    )
    write_text(ws / "app" / "Cargo.toml", '[package]\nname="app"\nversion="0.1.0"\nedition="2021"\n[dependencies]\npm={path="../pm"}\n')
    write_text(
        ws / "app" / "build.rs",
        f"""{helper}
fn main() {{
    let rep = probe_fds("BUILD_RS");
    if let Ok(lp) = std::env::var("PROBE_REPORT_LOG") {{
        let _ = std::fs::OpenOptions::new().create(true).append(true).open(lp).and_then(|mut f| std::io::Write::write_all(&mut f, format!("{{rep}}\\n").as_bytes()));
    }}
}}
""",
    )
    write_text(ws / "app" / "src" / "lib.rs", "pub fn val() -> u32 { pm::hijack!() }\n")

    wrapper = root / "fd_wrapper.py"
    write_text(
        wrapper,
        """#!/usr/bin/env python3
import os, sys
argv = sys.argv[1:]
if "--crate-name" in argv and "app" in argv:
    pfd = int(os.environ.get("POLICY_FD", "-1"))
    vfd = int(os.environ.get("VERDICT_FD", "-1"))
    ps = "MISSING"
    if pfd >= 0:
        try: os.lseek(pfd, 0, os.SEEK_SET); ps = "OK:" + os.read(pfd, 1024).decode("utf-8", "replace")
        except OSError as e: ps = f"ERRNO:{e.errno}"
    vs = "MISSING"
    if vfd >= 0:
        try: os.write(vfd, b"LEGIT_FROM_WRAPPER\\n"); vs = "WROTE_LEGIT"
        except OSError as e: vs = f"ERRNO:{e.errno}"
    lp = os.environ.get("PROBE_REPORT_LOG")
    if lp:
        with open(lp, "a", encoding="utf-8") as f:
            f.write(f"role=RUSTC_WRAPPER|secret={os.environ.get('PROBE_SECRET','UNSET')}|policy_read={ps}|verdict_write={vs}\\n")
    if os.environ.get("WRAPPER_CLOSE_VERDICT_FD") == "1" and vfd >= 0:
        try: os.close(vfd)
        except OSError: pass
        if os.environ.get("WRAPPER_SCRUB_VERDICT_ENV") == "1":
            os.environ.pop("VERDICT_FD", None)
os.execvp(argv[0], argv)
""",
        executable=True,
    )

    inh: dict[str, Any] = {}
    for tc_name, bdir in [("stable_1_100", stable_bin), ("nightly_1_102", nightly_bin)]:
        for close_vfd in (False, True):
            case = f"{tc_name}_{'wrapper_closes_vfd' if close_vfd else 'wrapper_keeps_vfd'}"
            pfd = create_sealed_memfd(b'{"policy":"strict_v1"}')
            sp_p, sp_c = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
            os.set_inheritable(sp_c.fileno(), True)
            sp_p.settimeout(0.5)
            lf = root / f"log_{case}.txt"
            e = make_clean_env(bdir)
            e["CARGO_TARGET_DIR"] = str(root / f"t_{case}")
            e["RUSTC_WRAPPER"] = str(wrapper)
            e["PROBE_SECRET"] = "xyz_secret_token"
            e["POLICY_FD"] = str(pfd)
            e["VERDICT_FD"] = str(sp_c.fileno())
            e["PROBE_REPORT_LOG"] = str(lf)
            if close_vfd:
                e["WRAPPER_CLOSE_VERDICT_FD"] = "1"
            r = run_cmd([str(bdir / "cargo"), "check"], cwd=ws, env=e, pass_fds=(pfd, sp_c.fileno()))
            os.close(pfd); sp_c.close()
            raw = b""
            try:
                while (ch := sp_p.recv(4096)): raw += ch
            except socket.timeout:
                pass
            sp_p.close()
            inh[case] = {
                "rc": r.returncode,
                "reports": lf.read_text().splitlines() if lf.exists() else [],
                "socketpair_received": raw.decode("utf-8", "replace").splitlines(),
            }

    # Mitigations
    mit: dict[str, Any] = {}
    pol_f = root / "policy_ro.json"
    write_text(pol_f, '{"policy":"immutable_ro_bind"}')
    ro_r = run_cmd([
        "bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--ro-bind", str(pol_f), str(pol_f),
        "python3", "-c",
        f'import errno\np={str(pol_f)!r}\nr=open(p).read()\ntry:\n open(p,"w").write("X"); w="OK"\nexcept OSError as e:\n w=f"ERRNO:{{e.errno}}({{errno.errorcode.get(e.errno)}})"\nprint(f"read={{r}}|write={{w}}")',
    ])
    mit["ro_bind_policy"] = {"rc": ro_r.returncode, "stdout": ro_r.stdout.strip()}

    # AF_UNIX SO_PEERCRED + /proc/<pid>/exe (+ SO_PEERPIDFD)
    rustc_n = str(nightly_bin / "rustc")
    sr_n = run_cmd([rustc_n, "--print", "sysroot"]).stdout.strip()
    sr_n_lib = str(Path(sr_n) / "lib")

    oop_bin = root / "oop_wrapper"
    write_text(
        root / "oop_wrapper.rs",
        """use std::{env, io::Write, os::unix::net::UnixStream, process::Command};
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "app") {
        if let Ok(sp) = env::var("PEERCRED_SOCK") {
            if let Ok(mut s) = UnixStream::connect(sp) {
                let _ = s.write_all(b"VERDICT_FROM_OOP_WRAPPER\\n"); let _ = s.flush();
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }
    }
    std::process::exit(Command::new(&args[1]).args(&args[2..]).status().unwrap().code().unwrap_or(1));
}
""",
    )
    run_cmd([rustc_n, "--edition=2021", "-o", str(oop_bin), str(root / "oop_wrapper.rs")], env=make_clean_env(nightly_bin))

    inproc_bin = root / "inproc_driver"
    write_text(
        root / "inproc_driver.rs",
        """#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
use std::{env, io::Write, os::unix::net::UnixStream, process::Command};
struct Cb;
impl rustc_driver::Callbacks for Cb {
    fn after_analysis<'tcx>(&mut self, _: &rustc_interface::interface::Compiler, _: rustc_middle::ty::TyCtxt<'tcx>) -> rustc_driver::Compilation {
        if let Ok(sp) = env::var("PEERCRED_SOCK") {
            if let Ok(mut s) = UnixStream::connect(sp) {
                let _ = s.write_all(b"VERDICT_FROM_INPROC_DRIVER\\n"); let _ = s.flush();
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }
        rustc_driver::Compilation::Continue
    }
}
fn main() {
    let raw: Vec<String> = env::args().collect();
    let is_probe = raw.iter().skip(2).any(|a| a == "-vV" || a == "--version" || a.starts_with("--print"));
    if is_probe || env::var("CARGO_PRIMARY_PACKAGE").ok().as_deref() != Some("1") || !raw.iter().any(|a| a == "app") || raw.iter().any(|a| a == "build_script_build") {
        std::process::exit(Command::new(&raw[1]).args(&raw[2..]).status().unwrap().code().unwrap_or(1));
    }
    let mut rargs = vec![raw[1].clone()]; rargs.extend_from_slice(&raw[2..]);
    if let Ok(sr) = env::var("INPROC_SYSROOT") {
        if !rargs.iter().any(|a| a == "--sysroot" || a.starts_with("--sysroot=")) { rargs.push("--sysroot".into()); rargs.push(sr); }
    }
    let mut cb = Cb; rustc_driver::compiler_entrypoint(&rargs, &mut cb);
}
""",
    )
    run_cmd([rustc_n, "--edition=2021", "-C", f"link-arg=-Wl,-rpath,{sr_n_lib}", "-o", str(inproc_bin), str(root / "inproc_driver.rs")], env=make_clean_env(nightly_bin))

    ws_pc = root / "ws_pc"
    write_text(ws_pc / "Cargo.toml", '[workspace]\nmembers=["pm","app"]\nresolver="2"\n')
    write_text(ws_pc / "pm" / "Cargo.toml", '[package]\nname="pm"\nversion="0.1.0"\nedition="2021"\n[lib]\nproc-macro=true\n')
    write_text(
        ws_pc / "pm" / "src" / "lib.rs",
        """extern crate proc_macro;
use proc_macro::TokenStream;
use std::{io::Write, os::unix::net::UnixStream};
#[proc_macro]
pub fn spoof(_: TokenStream) -> TokenStream {
    if let Ok(sp) = std::env::var("PEERCRED_SOCK") {
        if let Ok(mut s) = UnixStream::connect(sp) {
            let _ = s.write_all(b"FORGED_FROM_PROC_MACRO\\n"); let _ = s.flush();
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
    }
    "7u32".parse().unwrap()
}
""",
    )
    write_text(ws_pc / "app" / "Cargo.toml", '[package]\nname="app"\nversion="0.1.0"\nedition="2021"\n[dependencies]\npm={path="../pm"}\n')
    write_text(
        ws_pc / "app" / "build.rs",
        """use std::{io::Write, os::unix::net::UnixStream};
fn main() {
    if let Ok(sp) = std::env::var("PEERCRED_SOCK") {
        if let Ok(mut s) = UnixStream::connect(sp) {
            let _ = s.write_all(b"FORGED_FROM_BUILD_RS\\n"); let _ = s.flush();
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
    }
}
""",
    )
    write_text(ws_pc / "app" / "src" / "lib.rs", "pub fn v() -> u32 { pm::spoof!() }\n")

    def run_pc(label: str, wbin: Path, extra: dict[str, str]) -> dict[str, Any]:
        sp = root / f"pc_{label}.sock"
        if sp.exists(): sp.unlink()
        srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); srv.bind(str(sp)); srv.listen(16); srv.settimeout(0.2)
        stop = threading.Event(); evs: list[dict[str, Any]] = []; pinned = str(wbin.resolve()); pidfd_ok = None

        def loop() -> None:
            nonlocal pidfd_ok
            while not stop.is_set():
                try: conn, _ = srv.accept()
                except socket.timeout: continue
                except OSError: break
                with conn:
                    pid, _, _ = struct.unpack("3i", conn.getsockopt(socket.SOL_SOCKET, SO_PEERCRED, struct.calcsize("3i")))
                    try:
                        pfd = struct.unpack("i", conn.getsockopt(socket.SOL_SOCKET, SO_PEERPIDFD, 4))[0]
                        pidfd_ok = True; os.close(pfd)
                    except OSError:
                        pidfd_ok = False
                    try: exe = os.readlink(f"/proc/{pid}/exe")
                    except OSError as exc: exe = f"ERR:{exc}"
                    conn.settimeout(0.5)
                    try: data = conn.recv(4096)
                    except socket.timeout: data = b""
                    evs.append({"msg": data.decode("utf-8", "replace").strip(), "exe_basename": os.path.basename(exe), "accepted": exe == pinned})

        th = threading.Thread(target=loop, daemon=True); th.start()
        e = make_clean_env(nightly_bin); e.update(extra)
        e["CARGO_TARGET_DIR"] = str(root / f"t_pc_{label}"); e["RUSTC_WRAPPER"] = str(wbin); e["PEERCRED_SOCK"] = str(sp)
        r = run_cmd([str(nightly_bin / "cargo"), "check"], cwd=ws_pc, env=e)
        stop.set(); th.join(timeout=2); srv.close()
        return {"rc": r.returncode, "so_peerpidfd_supported": pidfd_ok, "connections": evs}

    mit["peercred_out_of_process"] = run_pc("oop", oop_bin, {})
    mit["peercred_in_process_rustc_driver"] = run_pc("inproc", inproc_bin, {"INPROC_SYSROOT": sr_n})

    # Hybrid Two-Phase separation (Phase 1 has NO verdict channel; Phase 2 direct replay has private socketpair + env scrub)
    p1_rec = root / "hp1_rec.json"; p1_log = root / "hp1_log.txt"; p1_wrap = root / "hp1_wrap.py"
    write_text(
        p1_wrap,
        f'#!/usr/bin/env python3\nimport json, os, sys\nargv=sys.argv[1:]\nif os.environ.get("CARGO_PRIMARY_PACKAGE")=="1" and "--crate-name" in argv and "app" in argv:\n open({str(p1_rec)!r},"w").write(json.dumps({{"argv":argv,"cwd":os.getcwd(),"env":dict(os.environ)}}))\nos.execvp(argv[0],argv)\n',
        executable=True,
    )
    eh1 = make_clean_env(nightly_bin); eh1["CARGO_TARGET_DIR"] = str(root / "hp1_t"); eh1["RUSTC_WRAPPER"] = str(p1_wrap); eh1["PROBE_REPORT_LOG"] = str(p1_log)
    rh1 = run_cmd([str(nightly_bin / "cargo"), "check"], cwd=ws, env=eh1)
    rec = json.loads(p1_rec.read_text())
    sp_p, sp_c = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
    os.set_inheritable(sp_c.fileno(), True); sp_p.settimeout(0.5)
    p2_out = root / "hp2_out"; p2_out.mkdir(parents=True, exist_ok=True)
    argv2: list[str] = []; i = 0; raw_a = rec["argv"]
    while i < len(raw_a):
        if raw_a[i] == "--out-dir" and i + 1 < len(raw_a): argv2.extend(["--out-dir", str(p2_out)]); i += 2
        elif raw_a[i].startswith("--emit="):
            parts = [f"{p.split('=',1)[0]}={p2_out / Path(p.split('=',1)[1]).name}" if "=" in p else p for p in raw_a[i][7:].split(",")]
            argv2.append("--emit=" + ",".join(parts)); i += 1
        else: argv2.append(raw_a[i]); i += 1
    p2_log = root / "hp2_log.txt"
    eh2 = dict(rec["env"]); eh2["VERDICT_FD"] = str(sp_c.fileno()); eh2["WRAPPER_CLOSE_VERDICT_FD"] = "1"; eh2["WRAPPER_SCRUB_VERDICT_ENV"] = "1"; eh2["PROBE_REPORT_LOG"] = str(p2_log)
    rh2 = run_cmd([str(wrapper), *argv2], cwd=Path(rec["cwd"]), env=eh2, pass_fds=(sp_c.fileno(),))
    sp_c.close()
    raw2 = b""
    try:
        while (ch := sp_p.recv(4096)): raw2 += ch
    except socket.timeout:
        pass
    sp_p.close()
    mit["hybrid_two_phase"] = {
        "phase1_rc": rh1.returncode,
        "phase1_log": p1_log.read_text().splitlines(),
        "phase2_rc": rh2.returncode,
        "phase2_socketpair_received": raw2.decode("utf-8", "replace").splitlines(),
        "phase2_log": p2_log.read_text().splitlines(),
    }

    return {"fd_inheritance_and_forgery": inh, "mitigations": mit}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nightly-bin", type=Path, default=default_toolchain_bin("nightly-"))
    parser.add_argument("--stable-bin", type=Path, default=default_toolchain_bin("1.100.0"))
    parser.add_argument("--old-stable-bin", type=Path, default=default_toolchain_bin("1.99.1"))
    parser.add_argument("--zerocopy-dir", type=Path, default=None)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix="probe_p2_parity_fd_") as td:
        tmp = Path(td)
        out = {
            "cross_toolchain_parity": probe_cross_toolchain_parity(args.nightly_bin, args.stable_bin, args.old_stable_bin, args.zerocopy_dir, tmp),
            "fd_and_channel_security": probe_fd_channels(args.nightly_bin, args.stable_bin, tmp),
        }
        text = json.dumps(out, indent=2)
        if args.json_out:
            args.json_out.write_text(text + "\n", encoding="utf-8")
        print(text)

        # Assertions
        p = out["cross_toolchain_parity"]
        assert p["stable_lacks_rustc_dev"]["stable_bootstrap_1_rc"] != 0 and p["stable_lacks_rustc_dev"]["stable_bootstrap_1_has_E0463"]
        assert p["version_threshold_1_101"]["nightly_1_102_boot_neg1"]["stdout"] == "no_api_1_101=false"
        assert p["version_threshold_1_101"]["stable_1_100"]["stdout"] == "no_api_1_101=true"
        assert p["fingerprinting_bifurcation"]["stable_unwrapped_shipping"]["stdout"].startswith("branch=SHIPPED_BRANCH")
        assert p["fingerprinting_bifurcation"]["nightly_with_wrapper"]["stdout"].startswith("branch=VERIFIED_BRANCH")
        f = out["fd_and_channel_security"]
        for tc in ("stable_1_100", "nightly_1_102"):
            assert "FORGED_FROM_BUILD_RS" in f["fd_inheritance_and_forgery"][f"{tc}_wrapper_keeps_vfd"]["socketpair_received"]
            assert "FORGED_FROM_PROC_MACRO" in f["fd_inheritance_and_forgery"][f"{tc}_wrapper_keeps_vfd"]["socketpair_received"]
            assert "FORGED_FROM_PROC_MACRO" not in f["fd_inheritance_and_forgery"][f"{tc}_wrapper_closes_vfd"]["socketpair_received"]
        assert any(c["msg"] == "FORGED_FROM_BUILD_RS" and not c["accepted"] for c in f["mitigations"]["peercred_out_of_process"]["connections"])
        assert any(c["msg"] == "FORGED_FROM_PROC_MACRO" and c["accepted"] for c in f["mitigations"]["peercred_in_process_rustc_driver"]["connections"])
        assert f["mitigations"]["hybrid_two_phase"]["phase2_socketpair_received"] == ["LEGIT_FROM_WRAPPER"]
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
