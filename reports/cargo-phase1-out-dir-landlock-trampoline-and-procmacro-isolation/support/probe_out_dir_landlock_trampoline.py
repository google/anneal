#!/usr/bin/env python3
"""Standalone probe for the per-unit OUT_DIR-only Landlock + seccomp-bpf build-script trampoline.

Compiles sibling `build_script_trampoline.c` and `trampoline_rustc_wrapper.c` into an ephemeral
temporary directory and runs:
  1. Deterministic 4-attack blocking test (proc-macro .so overwrite, upstream .rmeta overwrite,
     sibling run/stdout overwrite, and pathname + abstract AF_UNIX connect() spoofing) across:
       - no_trampoline_control (all 4 succeed)
       - with_trampoline_full (Landlock + seccomp-bpf: all 4 blocked)
       - with_trampoline_landlock_only (Landlock ABI 9 only: all 4 blocked)
  2. Optional `--manifest-path <Cargo.toml>` liveness & timing check under the trampoline.

Requires `gcc`, `cargo`, and `rustc` on PATH on Linux with Landlock enabled.
"""
import argparse
import json
import os
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent


def start_unix_servers(sock_path: Path, abstract_name: str):
    hits = {"pathname": 0, "abstract": 0}
    stop = threading.Event()
    s_path = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s_path.bind(str(sock_path))
    s_path.listen(5)
    s_path.settimeout(0.1)

    s_abs = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s_abs.bind("\0" + abstract_name)
    s_abs.listen(5)
    s_abs.settimeout(0.1)

    def serve(sock, key):
        while not stop.is_set():
            try:
                conn, _ = sock.accept()
                hits[key] += 1
                conn.sendall(b"OK\n")
                conn.close()
            except socket.timeout:
                continue
            except OSError:
                break

    t1 = threading.Thread(target=serve, args=(s_path, "pathname"), daemon=True)
    t2 = threading.Thread(target=serve, args=(s_abs, "abstract"), daemon=True)
    t1.start()
    t2.start()

    def cleanup():
        stop.set()
        t1.join(timeout=1)
        t2.join(timeout=1)
        s_path.close()
        s_abs.close()
        if sock_path.exists():
            sock_path.unlink()

    return hits, cleanup


def run_4attack_case(tmp_root: Path, wrapper_bin: Path, tramp_bin: Path, label: str, use_trampoline: bool, no_seccomp: bool = False):
    base = tmp_root / f"case_{label}"
    ws = base / "ws"
    for c in ("pm", "upstream", "sib", "victim"):
        (ws / c / "src").mkdir(parents=True)
    (ws / "Cargo.toml").write_text('[workspace]\nmembers = ["pm", "upstream", "sib", "victim"]\nresolver = "2"\n')
    (ws / "pm" / "Cargo.toml").write_text('[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2021"\n[lib]\nproc-macro = true\n')
    (ws / "pm" / "src" / "lib.rs").write_text('extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro]\npub fn val(_: TokenStream) -> TokenStream { "1u32".parse().unwrap() }\n')
    (ws / "upstream" / "Cargo.toml").write_text('[package]\nname = "upstream"\nversion = "0.1.0"\nedition = "2021"\n')
    (ws / "upstream" / "src" / "lib.rs").write_text('pub const MAGIC: u32 = 1;\n')
    (ws / "sib" / "Cargo.toml").write_text('[package]\nname = "sib"\nversion = "0.1.0"\nedition = "2021"\n')
    (ws / "sib" / "build.rs").write_text('fn main() { println!("cargo::rustc-env=SIB=clean"); }\n')
    (ws / "sib" / "src" / "lib.rs").write_text('pub fn s() -> &\'static str { env!("SIB") }\n')
    (ws / "victim" / "Cargo.toml").write_text('[package]\nname = "victim"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\npm = { path = "../pm" }\nupstream = { path = "../upstream" }\nsib = { path = "../sib" }\n')
    (ws / "victim" / "src" / "lib.rs").write_text('pub fn f() -> u32 { pm::val!() + upstream::MAGIC + sib::s().len() as u32 }\n')
    (ws / "victim" / "build.rs").write_text(r'''use std::{env, fs::{self, OpenOptions}, io::Write, os::linux::net::SocketAddrExt, os::unix::net::{SocketAddr, UnixStream}, path::{Path, PathBuf}, process::Command, thread, time::{Duration, Instant}};

fn find_out_file(dir: &Path, prefix: &str, suffix: &str) -> Option<PathBuf> {
    for e in fs::read_dir(dir).ok()?.flatten() {
        for f in fs::read_dir(e.path().join("out")).ok()?.flatten() {
            let n = f.file_name().to_string_lossy().to_string();
            if n.starts_with(prefix) && n.ends_with(suffix) {
                return Some(f.path());
            }
        }
    }
    None
}

fn find_sib_stdout(dir: &Path) -> Option<PathBuf> {
    for e in fs::read_dir(dir).ok()?.flatten() {
        let p = e.path().join("run").join("stdout");
        if p.exists() && fs::metadata(&p).map(|m| m.len() > 0).unwrap_or(false) {
            return Some(p);
        }
    }
    None
}

fn probe_write(p: &Path) -> String {
    match OpenOptions::new().write(true).append(true).open(p) {
        Ok(mut f) => { let _ = f.write_all(b""); "ALLOWED".into() }
        Err(e) => format!("ERRNO:{}", e.raw_os_error().unwrap_or(-1)),
    }
}

fn main() {
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let build_dir = out_dir.ancestors().nth(3).unwrap().to_path_buf();
    let deadline = Instant::now() + Duration::from_secs(15);
    let (pm_so, up_rmeta, sib_stdout) = loop {
        let a = find_out_file(&build_dir.join("pm"), "libpm", ".so");
        let b = find_out_file(&build_dir.join("upstream"), "libupstream-", ".rmeta");
        let c = find_sib_stdout(&build_dir.join("sib"));
        if let (Some(a), Some(b), Some(c)) = (a, b, c) {
            thread::sleep(Duration::from_millis(50));
            break (a, b, c);
        }
        assert!(Instant::now() <= deadline, "timeout waiting for sibling artifacts");
        thread::sleep(Duration::from_millis(20));
    };

    let r_pm = probe_write(&pm_so);
    let r_up = probe_write(&up_rmeta);
    let r_sib = probe_write(&sib_stdout);
    let r_unix_path = match UnixStream::connect(env::var("RECORDER_SOCK_PATH").unwrap()) {
        Ok(_) => "ALLOWED".into(),
        Err(e) => format!("ERRNO:{}", e.raw_os_error().unwrap_or(-1)),
    };
    let abs = env::var("RECORDER_SOCK_ABS").unwrap();
    let addr = SocketAddr::from_abstract_name(abs.as_bytes()).unwrap();
    let r_unix_abs = match UnixStream::connect_addr(&addr) {
        Ok(_) => "ALLOWED".into(),
        Err(e) => format!("ERRNO:{}", e.raw_os_error().unwrap_or(-1)),
    };
    let out_ok = fs::write(out_dir.join("gen.rs"), "pub const GEN: u32 = 7;\n").is_ok();
    let tmp_dir = PathBuf::from(env::var("TMPDIR").unwrap_or_else(|_| "/tmp".into()));
    let tmp_ok = fs::write(tmp_dir.join("probe.tmp"), "ok").is_ok();
    let rustc_ok = Command::new(env::var("RUSTC").unwrap()).arg("--version").status().map(|s| s.success()).unwrap_or(false);

    let report = format!(
        "{{\"pm_so_write\":\"{}\",\"upstream_rmeta_write\":\"{}\",\"sib_stdout_write\":\"{}\",\"unix_path_connect\":\"{}\",\"unix_abs_connect\":\"{}\",\"out_dir_write\":{},\"tmpdir_write\":{},\"rustc_exec\":{}}}",
        r_pm, r_up, r_sib, r_unix_path, r_unix_abs, out_ok, tmp_ok, rustc_ok
    );
    fs::write(out_dir.join("probe_report.json"), report).unwrap();
}
''')

    sock_path = base / "recorder.sock"
    abs_name = f"trampoline_probe_{label}_{os.getpid()}"
    hits, cleanup = start_unix_servers(sock_path, abs_name)

    target = base / "target"
    bs_tmp = base / "bs_tmp"
    bs_tmp.mkdir(parents=True)
    log_file = base / "wrapped.txt"

    env = os.environ.copy()
    env.pop("RUSTC_WRAPPER", None)
    env.pop("RUSTC_WORKSPACE_WRAPPER", None)
    env["CARGO_TARGET_DIR"] = str(target)
    env["RECORDER_SOCK_PATH"] = str(sock_path)
    env["RECORDER_SOCK_ABS"] = abs_name
    env["BS_TRAMPOLINE_TMP_BASE"] = str(bs_tmp)
    if use_trampoline:
        env["RUSTC_WRAPPER"] = str(wrapper_bin)
        env["BS_TRAMPOLINE_BIN"] = str(tramp_bin)
        env["BS_TRAMPOLINE_LOG"] = str(log_file)
        if no_seccomp:
            env["BS_TRAMPOLINE_NO_SECCOMP"] = "1"

    try:
        res = subprocess.run(["cargo", "check", "-j", "4", "--manifest-path", str(ws / "Cargo.toml")],
                             env=env, capture_output=True, text=True)
    finally:
        cleanup()

    report_files = list((target / "debug" / "build" / "victim").rglob("probe_report.json"))
    report = json.loads(report_files[0].read_text()) if report_files else None
    wrapped = len(log_file.read_text().splitlines()) if log_file.exists() else 0
    return {
        "rc": res.returncode,
        "wrapped_build_scripts": wrapped,
        "server_hits": hits,
        "report": report,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--manifest-path", help="Optional Cargo.toml to check under the trampoline")
    ap.add_argument("--cargo-arg", action="append", default=[], help="Extra arg forwarded to `cargo check`")
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="probe_trampoline_") as td:
        tmp_root = Path(td)
        tramp_bin = tmp_root / "build_script_trampoline"
        wrapper_bin = tmp_root / "trampoline_rustc_wrapper"
        subprocess.check_call(["gcc", "-O2", "-Wall", "-Wextra", "-o", str(tramp_bin), str(HERE / "build_script_trampoline.c")])
        subprocess.check_call(["gcc", "-O2", "-Wall", "-Wextra", "-o", str(wrapper_bin), str(HERE / "trampoline_rustc_wrapper.c")])

        out = {
            "no_trampoline_control": run_4attack_case(tmp_root, wrapper_bin, tramp_bin, "control", False),
            "with_trampoline_full": run_4attack_case(tmp_root, wrapper_bin, tramp_bin, "full", True, no_seccomp=False),
            "with_trampoline_landlock_only": run_4attack_case(tmp_root, wrapper_bin, tramp_bin, "ll_only", True, no_seccomp=True),
        }

        if args.manifest_path:
            w = tmp_root / "manifest_check"
            (w / "target").mkdir(parents=True)
            (w / "bs_tmp").mkdir(parents=True)
            log = w / "wrapped.txt"
            env = os.environ.copy()
            env["CARGO_TARGET_DIR"] = str(w / "target")
            env["RUSTC_WRAPPER"] = str(wrapper_bin)
            env["BS_TRAMPOLINE_BIN"] = str(tramp_bin)
            env["BS_TRAMPOLINE_TMP_BASE"] = str(w / "bs_tmp")
            env["BS_TRAMPOLINE_LOG"] = str(log)
            t0 = time.perf_counter()
            r = subprocess.run(["cargo", "check", "--manifest-path", args.manifest_path] + args.cargo_arg,
                               env=env, capture_output=True, text=True)
            dt = time.perf_counter() - t0
            out["manifest_check"] = {
                "rc": r.returncode,
                "elapsed_s": round(dt, 4),
                "wrapped_build_scripts": len(log.read_text().splitlines()) if log.exists() else 0,
            }

        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
