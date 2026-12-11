#!/usr/bin/env python3
"""Verify static-PIE Rust reproducibility across two distinct build directories
and empirically demonstrate POSIX exit(256)==0, ExitStatus::code()==None, and
abort() behavior under SYS_tgkill -> EPERM.
"""
import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

REPRO_SRC = """
fn fib(n: u64) -> u64 {
    if n <= 1 { n } else { fib(n - 1).wrapping_add(fib(n - 2)) }
}
fn main() {
    let p = file!();
    println!("fib10={} file={}", fib(10), p);
}
"""

POSIX_TRAPS_SRC = r"""
use std::os::unix::process::ExitStatusExt;
use std::process::Command;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() > 1 {
        match args[1].as_str() {
            "exit256" => std::process::exit(256),
            "exit257" => std::process::exit(257),
            "abort" => std::process::abort(),
            "sigkill-self" => unsafe { libc_kill(libc_getpid(), 9); },
            _ => {}
        }
        return;
    }
    let exe = std::env::current_exe().unwrap();
    for mode in ["exit256", "exit257", "abort", "sigkill-self"] {
        let st = Command::new(&exe).arg(mode).status().unwrap();
        println!("mode={:12} success={} code={:?} signal={:?} raw_wait_status=0x{:x}",
                 mode, st.success(), st.code(), st.signal(), st.into_raw());
    }
}
extern "C" {
    #[link_name = "kill"] fn libc_kill(pid: i32, sig: i32) -> i32;
    #[link_name = "getpid"] fn libc_getpid() -> i32;
}
"""


def check_repro(rustc: str, target: str | None):
    home = os.environ.get("HOME", "")
    configs = [
        ("naive_no_remap", [], False),
        ("remap_cgu1_lto_false", ["-C", "codegen-units=1", "-C", "lto=false", "-C", "symbol-mangling-version=v0"], True),
        ("remap_cgu1_lto_false_no_build_id", ["-C", "codegen-units=1", "-C", "lto=false", "-C", "symbol-mangling-version=v0", "-C", "link-arg=-Wl,--build-id=none"], True),
    ]
    for label, extra, remap in configs:
        hashes = []
        for idx, dname in enumerate(["dir_alpha_111", "dir_omega_999999"]):
            with tempfile.TemporaryDirectory(prefix=f"{dname}_") as td:
                tdp = Path(td)
                src = tdp / "main.rs"
                out = tdp / "app"
                src.write_text(REPRO_SRC)
                flags = ["-O", "-C", "target-feature=+crt-static", "-C", "relocation-model=pie"]
                if target:
                    flags += ["--target", target, "-C", "link-self-contained=yes"]
                flags += list(extra)
                if remap:
                    flags += ["--remap-path-prefix", f"{tdp}=/src"]
                    if home:
                        flags += ["--remap-path-prefix", f"{home}=/home"]
                subprocess.run([rustc, *flags, str(src), "-o", str(out)], cwd=str(tdp), check=True)
                hashes.append(hashlib.sha256(out.read_bytes()).hexdigest())
        print(f"{label:34s}: identical={hashes[0] == hashes[1]} sha={hashes[0][:16]} vs {hashes[1][:16]}")


def check_posix_traps(rustc: str, launcher: str | None):
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        src = tdp / "posix_traps.rs"
        bin_p = tdp / "posix_traps"
        src.write_text(POSIX_TRAPS_SRC)
        subprocess.run([rustc, "-O", str(src), "-o", str(bin_p)], check=True)
        print(subprocess.check_output([str(bin_p)], text=True).strip())
        if launcher:
            for mode in ["abort", "sigkill-self"]:
                p = subprocess.run([launcher, "--block-setsid", "--block-signals", "--", str(bin_p), mode], capture_output=True)
                print(f"{mode}_under_signal_EPERM: rc={p.returncode}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rustc", default="rustc")
    ap.add_argument("--target", default=None)
    ap.add_argument("--launcher", default=None)
    args = ap.parse_args()
    check_repro(args.rustc, args.target)
    check_posix_traps(args.rustc, args.launcher)


if __name__ == "__main__":
    main()
