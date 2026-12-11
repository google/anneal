#!/usr/bin/env python3
"""Revalidation probe: linking host executables and proc-macro .so crates via
rustc's bundled `rust-lld` + a minimal pinned glibc CRT directory with ZERO
`/usr/bin/gcc`, `/usr/bin/cc`, `/usr/libexec`, or `/usr/bin/ld` on PATH.

Usage:
  python3 -B probe_rust_lld_minimal_crt.py [--rustc /path/to/rustc] [--zerocopy-dir /path/to/zerocopy]
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


def locate_file(candidates: list[str], gcc_query: str | None = None) -> Path:
    for c in candidates:
        p = Path(c)
        if p.exists():
            return p.resolve()
    if gcc_query:
        out = subprocess.check_output(["gcc", f"-print-file-name={gcc_query}"], text=True).strip()
        p = Path(out)
        if p.exists():
            return p.resolve()
    raise FileNotFoundError(f"Could not locate any of {candidates} (gcc query: {gcc_query})")


def stage_min_crt(crt_dir: Path) -> dict[str, int]:
    crt_dir.mkdir(parents=True, exist_ok=True)
    sources = {
        "Scrt1.o": locate_file(["/usr/lib/x86_64-linux-gnu/Scrt1.o", "/usr/lib64/Scrt1.o"], "Scrt1.o"),
        "crti.o": locate_file(["/usr/lib/x86_64-linux-gnu/crti.o", "/usr/lib64/crti.o"], "crti.o"),
        "crtn.o": locate_file(["/usr/lib/x86_64-linux-gnu/crtn.o", "/usr/lib64/crtn.o"], "crtn.o"),
        "crtbeginS.o": locate_file([], "crtbeginS.o"),
        "crtendS.o": locate_file([], "crtendS.o"),
        "libc.so.6": locate_file(["/usr/lib/x86_64-linux-gnu/libc.so.6", "/lib64/libc.so.6"]),
        "libc_nonshared.a": locate_file(["/usr/lib/x86_64-linux-gnu/libc_nonshared.a", "/usr/lib64/libc_nonshared.a"]),
        "ld-linux-x86-64.so.2": locate_file(["/usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2", "/lib64/ld-linux-x86-64.so.2"]),
        "libgcc_s.so.1": locate_file(["/usr/lib/x86_64-linux-gnu/libgcc_s.so.1", "/lib64/libgcc_s.so.1"]),
        "libm.so.6": locate_file(["/usr/lib/x86_64-linux-gnu/libm.so.6", "/lib64/libm.so.6"]),
    }
    sizes: dict[str, int] = {}
    for name, src in sources.items():
        dst = crt_dir / name
        shutil.copy2(src, dst)
        sizes[name] = dst.stat().st_size

    libc_script = crt_dir / "libc.so"
    libc_script.write_text("GROUP ( libc.so.6 libc_nonshared.a AS_NEEDED ( ld-linux-x86-64.so.2 ) )\n")
    sizes["libc.so"] = libc_script.stat().st_size

    os.symlink("libgcc_s.so.1", crt_dir / "libgcc_s.so")
    os.symlink("libm.so.6", crt_dir / "libm.so")

    for lib in ("dl", "pthread", "rt", "util"):
        p = crt_dir / f"lib{lib}.a"
        p.write_bytes(b"!<arch>\n")
        sizes[f"lib{lib}.a"] = p.stat().st_size
    return sizes


def audit_strace_execs(log_path: Path) -> list[str]:
    execs: set[str] = set()
    for line in log_path.read_text().splitlines():
        if "execve(" in line and "= 0" in line:
            m = re.search(r'execve\("([^"]+)"', line)
            if m:
                execs.add(m.group(1))
    forbidden = [
        b for b in sorted(execs)
        if any(tok in b for tok in ("gcc", "/cc", "collect2", "/usr/bin/ld", "/usr/libexec"))
    ]
    assert not forbidden, f"Forbidden host C-toolchain binaries executed: {forbidden}"
    return sorted(execs)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--rustc", default=shutil.which("rustc") or "rustc")
    ap.add_argument("--zerocopy-dir", default=None, help="Optional path to zerocopy crate directory (containing Cargo.toml & vendor/)")
    args = ap.parse_args()

    rustc = str(Path(args.rustc).resolve())
    sysroot = Path(subprocess.check_output([rustc, "--print", "sysroot"], text=True).strip())
    rust_lld = sysroot / "lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
    assert rust_lld.exists(), f"Missing bundled rust-lld at {rust_lld}"

    with tempfile.TemporaryDirectory(prefix="probe_rust_lld_crt_") as td:
        root = Path(td)
        crt = root / "min_crt"
        empty_path = root / "empty_path"
        empty_path.mkdir()
        sizes = stage_min_crt(crt)
        print(f"Minimal pinned glibc CRT closure: {len(sizes)} regular files, {sum(sizes.values()):,} bytes")

        # 1. Self-contained executable probe (tests float/libm, catch_unwind, thread::spawn)
        exe_rs = root / "probe_exe.rs"
        exe_rs.write_text(
            'fn main() {\n'
            '    let x: f64 = std::hint::black_box(1.5_f64).sin();\n'
            '    assert!((x - 0.9974949866).abs() < 1e-6);\n'
            '    assert!(std::panic::catch_unwind(|| panic!("unwind")).is_err());\n'
            '    assert_eq!(std::thread::spawn(|| 42usize).join().unwrap(), 42);\n'
            '    println!("EXE_OK");\n'
            '}\n'
        )
        exe_bin = root / "probe_exe"
        exe_log = root / "strace_exe.log"
        subprocess.run(
            [
                "strace", "-f", "-e", "execve,openat", "-o", str(exe_log),
                "/usr/bin/env", "-i", "HOME=/tmp", f"PATH={empty_path}",
                rustc, "--edition=2021", str(exe_rs), "-o", str(exe_bin),
                "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
                "-C", "link-arg=--dynamic-linker=/lib64/ld-linux-x86-64.so.2",
                "-C", f"link-arg=-L{crt}",
                "-C", f"link-arg={crt}/Scrt1.o",
                "-C", f"link-arg={crt}/crti.o",
                "-C", f"link-arg={crt}/crtbeginS.o",
                "-C", f"link-arg={crt}/crtendS.o",
                "-C", f"link-arg={crt}/crtn.o",
            ],
            check=True,
        )
        exe_out = subprocess.check_output([str(exe_bin)], text=True).strip()
        assert exe_out == "EXE_OK"
        print("Executable probe execs:", audit_strace_execs(exe_log))

        # 2. Self-contained proc-macro .so probe (zero CRT .o files) + rustc expansion test
        pm_rs = root / "mini_pm.rs"
        pm_rs.write_text(
            'extern crate proc_macro;\n'
            'use proc_macro::TokenStream;\n'
            '#[proc_macro_derive(HelloDerive)]\n'
            'pub fn derive_hello(_input: TokenStream) -> TokenStream {\n'
            '    "impl Foo { fn answer() -> u32 { 42 } }".parse().unwrap()\n'
            '}\n'
        )
        pm_so = root / "libmini_pm.so"
        pm_log = root / "strace_pm.log"
        subprocess.run(
            [
                "strace", "-f", "-e", "execve,openat", "-o", str(pm_log),
                "/usr/bin/env", "-i", "HOME=/tmp", f"PATH={empty_path}",
                rustc, "--edition=2021", "--crate-name", "mini_pm", "--crate-type=proc-macro",
                str(pm_rs), "-o", str(pm_so),
                "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
                "-C", f"link-arg=-L{crt}",
            ],
            check=True,
        )
        print("Proc-macro .so probe execs:", audit_strace_execs(pm_log))

        use_pm_rs = root / "use_pm.rs"
        use_pm_rs.write_text(
            '#[derive(mini_pm::HelloDerive)]\n'
            'struct Foo;\n'
            'fn main() { assert_eq!(Foo::answer(), 42); println!("PM_EXPAND_OK"); }\n'
        )
        use_pm_bin = root / "use_pm"
        subprocess.run(
            [
                "/usr/bin/env", "-i", "HOME=/tmp", f"PATH={empty_path}",
                rustc, "--edition=2021", str(use_pm_rs), "-o", str(use_pm_bin),
                "--extern", f"mini_pm={pm_so}",
                "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
                "-C", "link-arg=--dynamic-linker=/lib64/ld-linux-x86-64.so.2",
                "-C", f"link-arg=-L{crt}", "-C", f"link-arg={crt}/Scrt1.o",
            ],
            check=True,
        )
        assert subprocess.check_output([str(use_pm_bin)], text=True).strip() == "PM_EXPAND_OK"
        print("Proc-macro dlopen + expansion + execution: PM_EXPAND_OK")

        # 3. Optional full offline `cargo build --features derive` on google/zerocopy
        if args.zerocopy_dir:
            zc_dir = Path(args.zerocopy_dir).resolve()
            cargo = str((sysroot / "bin/cargo").resolve())
            wrapper = root / "rust-lld-crt-wrapper"
            wrapper.write_text(
                f"#!/bin/sh\nset -eu\n"
                f'if [ "$#" -ge 2 ] && [ "$1" = "-flavor" ]; then flavor="$2"; shift 2; else flavor="gnu"; fi\n'
                f'is_shared=0\nfor a in "$@"; do if [ "$a" = "-shared" ]; then is_shared=1; break; fi; done\n'
                f'if [ "$is_shared" -eq 1 ]; then\n'
                f'  exec "{rust_lld}" -flavor "$flavor" -L"{crt}" "{crt}/crti.o" "{crt}/crtbeginS.o" "$@" "{crt}/crtendS.o" "{crt}/crtn.o"\n'
                f'else\n'
                f'  exec "{rust_lld}" -flavor "$flavor" --dynamic-linker=/lib64/ld-linux-x86-64.so.2 -L"{crt}" "{crt}/Scrt1.o" "{crt}/crti.o" "{crt}/crtbeginS.o" "$@" "{crt}/crtendS.o" "{crt}/crtn.o"\n'
                f'fi\n'
            )
            wrapper.chmod(0o755)
            zc_log = root / "strace_cargo_zerocopy.log"
            subprocess.run(
                [
                    "strace", "-f", "-e", "execve", "-o", str(zc_log),
                    "/usr/bin/env", "-i", "HOME=/tmp", f"PATH={empty_path}",
                    f"RUSTC={rustc}", f"CARGO_TARGET_DIR={root / 'zc_target'}",
                    f"CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER={wrapper}",
                    "RUSTFLAGS=-C linker-flavor=ld.lld",
                    cargo, "build", "--offline", "--manifest-path", str(zc_dir / "Cargo.toml"),
                    "--features", "derive",
                ],
                cwd=zc_dir,
                check=True,
            )
            print("Full zerocopy cargo build execs:", audit_strace_execs(zc_log))


if __name__ == "__main__":
    main()
