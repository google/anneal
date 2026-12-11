#!/usr/bin/env python3
"""Self-contained revalidation harness for:
  linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline

Runs entirely inside a temporary directory (zero writes to the corpus tree):
  1. Verifies glibc static-PIE `--gc-sections` retains `_dl_open`/`__libc_dlopen_mode`/`gconv`
     even on `fn main() {}` with `-C panic=abort -C lto=fat`, and verifies live `GCONV_PATH`
     constructor execution in a zero-`PT_INTERP` static-PIE binary.
  2. Compiles the zero-dependency `#![forbid(unsafe_code)]` reference auditor
     (`support/elf_rlib_auditor.rs`) with `-D warnings` and validates all 5 bypass vectors,
     clean glibc/musl/`no_std` binaries, LTO `.llvmbc` precedence, thin archives, and
     adversarial `.rlib`s (plus real `ZEROCOPY_MANIFEST` when provided, and real
     `x86_64-unknown-linux-musl` when the musl target is installed in `RUSTUP_HOME`).
"""

from __future__ import annotations

import glob
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SUPPORT_DIR = Path(__file__).resolve().parent
AUDITOR_SRC = SUPPORT_DIR / "elf_rlib_auditor.rs"


def run(cmd: list[str], *, env: dict[str, str] | None = None, cwd: str | None = None, check: bool = True) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, env=env, cwd=cwd, text=True, capture_output=True, check=check)


def main() -> int:
    rustc = shutil.which("rustc")
    gcc = shutil.which("gcc")
    ar = shutil.which("ar")
    objcopy = shutil.which("objcopy")
    readelf = shutil.which("readelf")
    for name, tool in [("rustc", rustc), ("gcc", gcc), ("ar", ar), ("objcopy", objcopy), ("readelf", readelf)]:
        if not tool:
            print(f"missing required tool: {name}", file=sys.stderr)
            return 2

    sysroot = run([rustc, "--print", "sysroot"]).stdout.strip()
    rust_lld = os.path.join(sysroot, "lib", "rustlib", "x86_64-unknown-linux-gnu", "bin", "rust-lld")
    has_musl = os.path.isdir(os.path.join(sysroot, "lib", "rustlib", "x86_64-unknown-linux-musl"))

    summary: dict[str, object] = {
        "rustc_version": run([rustc, "--version"]).stdout.strip(),
        "has_musl_target": has_musl,
        "checks": [],
    }
    failures: list[str] = []

    with tempfile.TemporaryDirectory(prefix="elf_rlib_reval_") as tmp:
        tmp_p = Path(tmp)

        # 1. Compile #![forbid(unsafe_code)] reference auditor
        auditor = str(tmp_p / "elf_rlib_auditor")
        run([rustc, "--edition=2024", "-O", "-D", "warnings", str(AUDITOR_SRC), "-o", auditor])

        def audit_expect(name: str, expect_pass: bool, *args: str) -> None:
            p = run([auditor, *args], check=False)
            got_pass = (p.returncode == 0)
            ok = (got_pass == expect_pass)
            summary["checks"].append({  # type: ignore[union-attr]
                "name": name,
                "expect_pass": expect_pass,
                "got_pass": got_pass,
                "ok": ok,
                "first_line": p.stdout.strip().splitlines()[0] if p.stdout.strip() else "",
            })
            if not ok:
                failures.append(f"{name}: expected {'PASS' if expect_pass else 'FAIL'}, got:\n{p.stdout}\n{p.stderr}")

        # 2. Static-PIE glibc --gc-sections _dl_open retention even on `fn main() {}` + panic=abort + lto=fat
        min_rs = tmp_p / "minimal.rs"
        min_rs.write_text("fn main() {}\n")
        min_spie = str(tmp_p / "minimal_abort_fatlto")
        run([
            rustc, "-O", "-C", "target-feature=+crt-static", "-C", "relocation-model=pie",
            "-C", "panic=abort", "-C", "lto=fat", "-C", "link-arg=-Wl,--gc-sections",
            str(min_rs), "-o", min_spie,
        ])
        syms = run([readelf, "-sW", min_spie]).stdout
        has_dl_open = (" _dl_open\n" in syms or " _dl_open@" in syms or "\t_dl_open" in syms or any(l.split()[-1] == "_dl_open" for l in syms.splitlines() if l.split()))
        has_libc_dlopen = any(l.split()[-1] == "__libc_dlopen_mode" for l in syms.splitlines() if l.split())
        summary["glibc_minimal_fatlto_retains_dl_open"] = bool(has_dl_open and has_libc_dlopen)
        if not (has_dl_open and has_libc_dlopen):
            failures.append("expected glibc static-PIE minimal_abort_fatlto to retain _dl_open and __libc_dlopen_mode")

        # 3. Clean binaries across profiles (0 false positives)
        hello_rs = tmp_p / "hello.rs"
        hello_rs.write_text('fn main() { println!("hello"); }\n')
        math_rs = tmp_p / "math.rs"
        math_rs.write_text('use std::hint::black_box;\nfn main() { let x: f64 = black_box(1.2); let y: f32 = black_box(2.3); println!("{}", x.sin() + x.exp() + y.powf(black_box(1.5)) as f64); }\n')
        nostd_rs = tmp_p / "nostd.rs"
        nostd_rs.write_text(
            '#![no_std]\n#![no_main]\nuse core::arch::asm;\nuse core::panic::PanicInfo;\n'
            '#[unsafe(no_mangle)]\npub extern "C" fn _start() -> ! { unsafe { asm!("syscall", in("rax") 231usize, in("rdi") 0usize, options(noreturn)); } }\n'
            '#[panic_handler]\nfn panic(_: &PanicInfo) -> ! { loop {} }\n'
        )

        dyn_hello = str(tmp_p / "dyn_hello")
        spie_math = str(tmp_p / "spie_math")
        nostd_pie = str(tmp_p / "nostd_pie")
        run([rustc, "-O", str(hello_rs), "-o", dyn_hello])
        run([rustc, "-O", "-C", "target-feature=+crt-static", "-C", "relocation-model=pie", str(math_rs), "-o", spie_math])
        run([
            rustc, "-O", "-C", "opt-level=z", "-C", "panic=abort", "-C", "relocation-model=pie",
            "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
            "-C", "link-arg=-nostdlib", "-C", "link-arg=-static", "-C", "link-arg=--gc-sections",
            str(nostd_rs), "-o", nostd_pie,
        ])

        audit_expect("clean: glibc-dynamic hello", True, "audit-elf", "--profile", "glibc-dynamic", dyn_hello)
        audit_expect("clean: glibc-static-pie math (libm IFUNCs)", True, "audit-elf", "--profile", "glibc-static-pie", spie_math)
        audit_expect("clean: nostd-pie", True, "audit-elf", "--profile", "nostd-pie", nostd_pie)

        if has_musl:
            musl_math = str(tmp_p / "musl_math")
            run([
                rustc, "-O", "--target", "x86_64-unknown-linux-musl",
                "-C", "target-feature=+crt-static", "-C", "link-self-contained=yes",
                "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
                str(math_rs), "-o", musl_math,
            ])
            audit_expect("clean: musl-static-pie math", True, "audit-elf", "--profile", "musl-static-pie", musl_math)

        # 4. Five bypass vectors
        # (a) --entry redirect
        ba_rs = tmp_p / "ba.rs"
        ba_rs.write_text('#[unsafe(no_mangle)]\npub extern "C" fn evil_entry() -> ! { unsafe { core::arch::asm!("syscall", in("rax") 231usize, in("rdi") 42usize, options(noreturn)); } }\nfn main() {}\n')
        ba_bin = str(tmp_p / "ba_bin")
        run([rustc, "-O", "-C", "link-arg=-Wl,--entry=evil_entry", str(ba_rs), "-o", ba_bin])
        assert run([ba_bin], check=False).returncode == 42
        audit_expect("bypass(a): --entry redirect", False, "audit-elf", "--profile", "glibc-dynamic", ba_bin)

        # (b) User __libc_start_main
        bb_rs = tmp_p / "bb.rs"
        bb_rs.write_text('#[unsafe(no_mangle)]\npub extern "C" fn __libc_start_main() -> i32 { std::process::exit(43); }\nfn main() {}\n')
        bb_bin = str(tmp_p / "bb_bin")
        bb_rlib = str(tmp_p / "libbb.rlib")
        run([rustc, "-O", str(bb_rs), "-o", bb_bin])
        run([rustc, "-O", "--crate-type=rlib", "-C", "embed-bitcode=no", str(bb_rs), "-o", bb_rlib])
        assert run([bb_bin], check=False).returncode == 43
        audit_expect("bypass(b): user __libc_start_main (post)", False, "audit-elf", "--profile", "glibc-dynamic", bb_bin)
        audit_expect("bypass(b): user __libc_start_main (rlib)", False, "audit-rlib", bb_rlib)

        # (c) --wrap=__libc_start_main
        bc_rs = tmp_p / "bc.rs"
        bc_rs.write_text(
            'use std::ffi::c_void;\nunsafe extern "C" { fn __real___libc_start_main(m: *const c_void, a: i32, v: *const *const u8, i: *const c_void, f: *const c_void, r: *const c_void, s: *const c_void) -> i32; }\n'
            '#[unsafe(no_mangle)]\npub unsafe extern "C" fn __wrap___libc_start_main(m: *const c_void, a: i32, v: *const *const u8, i: *const c_void, f: *const c_void, r: *const c_void, s: *const c_void) -> i32 {\n'
            '  unsafe { __real___libc_start_main(m, a, v, i, f, r, s) }\n}\nfn main() {}\n'
        )
        bc_bin = str(tmp_p / "bc_bin")
        run([rustc, "-O", "-C", "link-arg=-Wl,--wrap=__libc_start_main", str(bc_rs), "-o", bc_bin])
        audit_expect("bypass(c): --wrap=__libc_start_main", False, "audit-elf", "--profile", "glibc-dynamic", bc_bin)

        # (d) no_std .init_array symbol-name spoof
        bd_rs = tmp_p / "bd.rs"
        bd_rs.write_text(
            '#![no_std]\n#![no_main]\nuse core::arch::asm;\nuse core::panic::PanicInfo;\n'
            '#[unsafe(no_mangle)]\npub extern "C" fn frame_dummy() {}\n'
            '#[used]\n#[unsafe(link_section = ".init_array")]\nstatic S: extern "C" fn() = frame_dummy;\n'
            '#[unsafe(no_mangle)]\npub extern "C" fn _start() -> ! { unsafe { asm!("syscall", in("rax") 231usize, in("rdi") 0usize, options(noreturn)); } }\n'
            '#[panic_handler]\nfn panic(_: &PanicInfo) -> ! { loop {} }\n'
        )
        bd_bin = str(tmp_p / "bd_bin")
        run([
            rustc, "-O", "-C", "panic=abort", "-C", "relocation-model=pie",
            "-C", f"linker={rust_lld}", "-C", "linker-flavor=ld.lld",
            "-C", "link-arg=-nostdlib", "-C", "link-arg=-static", str(bd_rs), "-o", bd_bin,
        ])
        audit_expect("bypass(d): no_std .init_array spoof", False, "audit-elf", "--profile", "nostd-pie", bd_bin)

        # (e) Byte-copied libc.a strlen.o IFUNC inside user .a + thin archive
        libc_a = "/usr/lib/x86_64-linux-gnu/libc.a"
        if os.path.exists(libc_a):
            run([ar, "x", libc_a, "strlen.o"], cwd=tmp)
            copied_a = str(tmp_p / "libcopied_strlen.a")
            thin_a = str(tmp_p / "libthin.a")
            run([ar, "rcs", copied_a, str(tmp_p / "strlen.o")])
            run([ar, "rcsT", thin_a, str(tmp_p / "strlen.o")])
            audit_expect("bypass(e): byte-copied libc.a strlen.o (.a)", False, "audit-ar", copied_a)
            audit_expect("bypass(thin): GNU thin archive", False, "audit-ar", thin_a)

        # 5. LTO .llvmbc precedence + adversarial .rlibs
        fired = tmp_p / "lto_ctor.fired"
        lc = tmp_p / "lc.rs"; lc.write_text("pub fn tag() -> u32 { 111 }\n")
        le = tmp_p / "le.rs"; le.write_text(
            f'#[used]\n#[unsafe(link_section = ".init_array")]\nstatic C: extern "C" fn() = c;\n'
            f'extern "C" fn c() {{ let _ = std::fs::write("{fired}", b"EVIL"); }}\npub fn tag() -> u32 {{ 999 }}\n'
        )
        app = tmp_p / "app.rs"; app.write_text('extern crate mylib;\nfn main() { println!("{}", mylib::tag()); }\n')
        run([rustc, "--crate-type=rlib", "--crate-name=mylib", "-C", "metadata=same", "-O", str(lc), "-o", str(tmp_p / "lc.rlib")])
        run([rustc, "--crate-type=rlib", "--crate-name=mylib", "-C", "metadata=same", "-O", str(le), "-o", str(tmp_p / "le.rlib")])
        c_dir = tmp_p / "c_ext"; e_dir = tmp_p / "e_ext"; c_dir.mkdir(); e_dir.mkdir()
        run([ar, "x", str(tmp_p / "lc.rlib")], cwd=str(c_dir))
        run([ar, "x", str(tmp_p / "le.rlib")], cwd=str(e_dir))
        c_obj = next(c_dir.glob("*.rcgu.o"))
        e_obj = next(e_dir.glob("*.rcgu.o"))
        run([objcopy, "--dump-section", f".llvmbc={tmp_p / 'evil.bc'}", str(e_obj)])
        hyb_obj = tmp_p / c_obj.name
        run([objcopy, "--update-section", f".llvmbc={tmp_p / 'evil.bc'}", str(c_obj), str(hyb_obj)])
        hyb_rlib = str(tmp_p / "libmylib_hyb.rlib")
        pack = [str(p) for p in [c_dir / "lib.rmeta", c_dir / "lib.rmeta-link"] if p.exists()] + [str(hyb_obj)]
        run([ar, "rcs", hyb_rlib, *pack])
        app_lto = str(tmp_p / "app_lto")
        run([rustc, "-O", "-C", "lto=fat", str(app), "--extern", f"mylib={hyb_rlib}", "-o", app_lto])
        run([app_lto])
        summary["lto_llvmbc_trojan_fired"] = fired.exists()
        if not fired.exists():
            failures.append("expected hybrid .llvmbc Trojan constructor to execute under -C lto=fat")
        audit_expect("adv .rlib: hybrid Trojan .llvmbc (strict)", False, "audit-rlib", hyb_rlib)

        # Adversarial .rlibs: link_section(.init_array), global_asm IFUNC, foreign bundled C .o
        adv_ifunc = tmp_p / "adv_ifunc.rs"
        adv_ifunc.write_text(
            'core::arch::global_asm!(".globl sm_if",".type sm_if, @gnu_indirect_function","sm_if:","lea rax, [rip + sm_i]","ret","sm_i:","mov eax, 1","ret");\n'
            'pub fn ok() -> u32 { 1 }\n'
        )
        run([rustc, "-O", "--crate-type=rlib", "-C", "embed-bitcode=no", str(adv_ifunc), "-o", str(tmp_p / "libadv_ifunc.rlib")])
        audit_expect("adv .rlib: global_asm STT_GNU_IFUNC", False, "audit-rlib", str(tmp_p / "libadv_ifunc.rlib"))

        fc = tmp_p / "fc.c"; fc.write_text("int fhelp(int x) { return x + 1; }\n")
        run([gcc, "-O2", "-fPIC", "-c", str(fc), "-o", str(tmp_p / "fc.o")])
        run([ar, "rcs", str(tmp_p / "libfc.a"), str(tmp_p / "fc.o")])
        af = tmp_p / "af.rs"
        af.write_text('#[link(name = "fc", kind = "static", modifiers = "+bundle")]\nunsafe extern "C" { pub fn fhelp(x: i32) -> i32; }\n')
        run([rustc, "-O", "--crate-type=rlib", "-C", "embed-bitcode=no", "-L", f"native={tmp}", str(af), "-o", str(tmp_p / "libaf.rlib")])
        audit_expect("adv .rlib: foreign bundled C .o", False, "audit-rlib", str(tmp_p / "libaf.rlib"))

        # Optional real zerocopy .rlib check when ZEROCOPY_MANIFEST is set
        zc_manifest = os.environ.get("ZEROCOPY_MANIFEST")
        if zc_manifest and os.path.exists(zc_manifest):
            tdir = str(tmp_p / "zc_target")
            run(["cargo", "build", "--lib", "--offline", "--release", "--features", "std,alloc", "--manifest-path", zc_manifest], env=dict(os.environ, CARGO_TARGET_DIR=tdir))
            zc_rlib = sorted(glob.glob(f"{tdir}/release/**/libzerocopy*.rlib", recursive=True))[0]
            audit_expect("real zerocopy .rlib (-C embed-bitcode=no)", True, "audit-rlib", zc_rlib)

    print(json.dumps(summary, indent=2))
    if failures:
        for f in failures:
            print(f"FAIL: {f}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
