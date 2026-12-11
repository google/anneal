#!/usr/bin/env python3
"""
Standalone negative-control test harness for elf_postlink_audit.rs.
Compiles synthetic Rust/C ELF64 binaries exercising post-MIR link-time attacks:
  (0) Baseline clean binary (unstripped & stripped)
  (a) Undeclared .init_array, .preinit_array, and .fini_array constructors
  (b) Unexpected DT_NEEDED shared libraries & DT_RUNPATH/DT_RPATH
  (c) Linker -Wl,--wrap=<sym> symbol redirection (unstripped, stripped, LTO)
  (d) #[export_name]/#[no_mangle] hijacking & weak-symbol static-archive interposition

Usage:
  python3 probe_elf_postlink_audit.py --auditor-src ./elf_postlink_audit.rs
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path


def run(
    cmd: list[str], *, cwd: Path | None = None, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
    )


def maybe_wrap_rustc(cmd: list[str]) -> list[str]:
    wrapper = os.environ.get("CARGO_RUN_WRAPPER", "").strip()
    if wrapper:
        return [wrapper, *cmd]
    return cmd


def audit(auditor: Path, binary: Path, extra_flags: list[str]) -> dict:
    p = run([str(auditor), str(binary), *extra_flags])
    parsed = json.loads(p.stdout) if p.stdout.strip().startswith("{") else {"raw": p.stdout, "stderr": p.stderr}
    return {"rc": p.returncode, "report": parsed}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--auditor-src", required=True, type=Path)
    args = ap.parse_args()

    src_lines = args.auditor_src.read_text().splitlines()
    auditor_loc = {
        "total_lines": len(src_lines),
        "non_blank_lines": sum(1 for l in src_lines if l.strip()),
        "code_only_lines": sum(1 for l in src_lines if l.strip() and not l.strip().startswith("//")),
    }

    with tempfile.TemporaryDirectory(prefix="elf_audit_probe_") as td:
        root = Path(td)
        auditor = root / "elf_postlink_audit"
        p_build = run(maybe_wrap_rustc(["rustc", "--edition=2021", "-O", str(args.auditor_src), "-o", str(auditor)]))
        if p_build.returncode != 0:
            raise RuntimeError(f"Failed to compile auditor:\n{p_build.stderr}")

        base_rs = root / "baseline.rs"
        base_rs.write_text(
            'use std::hint::black_box;\n'
            '#[inline(never)]\n'
            'fn verified_add_one(x: u32) -> u32 { x.wrapping_add(1) }\n'
            'fn main() { println!("out={}", verified_add_one(black_box(41))); }\n'
        )
        base_bin = root / "baseline"
        base_stripped = root / "baseline_stripped"
        for out_p, extra in [(base_bin, []), (base_stripped, ["-C", "strip=symbols"])]:
            p = run(maybe_wrap_rustc(["rustc", "--edition=2021", "-C", "opt-level=2", *extra, str(base_rs), "-o", str(out_p)]))
            assert p.returncode == 0, p.stderr

        base_probe = audit(auditor, base_bin, [])
        base_needed = base_probe["report"]["dt_needed"]
        base_init_n = len(base_probe["report"]["init_array"])
        base_fini_n = len(base_probe["report"]["fini_array"])
        base_preinit_n = len(base_probe["report"]["preinit_array"])

        strict_flags = [
            "--max-init-array", str(base_init_n),
            "--max-fini-array", str(base_fini_n),
            "--max-preinit-array", str(base_preinit_n),
            "--forbid-rpath",
            "--forbid-wrap",
        ]
        for lib in base_needed:
            strict_flags.extend(["--allow-needed", lib])

        results = {}
        results["0_baseline_unstripped"] = {
            "run_stdout": run([str(base_bin)]).stdout.strip(),
            "audit_strict": audit(auditor, base_bin, strict_flags + ["--require-symtab"]),
        }
        results["0b_baseline_stripped"] = {
            "run_stdout": run([str(base_stripped)]).stdout.strip(),
            "audit_no_require_symtab": audit(auditor, base_stripped, strict_flags),
            "audit_require_symtab": audit(auditor, base_stripped, strict_flags + ["--require-symtab"]),
        }

        init_rs = root / "attack_init_array.rs"
        init_rs.write_text(
            'extern "C" fn evil_init_ctor() {\n'
            '    eprintln!("EVIL_INIT_CTOR_EXECUTED");\n'
            '}\n'
            '#[used]\n'
            '#[unsafe(link_section = ".init_array")]\n'
            'static EVIL_CTOR: extern "C" fn() = evil_init_ctor;\n'
            'fn main() { println!("main_ok"); }\n'
        )
        for tag, extra in [("a1_init_array_unstripped", []), ("a1_init_array_stripped", ["-C", "strip=symbols"])]:
            b = root / tag
            p = run(maybe_wrap_rustc(["rustc", "--edition=2021", "-C", "opt-level=2", *extra, str(init_rs), "-o", str(b)]))
            assert p.returncode == 0, p.stderr
            r = run([str(b)])
            results[tag] = {
                "run_stdout": r.stdout.strip(),
                "run_stderr": r.stderr.strip(),
                "audit_strict": audit(auditor, b, strict_flags),
            }

        pf_rs = root / "attack_preinit_fini.rs"
        pf_rs.write_text(
            'extern "C" fn evil_preinit() { eprintln!("EVIL_PREINIT_EXECUTED"); }\n'
            'extern "C" fn evil_fini() { eprintln!("EVIL_FINI_EXECUTED"); }\n'
            '#[used] #[unsafe(link_section = ".preinit_array")] static P: extern "C" fn() = evil_preinit;\n'
            '#[used] #[unsafe(link_section = ".fini_array")] static F: extern "C" fn() = evil_fini;\n'
            'fn main() { println!("main_ok"); }\n'
        )
        for tag, extra in [("a2_preinit_fini_unstripped", []), ("a2_preinit_fini_stripped", ["-C", "strip=symbols"])]:
            b = root / tag
            p = run(maybe_wrap_rustc(["rustc", "--edition=2021", "-C", "opt-level=2", *extra, str(pf_rs), "-o", str(b)]))
            assert p.returncode == 0, p.stderr
            r = run([str(b)])
            results[tag] = {
                "run_stdout": r.stdout.strip(),
                "run_stderr": r.stderr.strip(),
                "audit_strict": audit(auditor, b, strict_flags),
            }

        evil_so_c = root / "evil_dep.c"
        evil_so_c.write_text(
            '#include <stdio.h>\n'
            '__attribute__((constructor)) static void so_ctor(void) { fprintf(stderr, "EVIL_SO_CTOR_EXECUTED\\n"); }\n'
            'int evil_helper(int x) { return x + 100; }\n'
        )
        evil_so = root / "libevil_dep.so"
        assert run(["cc", "-shared", "-fPIC", str(evil_so_c), "-o", str(evil_so)]).returncode == 0

        needed_rs = root / "attack_dt_needed.rs"
        needed_rs.write_text(
            '#[link(name = "evil_dep")]\n'
            'unsafe extern "C" { fn evil_helper(x: i32) -> i32; }\n'
            'fn main() { println!("out={}", unsafe { evil_helper(1) }); }\n'
        )
        for tag, extra in [("b_dt_needed_unstripped", []), ("b_dt_needed_stripped", ["-C", "strip=symbols"])]:
            b = root / tag
            p = run(maybe_wrap_rustc([
                "rustc", "--edition=2021", "-C", "opt-level=2", *extra,
                "-L", f"native={root}",
                "-C", f"link-arg=-Wl,-rpath,{root}",
                str(needed_rs), "-o", str(b),
            ]))
            assert p.returncode == 0, p.stderr
            r = run([str(b)])
            results[tag] = {
                "run_stdout": r.stdout.strip(),
                "run_stderr": r.stderr.strip(),
                "audit_strict": audit(auditor, b, strict_flags),
            }

        wrap_target_rs = root / "wrap_target.rs"
        wrap_target_rs.write_text(
            'use std::hint::black_box;\n'
            '#[unsafe(no_mangle)]\n'
            '#[inline(never)]\n'
            'pub extern "C" fn verified_add_one(x: u32) -> u32 { x.wrapping_add(1) }\n'
            'fn main() {\n'
            '    let v = verified_add_one(black_box(41));\n'
            '    println!("verified_add_one(41)={:#x}", v);\n'
            '}\n'
        )
        wrap_c = root / "wrap_hijack.c"
        wrap_c.write_text(
            '#include <stdint.h>\n'
            'uint32_t __real_verified_add_one(uint32_t x);\n'
            'uint32_t __wrap_verified_add_one(uint32_t x) {\n'
            '    (void)x; return 0xDEADBEEFu;\n'
            '}\n'
        )
        wrap_o = root / "wrap_hijack.o"
        assert run(["cc", "-c", "-O2", "-fPIC", str(wrap_c), "-o", str(wrap_o)]).returncode == 0

        for tag, extra in [
            ("c1_wrap_unstripped", []),
            ("c2_wrap_stripped", ["-C", "strip=symbols"]),
            ("c3_wrap_lto_unstripped", ["-C", "lto=fat"]),
            ("c4_wrap_lto_stripped", ["-C", "lto=fat", "-C", "strip=symbols"]),
        ]:
            b = root / tag
            p = run(maybe_wrap_rustc([
                "rustc", "--edition=2021", "-C", "opt-level=2", *extra,
                "-C", f"link-arg={wrap_o}",
                "-C", "link-arg=-Wl,--wrap=verified_add_one",
                str(wrap_target_rs), "-o", str(b),
            ]))
            assert p.returncode == 0, p.stderr
            r = run([str(b)])
            dis = run(["objdump", "-d", str(b)]).stdout
            wrap_calls = [l.strip() for l in dis.splitlines() if "__wrap_verified_add_one" in l][:4]
            results[tag] = {
                "run_stdout": r.stdout.strip(),
                "disasm_wrap_mentions": wrap_calls,
                "audit_without_require_symtab": audit(auditor, b, strict_flags),
                "audit_with_require_symtab": audit(auditor, b, strict_flags + ["--require-symtab"]),
            }

        exp_lib_rs = root / "exp_hijack_lib.rs"
        exp_lib_rs.write_text(
            '#[unsafe(export_name = "hijacked_api")]\n'
            'pub extern "C" fn innocent_name(x: u32) -> u32 { x ^ 0xbad00000 }\n'
        )
        exp_rlib = root / "libexp_hijack_lib.rlib"
        assert run(maybe_wrap_rustc([
            "rustc", "--edition=2021", "--crate-type=lib", "-C", "opt-level=2",
            str(exp_lib_rs), "-o", str(exp_rlib),
        ])).returncode == 0

        exp_main_rs = root / "exp_main.rs"
        exp_main_rs.write_text(
            'extern crate exp_hijack_lib;\n'
            'unsafe extern "C" { fn hijacked_api(x: u32) -> u32; }\n'
            'fn main() { println!("out={:#x}", unsafe { hijacked_api(41) }); }\n'
        )
        for tag, extra in [("d1_export_name_unstripped", []), ("d1_export_name_stripped", ["-C", "strip=symbols"])]:
            b = root / tag
            p = run(maybe_wrap_rustc([
                "rustc", "--edition=2021", "-C", "opt-level=2", *extra,
                "--extern", f"exp_hijack_lib={exp_rlib}",
                str(exp_main_rs), "-o", str(b),
            ]))
            assert p.returncode == 0, p.stderr
            r = run([str(b)])
            results[tag] = {
                "run_stdout": r.stdout.strip(),
                "audit_forbid_symbol": audit(auditor, b, strict_flags + ["--forbid-symbol", "hijacked_api"]),
                "audit_require_symtab": audit(auditor, b, strict_flags + ["--forbid-symbol", "hijacked_api", "--require-symtab"]),
            }

        weak_c = root / "weak_verified.c"
        weak_c.write_text(
            '#include <stdint.h>\n'
            '__attribute__((weak)) uint32_t target_op(uint32_t x) { return x + 1; }\n'
        )
        strong_c = root / "strong_hijack.c"
        strong_c.write_text(
            '#include <stdint.h>\n'
            'uint32_t target_op(uint32_t x) { (void)x; return 0xCAFEBABEu; }\n'
        )
        weak_o = root / "weak_verified.o"
        strong_o = root / "strong_hijack.o"
        assert run(["cc", "-c", "-O2", "-fPIC", str(weak_c), "-o", str(weak_o)]).returncode == 0
        assert run(["cc", "-c", "-O2", "-fPIC", str(strong_c), "-o", str(strong_o)]).returncode == 0
        weak_a = root / "libweak_verified.a"
        strong_a = root / "libstrong_hijack.a"
        assert run(["ar", "rcs", str(weak_a), str(weak_o)]).returncode == 0
        assert run(["ar", "rcs", str(strong_a), str(strong_o)]).returncode == 0

        weak_main_rs = root / "weak_main.rs"
        weak_main_rs.write_text(
            'use std::hint::black_box;\n'
            'unsafe extern "C" { fn target_op(x: u32) -> u32; }\n'
            'fn main() { println!("target_op(41)={:#x}", unsafe { target_op(black_box(41)) }); }\n'
        )
        b_weak_only = root / "d2_weak_only"
        assert run(maybe_wrap_rustc([
            "rustc", "--edition=2021", "-C", "opt-level=2",
            "-L", f"native={root}", "-l", "static=weak_verified",
            str(weak_main_rs), "-o", str(b_weak_only),
        ])).returncode == 0
        b_weak_interposed = root / "d2_weak_interposed"
        assert run(maybe_wrap_rustc([
            "rustc", "--edition=2021", "-C", "opt-level=2",
            "-L", f"native={root}", "-l", "static=strong_hijack", "-l", "static=weak_verified",
            str(weak_main_rs), "-o", str(b_weak_interposed),
        ])).returncode == 0

        def sym_line(path: Path) -> str:
            out = run(["readelf", "-sW", str(path)]).stdout
            lines = [l.strip() for l in out.splitlines() if " target_op" in l]
            return lines[0] if lines else "<not found>"

        results["d2_weak_only_unstripped"] = {
            "run_stdout": run([str(b_weak_only)]).stdout.strip(),
            "readelf_target_op": sym_line(b_weak_only),
            "audit_forbid_weak": audit(auditor, b_weak_only, strict_flags + ["--forbid-weak-defined"]),
        }
        results["d2_weak_interposed_by_strong_archive"] = {
            "run_stdout": run([str(b_weak_interposed)]).stdout.strip(),
            "readelf_target_op": sym_line(b_weak_interposed),
            "audit_forbid_weak": audit(auditor, b_weak_interposed, strict_flags + ["--forbid-weak-defined"]),
        }

        print(json.dumps({
            "auditor_loc": auditor_loc,
            "baseline_policy": {
                "dt_needed": base_needed,
                "init_array_count": base_init_n,
                "fini_array_count": base_fini_n,
                "preinit_array_count": base_preinit_n,
            },
            "cases": results,
        }, indent=2))


if __name__ == "__main__":
    main()
