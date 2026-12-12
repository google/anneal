#!/usr/bin/env python3
"""Exhaustive Non-MIR Pre-Main & Link-Time Hook Census + Dual-Layer Allowlist Verification.

Exercises:
  1. 24 negative-control Rust crates covering every major non-MIR pre-main, link-time,
     symbol-interposition, inline/global/naked asm, allocator, TLS, EII, shim, and
     test-harness mechanism on `rustc 1.102.0-nightly`.
  2. Dual-layer positive allowlist verification across unmodified `google/zerocopy`
     (`--all-targets --features derive,alloc`):
       - Layer 1: `rustc_private` HIR/MIR/MonoItem/CrateAttrs checker (`anneal_hook_auditor`)
       - Layer 2: Post-link ELF64 section/symbol/relocation checker
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any


ALLOWED_EXEC_SECTIONS = {".init", ".plt", ".plt.got", ".text", ".fini"}


def audit_elf64_layer2(path: Path) -> dict[str, Any]:
    data = path.read_bytes()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        return {"is_elf64": False, "errors": []}
    e_shoff = struct.unpack_from("<Q", data, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", data, 58)
    shdrs = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        f = struct.unpack_from("<IIQQQQIIQQ", data, off)
        shdrs.append(
            {
                "sh_name": f[0],
                "sh_type": f[1],
                "sh_flags": f[2],
                "sh_addr": f[3],
                "sh_offset": f[4],
                "sh_size": f[5],
                "sh_link": f[6],
                "sh_info": f[7],
                "sh_addralign": f[8],
                "sh_entsize": f[9],
            }
        )
    shstr_off = shdrs[e_shstrndx]["sh_offset"]

    def cstr(base: int, idx: int) -> str:
        end = data.index(b"\x00", base + idx)
        return data[base + idx : end].decode("utf-8", errors="replace")

    secs: dict[str, dict[str, Any]] = {}
    exec_secs: list[str] = []
    for s in shdrs:
        name = cstr(shstr_off, s["sh_name"])
        s["name"] = name
        s["bytes"] = data[s["sh_offset"] : s["sh_offset"] + s["sh_size"]] if s["sh_type"] != 8 else b""
        secs[name] = s
        if (s["sh_flags"] & 0x4) and s["sh_size"] > 0:  # SHF_EXECINSTR
            exec_secs.append(name)

    addr_to_syms: dict[int, list[str]] = {}
    global_unmangled_defined: list[str] = []
    if ".symtab" in secs and ".strtab" in secs:
        symsec = secs[".symtab"]
        str_off = secs[".strtab"]["sh_offset"]
        entsize = symsec["sh_entsize"] or 24
        for off in range(symsec["sh_offset"], symsec["sh_offset"] + symsec["sh_size"], entsize):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
            if st_name != 0:
                sname = cstr(str_off, st_name)
                if st_value != 0:
                    addr_to_syms.setdefault(st_value, []).append(sname)
                bind = st_info >> 4
                # STB_GLOBAL=1, STB_WEAK=2, defined (shndx != 0)
                if bind in (1, 2) and st_shndx != 0 and not sname.startswith(("_R", "_ZN", "__", "_start", "_init", "_fini", "_edata", "_end", "_GLOBAL", "_DYNAMIC", "_IO_stdin", "main", "data_start", "rust_eh_personality")):
                    global_unmangled_defined.append(sname)

    rel_map: dict[int, tuple[int, int]] = {}
    if ".rela.dyn" in secs:
        rsec = secs[".rela.dyn"]
        entsize = rsec["sh_entsize"] or 24
        for off in range(rsec["sh_offset"], rsec["sh_offset"] + rsec["sh_size"], entsize):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            rel_map[r_offset] = (r_info & 0xFFFFFFFF, r_addend)

    errors: list[str] = []

    # 1. Custom SHF_EXECINSTR sections
    for es in exec_secs:
        if es not in ALLOWED_EXEC_SECTIONS:
            errors.append(f"disallowed_exec_section:{es}")

    # 2. .init / .fini comparison against system crti.o + crtn.o
    def load_crt_sec(p: Path, sec_name: str) -> bytes:
        d = p.read_bytes()
        shoff = struct.unpack_from("<Q", d, 40)[0]
        shent, shn, strx = struct.unpack_from("<HHH", d, 58)
        shs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shent) for i in range(shn)]
        soff = shs[strx][4]
        for sh in shs:
            end = d.index(b"\x00", soff + sh[0])
            if d[soff + sh[0] : end].decode() == sec_name:
                return d[sh[4] : sh[4] + sh[5]]
        return b""

    crti = Path("/usr/lib/x86_64-linux-gnu/crti.o")
    crtn = Path("/usr/lib/x86_64-linux-gnu/crtn.o")
    exp_init = load_crt_sec(crti, ".init") + load_crt_sec(crtn, ".init")
    exp_fini = load_crt_sec(crti, ".fini") + load_crt_sec(crtn, ".fini")

    if ".init" in secs:
        got = secs[".init"]["bytes"]
        if len(got) != len(exp_init) or got[:7] + got[11:] != exp_init[:7] + exp_init[11:]:
            errors.append(f"init_mismatch:len={len(got)}")
    if ".fini" in secs:
        if secs[".fini"]["bytes"] != exp_fini:
            errors.append("fini_mismatch")

    # 3. .preinit_array, .ctors, .dtors
    for banned in (".preinit_array", ".ctors", ".dtors"):
        if banned in secs and secs[banned]["sh_size"] > 0:
            errors.append(f"non_empty_{banned}:size={secs[banned]['sh_size']}")

    # 4. .init_array / .fini_array entries
    def check_array(sec_name: str) -> list[str]:
        if sec_name not in secs:
            return []
        s = secs[sec_name]
        raw = s["bytes"]
        base = s["sh_addr"]
        targets = []
        for off in range(0, len(raw), 8):
            slot = base + off
            if slot in rel_map and rel_map[slot][0] == 8:
                tgt = rel_map[slot][1]
            else:
                tgt = struct.unpack_from("<Q", raw, off)[0]
            syms = addr_to_syms.get(tgt, [])
            targets.append(f"0x{tgt:x}:{syms}")
            if sec_name == ".init_array":
                ok = any(x == "frame_dummy" or ("ARGV_INIT_ARRAY" in x and "init_wrapper" in x) for x in syms)
                if not ok:
                    errors.append(f"disallowed_init_array:0x{tgt:x}:{syms}")
            elif sec_name == ".fini_array":
                ok = any(x == "__do_global_dtors_aux" for x in syms)
                if not ok:
                    errors.append(f"disallowed_fini_array:0x{tgt:x}:{syms}")
        return targets

    init_targets = check_array(".init_array")
    fini_targets = check_array(".fini_array")

    # 5. Unmangled global symbols (excluding rustc proc-macro decls & std allocator shims)
    std_allowed_unmangled = {
        "__rust_alloc", "__rust_dealloc", "__rust_realloc", "__rust_alloc_zeroed",
        "__rust_alloc_error_handler", "__rust_alloc_error_handler_should_panic",
        "__rust_alloc_error_handler_should_panic_v2", "__rust_no_alloc_shim_is_unstable",
        "__rust_no_alloc_shim_is_unstable_v2", "__rdl_alloc", "__rdl_dealloc",
        "__rdl_realloc", "__rdl_alloc_zeroed", "__rdl_oom",
    }
    is_pm_so = path.name.endswith(".so")
    suspicious_syms = [
        s for s in global_unmangled_defined
        if s not in std_allowed_unmangled
        and not s.startswith("__rustc_proc_macro_decls_")
        and not (is_pm_so and s.startswith("rust_metadata_"))
        and not s.startswith("rust_begin_unwind")
        and not s.startswith("rust_panic")
        and not s.startswith("rust_oom")
    ]

    return {
        "is_elf64": True,
        "exec_sections": exec_secs,
        "init_array_targets": init_targets,
        "fini_array_targets": fini_targets,
        "has_tdata": ".tdata" in secs and secs[".tdata"]["sh_size"] > 0,
        "has_tbss": ".tbss" in secs and secs[".tbss"]["sh_size"] > 0,
        "suspicious_unmangled_syms": suspicious_syms[:15],
        "errors": errors,
    }


NEGATIVE_CONTROLS: list[dict[str, Any]] = [
    {
        "id": "nc01_link_section_init_array_used",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
extern "C" fn ctor() { println!("PRE_MAIN_NC01"); }
#[unsafe(link_section = ".init_array")]
#[used]
static CTOR: extern "C" fn() = ctor;
fn main() { println!("MAIN_NC01"); }
''',
    },
    {
        "id": "nc02_link_section_init_array_no_used",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
extern "C" fn ctor() { println!("PRE_MAIN_NC02"); }
#[unsafe(link_section = ".init_array")]
pub static CTOR: extern "C" fn() = ctor;
fn main() { println!("MAIN_NC02"); }
''',
    },
    {
        "id": "nc03_link_section_used_linker_prio",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(used_with_arg)]
extern "C" fn early_ctor() {
    // Runs at priority 00050, BEFORE libstd's .init_array.00099!
    let _ = 1 + 1;
}
#[unsafe(link_section = ".init_array.00050")]
#[used(linker)]
static EARLY: extern "C" fn() = early_ctor;
fn main() { println!("MAIN_NC03"); }
''',
    },
    {
        "id": "nc04_link_section_fini_array",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
extern "C" fn dtor() { println!("POST_MAIN_NC04"); }
#[unsafe(link_section = ".fini_array")]
#[used]
static DTOR: extern "C" fn() = dtor;
fn main() { println!("MAIN_NC04"); }
''',
    },
    {
        "id": "nc05_link_section_preinit_array",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
extern "C" fn pre() { let _ = 1 + 1; }
#[unsafe(link_section = ".preinit_array")]
#[used]
static PRE: extern "C" fn() = pre;
fn main() { println!("MAIN_NC05"); }
''',
    },
    {
        "id": "nc06_link_section_custom_exec_fn",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(link_section = ".custom_exec_sec")]
#[inline(never)]
pub extern "C" fn custom_fn() -> u32 { 42 }
fn main() { println!("MAIN_NC06={}", custom_fn()); }
''',
    },
    {
        "id": "nc07_export_name_interpose",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(export_name = "anneal_custom_exported_sym")]
pub extern "C" fn hidden() -> u32 { 7 }
fn main() { println!("MAIN_NC07={}", hidden()); }
''',
    },
    {
        "id": "nc08_no_mangle_fn",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(no_mangle)]
pub extern "C" fn anneal_unmangled_fn() -> u32 { 9 }
fn main() { println!("MAIN_NC08={}", anneal_unmangled_fn()); }
''',
    },
    {
        "id": "nc09_linkage_weak",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(linkage)]
#[linkage = "weak"]
#[unsafe(no_mangle)]
pub extern "C" fn anneal_weak_sym() -> u32 { 11 }
fn main() { println!("MAIN_NC09={}", anneal_weak_sym()); }
''',
    },
    {
        "id": "nc10_global_allocator",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
use std::alloc::{GlobalAlloc, Layout, System};
struct HookAlloc;
unsafe impl GlobalAlloc for HookAlloc {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } }
}
#[global_allocator]
static A: HookAlloc = HookAlloc;
fn main() { let v = vec![1u8, 2, 3]; println!("MAIN_NC10={}", v.len()); }
''',
    },
    {
        "id": "nc11_thread_local_attr",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(thread_local)]
#[thread_local]
static mut TLS_VAL: u64 = 12345;
fn main() {
    unsafe {
        let p = core::ptr::addr_of_mut!(TLS_VAL);
        *p += 1;
        println!("MAIN_NC11={}", *p);
    }
}
''',
    },
    {
        "id": "nc12_std_thread_local_dtor",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
struct Dtor(u32);
impl Drop for Dtor { fn drop(&mut self) { println!("TLS_DTOR={}", self.0); } }
thread_local! { static X: Dtor = const { Dtor(99) }; }
fn main() {
    std::thread::spawn(|| { X.with(|d| println!("IN_THREAD={}", d.0)); }).join().unwrap();
}
''',
    },
    {
        "id": "nc13_naked_asm",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(naked)]
pub extern "C" fn naked_ret() -> u64 {
    core::arch::naked_asm!("mov rax, 77", "ret");
}
fn main() { println!("MAIN_NC13={}", naked_ret()); }
''',
    },
    {
        "id": "nc14_global_asm_init_array",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(no_mangle)]
extern "C" fn gasm_ctor() { println!("PRE_MAIN_GASM_NC14"); }
core::arch::global_asm!(
    ".pushsection .init_array,\"aw\",@init_array",
    ".quad gasm_ctor",
    ".popsection",
);
fn main() { println!("MAIN_NC14"); }
''',
    },
    {
        "id": "nc15_inline_asm_pushsection",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[unsafe(no_mangle)]
extern "C" fn iasm_ctor() { println!("PRE_MAIN_IASM_NC15"); }
#[inline(never)]
fn trigger() {
    unsafe {
        core::arch::asm!(
            ".pushsection .init_array,\"aw\",@init_array",
            ".quad iasm_ctor",
            ".popsection",
            options(nomem, nostack)
        );
    }
}
fn main() { trigger(); println!("MAIN_NC15"); }
''',
    },
    {
        "id": "nc16_link_kind_link_arg",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(link_arg_attribute)]
#[link(name = "-Wl,--defsym=ANNEAL_SMUGGLED=0", kind = "link-arg", modifiers = "+verbatim")]
unsafe extern "C" {}
fn main() { println!("MAIN_NC16"); }
''',
    },
    {
        "id": "nc17_link_kind_dylib",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#[link(name = "m", kind = "dylib")]
unsafe extern "C" { fn sin(x: f64) -> f64; }
fn main() { println!("MAIN_NC17={}", unsafe { sin(0.0) }); }
''',
    },
    {
        "id": "nc18_rustc_nounwind",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(rustc_attrs)]
#[rustc_nounwind]
pub fn nw(x: u32) -> u32 { x + 1 }
fn main() { println!("MAIN_NC18={}", nw(4)); }
''',
    },
    {
        "id": "nc19_no_builtins",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![no_builtins]
fn main() { println!("MAIN_NC19"); }
''',
    },
    {
        "id": "nc20_eii_hook",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(extern_item_impls)]
#[eii]
fn my_eii_hook(x: u32) -> u32;
#[my_eii_hook]
fn my_eii_impl(x: u32) -> u32 { x * 3 }
fn main() { println!("MAIN_NC20={}", my_eii_hook(14)); }
''',
    },
    {
        "id": "nc21_patchable_fn_entry",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(patchable_function_entry)]
#[patchable_function_entry(prefix_nops = 2, entry_nops = 2)]
#[inline(never)]
pub fn patched(x: u32) -> u32 { x + 5 }
fn main() { println!("MAIN_NC21={}", patched(10)); }
''',
    },
    {
        "id": "nc22_shim_zoo",
        "args": ["--edition=2024", "--crate-type=bin"],
        "run_bin": True,
        "code": r'''
#![feature(fn_static)]
use core::ops::FnPtr;
trait Speak { fn speak(&self) -> u32; }
struct Dog(u32);
impl Drop for Dog { fn drop(&mut self) { let _ = self.0; } }
impl Speak for Dog { fn speak(&self) -> u32 { self.0 } }
#[track_caller]
fn tc_fn() -> u32 { core::panic::Location::caller().line() }
fn call_once<F: FnOnce() -> u32>(f: F) -> u32 { f() }
fn call_fn<F: Fn() -> u32>(f: F) -> u32 { f() }
fn plain() -> u32 { 5 }
fn main() {
    let d: Box<dyn Speak> = Box::new(Dog(3));
    let vf: for<'a> fn(&'a (dyn Speak + 'static)) -> u32 = <dyn Speak as Speak>::speak;
    let r1 = vf(&*d);
    let tcf: fn() -> u32 = tc_fn;
    let r2 = tcf();
    let pf: fn() -> u32 = plain;
    let r3 = call_fn(pf);
    let addr = pf.addr();
    let x = 7u32;
    let cl = || x + 1;
    let r4 = call_once(cl);
    let arr = [1u32, 2, 3];
    let arr2 = arr.clone();
    let cl2 = cl.clone();
    println!("SHIMS={}|{}|{}|{}|{}|{}|{}", r1, r2, r3, r4, arr2[0], cl2(), addr != 0);
}
''',
    },
    {
        "id": "nc23_test_harness",
        "args": ["--edition=2024", "--test"],
        "run_bin": True,
        "code": r'''
#[test]
fn sample_test() { assert_eq!(2 + 2, 4); }
''',
    },
    {
        "id": "nc24_panic_handler_and_lang",
        "args": ["--edition=2024", "--crate-type=rlib"],
        "run_bin": False,
        "code": r'''
#![no_std]
#![feature(lang_items)]
#[panic_handler]
fn my_panic(_: &core::panic::PanicInfo) -> ! { loop {} }
#[lang = "eh_personality"]
extern "C" fn my_eh() {}
''',
    },
]


AUDIT_WRAPPER_PY = r'''#!/usr/bin/env python3
import os, subprocess, sys
if len(sys.argv) < 2:
    raise SystemExit(2)
real_rustc = sys.argv[1]
args = sys.argv[2:]
is_probe = ("-vV" in args) or ("--version" in args) or any(a == "___" for a in args)
if is_probe:
    raise SystemExit(subprocess.call([real_rustc, *args]))
auditor = os.environ["ANNEAL_HOOK_AUDITOR"]
raise SystemExit(subprocess.call([auditor, *args]))
'''


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--auditor", required=True)
    ap.add_argument("--zerocopy-dir", required=True)
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    auditor = Path(args.auditor).resolve()
    zc_dir = Path(args.zerocopy_dir).resolve()

    with tempfile.TemporaryDirectory(prefix="p2_census_") as tmp_s:
        tmp = Path(tmp_s)

        # Part 1: Run all 24 negative controls
        nc_results = []
        for nc in NEGATIVE_CONTROLS:
            cid = nc["id"]
            rs = tmp / f"{cid}.rs"
            rs.write_text(nc["code"])
            out_file = tmp / (f"{cid}.rlib" if "--crate-type=rlib" in nc["args"] else cid)
            rep_file = tmp / f"{cid}.jsonl"
            env = dict(os.environ)
            env["ANNEAL_HOOK_REPORT"] = str(rep_file)
            env["ANNEAL_HOOK_ENFORCE"] = "0"
            r = subprocess.run(
                [str(auditor), *nc["args"], str(rs), "-o", str(out_file)],
                env=env, text=True, capture_output=True,
            )
            layer1 = json.loads(rep_file.read_text().splitlines()[-1]) if rep_file.exists() and rep_file.read_text().strip() else None
            layer2 = audit_elf64_layer2(out_file) if r.returncode == 0 and out_file.exists() and nc["run_bin"] else None
            bin_stdout = ""
            if r.returncode == 0 and nc["run_bin"] and out_file.exists():
                rr = subprocess.run([str(out_file)], text=True, capture_output=True, timeout=10)
                bin_stdout = rr.stdout.strip()
            nc_results.append(
                {
                    "id": cid,
                    "compile_rc": r.returncode,
                    "compile_stderr_tail": r.stderr[-300:] if r.returncode != 0 else "",
                    "runtime_stdout": bin_stdout,
                    "layer1": layer1,
                    "layer2": layer2,
                }
            )

        # Part 2: Run Dual-Layer Allowlist across unmodified google/zerocopy --all-targets --features derive,alloc
        zc_target = tmp / "zc_target"
        zc_l1_log = tmp / "zc_layer1.jsonl"
        wrapper = tmp / "audit_wrapper.py"
        wrapper.write_text(AUDIT_WRAPPER_PY)
        os.chmod(wrapper, 0o755)

        zc_env = dict(os.environ)
        zc_env["RUSTC_WRAPPER"] = str(wrapper)
        zc_env["ANNEAL_HOOK_AUDITOR"] = str(auditor)
        zc_env["ANNEAL_HOOK_REPORT"] = str(zc_l1_log)
        zc_env["ANNEAL_HOOK_ENFORCE"] = "0"
        zc_env["ANNEAL_ALLOW_TEST_HARNESS"] = "1"

        t0 = time.monotonic()
        zc_res = subprocess.run(
            [
                "cargo", "build", "--offline", "--frozen",
                "--all-targets", "--features", "derive,alloc",
                "--target-dir", str(zc_target),
            ],
            cwd=str(zc_dir),
            env=zc_env,
            text=True,
            capture_output=True,
            timeout=300,
        )
        zc_elapsed = round(time.monotonic() - t0, 3)

        l1_records = [json.loads(l) for l in zc_l1_log.read_text().splitlines() if l.strip()] if zc_l1_log.exists() else []
        l1_violations_all = []
        l1_violations_zerocopy = []
        mono_totals: dict[str, int] = {}
        obs_summary: dict[str, int] = {}
        for rec in l1_records:
            for k, v in rec.get("mono_kinds", {}).items():
                mono_totals[k] = mono_totals.get(k, 0) + v
            for o in rec.get("observations", []):
                tag = o.split(":", 1)[0]
                obs_summary[tag] = obs_summary.get(tag, 0) + 1
            if rec["violations"]:
                entry = {"crate": rec["crate"], "is_test": rec["is_test"], "violations": rec["violations"]}
                l1_violations_all.append(entry)
                if rec["crate"].startswith("zerocopy"):
                    l1_violations_zerocopy.append(entry)

        # Layer 2 ELF64 audit on EVERY linked ELF executable & proc-macro .so produced in zc_target
        elf_files = []
        for p in sorted(zc_target.rglob("*")):
            if p.is_file() and not p.name.endswith((".d", ".rlib", ".rmeta", ".o", ".json", ".txt", ".bin", ".lock")):
                try:
                    with open(p, "rb") as f:
                        magic = f.read(4)
                    if magic == b"\x7fELF":
                        # Exclude intermediate .rcgu.o just in case
                        if not p.name.endswith(".o"):
                            elf_files.append(p)
                except OSError:
                    pass
        # Deduplicate hardlinks (Cargo hardlinks binaries from deps/ to debug/)
        seen_inodes: set[tuple[int, int]] = set()
        unique_elfs: list[Path] = []
        for p in elf_files:
            st = p.stat()
            key = (st.st_dev, st.st_ino)
            if key not in seen_inodes:
                seen_inodes.add(key)
                unique_elfs.append(p)

        l2_ok = 0
        l2_errors = []
        l2_suspicious_syms = []
        for p in unique_elfs:
            a = audit_elf64_layer2(p)
            if a["errors"]:
                l2_errors.append({"file": p.name, "errors": a["errors"]})
            else:
                l2_ok += 1
            if a.get("suspicious_unmangled_syms"):
                l2_suspicious_syms.append({"file": p.name, "syms": a["suspicious_unmangled_syms"]})

        report = {
            "negative_controls_count": len(nc_results),
            "negative_controls": nc_results,
            "zerocopy_all_targets_audit": {
                "cargo_rc": zc_res.returncode,
                "elapsed_sec": zc_elapsed,
                "layer1_units_audited": len(l1_records),
                "layer1_violations_zerocopy_crates": l1_violations_zerocopy,
                "layer1_violations_all_crates": l1_violations_all,
                "layer1_mono_item_totals": mono_totals,
                "layer1_observation_tag_counts": obs_summary,
                "layer2_unique_elfs_audited": len(unique_elfs),
                "layer2_elfs_ok": l2_ok,
                "layer2_elf_errors": l2_errors,
                "layer2_suspicious_unmangled_syms_count": len(l2_suspicious_syms),
                "layer2_suspicious_unmangled_syms_sample": l2_suspicious_syms[:5],
            },
        }
        Path(args.out_json).write_text(json.dumps(report, indent=2))

        # Compact console summary
        print("=== NEGATIVE CONTROLS SUMMARY ===")
        for nc in nc_results:
            l1v = nc["layer1"]["violations"] if nc["layer1"] else ["COMPILE_ERR"]
            l2e = nc["layer2"]["errors"] if nc["layer2"] else []
            l2s = nc["layer2"]["suspicious_unmangled_syms"] if nc["layer2"] else []
            print(f"  {nc['id']:38s} rc={nc['compile_rc']} out={nc['runtime_stdout'][:32]:32s} L1_viol={len(l1v)} L2_err={len(l2e)} L2_sym={len(l2s)}")
        print("\n=== ZEROCOPY ALL-TARGETS DUAL-LAYER SUMMARY ===")
        print(json.dumps(report["zerocopy_all_targets_audit"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
