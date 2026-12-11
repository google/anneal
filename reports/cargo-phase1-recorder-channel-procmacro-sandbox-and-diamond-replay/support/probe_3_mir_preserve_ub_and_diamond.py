#!/usr/bin/env python3
"""Probe 3: -Zmir-preserve-ub codegen/rmeta/Svh diff matrix, 4-crate diamond Phase-2 replay,
and RUSTC_WORKSPACE_WRAPPER -C metadata neutralization.

Measures on rustc/cargo 1.102-nightly + real google/zerocopy:
  1. Controlled byte-level diff matrix of lib.rmeta, every .rcgu.o inside .rlib, linked ELF .text,
     and crate SVH across opt-level={0,1,2,3,s,z} x debuginfo={default,0} across 4 invocations:
       (i)   stock bin/rustc
       (ii)  rustc_private driver (mir_preserve_ub = false)
       (iii) rustc_private driver (mir_preserve_ub = true)
       (iv)  stock bin/rustc inside identical frozen Phase-2 bwrap sandbox
     PLUS exact MIR, LLVM IR, and objdump disassembly root-cause diff explaining opt-level=0
     divergence vs opt-level=2 byte identity!
  2. 4-crate diamond workspace (base -> mid -> app, base -> app, plus test target, build.rs, proc-macro):
     - Partial Phase-2 replay (base mutated with mir_preserve_ub=true, mid kept from Phase 1) -> E0460
     - Topological upward-closure Phase-2 replay (base -> mid -> app + app test) -> rc=0
  3. Exact effect of RUSTC_WORKSPACE_WRAPPER="" and --config neutralization on Cargo's -C metadata hash.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

DRIVER_RS = r'''
#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;

use std::env;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;

struct ProbeCallbacks {
    preserve_ub: bool,
}

impl Callbacks for ProbeCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        if self.preserve_ub {
            config.opts.unstable_opts.mir_preserve_ub = true;
        }
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        _tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        Compilation::Continue
    }
}

fn main() {
    let preserve_ub = env::var("DRIVER_MIR_PRESERVE_UB").ok().as_deref() == Some("1");
    let args: Vec<String> = env::args().collect();
    let mut cb = ProbeCallbacks { preserve_ub };
    rustc_driver::compiler_entrypoint(&args, &mut cb);
}
'''


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def extract_rlib_members(rlib_path: Path, extract_dir: Path) -> dict:
    extract_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run(["ar", "x", str(rlib_path.resolve())], cwd=str(extract_dir), check=True)
    members = {}
    for f in sorted(extract_dir.iterdir()):
        if f.is_file():
            data = f.read_bytes()
            text_info = None
            if f.name.endswith(".rcgu.o"):
                text_info = extract_elf_text_section(f)
            members[f.name] = {
                "size": len(data),
                "sha256": sha256_bytes(data),
                "text": text_info,
            }
    return members


def read_crate_svh(rustc: Path, artifact: Path) -> str | None:
    p = subprocess.run(
        [str(rustc), "-Z", "ls=root", str(artifact)],
        capture_output=True, text=True,
    )
    m = re.search(r"^hash\s+([0-9a-f]+)", p.stdout + p.stderr, re.MULTILINE)
    return m.group(1) if m else None


def extract_elf_text_section(obj_path: Path) -> dict:
    """Extract raw .text section bytes and SHA-256 via objcopy."""
    with tempfile.NamedTemporaryFile(suffix=".text") as tf:
        p = subprocess.run(
            ["objcopy", "-O", "binary", "--only-section=.text", str(obj_path), tf.name],
            capture_output=True, text=True,
        )
        if p.returncode != 0:
            return {"size": 0, "sha256": sha256_bytes(b""), "present": False}
        data = Path(tf.name).read_bytes()
        return {"size": len(data), "sha256": sha256_bytes(data), "present": True}


def get_driver_ld_path(toolchain: Path) -> str:
    lib_dir = toolchain / "lib"
    rustlib_dir = toolchain / "lib" / "rustlib" / "x86_64-unknown-linux-gnu" / "lib"
    existing = os.environ.get("LD_LIBRARY_PATH", "")
    parts = [str(lib_dir), str(rustlib_dir)]
    if existing:
        parts.append(existing)
    return ":".join(parts)


def run_in_bwrap(toolchain: Path, work_dir: Path, exe_args: list[str], extra_env: dict[str, str] | None = None, ro_binds: list[tuple[Path, str]] | None = None) -> subprocess.CompletedProcess:
    cmd = [
        "bwrap",
        "--die-with-parent",
        "--unshare-pid",
        "--unshare-ipc",
        "--unshare-uts",
        "--unshare-net",
        "--clearenv",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/bin", "/bin",
        "--ro-bind", "/lib", "/lib",
        "--ro-bind", "/lib64", "/lib64",
        "--ro-bind", "/etc", "/etc",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
        "--ro-bind", str(toolchain), "/sysroot",
        "--bind", str(work_dir), "/work",
        "--chdir", "/work",
        "--setenv", "PATH", "/sysroot/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp",
    ]
    if ro_binds:
        for hp, gp in ro_binds:
            cmd += ["--ro-bind", str(hp), gp]
    if extra_env:
        for k, v in extra_env.items():
            cmd += ["--setenv", k, v]
    cmd += exe_args
    return subprocess.run(cmd, capture_output=True, text=True)


def run_part1_diff_matrix(toolchain: Path, driver_bin: Path, zerocopy_root: Path, td: Path) -> dict:
    """Controlled byte-level diff matrix across opt-level={0,1,2,3,s,z} x debuginfo={default,0}."""
    rustc = toolchain / "bin" / "rustc"
    ld_path = get_driver_ld_path(toolchain)

    # First compile zerocopy (--no-default-features) as a shared baseline rlib using stock rustc
    zc_crate_dir = zerocopy_root / "zerocopy" if (zerocopy_root / "zerocopy" / "Cargo.toml").exists() else zerocopy_root
    zc_rlib = td / "libzerocopy.rlib"
    zc_env = os.environ.copy()
    zc_env["CARGO_PKG_VERSION"] = "0.8.66"
    zc_env["CARGO_PKG_NAME"] = "zerocopy"
    subprocess.run(
        [
            str(rustc), "--edition=2021", "--crate-name", "zerocopy", "--crate-type=rlib",
            "-C", "opt-level=2", "--remap-path-prefix", f"{zc_crate_dir}=/zc",
            str(zc_crate_dir / "src" / "lib.rs"), "-o", str(zc_rlib),
        ],
        env=zc_env,
        check=True, capture_output=True, text=True,
    )

    # Library + downstream monomorphizing binary exercising zerocopy APIs + SwitchInt/PlaceMention patterns
    lib_src = td / "mylib.rs"
    lib_src.write_text(
        r'''
extern crate zerocopy;
use zerocopy::{FromBytes, IntoBytes, TryFromBytes};

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Packet {
    pub tag: u32,
    pub len: u32,
    pub payload: [u8; 8],
}

// Concrete non-generic helper calling zerocopy byte-slice APIs
#[inline(never)]
pub fn parse_u64_prefix(buf: &[u8]) -> Option<u64> {
    let (v, _rest) = u64::read_from_prefix(buf).ok()?;
    Some(v)
}

#[inline(never)]
pub fn try_parse_bool_prefix(buf: &[u8]) -> Option<bool> {
    let (b, _rest) = bool::try_read_from_prefix(buf).ok()?;
    Some(b)
}

#[inline(never)]
pub fn place_mention_witness(p: *const (u64, u64)) -> u64 {
    unsafe {
        let _ = (*p).1;
    }
    42
}

#[inline(never)]
pub fn equal_target_switch_witness(x: u8) -> u32 {
    match x {
        0 => 99,
        1 => 99,
        _ => 99,
    }
}

pub fn generic_read<T: FromBytes + Copy>(buf: &[u8]) -> Option<T> {
    let (v, _) = T::read_from_prefix(buf).ok()?;
    Some(v)
}
'''
    )

    bin_src = td / "mybin.rs"
    bin_src.write_text(
        r'''
extern crate mylib;
extern crate zerocopy;
use zerocopy::{FromBytes, IntoBytes, TryFromBytes};

#[inline(never)]
fn mono_zc_calls(buf: &[u8]) -> u64 {
    let a = mylib::parse_u64_prefix(buf).unwrap_or(0);
    let b = mylib::try_parse_bool_prefix(buf).unwrap_or(false) as u64;
    let c = mylib::generic_read::<[u32; 2]>(buf).map(|x| x[0] as u64 + x[1] as u64).unwrap_or(0);
    let d = u32::try_read_from_prefix(buf).map(|(v, _)| v as u64).unwrap_or(0);
    let e = a.as_bytes()[0] as u64;
    let pair = (a, c);
    let f = mylib::place_mention_witness(&pair as *const _);
    let g = mylib::equal_target_switch_witness(buf.first().copied().unwrap_or(0)) as u64;
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e).wrapping_add(f).wrapping_add(g)
}

fn main() {
    let data = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let res = mono_zc_calls(std::hint::black_box(&data));
    std::hint::black_box(res);
}
'''
    )

    matrix = []
    configs = [
        (opt, dbg)
        for opt in ["0", "1", "2", "3", "s", "z"]
        for dbg in ["default", "0"]
    ]

    for opt, dbg in configs:
        row = {"opt_level": opt, "debuginfo": dbg, "lib": {}, "bin": {}}
        opt_flags = ["-C", f"opt-level={opt}", "-C", "codegen-units=1"]
        if dbg == "0":
            opt_flags += ["-C", "debuginfo=0"]
        else:
            opt_flags += ["-C", "debuginfo=2"]

        # Canonical work dir per mode so absolute paths inside bwrap/host match via --remap-path-prefix
        modes = [
            ("stock_host", "stock", False, False),
            ("driver_pub0", "driver", False, False),
            ("driver_pub1", "driver", True, False),
            ("stock_bwrap", "stock", False, True),
        ]

        # First build lib in all 4 modes
        lib_outputs = {}
        for mname, kind, pub, use_bwrap in modes:
            mdir = td / f"m_{opt}_{dbg}_{mname}"
            mdir.mkdir(parents=True, exist_ok=True)
            shutil.copy2(lib_src, mdir / "mylib.rs")
            shutil.copy2(bin_src, mdir / "mybin.rs")
            shutil.copy2(zc_rlib, mdir / "libzerocopy.rlib")

            if use_bwrap:
                lib_args = [
                    "/sysroot/bin/rustc", "--edition=2021", "--crate-name", "mylib",
                    "--crate-type=rlib", "--extern", "zerocopy=/work/libzerocopy.rlib",
                    "--remap-path-prefix", "/work=/src",
                    "--remap-path-prefix", "/sysroot=/rustc_sysroot",
                    "-C", "metadata=fixedmeta", "-C", "extra-filename=-fixedmeta",
                    *opt_flags,
                    "/work/mylib.rs", "-o", "/work/libmylib.rlib",
                ]
                p = run_in_bwrap(toolchain, mdir, lib_args)
                assert p.returncode == 0, f"bwrap lib failed: {p.stderr}"
                svh = None
            else:
                exe = str(rustc) if kind == "stock" else str(driver_bin)
                svh_file = mdir / "lib_svh.txt"
                lib_args = [
                    exe, "--edition=2021", "--crate-name", "mylib",
                    "--crate-type=rlib", "--extern", f"zerocopy={mdir / 'libzerocopy.rlib'}",
                    "--remap-path-prefix", f"{mdir}=/src",
                    "--remap-path-prefix", f"{toolchain}=/rustc_sysroot",
                    "-C", "metadata=fixedmeta", "-C", "extra-filename=-fixedmeta",
                    *opt_flags,
                    str(mdir / "mylib.rs"), "-o", str(mdir / "libmylib.rlib"),
                ]
                env = os.environ.copy()
                if kind == "driver":
                    env["LD_LIBRARY_PATH"] = ld_path
                    env["DRIVER_MIR_PRESERVE_UB"] = "1" if pub else "0"
                    env["DRIVER_SVH_OUT"] = str(svh_file)
                p = subprocess.run(lib_args, env=env, capture_output=True, text=True)
                assert p.returncode == 0, f"{mname} lib failed: {p.stderr}"
                svh = svh_file.read_text().strip() if svh_file.exists() else None

            rlib_p = mdir / "libmylib.rlib"
            svh = read_crate_svh(rustc, rlib_p)
            members = extract_rlib_members(rlib_p, mdir / "rlib_members")
            rcgu_members = {k: v for k, v in members.items() if k.endswith(".rcgu.o")}
            rmeta_info = members.get("lib.rmeta", {})
            lib_outputs[mname] = {
                "rlib_sha256": sha256_file(rlib_p),
                "rlib_size": rlib_p.stat().st_size,
                "rmeta_sha256": rmeta_info.get("sha256"),
                "rmeta_size": rmeta_info.get("size"),
                "rcgu_sha256s": {k: v["sha256"] for k, v in rcgu_members.items()},
                "rcgu_text": {k: v["text"] for k, v in rcgu_members.items()},
                "svh": svh,
            }

            # Now build downstream monomorphizing binary (linking against THAT mode's libmylib.rlib)
            if use_bwrap:
                bin_args = [
                    "/sysroot/bin/rustc", "--edition=2021", "--crate-name", "mybin",
                    "--crate-type=bin",
                    "-L", "dependency=/work",
                    "--extern", "zerocopy=/work/libzerocopy.rlib",
                    "--extern", "mylib=/work/libmylib.rlib",
                    "--remap-path-prefix", "/work=/src",
                    "--remap-path-prefix", "/sysroot=/rustc_sysroot",
                    *opt_flags,
                    "/work/mybin.rs", "-o", "/work/mybin",
                ]
                p2 = run_in_bwrap(toolchain, mdir, bin_args)
                assert p2.returncode == 0, f"bwrap bin failed: {p2.stderr}"
                bin_svh = None
            else:
                exe = str(rustc) if kind == "stock" else str(driver_bin)
                bsvh_file = mdir / "bin_svh.txt"
                bin_args = [
                    exe, "--edition=2021", "--crate-name", "mybin",
                    "--crate-type=bin",
                    "-L", f"dependency={mdir}",
                    "--extern", f"zerocopy={mdir / 'libzerocopy.rlib'}",
                    "--extern", f"mylib={mdir / 'libmylib.rlib'}",
                    "--remap-path-prefix", f"{mdir}=/src",
                    "--remap-path-prefix", f"{toolchain}=/rustc_sysroot",
                    *opt_flags,
                    str(mdir / "mybin.rs"), "-o", str(mdir / "mybin"),
                ]
                env = os.environ.copy()
                if kind == "driver":
                    env["LD_LIBRARY_PATH"] = ld_path
                    env["DRIVER_MIR_PRESERVE_UB"] = "1" if pub else "0"
                    env["DRIVER_SVH_OUT"] = str(bsvh_file)
                p2 = subprocess.run(bin_args, env=env, capture_output=True, text=True)
                assert p2.returncode == 0, f"{mname} bin failed: {p2.stderr}"
                bin_svh = bsvh_file.read_text().strip() if bsvh_file.exists() else None

            bin_p = mdir / "mybin"
            row["bin"][mname] = {
                "elf_sha256": sha256_file(bin_p),
                "elf_size": bin_p.stat().st_size,
                "text": extract_elf_text_section(bin_p),
                "svh": bin_svh,
            }

        row["lib"] = lib_outputs
        # Compute concise comparison booleans
        s = lib_outputs["stock_host"]
        d0 = lib_outputs["driver_pub0"]
        d1 = lib_outputs["driver_pub1"]
        sb = lib_outputs["stock_bwrap"]
        bs = row["bin"]["stock_host"]
        bd0 = row["bin"]["driver_pub0"]
        bd1 = row["bin"]["driver_pub1"]
        bsb = row["bin"]["stock_bwrap"]

        row["comparisons"] = {
            "lib_rcgu_stock_eq_driver0": s["rcgu_sha256s"] == d0["rcgu_sha256s"],
            "lib_rcgu_stock_eq_driver1": s["rcgu_sha256s"] == d1["rcgu_sha256s"],
            "lib_rcgu_stock_eq_bwrap": s["rcgu_sha256s"] == sb["rcgu_sha256s"],
            "lib_text_stock_eq_driver1": s["rcgu_text"] == d1["rcgu_text"],
            "lib_rmeta_stock_eq_driver0": s["rmeta_sha256"] == d0["rmeta_sha256"],
            "lib_rmeta_stock_eq_driver1": s["rmeta_sha256"] == d1["rmeta_sha256"],
            "lib_rmeta_stock_eq_bwrap": s["rmeta_sha256"] == sb["rmeta_sha256"],
            "lib_svh_driver0_eq_driver1": d0["svh"] == d1["svh"],
            "bin_text_stock_eq_driver0": bs["text"]["sha256"] == bd0["text"]["sha256"],
            "bin_text_stock_eq_driver1": bs["text"]["sha256"] == bd1["text"]["sha256"],
            "bin_text_stock_eq_bwrap": bs["text"]["sha256"] == bsb["text"]["sha256"],
            "bin_elf_stock_eq_driver0": bs["elf_sha256"] == bd0["elf_sha256"],
            "bin_elf_stock_eq_driver1": bs["elf_sha256"] == bd1["elf_sha256"],
            "bin_text_sizes": {
                "stock": bs["text"]["size"],
                "driver0": bd0["text"]["size"],
                "driver1": bd1["text"]["size"],
                "bwrap": bsb["text"]["size"],
            },
        }
        matrix.append(row)

    # Root-cause isolation at opt-level=0 vs opt-level=2: emit MIR + LLVM IR + objdump on equal_target_switch_witness and place_mention_witness and mono_zc_calls!
    rc_dir = td / "root_cause"
    rc_dir.mkdir()
    root_cause = {}
    for opt in ["0", "2"]:
        for pub in [False, True]:
            tag = f"opt{opt}_pub{int(pub)}"
            od = rc_dir / tag
            od.mkdir()
            shutil.copy2(lib_src, od / "mylib.rs")
            shutil.copy2(zc_rlib, od / "libzerocopy.rlib")
            cmd = [
                str(rustc), "--edition=2021", "--crate-name", "mylib", "--crate-type=rlib",
                "--extern", f"zerocopy={od / 'libzerocopy.rlib'}",
                "-C", f"opt-level={opt}", "-C", "codegen-units=1", "-C", "debuginfo=0",
                "--emit=llvm-ir,obj,mir",
                "-Z", f"mir-preserve-ub={'yes' if pub else 'no'}",
                str(od / "mylib.rs"), "--out-dir", str(od),
            ]
            subprocess.run(cmd, check=True, capture_output=True, text=True)
            obj_p = od / "mylib.o"
            ll_p = od / "mylib.ll"
            mir_p = od / "mylib.mir"
            disasm = subprocess.check_output(["objdump", "-d", "-r", str(obj_p)], text=True)
            # Extract per-function disassembly sizes for our 4 functions
            fn_disasm = {}
            cur_fn = None
            cur_lines = []
            for line in disasm.splitlines():
                m = re.match(r"^[0-9a-f]+ <(.+)>:$", line)
                if m:
                    if cur_fn:
                        fn_disasm[cur_fn] = cur_lines
                    cur_fn = m.group(1)
                    cur_lines = []
                elif cur_fn and line.strip():
                    cur_lines.append(line)
            if cur_fn:
                fn_disasm[cur_fn] = cur_lines

            root_cause[tag] = {
                "obj_text": extract_elf_text_section(obj_p),
                "fn_insn_counts": {k: len(v) for k, v in fn_disasm.items()},
                "fn_disasm": fn_disasm,
                "ll_text": ll_p.read_text(),
                "mir_text": mir_p.read_text(),
            }

    # Find exact functions whose instruction count or disassembly differs between opt0_pub0 and opt0_pub1
    diff_fns_opt0 = []
    f0 = root_cause["opt0_pub0"]["fn_disasm"]
    f1 = root_cause["opt0_pub1"]["fn_disasm"]
    for fn_name in sorted(set(f0.keys()) | set(f1.keys())):
        if f0.get(fn_name) != f1.get(fn_name):
            diff_fns_opt0.append({
                "symbol": fn_name,
                "insns_pub0": len(f0.get(fn_name, [])),
                "insns_pub1": len(f1.get(fn_name, [])),
                "disasm_pub0": f0.get(fn_name, []),
                "disasm_pub1": f1.get(fn_name, []),
            })

    diff_fns_opt2 = []
    g0 = root_cause["opt2_pub0"]["fn_disasm"]
    g1 = root_cause["opt2_pub1"]["fn_disasm"]
    for fn_name in sorted(set(g0.keys()) | set(g1.keys())):
        if g0.get(fn_name) != g1.get(fn_name):
            diff_fns_opt2.append({
                "symbol": fn_name,
                "insns_pub0": len(g0.get(fn_name, [])),
                "insns_pub1": len(g1.get(fn_name, [])),
            })

    # Extract concise MIR + LLVM IR snippets for equal_target_switch_witness and parse_u64_prefix at opt0
    def extract_fn_block(text: str, marker: str, max_lines: int = 45) -> str:
        lines = text.splitlines()
        for idx, l in enumerate(lines):
            if marker in l:
                return "\n".join(lines[idx: idx + max_lines])
        return ""

    root_cause_summary = {
        "opt0_text_pub0": root_cause["opt0_pub0"]["obj_text"],
        "opt0_text_pub1": root_cause["opt0_pub1"]["obj_text"],
        "opt2_text_pub0": root_cause["opt2_pub0"]["obj_text"],
        "opt2_text_pub1": root_cause["opt2_pub1"]["obj_text"],
        "opt0_diverging_functions": diff_fns_opt0,
        "opt2_diverging_functions": diff_fns_opt2,
        "mir_equal_target_switch_opt0_pub0": extract_fn_block(root_cause["opt0_pub0"]["mir_text"], "fn equal_target_switch_witness"),
        "mir_equal_target_switch_opt0_pub1": extract_fn_block(root_cause["opt0_pub1"]["mir_text"], "fn equal_target_switch_witness"),
        "mir_place_mention_opt0_pub0": extract_fn_block(root_cause["opt0_pub0"]["mir_text"], "fn place_mention_witness"),
        "mir_place_mention_opt0_pub1": extract_fn_block(root_cause["opt0_pub1"]["mir_text"], "fn place_mention_witness"),
        "mir_try_parse_bool_opt0_pub0": extract_fn_block(root_cause["opt0_pub0"]["mir_text"], "fn try_parse_bool_prefix"),
        "mir_try_parse_bool_opt0_pub1": extract_fn_block(root_cause["opt0_pub1"]["mir_text"], "fn try_parse_bool_prefix"),
        "ll_equal_target_switch_opt0_pub0": extract_fn_block(root_cause["opt0_pub0"]["ll_text"], "equal_target_switch_witness", 35),
        "ll_equal_target_switch_opt0_pub1": extract_fn_block(root_cause["opt0_pub1"]["ll_text"], "equal_target_switch_witness", 35),
        "ll_equal_target_switch_opt2_pub0": extract_fn_block(root_cause["opt2_pub0"]["ll_text"], "equal_target_switch_witness", 25),
        "ll_equal_target_switch_opt2_pub1": extract_fn_block(root_cause["opt2_pub1"]["ll_text"], "equal_target_switch_witness", 25),
    }

    return {"matrix": matrix, "root_cause": root_cause_summary}


def run_part2_diamond_replay(toolchain: Path, driver_bin: Path, td: Path) -> dict:
    """4-crate diamond workspace: base -> mid -> app and base -> app, plus test target, build.rs, proc-macro."""
    rustc = toolchain / "bin" / "rustc"
    cargo = toolchain / "bin" / "cargo"
    ld_path = get_driver_ld_path(toolchain)

    ws = td / "diamond_ws"
    (ws / "pm" / "src").mkdir(parents=True)
    (ws / "base" / "src").mkdir(parents=True)
    (ws / "mid" / "src").mkdir(parents=True)
    (ws / "app" / "src").mkdir(parents=True)
    (ws / "app" / "tests").mkdir(parents=True)

    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["pm", "base", "mid", "app"]\nresolver = "2"\n'
    )
    (ws / "pm" / "Cargo.toml").write_text(
        '[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\nproc-macro = true\n'
    )
    (ws / "pm" / "src" / "lib.rs").write_text(
        'extern crate proc_macro;\nuse proc_macro::TokenStream;\n'
        '#[proc_macro]\npub fn mk_const(_ts: TokenStream) -> TokenStream { "pub const PM_K: u32 = 7;".parse().unwrap() }\n'
    )

    (ws / "base" / "Cargo.toml").write_text(
        '[package]\nname = "base"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ws / "base" / "build.rs").write_text(
        'fn main() { println!("cargo::rustc-check-cfg=cfg(base_ready)"); println!("cargo::rustc-cfg=base_ready"); }\n'
    )
    (ws / "base" / "src" / "lib.rs").write_text(
        '#[derive(Clone, Copy, Debug, PartialEq, Eq)]\npub struct BaseVal(pub u32);\n'
        'pub fn make_base(x: u32) -> BaseVal { if cfg!(base_ready) { BaseVal(x + 1) } else { BaseVal(x) } }\n'
    )

    (ws / "mid" / "Cargo.toml").write_text(
        '[package]\nname = "mid"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\nbase = { path = "../base" }\n'
    )
    (ws / "mid" / "src" / "lib.rs").write_text(
        'pub fn wrap_base(x: u32) -> base::BaseVal { let v = base::make_base(x); base::BaseVal(v.0 * 2) }\n'
    )

    (ws / "app" / "Cargo.toml").write_text(
        '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[dependencies]\nbase = { path = "../base" }\nmid = { path = "../mid" }\npm = { path = "../pm" }\n'
    )
    (ws / "app" / "src" / "lib.rs").write_text(
        'pm::mk_const!();\n'
        'pub fn combine(x: u32) -> u32 { base::make_base(x).0 + mid::wrap_base(x).0 + PM_K }\n'
    )
    (ws / "app" / "tests" / "integ.rs").write_text(
        '#[test]\nfn check_combine() { assert_eq!(app::combine(5), 6 + 12 + 7); }\n'
    )

    # Build recorder wrapper
    rec_src = td / "diamond_rec.rs"
    rec_bin = td / "diamond_rec"
    rec_src.write_text(
        r'''
use std::env;
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::process::Command;

fn main() {
    let args: Vec<String> = env::args().collect();
    let rustc = &args[1];
    let rustc_args = &args[2..];
    if let Ok(log) = env::var("DIAMOND_LOG") {
        if !rustc_args.iter().any(|a| a == "-vV" || a == "--print=cfg") {
            let crate_name = rustc_args.windows(2).find(|w| w[0] == "--crate-name").map(|w| w[1].clone()).unwrap_or_default();
            let is_test = rustc_args.iter().any(|a| a == "--test");
            let rec = format!(
                "{{\"crate_name\":\"{}\",\"is_test\":{},\"argv\":[{}]}}\n",
                crate_name,
                if is_test { "true" } else { "false" },
                rustc_args.iter().map(|a| format!("\"{}\"", a.replace('\\', "\\\\").replace('"', "\\\""))).collect::<Vec<_>>().join(",")
            );
            if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&log) {
                let _ = f.write_all(rec.as_bytes());
            }
        }
    }
    let err = Command::new(rustc).args(rustc_args).exec();
    eprintln!("exec failed: {err}");
    std::process::exit(127);
}
'''
    )
    subprocess.run([str(rustc), "-O", str(rec_src), "-o", str(rec_bin)], check=True)

    target_dir = td / "diamond_target"
    target_dir.mkdir()
    log_path = td / "diamond_argv.jsonl"
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["RUSTC"] = str(rustc)
    env["RUSTC_WRAPPER"] = str(rec_bin)
    env["DIAMOND_LOG"] = str(log_path)

    subprocess.run([str(cargo), "test", "--no-run", "--offline", "--workspace"], cwd=str(ws), env=env, check=True, capture_output=True)

    recs = [json.loads(l) for l in log_path.read_text().splitlines() if l.strip()]

    def find_rec(crate_name: str, is_test: bool = False) -> list[str]:
        matches = [
            r["argv"] for r in recs
            if r["crate_name"] == crate_name
            and r["is_test"] == is_test
            and ("lib" in r["argv"] or is_test)
        ]
        assert matches, f"Missing invocation for {crate_name} (test={is_test})"
        return matches[-1]

    argv_base = find_rec("base", False)
    argv_mid = find_rec("mid", False)
    argv_app = find_rec("app", False)
    argv_integ = find_rec("integ", True)

    def replay_unit(
        argv: list[str],
        out_dir: Path,
        extern_overrides: dict[str, dict[str, Path]],
        preserve_ub: bool,
        emit_override: str | None = None,
    ) -> dict:
        out_dir.mkdir(parents=True, exist_ok=True)
        # Collect original parent dirs of overridden externs so we can swap their -L dependency= entries cleanly!
        replaced_dirs: dict[str, str] = {}
        for i in range(len(argv) - 1):
            if argv[i] == "--extern":
                spec = argv[i + 1]
                if "=" in spec:
                    cname, old_path = spec.split("=", 1)
                    if cname in extern_overrides:
                        ext_kind = "rmeta" if old_path.endswith(".rmeta") else "rlib"
                        new_p = extern_overrides[cname].get(ext_kind) or extern_overrides[cname]["rlib"]
                        replaced_dirs[str(Path(old_path).parent)] = str(new_p.parent)

        new_argv = [str(driver_bin)]
        i = 0
        while i < len(argv):
            a = argv[i]
            if a == "--out-dir" and i + 1 < len(argv):
                new_argv.extend(["--out-dir", str(out_dir)])
                i += 2
                continue
            if a.startswith("--emit=") and emit_override is not None:
                new_argv.append(f"--emit={emit_override}")
                i += 1
                continue
            if a == "--extern" and i + 1 < len(argv):
                spec = argv[i + 1]
                cname = spec.split("=", 1)[0]
                old_path = spec.split("=", 1)[1] if "=" in spec else ""
                if cname in extern_overrides:
                    # Preserve Cargo 1.102 .rmeta vs .rlib flavor! Under -Z embed-metadata=no,
                    # .rlib contains only a metadata stub while full metadata lives in .rmeta.
                    ext_kind = "rmeta" if old_path.endswith(".rmeta") else "rlib"
                    new_p = extern_overrides[cname].get(ext_kind) or extern_overrides[cname]["rlib"]
                    new_argv.extend(["--extern", f"{cname}={new_p}"])
                else:
                    new_argv.extend(["--extern", spec])
                i += 2
                continue
            if a == "-L" and i + 1 < len(argv):
                lval = argv[i + 1]
                if lval.startswith("dependency="):
                    ldir = lval.split("=", 1)[1]
                    if ldir in replaced_dirs:
                        new_argv.extend(["-L", f"dependency={replaced_dirs[ldir]}"])
                        i += 2
                        continue
                new_argv.extend(["-L", lval])
                i += 2
                continue
            new_argv.append(a)
            i += 1

        # Add -L dependency=<parent> for any overridden extern not already present
        existing_l = {new_argv[j + 1] for j in range(len(new_argv) - 1) if new_argv[j] == "-L"}
        for ov in extern_overrides.values():
            parent_dir = (ov.get("rlib") or ov.get("rmeta")).parent
            entry = f"dependency={parent_dir}"
            if entry not in existing_l:
                new_argv.extend(["-L", entry])
                existing_l.add(entry)

        run_env = os.environ.copy()
        run_env["LD_LIBRARY_PATH"] = ld_path
        run_env["DRIVER_MIR_PRESERVE_UB"] = "1" if preserve_ub else "0"
        p = subprocess.run(new_argv, cwd=str(ws), env=run_env, capture_output=True, text=True)
        err_codes = sorted(set(re.findall(r"E\d{4}", p.stderr)))
        rlibs = sorted(out_dir.glob("*.rlib"))
        rmetas = sorted(out_dir.glob("*.rmeta"))
        svh = read_crate_svh(rustc, rmetas[0]) if rmetas else (read_crate_svh(rustc, rlibs[0]) if rlibs else None)
        return {
            "rc": p.returncode,
            "error_codes": err_codes,
            "stderr_head": p.stderr[:800],
            "svh": svh,
            "rlib": str(rlibs[0]) if rlibs else None,
            "rmeta": str(rmetas[0]) if rmetas else None,
        }

    # Phase-2 replay of `base` with mir_preserve_ub=true (--emit=metadata,link)
    p2_base_dir = td / "p2_base"
    res_base_p2 = replay_unit(argv_base, p2_base_dir, {}, preserve_ub=True, emit_override="metadata,link")
    assert res_base_p2["rc"] == 0 and res_base_p2["rlib"] and res_base_p2["rmeta"], f"base p2 failed: {res_base_p2}"
    res_base_p1_svh = replay_unit(argv_base, td / "p2_base_pub0", {}, preserve_ub=False, emit_override="metadata,link")
    base_p2_ov = {"rlib": Path(res_base_p2["rlib"]), "rmeta": Path(res_base_p2["rmeta"])}

    # Also test naive .rlib-only override under Cargo 1.102 `-Z embed-metadata=no`!
    res_mid_stub_trap = replay_unit(
        argv_mid, td / "p2_mid_stub_trap", {"base": {"rlib": Path(res_base_p2["rlib"])}},
        preserve_ub=True, emit_override="metadata,link",
    )

    # Case A: Partial replay — rewrite ONLY `app`'s --extern base=... to Phase-2 base,
    # keeping Phase-1 `mid` (which was compiled against Phase-1 `base` with mir_preserve_ub=false!)
    res_app_partial = replay_unit(
        argv_app, td / "p2_app_partial", {"base": base_p2_ov}, preserve_ub=True, emit_override="metadata,link"
    )

    # Case B: Topological upward-closure replay — replay `mid` against Phase-2 `base`,
    # then replay `app` and `integ` (--test) against Phase-2 `base` + Phase-2 `mid` (+ Phase-2 `app`).
    res_mid_p2 = replay_unit(
        argv_mid, td / "p2_mid", {"base": base_p2_ov}, preserve_ub=True, emit_override="metadata,link"
    )
    assert res_mid_p2["rc"] == 0 and res_mid_p2["rlib"] and res_mid_p2["rmeta"], f"mid p2 failed: {res_mid_p2}"
    mid_p2_ov = {"rlib": Path(res_mid_p2["rlib"]), "rmeta": Path(res_mid_p2["rmeta"])}
    res_app_topo = replay_unit(
        argv_app, td / "p2_app_topo", {"base": base_p2_ov, "mid": mid_p2_ov},
        preserve_ub=True, emit_override="metadata,link",
    )
    assert res_app_topo["rc"] == 0 and res_app_topo["rlib"] and res_app_topo["rmeta"], f"app topo failed: {res_app_topo}"
    app_p2_ov = {"rlib": Path(res_app_topo["rlib"]), "rmeta": Path(res_app_topo["rmeta"])}
    res_integ_topo = replay_unit(
        argv_integ, td / "p2_integ_topo",
        {"base": base_p2_ov, "mid": mid_p2_ov, "app": app_p2_ov},
        preserve_ub=True, emit_override="link",
    )

    # Also test running the replayed integration test binary!
    integ_bins = [p for p in (td / "p2_integ_topo").iterdir() if p.is_file() and os.access(p, os.X_OK) and not p.suffix]
    integ_run_rc = None
    if integ_bins:
        integ_run_rc = subprocess.run([str(integ_bins[0])], capture_output=True, text=True).returncode

    # Case C: Non-mutating capture (replay `app` against unmodified Phase-1 `base` + `mid` without swapping `--extern`)
    res_app_unswapped = replay_unit(
        argv_app, td / "p2_app_unswapped", {}, preserve_ub=True, emit_override="metadata,link"
    )

    return {
        "cargo_1_102_base_has_embed_metadata_no": any("embed-metadata=no" in a for a in argv_base),
        "base_svh_pub0": res_base_p1_svh["svh"],
        "base_svh_pub1": res_base_p2["svh"],
        "base_svh_changed_by_mir_preserve_ub": res_base_p1_svh["svh"] != res_base_p2["svh"],
        "naive_rlib_only_override_under_embed_metadata_no": {
            "rc": res_mid_stub_trap["rc"],
            "stderr_head": res_mid_stub_trap["stderr_head"][:400],
        },
        "partial_replay_app_with_phase1_mid": {
            "rc": res_app_partial["rc"],
            "error_codes": res_app_partial["error_codes"],
            "stderr_head": res_app_partial["stderr_head"][:500],
        },
        "topological_replay": {
            "base_rc": res_base_p2["rc"],
            "mid_rc": res_mid_p2["rc"],
            "app_rc": res_app_topo["rc"],
            "integ_test_compile_rc": res_integ_topo["rc"],
            "integ_test_exec_rc": integ_run_rc,
        },
        "unswapped_phase1_deps_replay": {
            "app_rc": res_app_unswapped["rc"],
            "error_codes": res_app_unswapped["error_codes"],
        },
    }


def run_part3_workspace_wrapper_metadata(toolchain: Path, td: Path) -> dict:
    """Measure exact effect of RUSTC_WORKSPACE_WRAPPER="" and .cargo/config.toml neutralization on -C metadata."""
    rustc = toolchain / "bin" / "rustc"
    cargo = toolchain / "bin" / "cargo"

    ws = td / "ws_wrap_test"
    (ws / "src").mkdir(parents=True)
    (ws / "Cargo.toml").write_text(
        '[package]\nname = "meta_probe"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (ws / "src" / "lib.rs").write_text("pub fn f() -> u32 { 1 }\n")

    # Pass-through wrapper script that records argv and marks execution
    marker = td / "ws_wrapper_ran.txt"
    fake_ws_wrapper = td / "fake_ws_wrapper.sh"
    fake_ws_wrapper.write_text(
        f'#!/bin/sh\necho "WS_WRAPPER_RAN" > "{marker}"\nexec "$@"\n'
    )
    fake_ws_wrapper.chmod(0o755)

    # Also a RUSTC_WRAPPER that captures -C metadata and -C extra-filename
    cap_src = td / "meta_cap.rs"
    cap_bin = td / "meta_cap"
    cap_src.write_text(
        r'''
use std::env;
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::process::Command;

fn main() {
    let args: Vec<String> = env::args().collect();
    let rustc = &args[1];
    let rustc_args = &args[2..];
    if let Ok(out) = env::var("META_OUT") {
        if rustc_args.windows(2).any(|w| w[0] == "--crate-name" && w[1] == "meta_probe") {
            let meta = rustc_args.iter().find(|a| a.starts_with("metadata=")).cloned().unwrap_or_default();
            let extra = rustc_args.iter().find(|a| a.starts_with("extra-filename=")).cloned().unwrap_or_default();
            let _ = std::fs::write(&out, format!("{meta}|{extra}\n"));
        }
    }
    let err = Command::new(rustc).args(rustc_args).exec();
    eprintln!("exec failed: {err}");
    std::process::exit(127);
}
'''
    )
    subprocess.run([str(rustc), "-O", str(cap_src), "-o", str(cap_bin)], check=True)

    def run_case(name: str, has_config: bool, env_ws_wrapper: str | None, extra_cargo_args: list[str]) -> dict:
        cfg_dir = ws / ".cargo"
        if cfg_dir.exists():
            shutil.rmtree(cfg_dir)
        if has_config:
            cfg_dir.mkdir()
            (cfg_dir / "config.toml").write_text(
                f'[build]\nrustc-workspace-wrapper = "{fake_ws_wrapper}"\n'
            )
        if marker.exists():
            marker.unlink()

        tdir = td / f"meta_t_{name}"
        tdir.mkdir(exist_ok=True)
        meta_out = td / f"meta_out_{name}.txt"
        if meta_out.exists():
            meta_out.unlink()

        env = os.environ.copy()
        env.pop("RUSTC_WORKSPACE_WRAPPER", None)
        env["CARGO_TARGET_DIR"] = str(tdir)
        env["CARGO_HOME"] = str(td / f"ch_{name}")
        env["RUSTC"] = str(rustc)
        env["RUSTC_WRAPPER"] = str(cap_bin)
        env["META_OUT"] = str(meta_out)
        if env_ws_wrapper is not None:
            env["RUSTC_WORKSPACE_WRAPPER"] = env_ws_wrapper

        p = subprocess.run(
            [str(cargo), "check", "--offline"] + extra_cargo_args,
            cwd=str(ws), env=env, capture_output=True, text=True,
        )
        captured = meta_out.read_text().strip() if meta_out.exists() else ""
        # Also run without RUSTC_WRAPPER (using --verbose) to inspect pure Cargo -C metadata without wrapper influence!
        tdir_pure = td / f"meta_tpure_{name}"
        tdir_pure.mkdir(exist_ok=True)
        env_pure = env.copy()
        env_pure.pop("RUSTC_WRAPPER", None)
        env_pure["CARGO_TARGET_DIR"] = str(tdir_pure)
        if marker.exists():
            marker.unlink()
        p_pure = subprocess.run(
            [str(cargo), "check", "--offline", "-vv"] + extra_cargo_args,
            cwd=str(ws), env=env_pure, capture_output=True, text=True,
        )
        m_meta = re.search(r"metadata=([0-9a-f]+)", p_pure.stderr)
        m_extra = re.search(r"extra-filename=-([0-9a-f]+)", p_pure.stderr)
        return {
            "rc": p.returncode,
            "pure_rc": p_pure.returncode,
            "ws_wrapper_executed": marker.exists(),
            "with_rustc_wrapper_meta": captured,
            "pure_cargo_metadata": m_meta.group(1) if m_meta else None,
            "pure_cargo_extra_filename": m_extra.group(1) if m_extra else None,
            "stderr_head": p_pure.stderr[:300] if p_pure.returncode != 0 else "",
        }

    cases = {}
    cases["baseline_no_config_unset"] = run_case("base", False, None, [])
    cases["no_config_env_empty"] = run_case("env_empty", False, "", [])
    cases["with_config_active"] = run_case("cfg_active", True, None, [])
    cases["with_config_env_empty"] = run_case("cfg_env_empty", True, "", [])
    cases["with_config_cli_empty"] = run_case("cfg_cli_empty", True, None, ["--config", 'build.rustc-workspace-wrapper=""'])
    cases["with_config_cli_unset_env_empty"] = run_case("cfg_both_empty", True, "", ["--config", 'build.rustc-workspace-wrapper=""'])

    base_meta = cases["baseline_no_config_unset"]["pure_cargo_metadata"]
    for k, v in cases.items():
        v["matches_baseline_metadata"] = (v["pure_cargo_metadata"] == base_meta)

    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--toolchain",
        default=os.path.expanduser(
            "~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu"
        ),
    )
    parser.add_argument("--zerocopy-dir", default="/tmp/zerocopy")
    parser.add_argument("--json-out", default="/tmp/probe3_results.json")
    args = parser.parse_args()

    toolchain = Path(args.toolchain).resolve()
    rustc = toolchain / "bin" / "rustc"

    results = {
        "rustc_version": subprocess.check_output([str(rustc), "--version"], text=True).strip(),
        "cargo_version": subprocess.check_output([str(toolchain / "bin" / "cargo"), "--version"], text=True).strip(),
    }

    with tempfile.TemporaryDirectory(prefix="probe3_mir_diamond_") as td:
        td_path = Path(td)
        driver_src = td_path / "probe3_driver.rs"
        driver_bin = td_path / "probe3_driver"
        driver_src.write_text(DRIVER_RS)
        subprocess.run(
            [
                str(rustc), "--edition=2021", "-O",
                "-L", f"dependency={toolchain / 'lib' / 'rustlib' / 'x86_64-unknown-linux-gnu' / 'lib'}",
                str(driver_src), "-o", str(driver_bin),
            ],
            check=True,
        )

        results["part1_diff_matrix"] = run_part1_diff_matrix(toolchain, driver_bin, Path(args.zerocopy_dir), td_path)
        results["part2_diamond_replay"] = run_part2_diamond_replay(toolchain, driver_bin, td_path)
        results["part3_workspace_wrapper_metadata"] = run_part3_workspace_wrapper_metadata(toolchain, td_path)

    Path(args.json_out).write_text(json.dumps(results, indent=2))
    # Print compact summary to stdout
    compact = {
        "matrix_summary": [
            {
                "opt": r["opt_level"],
                "dbg": r["debuginfo"],
                **r["comparisons"],
            }
            for r in results["part1_diff_matrix"]["matrix"]
        ],
        "opt0_diverging_symbols": [
            {"symbol": d["symbol"], "pub0": d["insns_pub0"], "pub1": d["insns_pub1"]}
            for d in results["part1_diff_matrix"]["root_cause"]["opt0_diverging_functions"]
        ],
        "opt2_diverging_symbols": results["part1_diff_matrix"]["root_cause"]["opt2_diverging_functions"],
        "part2_diamond_replay": results["part2_diamond_replay"],
        "part3_workspace_wrapper_metadata": results["part3_workspace_wrapper_metadata"],
    }
    print(json.dumps(compact, indent=2))


if __name__ == "__main__":
    main()
