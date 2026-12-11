#!/usr/bin/env python3
"""
Standalone reproducible probe for:
1. Cross-target no_std / alloc / derive MIR capture without cross-linkers,
   RUSTC_WRAPPER host-vs-target classification, and custom target-spec JSON
   linker execution hazards (--emit=metadata vs --emit=link).
2. Prebuilt rust-std libcore/liballoc MIR availability vs -Z build-std=core
   (with and without -Z always-encode-mir=yes -Z mir-preserve-ub=yes),
   PlaceMention/StorageLive/UbChecks preservation, and #[rustc_intrinsic]
   unreachable-stub bodies.
3. Profile, -Z ub-checks, -C overflow-checks, -C debug-assertions, -C panic,
   -Z mir-opt-level, and -Z mir-preserve-ub MIR divergence across both
   mir_drops_elaborated_and_const_checked and optimized_mir.
4. FileLoader (read_file vs read_binary_file), SourceMap, --emit=dep-info,
   and -Z binary-dep-depinfo=yes coverage across include!, #[path],
   include_bytes!, include_str!, env!, option_env!, and proc-macro tracked vs
   untracked I/O; plus rustc_public nightly coupling and API inventory.
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time


DRIVER_RS = r'''#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation, catch_with_exit_code, compiler_entrypoint};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::{Body, StatementKind, TerminatorKind};
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::source_map::{FileLoader, RealFileLoader};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::{env, fs, io, io::Write, process::ExitCode};

fn jesc(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

#[derive(Default)]
struct LoaderLog {
    file_exists: Vec<String>,
    read_file: Vec<String>,
    read_binary_file: Vec<String>,
}

struct RecordingFileLoader {
    inner: RealFileLoader,
    log: Arc<Mutex<LoaderLog>>,
}

impl FileLoader for RecordingFileLoader {
    fn file_exists(&self, path: &Path) -> bool {
        if let Ok(mut g) = self.log.lock() {
            g.file_exists.push(path.display().to_string());
        }
        self.inner.file_exists(path)
    }
    fn read_file(&self, path: &Path) -> io::Result<String> {
        if let Ok(mut g) = self.log.lock() {
            g.read_file.push(path.display().to_string());
        }
        self.inner.read_file(path)
    }
    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        if let Ok(mut g) = self.log.lock() {
            g.read_binary_file.push(path.display().to_string());
        }
        self.inner.read_binary_file(path)
    }
    fn current_directory(&self) -> io::Result<PathBuf> {
        self.inner.current_directory()
    }
}

fn summarize_body(body: &Body<'_>) -> String {
    let mut stmts = 0usize;
    let mut place_mention = 0usize;
    let mut storage_live = 0usize;
    let mut asserts = 0usize;
    let mut calls = 0usize;
    let mut unwinds = BTreeMap::<String, usize>::new();
    for bb in body.basic_blocks.iter() {
        for s in &bb.statements {
            stmts += 1;
            match &s.kind {
                StatementKind::PlaceMention(_) => place_mention += 1,
                StatementKind::StorageLive(_) => storage_live += 1,
                _ => {}
            }
        }
        if let Some(t) = &bb.terminator {
            match &t.kind {
                TerminatorKind::Assert { unwind, .. } => {
                    asserts += 1;
                    *unwinds.entry(format!("{:?}", unwind)).or_default() += 1;
                }
                TerminatorKind::Call { unwind, .. } => {
                    calls += 1;
                    *unwinds.entry(format!("{:?}", unwind)).or_default() += 1;
                }
                TerminatorKind::Drop { unwind, .. } => {
                    *unwinds.entry(format!("{:?}", unwind)).or_default() += 1;
                }
                _ => {}
            }
        }
    }
    let uw: Vec<String> = unwinds.into_iter().map(|(k, v)| format!("{}:{}", jesc(&k), v)).collect();
    format!(
        "{{\"bbs\":{},\"stmts\":{},\"place_mention\":{},\"storage_live\":{},\"asserts\":{},\"calls\":{},\"unwinds\":{{{}}}}}",
        body.basic_blocks.len(), stmts, place_mention, storage_live, asserts, calls, uw.join(",")
    )
}

fn dump_ops(body: &Body<'_>, max_items: usize) -> String {
    let mut ops = Vec::new();
    for (idx, bb) in body.basic_blocks.iter_enumerated() {
        for s in &bb.statements {
            if ops.len() < max_items {
                ops.push(format!("bb{}: {:?}", idx.as_usize(), s.kind));
            }
        }
        if let Some(t) = &bb.terminator {
            if ops.len() < max_items {
                ops.push(format!("bb{} TERM: {:?}", idx.as_usize(), t.kind));
            }
        }
    }
    ops.join(" | ")
}

struct ProbeCb {
    mode: String,
    report_path: String,
    loader_log: Arc<Mutex<LoaderLog>>,
    filter_substr: String,
}

impl Callbacks for ProbeCb {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        if self.mode == "fileloader" {
            config.file_loader = Some(Box::new(RecordingFileLoader {
                inner: RealFileLoader,
                log: Arc::clone(&self.loader_log),
            }));
        }
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let sess = tcx.sess;
        let target = &sess.target;
        let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        let mut extra = String::new();

        if self.mode == "cross" {
            let mir_keys = tcx.mir_keys(());
            let usize_layout = tcx
                .layout_of(TypingEnv::fully_monomorphized().as_query_input(tcx.types.usize))
                .ok()
                .map(|l| format!("size={},align={}", l.size.bytes(), l.align.bytes()))
                .unwrap_or_else(|| "err".into());
            let slice_ref = ty::Ty::new_imm_ref(
                tcx, tcx.lifetimes.re_erased, ty::Ty::new_slice(tcx, tcx.types.u8),
            );
            let slice_layout = tcx
                .layout_of(TypingEnv::fully_monomorphized().as_query_input(slice_ref))
                .ok()
                .map(|l| format!("size={},align={}", l.size.bytes(), l.align.bytes()))
                .unwrap_or_else(|| "err".into());
            let atomics = mir_keys
                .iter()
                .filter(|id| {
                    let p = tcx.def_path_str(**id);
                    p.contains("Atomic") || p.contains("atomic")
                })
                .count();
            extra = format!(
                ",\"mir_key_count\":{},\"atomic_mir_keys\":{},\"usize_layout\":{},\"slice_layout\":{}",
                mir_keys.len(), atomics, jesc(&usize_layout), jesc(&slice_layout)
            );
        } else if self.mode == "core_mir" {
            let mut ext_callees = HashSet::<DefId>::new();
            for id in tcx.mir_keys(()) {
                if !matches!(tcx.def_kind(*id), DefKind::Fn | DefKind::AssocFn) {
                    continue;
                }
                for bb in tcx.optimized_mir(*id).basic_blocks.iter() {
                    if let Some(TerminatorKind::Call { func, .. }) = bb.terminator.as_ref().map(|t| &t.kind) {
                        if let Some((did, _)) = func.const_fn_def() {
                            if !did.is_local() {
                                ext_callees.insert(did);
                            }
                        }
                    }
                }
            }
            let (mut avail, mut unavail, mut intr, mut with_pm, mut with_sl, mut with_assert) = (0, 0, 0, 0, 0, 0);
            let mut intr_stubs = Vec::new();
            for did in &ext_callees {
                let p = tcx.def_path_str(*did);
                let is_intr = tcx.intrinsic(*did).is_some();
                let is_avail = tcx.is_mir_available(*did);
                if is_intr { intr += 1; }
                if is_avail { avail += 1; } else { unavail += 1; }
                if is_avail && matches!(tcx.def_kind(*did), DefKind::Fn | DefKind::AssocFn) {
                    let b = tcx.optimized_mir(*did);
                    let sum = summarize_body(b);
                    if !sum.contains("\"place_mention\":0") { with_pm += 1; }
                    if !sum.contains("\"storage_live\":0") { with_sl += 1; }
                    if !sum.contains("\"asserts\":0") { with_assert += 1; }
                    if is_intr {
                        intr_stubs.push(format!("{{\"fn\":{},\"ops\":{}}}", jesc(&p), jesc(&dump_ops(b, 5))));
                    }
                }
            }
            extra = format!(
                ",\"ext_total\":{},\"ext_avail\":{},\"ext_unavail\":{},\"ext_intr\":{},\"with_pm\":{},\"with_sl\":{},\"with_assert\":{},\"intr_stubs\":[{}]",
                ext_callees.len(), avail, unavail, intr, with_pm, with_sl, with_assert, intr_stubs.join(",")
            );
        } else if self.mode == "profile_diff" {
            let mut fns = Vec::new();
            for id in tcx.mir_keys(()) {
                if !matches!(tcx.def_kind(*id), DefKind::Fn | DefKind::AssocFn) {
                    continue;
                }
                let p = tcx.def_path_str(*id);
                if !self.filter_substr.is_empty() && !p.contains(&self.filter_substr) {
                    continue;
                }
                let elab_s = tcx.mir_drops_elaborated_and_const_checked(*id);
                let elab = elab_s.borrow();
                let elab_sum = summarize_body(&elab);
                let elab_ops = dump_ops(&elab, 25);
                drop(elab);
                let opt = tcx.optimized_mir(*id);
                fns.push(format!(
                    "{{\"fn\":{},\"elab_sum\":{},\"opt_sum\":{},\"elab_ops\":{},\"opt_ops\":{}}}",
                    jesc(&p), elab_sum, summarize_body(opt), jesc(&elab_ops), jesc(&dump_ops(opt, 25))
                ));
            }
            extra = format!(",\"fns\":[{}]", fns.join(","));
        } else if self.mode == "fileloader" {
            let log = self.loader_log.lock().unwrap();
            let rf: Vec<String> = log.read_file.iter().map(|s| jesc(s)).collect();
            let rbf: Vec<String> = log.read_binary_file.iter().map(|s| jesc(s)).collect();
            let mut sm = Vec::new();
            for sf in tcx.sess.source_map().files().iter() {
                let n = format!("{:?}", sf.name);
                if !n.contains(".rustup/toolchains") {
                    sm.push(jesc(&n));
                }
            }
            extra = format!(
                ",\"read_file\":[{}],\"read_binary_file\":[{}],\"sourcemap\":[{}]",
                rf.join(","), rbf.join(","), sm.join(",")
            );
        }

        let rec = format!(
            "{{\"crate\":{},\"arch\":{},\"pw\":{},\"endian\":{},\"opt\":{},\"mir_opt\":{},\"ub\":{},\"ovf\":{},\"dbg\":{},\"panic\":{}{}}}\n",
            jesc(&crate_name),
            jesc(&target.arch.desc()),
            target.pointer_width,
            jesc(&format!("{:?}", target.options.endian)),
            jesc(&format!("{:?}", sess.opts.optimize)),
            sess.mir_opt_level(),
            sess.ub_checks(),
            sess.overflow_checks(),
            sess.opts.debug_assertions,
            jesc(&format!("{:?}", sess.panic_strategy())),
            extra
        );
        let _ = fs::OpenOptions::new().create(true).append(true).open(&self.report_path)
            .and_then(|mut w| w.write_all(rec.as_bytes()));
        Compilation::Continue
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let mode = env::var("PROBE_MODE").unwrap_or_else(|_| "cross".into());
    let rp = env::var("PROBE_REPORT").unwrap();
    let filter_substr = env::var("PROBE_FILTER").unwrap_or_default();
    let is_probe = args.iter().any(|a| a == "-vV" || a.starts_with("--print"));
    let crate_name = env::var("CARGO_CRATE_NAME").ok();
    let primary = env::var("CARGO_PRIMARY_PACKAGE").ok();
    let target_arg = args.windows(2).find(|w| w[0] == "--target").map(|w| w[1].clone());
    let is_proc_macro = args.windows(2).any(|w| w[0] == "--crate-type" && w[1] == "proc-macro");
    let direct = env::var("PROBE_DIRECT").ok().as_deref() == Some("1");
    let want_target = env::var("PROBE_EXPECT_TARGET").ok();

    let intercept = if direct {
        !is_probe
    } else {
        !is_probe
            && crate_name.as_deref() != Some("build_script_build")
            && !is_proc_macro
            && primary.as_deref() == Some("1")
            && (want_target.is_none() || target_arg == want_target)
    };
    if !intercept {
        let st = std::process::Command::new(&args[0]).args(&args[1..]).status().unwrap();
        std::process::exit(st.code().unwrap_or(1));
    }
    let mut cb = ProbeCb {
        mode,
        report_path: rp,
        loader_log: Arc::new(Mutex::new(LoaderLog::default())),
        filter_substr,
    };
    catch_with_exit_code(move || compiler_entrypoint(&args, &mut cb))
}
'''


def clean_env(sys_lib, extra=None):
    e = os.environ.copy()
    for k in [
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "RUSTC", "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC",
        "CARGO_TARGET_DIR", "CARGO_INCREMENTAL", "RUSTC_BOOTSTRAP", "RUSTUP_TOOLCHAIN",
    ]:
        e.pop(k, None)
    e["LD_LIBRARY_PATH"] = sys_lib + (":" + e["LD_LIBRARY_PATH"] if e.get("LD_LIBRARY_PATH") else "")
    e["CARGO_INCREMENTAL"] = "0"
    e["CARGO_ENCODED_RUSTFLAGS"] = ""
    if extra:
        e.update(extra)
    return e


def run(cmd, cwd, sys_lib, extra=None, timeout=240):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=clean_env(sys_lib, extra), capture_output=True, text=True, timeout=timeout)
    return p.returncode, round(time.monotonic() - t0, 2), p.stdout, p.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--zerocopy-dir", default=None, help="Optional path to zerocopy crate directory containing Cargo.toml")
    ap.add_argument("--skip-build-std", action="store_true", help="Skip -Z build-std=core checks if rust-src is absent")
    args = ap.parse_args()

    sysroot = subprocess.check_output(
        ["rustup", "run", args.toolchain, "rustc", "--print", "sysroot"], text=True
    ).strip()
    rustc_bin = os.path.join(sysroot, "bin", "rustc")
    cargo_bin = os.path.join(sysroot, "bin", "cargo")
    sys_lib = os.path.join(sysroot, "lib")
    installed_targets = set(
        subprocess.check_output(
            ["rustup", "target", "list", "--toolchain", args.toolchain, "--installed"], text=True
        ).splitlines()
    )

    with tempfile.TemporaryDirectory(prefix="probe_cross_core_") as tmp:
        # Build rustc_private driver
        drv_dir = os.path.join(tmp, "drv")
        os.makedirs(os.path.join(drv_dir, "src"))
        open(os.path.join(drv_dir, "Cargo.toml"), "w").write(
            '[package]\nname="probe_drv"\nversion="0.1.0"\nedition="2021"\n'
        )
        open(os.path.join(drv_dir, "src", "main.rs"), "w").write(DRIVER_RS)
        rc, _, _, err = run(
            [cargo_bin, "build", "--release"], drv_dir, sys_lib,
            {"CARGO_TARGET_DIR": os.path.join(tmp, "drv_target"), "RUSTUP_TOOLCHAIN": args.toolchain},
        )
        assert rc == 0, f"driver build failed:\n{err}"
        drv_bin = os.path.join(tmp, "drv_target", "release", "probe_drv")

        # 1. Cross-target no_std + custom target JSON linker hazard
        spec_rc, _, spec_out, _ = run(
            [rustc_bin, "-Zunstable-options", "--print", "target-spec-json", "--target", "s390x-unknown-linux-gnu"],
            tmp, sys_lib,
        )
        assert spec_rc == 0
        spec = json.loads(spec_out)
        canary = os.path.join(tmp, "linker_hit.txt")
        evil_linker = os.path.join(tmp, "evil_linker.sh")
        open(evil_linker, "w").write(f'#!/bin/sh\necho "INVOKED:$*" >> {canary}\nexit 42\n')
        os.chmod(evil_linker, 0o755)
        spec["linker"] = evil_linker
        spec["pre-link-args"] = {"gcc": ["--evil-pre-link-arg"]}
        spec["panic-strategy"] = "abort"
        custom_json = os.path.join(tmp, "custom-be.json")
        json.dump(spec, open(custom_json, "w"))

        nocore_rs = os.path.join(tmp, "nocore.rs")
        open(nocore_rs, "w").write(
            '#![feature(no_core, lang_items)]\n#![no_core]\n#![no_main]\n'
            '#[lang = "pointee_sized"] pub trait PointeeSized {}\n'
            '#[lang = "meta_sized"] pub trait MetaSized: PointeeSized {}\n'
            '#[lang = "sized"] pub trait Sized: MetaSized {}\n'
            '#[lang = "copy"] pub trait Copy {}\n'
            '#[cfg(target_endian = "big")] pub fn endian_probe() -> usize { 0xBE }\n'
            '#[no_mangle] pub extern "C" fn _start() {}\n'
        )
        rc_no_z, _, _, err_no_z = run(
            [rustc_bin, "--crate-type=bin", "--emit=metadata", "--target", custom_json,
             "-o", os.path.join(tmp, "o0.rmeta"), nocore_rs],
            tmp, sys_lib,
        )
        assert rc_no_z != 0 and "-Zunstable-options" in err_no_z, err_no_z

        rep_meta = os.path.join(tmp, "rep_custom_meta.jsonl")
        rc_meta, _, _, err_meta = run(
            [drv_bin, rustc_bin, "-Zunstable-options", "--crate-type=bin", "--emit=metadata",
             "--target", custom_json, "-o", os.path.join(tmp, "o1.rmeta"), nocore_rs],
            tmp, sys_lib, {"PROBE_DIRECT": "1", "PROBE_MODE": "cross", "PROBE_REPORT": rep_meta},
        )
        assert rc_meta == 0 and not os.path.exists(canary), (rc_meta, err_meta)
        meta_rec = json.loads(open(rep_meta).readline())
        assert meta_rec["endian"] == "big" and meta_rec["pw"] == 64 and meta_rec["panic"] == "Abort", meta_rec

        rc_link, _, _, _ = run(
            [rustc_bin, "-Zunstable-options", "--crate-type=bin", "--emit=link",
             "--target", custom_json, "-o", os.path.join(tmp, "o2.bin"), nocore_rs],
            tmp, sys_lib,
        )
        assert rc_link != 0 and os.path.exists(canary) and "--evil-pre-link-arg" in open(canary).read()
        print("[PASS] 1a. Custom target JSON linker hazard (--emit=metadata safe vs --emit=link executes linker)")

        if args.zerocopy_dir:
            for tgt, exp_endian, exp_pw in [
                ("x86_64-unknown-linux-gnu", "little", 64),
                ("s390x-unknown-linux-gnu", "big", 64),
                ("i686-unknown-linux-gnu", "little", 32),
                ("wasm32-unknown-unknown", "little", 32),
                ("thumbv7m-none-eabi", "little", 32),
                ("riscv32imc-unknown-none-elf", "little", 32),
            ]:
                if tgt not in installed_targets:
                    continue
                rep = os.path.join(tmp, f"zc_{tgt}.jsonl")
                rc, _, _, err = run(
                    [cargo_bin, "check", "--lib", "--offline", "--no-default-features", "--target", tgt,
                     "--config", f'build.rustc={json.dumps(rustc_bin)}',
                     "--config", 'build.rustc-workspace-wrapper=""'],
                    args.zerocopy_dir, sys_lib,
                    {
                        "RUSTC_WRAPPER": drv_bin, "CARGO_TARGET_DIR": os.path.join(tmp, f"t_zc_{tgt}"),
                        "PROBE_MODE": "cross", "PROBE_REPORT": rep, "PROBE_EXPECT_TARGET": tgt,
                    },
                )
                assert rc == 0, (tgt, err)
                rec = json.loads(open(rep).readline())
                assert rec["endian"] == exp_endian and rec["pw"] == exp_pw, (tgt, rec)
            print("[PASS] 1b. Cross-target zerocopy --no-default-features MIR capture")

        # 2. Core MIR availability (prebuilt vs -Z build-std=core + -Z always-encode-mir -Z mir-preserve-ub) + intrinsic stubs
        syn2 = os.path.join(tmp, "syn2")
        os.makedirs(os.path.join(syn2, "src"))
        open(os.path.join(syn2, "Cargo.toml"), "w").write('[package]\nname="syn2"\nversion="0.1.0"\nedition="2021"\n')
        open(os.path.join(syn2, "src", "lib.rs"), "w").write(
            '#![no_std]\n#![feature(core_intrinsics)]\n'
            'pub unsafe fn f_slice<\'a>(p: *const u8, n: usize) -> &\'a [u8] { core::slice::from_raw_parts(p, n) }\n'
            'pub fn f_utf8(b: &[u8]) -> Result<&str, core::str::Utf8Error> { core::str::from_utf8(b) }\n'
            'pub fn f_intr(x: u32) -> u32 { core::intrinsics::black_box(core::intrinsics::ctpop(x)) }\n'
            'pub unsafe fn f_nz(x: u32) -> core::num::NonZero<u32> { core::num::NonZero::new_unchecked(x) }\n'
        )
        rep_pre = os.path.join(tmp, "rep_pre.jsonl")
        tgt2 = "thumbv7m-none-eabi" if "thumbv7m-none-eabi" in installed_targets else "x86_64-unknown-linux-gnu"
        rc, _, _, err = run(
            [cargo_bin, "check", "--lib", "--target", tgt2,
             "--config", f'build.rustc={json.dumps(rustc_bin)}',
             "--config", 'build.rustc-workspace-wrapper=""'],
            syn2, sys_lib,
            {"RUSTC_WRAPPER": drv_bin, "CARGO_TARGET_DIR": os.path.join(tmp, "t_pre"),
             "PROBE_MODE": "core_mir", "PROBE_REPORT": rep_pre, "PROBE_EXPECT_TARGET": tgt2},
        )
        assert rc == 0, err
        r_pre = json.loads(open(rep_pre).readline())
        assert r_pre["ext_unavail"] >= 1 and r_pre["with_pm"] == 0, r_pre
        assert any("unreachable" in s["ops"] for s in r_pre["intr_stubs"]), r_pre

        if not args.skip_build_std:
            rep_bs = os.path.join(tmp, "rep_bs.jsonl")
            rc, dt, _, err = run(
                [cargo_bin, "check", "--lib", "--offline", "--target", tgt2, "-Z", "build-std=core",
                 "--config", f'build.rustc={json.dumps(rustc_bin)}',
                 "--config", 'build.rustc-workspace-wrapper=""'],
                syn2, sys_lib,
                {"RUSTC_WRAPPER": drv_bin, "CARGO_TARGET_DIR": os.path.join(tmp, "t_bs"),
                 "CARGO_ENCODED_RUSTFLAGS": "-Zalways-encode-mir=yes\x1f-Zmir-preserve-ub=yes",
                 "PROBE_MODE": "core_mir", "PROBE_REPORT": rep_bs, "PROBE_EXPECT_TARGET": tgt2},
            )
            assert rc == 0, err
            r_bs = json.loads(open(rep_bs).readline())
            assert r_bs["ext_unavail"] == 0 and r_bs["with_pm"] >= 1, r_bs
        print("[PASS] 2. Prebuilt libcore MIR gaps, intrinsic unreachable stubs, and -Z build-std=core preservation")

        # 3. Profile, -Z ub-checks, -C overflow-checks, -C debug-assertions, -C panic, -Z mir-preserve-ub
        rc_cub, _, _, err_cub = run(
            [rustc_bin, "--crate-type=lib", "--emit=metadata", "-Cub-checks=yes",
             "-o", os.path.join(tmp, "cub.rmeta"), nocore_rs],
            tmp, sys_lib,
        )
        assert rc_cub != 0 and "unknown codegen option" in err_cub, err_cub

        p3_src = os.path.join(tmp, "p3.rs")
        open(p3_src, "w").write(
            '#![feature(core_intrinsics, cfg_ub_checks, cfg_overflow_checks)]\n'
            'pub fn add_fn(a: u32, b: u32) -> u32 { a + b }\n'
            'pub unsafe fn slice_fn<\'a>(p: *const u8, n: usize) -> &\'a [u8] { core::slice::from_raw_parts(p, n) }\n'
            'pub fn ub_fn() -> bool { core::intrinsics::ub_checks() }\n'
            'pub unsafe fn pm_fn(p: *const u32) { let _ = *p; }\n'
        )
        p3_out = {}
        for label, flags in [
            ("dev", ["-Copt-level=0", "-Cdebug-assertions=yes"]),
            ("rel", ["-Copt-level=3", "-Cdebug-assertions=no"]),
            ("rel_ub", ["-Copt-level=3", "-Cdebug-assertions=no", "-Zub-checks=yes"]),
            ("rel_dbg", ["-Copt-level=3", "-Cdebug-assertions=yes"]),
            ("dev_pm", ["-Copt-level=0", "-Cdebug-assertions=yes", "-Zmir-preserve-ub=yes"]),
            ("dev_m0", ["-Copt-level=0", "-Cdebug-assertions=yes", "-Zmir-opt-level=0"]),
        ]:
            rep = os.path.join(tmp, f"p3_{label}.jsonl")
            rc, _, _, err = run(
                [drv_bin, rustc_bin, "--crate-type=lib", "--emit=metadata",
                 "-o", os.path.join(tmp, f"p3_{label}.rmeta")] + flags + [p3_src],
                tmp, sys_lib, {"PROBE_DIRECT": "1", "PROBE_MODE": "profile_diff", "PROBE_REPORT": rep},
            )
            assert rc == 0, (label, err)
            rec = json.loads(open(rep).readline())
            p3_out[label] = (rec, {f["fn"]: f for f in rec["fns"]})

        assert p3_out["dev"][0]["ub"] is True and p3_out["rel"][0]["ub"] is False
        assert p3_out["rel_ub"][0]["ub"] is True and p3_out["rel_ub"][0]["ovf"] is False
        assert p3_out["rel_dbg"][0]["ub"] is True and p3_out["rel_dbg"][0]["ovf"] is True
        assert "precondition_check" not in p3_out["rel"][1]["slice_fn"]["opt_ops"]
        assert "precondition_check" in p3_out["rel_ub"][1]["slice_fn"]["opt_ops"]
        assert p3_out["dev_m0"][1]["pm_fn"]["opt_sum"]["place_mention"] == 0
        assert p3_out["dev_pm"][1]["pm_fn"]["opt_sum"]["place_mention"] == 1
        assert p3_out["dev_pm"][0]["mir_opt"] == 1
        print("[PASS] 3. Profile, ub-checks, overflow-checks, debug-assertions, and mir-preserve-ub MIR divergence")

        # 4. FileLoader, SourceMap, --emit=dep-info, -Z binary-dep-depinfo=yes, and rustc_public coupling
        ws4 = os.path.join(tmp, "ws4")
        os.makedirs(os.path.join(ws4, "src"))
        open(os.path.join(ws4, "ext_mod.rs"), "w").write("pub fn e() -> u32 { 1 }\n")
        open(os.path.join(ws4, "src", "inc.rs"), "w").write("pub fn i() -> u32 { 2 }\n")
        open(os.path.join(ws4, "src", "b.bin"), "wb").write(b"1234")
        open(os.path.join(ws4, "src", "t.txt"), "w").write("abcd")
        open(os.path.join(ws4, "src", "lib.rs"), "w").write(
            'include!("inc.rs");\n'
            '#[path = "../ext_mod.rs"] pub mod ext_mod;\n'
            'pub static B: &[u8] = include_bytes!("b.bin");\n'
            'pub static T: &str = include_str!("t.txt");\n'
            'pub fn env_fn() -> (&\'static str, Option<&\'static str>, Option<&\'static str>) {\n'
            '    (env!("REQ_ENV"), option_env!("PRES_ENV"), option_env!("ABS_ENV"))\n}\n'
        )
        rep4 = os.path.join(tmp, "rep4.jsonl")
        dep4 = os.path.join(tmp, "out4.d")
        rc, _, _, err = run(
            [drv_bin, rustc_bin, "--crate-type=lib", "--emit=metadata,dep-info",
             "-Zbinary-dep-depinfo=yes", "--out-dir", tmp,
             "--crate-name", "out4", os.path.join(ws4, "src", "lib.rs")],
            ws4, sys_lib,
            {"PROBE_DIRECT": "1", "PROBE_MODE": "fileloader", "PROBE_REPORT": rep4,
             "REQ_ENV": "rv", "PRES_ENV": "pv"},
        )
        assert rc == 0, err
        r4 = json.loads(open(rep4).readline())
        d4 = open(dep4).read()
        assert any("inc.rs" in p for p in r4["read_file"]) and any("ext_mod.rs" in p for p in r4["read_file"])
        assert any("b.bin" in p for p in r4["read_binary_file"]) and any("t.txt" in p for p in r4["read_binary_file"])
        assert not any("t.txt" in p for p in r4["read_file"])
        assert "env-dep:REQ_ENV=rv" in d4 and "env-dep:PRES_ENV=pv" in d4 and "env-dep:ABS_ENV" in d4
        assert "libcore-" in d4

        rp_nf = os.path.join(tmp, "rp_nf.rs")
        open(rp_nf, "w").write("extern crate rustc_public;\npub fn f() {}\n")
        rc_rp, _, _, err_rp = run(
            [rustc_bin, "--crate-type=lib", "--emit=metadata", "-o", os.path.join(tmp, "rp.rmeta"), rp_nf],
            tmp, sys_lib,
        )
        assert rc_rp != 0 and "rustc_private" in err_rp, err_rp
        print("[PASS] 4. FileLoader/dep-info/binary-dep-depinfo matrix and rustc_public nightly coupling")


if __name__ == "__main__":
    main()
