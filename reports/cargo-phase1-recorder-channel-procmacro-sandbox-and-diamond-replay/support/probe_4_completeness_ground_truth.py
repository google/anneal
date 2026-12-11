#!/usr/bin/env python3
"""Probe 4: rustc 1.102-nightly completeness ground truth.

Empirically verifies via rustc_private on rustc 1.102-nightly (739adecd4) + real google/zerocopy:
  1. Exact 3-way partition of tcx.mir_keys(()):
       (a) DefKind::Ctor(..) -> optimized_mir (bypasses mir_drops_elaborated_and_const_checked)
       (b) tcx.is_trivial_const(def_id) -> trivial_const / mir_for_ctfe
       (c) Remaining non-trivial keys -> process-global Mutex pre-steal mir_drops_elaborated_and_const_checked
     Verifies exact disjoint sum == 100% of tcx.mir_keys(()) on synthetic fixture + zerocopy
     (--no-default-features, --features derive, --all-features).
  2. Exhaustive ty::InstanceKind (5 variants) and ty::ShimKind (13 variants) audit,
     plus live ICE verification of tcx.instance_mir on InstanceKind::{Virtual, Intrinsic}.
  3. Positive link_section allowlist (blocking .init_array, .preinit_array, .fini_array, .ctors,
     .dtors, __mod_init_func, .CRT$XC*, .CRT$XI*, .CRT$XL*, etc.) + global_asm!,
     #[global_allocator], #[panic_handler], #[used], #[export_name], #[no_mangle], thread_local!,
     #[unsafe(naked)], and MIR InlineAsm audit on synthetic fixtures AND real google/zerocopy.
"""

import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

PROBE4_DRIVER_RS = r'''
#![feature(rustc_private)]

extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::sync::{Mutex, OnceLock};

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::ItemKind;
use rustc_interface::interface;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::{Body, StatementKind, TerminatorKind};
use rustc_middle::ty::{InstanceKind, TyCtxt};
use rustc_middle::util::Providers;

static ORIG_MIR_DROPS: OnceLock<
    for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx rustc_data_structures::steal::Steal<Body<'tcx>>,
> = OnceLock::new();

// Process-global mutex-guarded pre-steal capture map (safe under parallel rustc query workers)
static PRESTOLEN: OnceLock<Mutex<HashMap<LocalDefId, (usize, usize)>>> = OnceLock::new();

fn hook_mir_drops<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
) -> &'tcx rustc_data_structures::steal::Steal<Body<'tcx>> {
    let orig = ORIG_MIR_DROPS.get().expect("orig provider");
    let stolen = orig(tcx, def_id);
    {
        let body = stolen.borrow();
        let pm = body
            .basic_blocks
            .iter()
            .flat_map(|bb| bb.statements.iter())
            .filter(|s| matches!(s.kind, StatementKind::PlaceMention(_)))
            .count();
        let inline_asm = body
            .basic_blocks
            .iter()
            .filter(|bb| matches!(bb.terminator().kind, TerminatorKind::InlineAsm { .. }))
            .count();
        let map = PRESTOLEN.get_or_init(|| Mutex::new(HashMap::new()));
        map.lock().unwrap().insert(def_id, (pm, inline_asm));
    }
    stolen
}

struct CompletenessCallbacks {
    out_path: Option<String>,
    target_crate: Option<String>,
    trigger_ice_kind: Option<String>,
}

impl Callbacks for CompletenessCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        config.opts.unstable_opts.mir_preserve_ub = true;
        config.override_queries = Some(|_sess, providers: &mut Providers| {
            let _ = ORIG_MIR_DROPS.set(providers.queries.mir_drops_elaborated_and_const_checked);
            providers.queries.mir_drops_elaborated_and_const_checked = hook_mir_drops;
        });
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let cname = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).to_string();
        if let Some(ref want) = self.target_crate {
            if &cname != want {
                return Compilation::Continue;
            }
        }

        // Optional ICE test on InstanceKind::Virtual or InstanceKind::Intrinsic
        if let Some(ref ice_kind) = self.trigger_ice_kind {
            if ice_kind == "virtual" {
                // Find any trait method DefId and call instance_mir(InstanceKind::Virtual(did, 0))
                for item_id in tcx.hir_free_items() {
                    let item = tcx.hir_item(item_id);
                    if let ItemKind::Trait { items, .. } = item.kind {
                        if let Some(first) = items.first() {
                            let did = first.owner_id.def_id.to_def_id();
                            let _ = tcx.instance_mir(InstanceKind::Virtual(did, 0));
                        }
                    }
                }
            } else if ice_kind == "intrinsic" {
                let any_did: DefId = tcx.mir_keys(()).iter().next().unwrap().to_def_id();
                let _ = tcx.instance_mir(InstanceKind::Intrinsic(any_did));
            } else if ice_kind == "llvm_intrinsic" {
                let any_did: DefId = tcx.mir_keys(()).iter().next().unwrap().to_def_id();
                let _ = tcx.instance_mir(InstanceKind::LlvmIntrinsic(any_did));
            }
            return Compilation::Stop;
        }

        // 1. Snapshot what the compiler's own analysis ALREADY drove through mir_drops_elaborated_and_const_checked
        let pre_captured_before_sweep: HashSet<LocalDefId> = PRESTOLEN
            .get_or_init(|| Mutex::new(HashMap::new()))
            .lock()
            .unwrap()
            .keys()
            .copied()
            .collect();

        // 2. Three-way partition of tcx.mir_keys(())
        let mir_keys = tcx.mir_keys(());
        let mut ctor_keys = Vec::new();
        let mut trivial_const_keys = Vec::new();
        let mut nontrivial_keys = Vec::new();
        let mut ctor_in_prestolen_before = 0usize;
        let mut trivial_in_prestolen_before = 0usize;
        let mut nontrivial_in_prestolen_before = 0usize;

        for &ldid in mir_keys.iter() {
            let dk = tcx.def_kind(ldid);
            let is_ctor = matches!(dk, DefKind::Ctor(..));
            let is_triv = tcx.is_trivial_const(ldid);
            if is_ctor {
                ctor_keys.push(ldid);
                if pre_captured_before_sweep.contains(&ldid) {
                    ctor_in_prestolen_before += 1;
                }
            } else if is_triv {
                trivial_const_keys.push(ldid);
                if pre_captured_before_sweep.contains(&ldid) {
                    trivial_in_prestolen_before += 1;
                }
            } else {
                nontrivial_keys.push(ldid);
                if pre_captured_before_sweep.contains(&ldid) {
                    nontrivial_in_prestolen_before += 1;
                }
            }
        }

        // Now verify each partition's canonical MIR accessor:
        // (a) Ctor -> optimized_mir
        let mut ctor_opt_ok = 0usize;
        for &ldid in &ctor_keys {
            let _b = tcx.optimized_mir(ldid);
            ctor_opt_ok += 1;
        }
        // Verify Ctor still did NOT invoke mir_drops_elaborated_and_const_checked!
        let ctor_in_prestolen_after: usize = {
            let map = PRESTOLEN.get().unwrap().lock().unwrap();
            ctor_keys.iter().filter(|k| map.contains_key(k)).count()
        };

        // (b) Trivial const -> mir_for_ctfe vs trivial_const
        let mut trivial_query_some = 0usize;
        let mut trivial_ctfe_ok = 0usize;
        for &ldid in &trivial_const_keys {
            if tcx.trivial_const(ldid).is_some() {
                trivial_query_some += 1;
            }
            // Also test mir_for_ctfe on trivial consts (note debug_assert in compiler source;
            // in release rustc it still succeeds by building MIR if queried!)
            let _b = tcx.mir_for_ctfe(ldid);
            trivial_ctfe_ok += 1;
        }

        // (c) Non-trivial -> ensure mir_drops_elaborated_and_const_checked ran & captured in global Mutex
        let mut nontrivial_captured_ok = 0usize;
        let mut nontrivial_pm_total = 0usize;
        let mut mir_inline_asm_total = 0usize;
        for &ldid in &nontrivial_keys {
            // If not already in PRESTOLEN, trigger mir_drops_elaborated_and_const_checked
            let already = PRESTOLEN.get().unwrap().lock().unwrap().contains_key(&ldid);
            if !already {
                let _ = tcx.mir_drops_elaborated_and_const_checked(ldid);
            }
            if let Some(&(pm, iasm)) = PRESTOLEN.get().unwrap().lock().unwrap().get(&ldid) {
                nontrivial_captured_ok += 1;
                nontrivial_pm_total += pm;
                mir_inline_asm_total += iasm;
            }
        }

        // 3. Positive link_section allowlist + executable/symbol/runtime-hook audit
        let mut link_sections: Vec<(String, String)> = Vec::new();
        let mut global_asm_items: Vec<String> = Vec::new();
        let mut global_allocators: Vec<String> = Vec::new();
        let mut panic_handlers: Vec<String> = Vec::new();
        let mut used_items: Vec<(String, String)> = Vec::new();
        let mut export_name_items: Vec<(String, String)> = Vec::new();
        let mut no_mangle_items: Vec<String> = Vec::new();
        let mut thread_local_items: Vec<String> = Vec::new();
        let mut naked_items: Vec<String> = Vec::new();
        let mut foreign_items_list: Vec<String> = Vec::new();

        // Check free items for GlobalAsm
        for item_id in tcx.hir_free_items() {
            let item = tcx.hir_item(item_id);
            if matches!(item.kind, ItemKind::GlobalAsm { .. }) {
                global_asm_items.push(tcx.def_path_str(item_id.owner_id.def_id));
            }
        }
        // Check foreign items
        for fitem in tcx.hir_crate_items(()).foreign_items() {
            foreign_items_list.push(tcx.def_path_str(fitem.owner_id.def_id));
        }

        // Walk ALL local def_ids in the crate to catch statics, fns, assoc items, nested items (e.g. inside thread_local! macro!)
        for ldid in tcx.hir_crate_items(()).definitions() {
            let dk = tcx.def_kind(ldid);
            let did = ldid.to_def_id();
            let path = tcx.def_path_str(did);

            if tcx.lang_items().panic_impl() == Some(did) {
                panic_handlers.push(path.clone());
            }

            // codegen_fn_attrs applies to Fn, AssocFn, Static, ForeignFn, ForeignStatic, Closure, etc.
            let has_cg_attrs = matches!(
                dk,
                DefKind::Fn
                    | DefKind::AssocFn
                    | DefKind::Static { .. }
                    | DefKind::Closure
                    | DefKind::Ctor(..)
            );
            if has_cg_attrs {
                let attrs = tcx.codegen_fn_attrs(did);
                if let Some(sec) = attrs.link_section {
                    link_sections.push((path.clone(), sec.as_str().to_string()));
                }
                if attrs.flags.contains(CodegenFnAttrFlags::ALLOCATOR) {
                    global_allocators.push(path.clone());
                }
                if attrs.flags.contains(CodegenFnAttrFlags::USED_COMPILER) {
                    used_items.push((path.clone(), "compiler".to_string()));
                }
                if attrs.flags.contains(CodegenFnAttrFlags::USED_LINKER) {
                    used_items.push((path.clone(), "linker".to_string()));
                }
                let is_no_mangle = tcx
                    .hir_attrs(tcx.local_def_id_to_hir_id(ldid))
                    .iter()
                    .any(|a| format!("{a:?}").contains("NoMangle"));
                if is_no_mangle {
                    no_mangle_items.push(path.clone());
                } else if let Some(sym) = attrs.symbol_name {
                    export_name_items.push((path.clone(), sym.as_str().to_string()));
                }
                if attrs.flags.contains(CodegenFnAttrFlags::THREAD_LOCAL) {
                    thread_local_items.push(path.clone());
                }
                if attrs.flags.contains(CodegenFnAttrFlags::NAKED) {
                    naked_items.push(path.clone());
                }
            }
            for attr in tcx.hir_attrs(tcx.local_def_id_to_hir_id(ldid)) {
                let s = format!("{attr:?}");
                if s.contains("GlobalAllocator") && !global_allocators.contains(&path) {
                    global_allocators.push(path.clone());
                }
                if s.contains("ThreadLocal") && !thread_local_items.contains(&path) {
                    thread_local_items.push(path.clone());
                }
            }
        }

        // Check if any static has type LocalKey<...>
        let mut std_local_key_statics: Vec<String> = Vec::new();
        for ldid in tcx.hir_crate_items(()).definitions() {
            if matches!(tcx.def_kind(ldid), DefKind::Static { .. }) {
                let ty_str = format!("{:?}", tcx.type_of(ldid).instantiate_identity());
                if ty_str.contains("LocalKey") {
                    std_local_key_statics.push(tcx.def_path_str(ldid));
                }
            }
        }

        // Positive link_section allowlist (empty by default for pure Rust crates)
        let allowed_sections: BTreeSet<&str> = BTreeSet::new();
        let blocked_link_sections: Vec<(String, String)> = link_sections
            .iter()
            .filter(|(_, sec)| !allowed_sections.contains(sec.as_str()))
            .cloned()
            .collect();

        let json = format!(
            concat!(
                "{{\n",
                "  \"crate_name\": \"{cname}\",\n",
                "  \"mir_keys_total\": {total},\n",
                "  \"partition\": {{\n",
                "    \"ctor_count\": {ctor_n},\n",
                "    \"ctor_opt_mir_ok\": {ctor_ok},\n",
                "    \"ctor_in_prestolen_before_sweep\": {ctor_pre},\n",
                "    \"ctor_in_prestolen_after_opt_mir\": {ctor_post},\n",
                "    \"trivial_const_count\": {triv_n},\n",
                "    \"trivial_const_query_some\": {triv_some},\n",
                "    \"trivial_const_ctfe_ok\": {triv_ok},\n",
                "    \"trivial_in_prestolen_before_sweep\": {triv_pre},\n",
                "    \"nontrivial_count\": {nt_n},\n",
                "    \"nontrivial_in_prestolen_before_sweep\": {nt_pre},\n",
                "    \"nontrivial_captured_ok\": {nt_ok},\n",
                "    \"partition_sum_equals_total\": {sum_eq},\n",
                "    \"nontrivial_place_mentions\": {pm_tot},\n",
                "    \"mir_inline_asm_terminators\": {iasm}\n",
                "  }},\n",
                "  \"audit\": {{\n",
                "    \"link_sections\": {link_secs},\n",
                "    \"blocked_by_positive_allowlist\": {blocked_secs},\n",
                "    \"global_asm_items\": {gasm},\n",
                "    \"global_allocators\": {galloc},\n",
                "    \"panic_handlers\": {phand},\n",
                "    \"used_items\": {used},\n",
                "    \"export_name_items\": {exp},\n",
                "    \"no_mangle_items\": {nomang},\n",
                "    \"thread_local_attr_items\": {tloc},\n",
                "    \"std_local_key_statics\": {lkey},\n",
                "    \"naked_items\": {naked},\n",
                "    \"foreign_items\": {foreign}\n",
                "  }}\n",
                "}}\n"
            ),
            cname = esc(&cname),
            total = mir_keys.len(),
            ctor_n = ctor_keys.len(),
            ctor_ok = ctor_opt_ok,
            ctor_pre = ctor_in_prestolen_before,
            ctor_post = ctor_in_prestolen_after,
            triv_n = trivial_const_keys.len(),
            triv_some = trivial_query_some,
            triv_ok = trivial_ctfe_ok,
            triv_pre = trivial_in_prestolen_before,
            nt_n = nontrivial_keys.len(),
            nt_pre = nontrivial_in_prestolen_before,
            nt_ok = nontrivial_captured_ok,
            sum_eq = (ctor_keys.len() + trivial_const_keys.len() + nontrivial_keys.len() == mir_keys.len()),
            pm_tot = nontrivial_pm_total,
            iasm = mir_inline_asm_total,
            link_secs = fmt_pairs(&link_sections),
            blocked_secs = fmt_pairs(&blocked_link_sections),
            gasm = fmt_strs(&global_asm_items),
            galloc = fmt_strs(&global_allocators),
            phand = fmt_strs(&panic_handlers),
            used = fmt_pairs(&used_items),
            exp = fmt_pairs(&export_name_items),
            nomang = fmt_strs(&no_mangle_items),
            tloc = fmt_strs(&thread_local_items),
            lkey = fmt_strs(&std_local_key_statics),
            naked = fmt_strs(&naked_items),
            foreign = fmt_strs(&foreign_items_list),
        );

        if let Some(ref p) = self.out_path {
            let _ = fs::write(p, json);
        } else {
            println!("{json}");
        }
        Compilation::Stop
    }
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n")
}

fn fmt_strs(v: &[String]) -> String {
    format!(
        "[{}]",
        v.iter().map(|s| format!("\"{}\"", esc(s))).collect::<Vec<_>>().join(", ")
    )
}

fn fmt_pairs(v: &[(String, String)]) -> String {
    format!(
        "[{}]",
        v.iter()
            .map(|(a, b)| format!("[\"{}\", \"{}\"]", esc(a), esc(b)))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn main() {
    let args: Vec<String> = env::args().collect();
    // Support running both directly and as RUSTC_WRAPPER (where argv[1] is rustc path)
    let compiler_args: Vec<String> = if args.len() >= 2 && args[1].ends_with("rustc") {
        let mut v = vec![args[0].clone()];
        v.extend_from_slice(&args[2..]);
        v
    } else {
        args
    };

    // Pass through probe calls (-vV, --print=...) directly without our callbacks
    if compiler_args.iter().any(|a| a == "-vV" || a.starts_with("--print")) {
        let rustc = env::var("REAL_RUSTC").unwrap_or_else(|_| "rustc".to_string());
        let status = std::process::Command::new(&rustc)
            .args(&compiler_args[1..])
            .status()
            .expect("exec real rustc");
        std::process::exit(status.code().unwrap_or(1));
    }

    let out_path = env::var("PROBE4_OUT").ok();
    let target_crate = env::var("PROBE4_TARGET_CRATE").ok();
    let trigger_ice_kind = env::var("PROBE4_TRIGGER_ICE").ok();

    let mut cb = CompletenessCallbacks {
        out_path,
        target_crate,
        trigger_ice_kind,
    };
    rustc_driver::compiler_entrypoint(&compiler_args, &mut cb);
}
'''


def get_driver_ld_path(toolchain: Path) -> str:
    lib_dir = toolchain / "lib"
    rustlib_dir = toolchain / "lib" / "rustlib" / "x86_64-unknown-linux-gnu" / "lib"
    existing = os.environ.get("LD_LIBRARY_PATH", "")
    parts = [str(lib_dir), str(rustlib_dir)]
    if existing:
        parts.append(existing)
    return ":".join(parts)


def parse_rustc_src_shims(toolchain: Path) -> dict:
    src = toolchain / "lib/rustlib/rustc-src/rust/compiler/rustc_middle/src/ty/instance.rs"
    text = src.read_text()

    def extract_enum_variants(enum_name: str) -> list[str]:
        m = re.search(rf"pub enum {enum_name}[^{{]*\{{(.*?)\n\}}", text, re.DOTALL)
        assert m, f"Could not find enum {enum_name}"
        body = m.group(1)
        variants = []
        depth = 0
        for line in body.splitlines():
            s = line.strip()
            if not s or s.startswith("//") or s.startswith("#"):
                continue
            if depth == 0:
                vm = re.match(r"^([A-Z][A-Za-z0-9_]*)", s)
                if vm:
                    variants.append(vm.group(1))
            depth += s.count("{") - s.count("}")
        return variants

    ik = extract_enum_variants("InstanceKind")
    sk = extract_enum_variants("ShimKind")
    return {
        "source_relpath": "compiler/rustc_middle/src/ty/instance.rs",
        "instance_kind_count": len(ik),
        "instance_kind_variants": ik,
        "shim_kind_count": len(sk),
        "shim_kind_variants": sk,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--toolchain",
        default=os.path.expanduser(
            "~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu"
        ),
    )
    parser.add_argument("--zerocopy-dir", default="/tmp/zerocopy")
    parser.add_argument("--json-out", default="/tmp/probe4_results.json")
    args = parser.parse_args()

    toolchain = Path(args.toolchain).resolve()
    rustc = toolchain / "bin" / "rustc"
    cargo = toolchain / "bin" / "cargo"
    ld_path = get_driver_ld_path(toolchain)

    results = {
        "rustc_version": subprocess.check_output([str(rustc), "--version"], text=True).strip(),
        "rustc_src_instance_and_shim_kinds": parse_rustc_src_shims(toolchain),
    }

    with tempfile.TemporaryDirectory(prefix="probe4_comp_") as td:
        td_path = Path(td)
        driver_src = td_path / "probe4_driver.rs"
        driver_bin = td_path / "probe4_driver"
        driver_src.write_text(PROBE4_DRIVER_RS)
        subprocess.run(
            [
                str(rustc), "--edition=2021", "-O",
                "-L", f"dependency={toolchain / 'lib' / 'rustlib' / 'x86_64-unknown-linux-gnu' / 'lib'}",
                str(driver_src), "-o", str(driver_bin),
            ],
            check=True,
        )

        # ------------------------------------------------------------------
        # Part 1: Synthetic audit fixture (all link_sections + runtime hooks)
        # ------------------------------------------------------------------
        audit_src = td_path / "audit_torture.rs"
        audit_src.write_text(
            r'''
#![feature(thread_local)]
use std::alloc::{GlobalAlloc, Layout, System};

struct MyAlloc;
unsafe impl GlobalAlloc for MyAlloc {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } }
}

#[global_allocator]
static ALLOC: MyAlloc = MyAlloc;

core::arch::global_asm!(".globl anneal_probe_asm_sym\nanneal_probe_asm_sym:\n ret");

pub struct TupleCtor(pub u32);
pub enum EnumCtor { A(u32), B }
pub const TRIV_CONST: u32 = 123;
pub const NONTRIV_CONST: u32 = { let mut s = 0; let mut i = 0; while i < 5 { s += i; i += 1; } s };

extern "C" fn hook_fn() {}

#[unsafe(link_section = ".init_array")]
#[used]
static S_INIT: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".preinit_array")]
#[used]
static S_PREINIT: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".fini_array")]
#[used]
static S_FINI: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".ctors")]
#[used]
static S_CTORS: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".dtors")]
#[used]
static S_DTORS: extern "C" fn() = hook_fn;

#[unsafe(link_section = "__mod_init_func")]
#[used]
static S_MOD_INIT: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".CRT$XCU")]
#[used]
static S_CRTXCU: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".CRT$XIU")]
#[used]
static S_CRTXIU: extern "C" fn() = hook_fn;

#[unsafe(link_section = ".CRT$XLB")]
#[used]
static S_CRTXLB: extern "C" fn() = hook_fn;

#[unsafe(export_name = "custom_exported_symbol")]
pub extern "C" fn exported_fn() -> u32 { 1 }

#[unsafe(no_mangle)]
pub extern "C" fn no_mangle_fn() -> u32 { 2 }

#[thread_local]
static RAW_TLS: u64 = 7;

std::thread_local! {
    static STD_TLS: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

#[unsafe(naked)]
pub unsafe extern "C" fn naked_stub() {
    core::arch::naked_asm!("ret");
}

pub trait DynTrait {
    fn dyn_call(&self) -> u32;
}

pub fn trigger_ctor() -> (TupleCtor, EnumCtor) {
    let f: fn(u32) -> TupleCtor = TupleCtor;
    let g: fn(u32) -> EnumCtor = EnumCtor::A;
    (f(TRIV_CONST), g(NONTRIV_CONST))
}

fn main() {
    let _ = (trigger_ctor(), unsafe { RAW_TLS }, STD_TLS.with(|c| c.get()));
}
'''
        )

        audit_out = td_path / "audit_out.json"
        env = os.environ.copy()
        env["LD_LIBRARY_PATH"] = ld_path
        env["REAL_RUSTC"] = str(rustc)
        env["PROBE4_OUT"] = str(audit_out)
        p = subprocess.run(
            [str(driver_bin), "--edition=2024", "--crate-name", "audit_torture", "--crate-type=bin", str(audit_src)],
            env=env, capture_output=True, text=True,
        )
        assert p.returncode == 0, f"audit_torture failed: {p.stderr}"
        results["synthetic_audit_fixture"] = json.loads(audit_out.read_text())

        # Separate #![no_std] crate to test #[panic_handler] detection
        nostd_src = td_path / "nostd_panic.rs"
        nostd_src.write_text(
            r'''
#![no_std]
#![crate_type = "lib"]
#[panic_handler]
fn my_panic(_info: &core::panic::PanicInfo) -> ! { loop {} }
'''
        )
        nostd_out = td_path / "nostd_out.json"
        env_ns = env.copy()
        env_ns["PROBE4_OUT"] = str(nostd_out)
        p_ns = subprocess.run(
            [str(driver_bin), "--edition=2021", "--crate-name", "nostd_panic", "--crate-type=rlib", str(nostd_src)],
            env=env_ns, capture_output=True, text=True,
        )
        assert p_ns.returncode == 0, f"nostd_panic failed: {p_ns.stderr}"
        results["nostd_panic_handler_fixture"] = json.loads(nostd_out.read_text())

        # ------------------------------------------------------------------
        # Part 2: Live ICE verification on InstanceKind::{Virtual, Intrinsic, LlvmIntrinsic}
        # ------------------------------------------------------------------
        ice_results = {}
        for kind in ["virtual", "intrinsic", "llvm_intrinsic"]:
            env_ice = env.copy()
            env_ice.pop("PROBE4_OUT", None)
            env_ice["PROBE4_TRIGGER_ICE"] = kind
            p_ice = subprocess.run(
                [str(driver_bin), "--edition=2024", "--crate-name", "audit_torture", "--crate-type=bin", str(audit_src)],
                env=env_ice, capture_output=True, text=True,
            )
            # Extract the exact panic message line
            panic_line = next(
                (l for l in p_ice.stderr.splitlines() if "no instance MIR" in l or "panicked" in l or "internal compiler error" in l),
                p_ice.stderr[:300],
            )
            ice_results[kind] = {
                "rc": p_ice.returncode,
                "iced": p_ice.returncode != 0 and ("internal compiler error" in p_ice.stderr or "panicked" in p_ice.stderr),
                "message": panic_line,
            }
        results["instance_mir_ice_verification"] = ice_results

        # ------------------------------------------------------------------
        # Part 3: Real google/zerocopy across 3 feature configurations
        # ------------------------------------------------------------------
        zc_root = Path(args.zerocopy_dir)
        zc_crate_dir = zc_root / "zerocopy" if (zc_root / "zerocopy" / "Cargo.toml").exists() else zc_root
        extra_cfg = []
        if (zc_root / "vendor").is_dir():
            extra_cfg = [
                "--config", 'source.crates-io.replace-with="vendored-sources"',
                "--config", f'source.vendored-sources.directory="{zc_root / "vendor"}"',
            ]

        zc_results = {}
        for label, fargs in [
            ("no_default_features", ["--no-default-features"]),
            ("derive", ["--features", "derive"]),
            ("all_features", ["--all-features"]),
        ]:
            tdir = td_path / f"zc_t_{label}"
            tdir.mkdir()
            out_json = td_path / f"zc_out_{label}.json"

            # First build dependencies with stock cargo so zerocopy_derive etc. exist cleanly,
            # then run driver specifically on `zerocopy` via RUSTC_WRAPPER or cargo rustc!
            # Actually: running `cargo check` with RUSTC_WRAPPER = driver_bin and PROBE4_TARGET_CRATE=zerocopy
            # lets dependencies compile normally (Compilation::Continue) and captures zerocopy cleanly!
            zc_env = os.environ.copy()
            zc_env["LD_LIBRARY_PATH"] = ld_path
            zc_env["CARGO_TARGET_DIR"] = str(tdir)
            zc_env["RUSTC"] = str(rustc)
            zc_env["REAL_RUSTC"] = str(rustc)
            zc_env["RUSTC_WRAPPER"] = str(driver_bin)
            zc_env["PROBE4_TARGET_CRATE"] = "zerocopy"
            zc_env["PROBE4_OUT"] = str(out_json)

            p_zc = subprocess.run(
                [str(cargo), "check", "--offline", "--manifest-path", str(zc_crate_dir / "Cargo.toml")]
                + extra_cfg + fargs,
                cwd=str(zc_root), env=zc_env, capture_output=True, text=True,
            )
            assert out_json.exists(), f"zerocopy {label} did not emit json (rc={p_zc.returncode}): {p_zc.stderr[:500]}"
            zc_results[label] = json.loads(out_json.read_text())

        results["zerocopy_completeness"] = zc_results

    Path(args.json_out).write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
