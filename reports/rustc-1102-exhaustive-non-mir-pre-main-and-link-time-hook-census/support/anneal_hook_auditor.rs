#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_structures;

use rustc_ast::attr::AttributeExt;
use rustc_driver::Compilation;
use rustc_hir::def::DefKind;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{InstanceKind, ShimKind, TyCtxt};
use rustc_span::def_id::LOCAL_CRATE;
use std::collections::BTreeMap;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::PathBuf;

struct HookAuditCallbacks {
    report_path: Option<PathBuf>,
    enforce: bool,
    allow_test_harness: bool,
}

fn shim_kind_name(sk: &ShimKind<'_>) -> &'static str {
    match sk {
        ShimKind::VTable(_) => "Shim::VTable",
        ShimKind::Reify(_, _) => "Shim::Reify",
        ShimKind::FnPtr(_, _) => "Shim::FnPtr",
        ShimKind::ClosureOnce { .. } => "Shim::ClosureOnce",
        ShimKind::ConstructCoroutineInClosure { .. } => "Shim::ConstructCoroutineInClosure",
        ShimKind::ThreadLocal(_) => "Shim::ThreadLocal",
        ShimKind::FutureDropPoll(_, _, _) => "Shim::FutureDropPoll",
        ShimKind::DropGlue(_, _) => "Shim::DropGlue",
        ShimKind::Clone(_, _) => "Shim::Clone",
        ShimKind::FnPtrAsPtr(_, _) => "Shim::FnPtrAsPtr",
        ShimKind::FnPtrFromPtr(_, _) => "Shim::FnPtrFromPtr",
        ShimKind::AsyncDropGlueCtor(_, _) => "Shim::AsyncDropGlueCtor",
        ShimKind::AsyncDropGlue(_, _) => "Shim::AsyncDropGlue",
    }
}

fn instance_kind_name(ik: &InstanceKind<'_>) -> &'static str {
    match ik {
        InstanceKind::Item(_) => "Item",
        InstanceKind::Intrinsic(_) => "Intrinsic",
        InstanceKind::LlvmIntrinsic(_) => "LlvmIntrinsic",
        InstanceKind::Virtual(_, _) => "Virtual",
        InstanceKind::Shim(sk) => shim_kind_name(sk),
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl rustc_driver::Callbacks for HookAuditCallbacks {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        let is_test = tcx.sess.opts.test;
        let is_proc_macro = tcx
            .crate_types()
            .iter()
            .any(|ct| matches!(ct, rustc_structures::CrateType::ProcMacro));

        let mut violations: Vec<String> = Vec::new();
        let mut observations: Vec<String> = Vec::new();

        // 1. Crate-level attributes check
        for attr in tcx.hir_attrs(rustc_hir::CRATE_HIR_ID) {
            if let Some(name) = attr.name() {
                let s = name.as_str();
                match s {
                    "no_builtins"
                    | "no_main"
                    | "panic_runtime"
                    | "compiler_builtins"
                    | "needs_allocator"
                    | "needs_panic_runtime"
                    | "default_lib_allocator"
                    | "test_runner"
                    | "reexport_test_harness_main" => {
                        violations.push(format!("crate_attr:{s}"));
                    }
                    _ => {}
                }
            }
        }

        // 2. Allocator kind check (#[global_allocator])
        if let Some(alloc_kind) = tcx.allocator_kind(()) {
            if matches!(alloc_kind, rustc_ast::expand::allocator::AllocatorKind::Global) {
                violations.push("global_allocator:Global".to_string());
            }
        }

        // 3. Native libraries check (ALL #[link(...)] attributes -> NativeLibKind)
        for lib in tcx.native_libraries(LOCAL_CRATE) {
            violations.push(format!(
                "native_lib:name={}:kind={:?}:verbatim={:?}",
                lib.name, lib.kind, lib.verbatim
            ));
        }

        // 4. Local lang items & #[panic_handler] & #[alloc_error_handler]
        let lang_items = tcx.lang_items();
        for (lang_item, def_id) in lang_items.iter() {
            if def_id.is_local() {
                violations.push(format!(
                    "local_lang_item:{:?}:{}",
                    lang_item,
                    tcx.def_path_str(def_id)
                ));
            }
        }

        // 5. Inspect all local HIR owners for CodegenFnAttrs, GlobalAsm, ForeignMod, ABI
        let mir_keys_set: std::collections::HashSet<_> =
            tcx.mir_keys(()).iter().copied().collect();

        for local_def_id in tcx.hir_crate_items(()).definitions() {
            let def_id = local_def_id.to_def_id();
            let dk = tcx.def_kind(local_def_id);
            let path = tcx.def_path_str(def_id);

            if matches!(dk, DefKind::GlobalAsm) {
                violations.push(format!("global_asm:{path}"));
                continue;
            }

            // Check CodegenFnAttrs on functions, methods, statics, foreign items
            if matches!(
                dk,
                DefKind::Fn | DefKind::AssocFn | DefKind::Static { .. }
            ) {
                let cfa = tcx.codegen_fn_attrs(def_id);

                let is_foreign = cfa.flags.contains(CodegenFnAttrFlags::FOREIGN_ITEM);

                if let Some(sec) = cfa.link_section {
                    violations.push(format!("link_section:{path}:{}", sec.as_str()));
                }
                if let Some(sym) = cfa.symbol_name {
                    let s = sym.as_str();
                    if is_foreign {
                        observations.push(format!("foreign_import:{path}:{s}"));
                    } else {
                        let ok_pm = is_proc_macro && s.starts_with("__rustc_proc_macro_decls_");
                        if !ok_pm {
                            violations.push(format!("export_or_no_mangle:{path}:{s}"));
                        }
                    }
                }
                if let Some(lk) = cfa.linkage {
                    violations.push(format!("linkage:{path}:{lk:?}"));
                }
                if let Some(ilk) = cfa.import_linkage {
                    violations.push(format!("import_linkage:{path}:{ilk:?}"));
                }
                if let Some(ord) = cfa.link_ordinal {
                    violations.push(format!("link_ordinal:{path}:{ord}"));
                }
                if !cfa.target_features.is_empty() {
                    let feats: Vec<_> = cfa
                        .target_features
                        .iter()
                        .map(|f| f.name.as_str())
                        .collect();
                    observations.push(format!("target_feature:{path}:{}", feats.join(",")));
                }
                if let Some(iset) = cfa.instruction_set {
                    violations.push(format!("instruction_set:{path}:{iset:?}"));
                }
                if let Some(pfe) = cfa.patchable_function_entry {
                    violations.push(format!("patchable_function_entry:{path}:{pfe:?}"));
                }
                if let Some(inst) = cfa.instrument_fn {
                    violations.push(format!("instrument_fn:{path}:{inst:?}"));
                }
                if cfa.objc_class.is_some() || cfa.objc_selector.is_some() {
                    violations.push(format!("objc_attr:{path}"));
                }

                // Positive flag allowlist: ONLY COLD, TRACK_CALLER, FOREIGN_ITEM (checked separately)
                let forbidden_flags = cfa.flags
                    & !(CodegenFnAttrFlags::COLD
                        | CodegenFnAttrFlags::TRACK_CALLER
                        | CodegenFnAttrFlags::FOREIGN_ITEM);
                if !forbidden_flags.is_empty() {
                    // Allow compiler-synthesized #[rustc_proc_macro_decls] static (`_::_DECLS`) in proc-macro crates
                    let is_pm_decls = is_proc_macro
                        && (path.contains("__rustc_proc_macro_decls") || path.ends_with("::_DECLS"))
                        && forbidden_flags == CodegenFnAttrFlags::USED_LINKER;
                    if !is_pm_decls {
                        violations.push(format!("codegen_flags:{path}:{forbidden_flags:?}"));
                    }
                }
                if cfa.flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
                    observations.push(format!("track_caller:{path}"));
                }
                if cfa.flags.contains(CodegenFnAttrFlags::COLD) {
                    observations.push(format!("cold:{path}"));
                }
            }

            // Check extern "C-unwind" ABI on local fns
            if matches!(dk, DefKind::Fn | DefKind::AssocFn) {
                let sig = tcx.fn_sig(def_id).skip_binder();
                let abi = sig.abi();
                let abi_s = format!("{abi:?}");
                if abi_s.contains("Unwind") {
                    observations.push(format!("unwind_abi:{path}:{abi_s}"));
                }
            }

            // Check MIR bodies in mir_keys for InlineAsm (covers both asm! and naked_asm!)
            if mir_keys_set.contains(&local_def_id)
                && matches!(
                    dk,
                    DefKind::Fn
                        | DefKind::AssocFn
                        | DefKind::Closure
                        | DefKind::SyntheticCoroutineBody
                )
            {
                let body = tcx.optimized_mir(def_id);
                for bb in body.basic_blocks.iter() {
                    if let Some(term) = &bb.terminator {
                        if matches!(term.kind, TerminatorKind::InlineAsm { .. }) {
                            violations.push(format!("inline_asm:{path}"));
                            break;
                        }
                    }
                }
            }
        }

        // 6. MonoItem & InstanceKind census (collect_and_partition_mono_items)
        let mut mono_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut non_mir_local_items: Vec<String> = Vec::new();
        let mut static_count = 0usize;
        let mut global_asm_mono = 0usize;

        // Only collect mono items when crate will produce codegen (skip check-only/rlib if needed?
        // Actually collect_and_partition_mono_items works on ALL crate types!)
        let partitions = tcx.collect_and_partition_mono_items(());
        for cgu in partitions.codegen_units.iter() {
            for (mono_item, _) in cgu.items() {
                match mono_item {
                    MonoItem::GlobalAsm(_) => {
                        global_asm_mono += 1;
                        *mono_counts.entry("MonoItem::GlobalAsm".to_string()).or_insert(0) += 1;
                    }
                    MonoItem::Static(did) => {
                        static_count += 1;
                        *mono_counts.entry("MonoItem::Static".to_string()).or_insert(0) += 1;
                        if did.is_local() {
                            let ldid = did.expect_local();
                            if !mir_keys_set.contains(&ldid) {
                                non_mir_local_items.push(format!("Static:{}", tcx.def_path_str(*did)));
                            }
                        }
                    }
                    MonoItem::Fn(inst) => {
                        let kname = instance_kind_name(&inst.def).to_string();
                        *mono_counts.entry(kname.clone()).or_insert(0) += 1;
                        match inst.def {
                            InstanceKind::Item(did) => {
                                if did.is_local() {
                                    let ldid = did.expect_local();
                                    if !mir_keys_set.contains(&ldid) {
                                        non_mir_local_items
                                            .push(format!("Item:{}", tcx.def_path_str(did)));
                                    }
                                }
                            }
                            InstanceKind::Shim(ShimKind::ThreadLocal(_)) => {
                                violations.push(format!("mono_shim_thread_local:{inst}"));
                            }
                            InstanceKind::Shim(ShimKind::AsyncDropGlue(_, _))
                            | InstanceKind::Shim(ShimKind::AsyncDropGlueCtor(_, _))
                            | InstanceKind::Shim(ShimKind::FutureDropPoll(_, _, _)) => {
                                observations.push(format!("mono_shim_async_drop:{kname}"));
                            }
                            InstanceKind::LlvmIntrinsic(did) => {
                                violations.push(format!(
                                    "mono_llvm_intrinsic:{}",
                                    tcx.def_path_str(did)
                                ));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        // Check test harness synthesis
        if is_test && !self.allow_test_harness {
            observations.push("test_harness_synthesized".to_string());
        }

        if let Some(ref rp) = self.report_path {
            let mono_json: Vec<String> = mono_counts
                .iter()
                .map(|(k, v)| format!("{}:{}", json_escape(k), v))
                .collect();
            let viol_json: Vec<String> = violations.iter().map(|s| json_escape(s)).collect();
            let obs_json: Vec<String> = observations.iter().map(|s| json_escape(s)).collect();
            let nm_json: Vec<String> = non_mir_local_items
                .iter()
                .take(20)
                .map(|s| json_escape(s))
                .collect();
            let line = format!(
                "{{\"crate\":{},\"is_test\":{},\"is_proc_macro\":{},\"mir_keys\":{},\"static_mono\":{},\"global_asm_mono\":{},\"mono_kinds\":{{{}}},\"violations\":[{}],\"observations\":[{}],\"non_mir_local_sample\":[{}]}}\n",
                json_escape(&crate_name),
                is_test,
                is_proc_macro,
                mir_keys_set.len(),
                static_count,
                global_asm_mono,
                mono_json.join(","),
                viol_json.join(","),
                obs_json.join(","),
                nm_json.join(","),
            );
            if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(rp) {
                let _ = f.write_all(line.as_bytes());
            }
        }

        if self.enforce && !violations.is_empty() {
            eprintln!(
                "anneal-hook-auditor: REJECTED crate `{crate_name}` with {} violation(s): {:?}",
                violations.len(),
                violations
            );
            std::process::exit(104);
        }

        Compilation::Continue
    }
}

fn main() {
    let raw_args: Vec<String> = std::env::args().collect();
    let mut rustc_args = Vec::with_capacity(raw_args.len());
    let mut report_path: Option<PathBuf> = std::env::var_os("ANNEAL_HOOK_REPORT").map(PathBuf::from);
    let mut enforce = std::env::var("ANNEAL_HOOK_ENFORCE").ok().as_deref() == Some("1");
    let allow_test_harness = std::env::var("ANNEAL_ALLOW_TEST_HARNESS").ok().as_deref() == Some("1");

    let mut i = 0;
    while i < raw_args.len() {
        if raw_args[i] == "--anneal-hook-report" && i + 1 < raw_args.len() {
            report_path = Some(PathBuf::from(&raw_args[i + 1]));
            i += 2;
        } else if raw_args[i] == "--anneal-hook-enforce" {
            enforce = true;
            i += 1;
        } else {
            rustc_args.push(raw_args[i].clone());
            i += 1;
        }
    }

    let mut cb = HookAuditCallbacks {
        report_path,
        enforce,
        allow_test_harness,
    };
    rustc_driver::compiler_entrypoint(&rustc_args, &mut cb);
}
