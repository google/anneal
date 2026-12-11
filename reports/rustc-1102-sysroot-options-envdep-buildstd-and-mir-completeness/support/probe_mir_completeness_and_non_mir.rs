#![feature(rustc_private)]

//! Standalone `rustc_private` probe driver for rustc 1.102 MIR completeness and
//! non-MIR execution / symbol-interposition hook detection.
//!
//! Compile with:
//!   SYSROOT=$(rustc --print sysroot)
//!   rustc --edition=2024 -O \
//!     -L "dependency=${SYSROOT}/lib/rustlib/x86_64-unknown-linux-gnu/lib" \
//!     -C "link-arg=-Wl,--disable-new-dtags,-rpath,${SYSROOT}/lib" \
//!     -o /tmp/probe_mir_driver probe_mir_completeness_and_non_mir.rs

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use rustc_hir::ItemKind;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{self, Instance, InstanceKind, TyCtxt, VtblEntry};

struct ProbeCallbacks;

fn format_codegen_attrs(tcx: TyCtxt<'_>, did: rustc_hir::def_id::DefId) -> Vec<String> {
    let attrs = tcx.codegen_fn_attrs(did);
    let mut flags = Vec::new();
    if attrs.flags.contains(CodegenFnAttrFlags::NAKED) {
        flags.push("NAKED".to_string());
    }
    if attrs.flags.contains(CodegenFnAttrFlags::USED_COMPILER) {
        flags.push("USED_COMPILER".to_string());
    }
    if attrs.flags.contains(CodegenFnAttrFlags::USED_LINKER) {
        flags.push("USED_LINKER".to_string());
    }
    if let Some(sec) = attrs.link_section {
        flags.push(format!("link_section={sec}"));
    }
    if let Some(sym) = attrs.symbol_name {
        flags.push(format!("symbol_name={sym}"));
    }
    if let Some(lk) = attrs.linkage {
        flags.push(format!("linkage={lk:?}"));
    }
    if attrs.contains_extern_indicator() {
        flags.push("extern_indicator=true".to_string());
    }
    flags
}

impl rustc_driver::Callbacks for ProbeCallbacks {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        println!(
            "=== CRATE: {} (types={:?}) ===",
            tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE),
            tcx.crate_types()
        );

        // [1] Local mir_keys: check crate-local #[rustc_intrinsic] stubs and CTFE bodies
        let mir_keys = tcx.mir_keys(());
        println!("[1] mir_keys count = {}", mir_keys.len());
        for &ldid in mir_keys.iter() {
            let did = ldid.to_def_id();
            let path = tcx.def_path_str(did);
            let def_kind = tcx.def_kind(did);
            let mut notes = Vec::new();
            if tcx.intrinsic(did).is_some() {
                let body = tcx.optimized_mir(did);
                let bb0 = &body.basic_blocks[rustc_middle::mir::START_BLOCK];
                notes.push(format!(
                    "INTRINSIC(bbs={}, bb0_stmts={}, bb0_term={:?})",
                    body.basic_blocks.len(),
                    bb0.statements.len(),
                    bb0.terminator().kind
                ));
            }
            if matches!(
                def_kind,
                rustc_hir::def::DefKind::Const
                    | rustc_hir::def::DefKind::AssocConst
                    | rustc_hir::def::DefKind::AnonConst
                    | rustc_hir::def::DefKind::Static { .. }
            ) {
                let ctfe = tcx.mir_for_ctfe(did);
                notes.push(format!("CTFE(bbs={})", ctfe.basic_blocks.len()));
            }
            if matches!(
                def_kind,
                rustc_hir::def::DefKind::Fn
                    | rustc_hir::def::DefKind::AssocFn
                    | rustc_hir::def::DefKind::Static { .. }
            ) {
                let fl = format_codegen_attrs(tcx, did);
                if !fl.is_empty() {
                    notes.push(format!("attrs=[{}]", fl.join(",")));
                }
            }
            println!("  mir_key: {} (kind={:?}) {}", path, def_kind, notes.join(" "));
        }

        // [2] Non-MIR & symbol-interposition audit via hir_crate_items + codegen_fn_attrs + native_libraries
        println!("[2] Non-MIR & symbol-interposition hooks:");
        let items = tcx.hir_crate_items(());
        for id in items.free_items() {
            let item = tcx.hir_item(id);
            let ldid = id.owner_id.def_id;
            let did = ldid.to_def_id();
            let in_mir_keys = mir_keys.contains(&ldid);
            match item.kind {
                ItemKind::GlobalAsm { .. } => {
                    println!("  GLOBAL_ASM: def_id={:?} in_mir_keys={}", did, in_mir_keys);
                }
                ItemKind::Fn { .. } | ItemKind::Static(..) => {
                    let fl = format_codegen_attrs(tcx, did);
                    if !fl.is_empty() {
                        println!(
                            "  HOOK_ITEM: {} (kind={:?}, in_mir_keys={}) [{}]",
                            tcx.def_path_str(did),
                            tcx.def_kind(did),
                            in_mir_keys,
                            fl.join(", ")
                        );
                    }
                }
                _ => {}
            }
        }
        for id in items.impl_items() {
            let ldid = id.owner_id.def_id;
            let did = ldid.to_def_id();
            if matches!(tcx.def_kind(did), rustc_hir::def::DefKind::AssocFn) {
                let fl = format_codegen_attrs(tcx, did);
                if !fl.is_empty() {
                    println!(
                        "  HOOK_IMPL_ITEM: {} (in_mir_keys={}) [{}]",
                        tcx.def_path_str(did),
                        mir_keys.contains(&ldid),
                        fl.join(", ")
                    );
                }
            }
        }
        for fid in items.foreign_items() {
            let ldid = fid.owner_id.def_id;
            let did = ldid.to_def_id();
            println!(
                "  FOREIGN_ITEM: {} (in_mir_keys={})",
                tcx.def_path_str(did),
                mir_keys.contains(&ldid)
            );
        }
        for nlib in tcx.native_libraries(rustc_hir::def_id::LOCAL_CRATE) {
            println!("  NATIVE_LIB: name={} kind={:?}", nlib.name, nlib.kind);
        }

        // [3] Monomorphization collector: collect_and_partition_mono_items
        let partitions = tcx.collect_and_partition_mono_items(());
        let mut mono_items = Vec::new();
        for cgu in partitions.codegen_units {
            for (mi, _) in cgu.items() {
                mono_items.push(*mi);
            }
        }
        println!(
            "[3] collect_and_partition_mono_items: cgus={} mono_items={} all_mono_def_ids={}",
            partitions.codegen_units.len(),
            mono_items.len(),
            partitions.all_mono_items.len()
        );
        for mi in &mono_items {
            match mi {
                MonoItem::Fn(inst) => {
                    let did = inst.def_id();
                    let path = tcx.def_path_str(did);
                    if path.starts_with("core::") || path.starts_with("std::") || path.starts_with("alloc::") {
                        continue;
                    }
                    println!(
                        "  MONO_FN: {} def={:?} local={} is_mir_available={}",
                        path,
                        inst.def,
                        did.is_local(),
                        tcx.is_mir_available(did)
                    );
                }
                MonoItem::Static(did) => {
                    println!(
                        "  MONO_STATIC: {} local={} is_mir_available={}",
                        tcx.def_path_str(*did),
                        did.is_local(),
                        tcx.is_mir_available(*did)
                    );
                }
                MonoItem::GlobalAsm(item_id) => {
                    println!("  MONO_GLOBAL_ASM: {:?}", item_id);
                }
            }
        }

        // [4] Cross-crate calls, Virtual calls, VTable enumeration, and Drop glue
        println!("[4] Calls, Virtual/VTable, DropGlue, and Cross-Crate MIR availability:");
        for mi in &mono_items {
            let MonoItem::Fn(inst) = mi else { continue };
            if !inst.def_id().is_local() || !matches!(inst.def, InstanceKind::Item(_)) {
                continue;
            }
            if tcx.codegen_fn_attrs(inst.def_id()).flags.contains(CodegenFnAttrFlags::NAKED) {
                let has_mir = tcx.is_mir_available(inst.def_id());
                println!("  NAKED_FN_MIR: {} is_mir_available={}", tcx.def_path_str(inst.def_id()), has_mir);
                if has_mir {
                    let b = tcx.optimized_mir(inst.def_id());
                    println!(
                        "    naked bbs={} bb0_term={:?}",
                        b.basic_blocks.len(),
                        b.basic_blocks[rustc_middle::mir::START_BLOCK].terminator().kind
                    );
                }
                continue;
            }
            let body = tcx.instance_mir(inst.def);
            let caller = tcx.def_path_str(inst.def_id());
            for bb in body.basic_blocks.iter() {
                for stmt in &bb.statements {
                    if let rustc_middle::mir::StatementKind::Assign(assign) = &stmt.kind {
                        if let rustc_middle::mir::Rvalue::Cast(
                            rustc_middle::mir::CastKind::PointerCoercion(
                                rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                                _,
                            ),
                            op,
                            target_ty,
                        ) = &assign.1
                        {
                            let src_ty = inst.instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                ty::TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(tcx, op.ty(body, tcx)),
                            );
                            let dst_ty = inst.instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                ty::TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(tcx, *target_ty),
                            );
                            if let (Some(src_inner), Some(dst_inner)) =
                                (src_ty.builtin_deref(true), dst_ty.builtin_deref(true))
                            {
                                if let ty::Dynamic(preds, _) = dst_inner.kind() {
                                    if let Some(principal) = preds.principal() {
                                        let trait_ref = principal.with_self_ty(tcx, src_inner);
                                        let trait_ref =
                                            tcx.instantiate_bound_regions_with_erased(trait_ref);
                                        let entries = tcx.vtable_entries(trait_ref);
                                        println!(
                                            "  VTABLE in {}: ({} as {}) -> {} entries",
                                            caller, src_inner, dst_inner, entries.len()
                                        );
                                        for (idx, e) in entries.iter().enumerate() {
                                            match e {
                                                VtblEntry::Method(m_inst) => println!(
                                                    "    slot[{}] Method: {} (local={}, mir_avail={})",
                                                    idx,
                                                    tcx.def_path_str(m_inst.def_id()),
                                                    m_inst.def_id().is_local(),
                                                    tcx.is_mir_available(m_inst.def_id())
                                                ),
                                                VtblEntry::MetadataDropInPlace => {
                                                    let drop_inst = Instance::resolve_drop_glue(tcx, src_inner);
                                                    let drop_mir = tcx.instance_mir(drop_inst.def);
                                                    println!(
                                                        "    slot[{}] DropInPlace: {:?} (drop_mir_bbs={})",
                                                        idx, drop_inst.def, drop_mir.basic_blocks.len()
                                                    );
                                                }
                                                other => println!("    slot[{}] {:?}", idx, other),
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(term) = &bb.terminator {
                    match &term.kind {
                        rustc_middle::mir::TerminatorKind::Call { func, .. } => {
                            let func_ty = inst.instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                ty::TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(tcx, func.ty(body, tcx)),
                            );
                            if let ty::FnDef(callee_did, args) = *func_ty.kind() {
                                let args = tcx.instantiate_bound_regions_with_erased(args);
                                if let Ok(Some(resolved)) = Instance::try_resolve(
                                    tcx,
                                    ty::TypingEnv::fully_monomorphized(),
                                    callee_did,
                                    args,
                                ) {
                                    let cpath = tcx.def_path_str(resolved.def_id());
                                    if matches!(resolved.def, InstanceKind::Virtual(..)) {
                                        println!("  VIRTUAL_CALL in {}: {:?}", caller, resolved.def);
                                    } else if !resolved.def_id().is_local()
                                        && !cpath.starts_with("core::")
                                        && !cpath.starts_with("std::")
                                    {
                                        println!(
                                            "  CROSS_CRATE_CALL in {} -> {} (def={:?}, is_mir_available={})",
                                            caller,
                                            cpath,
                                            resolved.def,
                                            tcx.is_mir_available(resolved.def_id())
                                        );
                                    }
                                }
                            }
                        }
                        rustc_middle::mir::TerminatorKind::Drop { place, .. } => {
                            let drop_ty = inst.instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                ty::TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(tcx, place.ty(body, tcx).ty),
                            );
                            let drop_inst = Instance::resolve_drop_glue(tcx, drop_ty);
                            let drop_mir = tcx.instance_mir(drop_inst.def);
                            println!(
                                "  DROP_GLUE in {} for {}: {:?} (bbs={})",
                                caller, drop_ty, drop_inst.def, drop_mir.basic_blocks.len()
                            );
                        }
                        _ => {}
                    }
                }
            }
        }

        rustc_driver::Compilation::Stop
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let mut callbacks = ProbeCallbacks;
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut callbacks);
    })
}
