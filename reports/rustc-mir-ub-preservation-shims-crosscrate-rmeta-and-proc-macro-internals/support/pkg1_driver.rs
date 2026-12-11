#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::os::unix::io::AsRawFd;
use std::process::Command;
use std::sync::{Mutex, OnceLock};

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_hir::ItemKind;
use rustc_interface::interface;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::{
    AssertKind, Body, Operand, Place, ProjectionElem, RuntimeChecks, Rvalue, StatementKind,
    TerminatorKind, WithRetag,
};
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{InstanceKind, ShimKind, TyCtxt};
use rustc_middle::util::Providers;

#[derive(Default, Clone, Debug)]
struct BodyStats {
    phase: String,
    bb_count: usize,
    cleanup_bb_count: usize,
    stmt_count: usize,
    place_mention: usize,
    place_mention_deref: usize,
    place_mention_deref_field: usize,
    switchint: usize,
    equal_target_switchint: usize,
    storage_live: usize,
    storage_dead: usize,
    fake_read: usize,
    with_retag_yes: usize,
    with_retag_no: usize,
    assert_overflow: usize,
    ub_check_nullop: usize,
    unreachable_term: usize,
    inline_asm: usize,
    intrinsic_calls: usize,
    foreign_calls: usize,
    external_calls: usize,
}

fn analyze_body<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> BodyStats {
    let mut s = BodyStats {
        phase: format!("{:?}", body.phase),
        bb_count: body.basic_blocks.len(),
        ..Default::default()
    };
    for bb in body.basic_blocks.iter() {
        if bb.is_cleanup {
            s.cleanup_bb_count += 1;
        }
        for stmt in &bb.statements {
            s.stmt_count += 1;
            match &stmt.kind {
                StatementKind::PlaceMention(place) => {
                    s.place_mention += 1;
                    let (has_deref, has_field_after_deref) = inspect_place(place);
                    if has_deref {
                        s.place_mention_deref += 1;
                        if has_field_after_deref {
                            s.place_mention_deref_field += 1;
                        }
                    }
                }
                StatementKind::StorageLive(_) => s.storage_live += 1,
                StatementKind::StorageDead(_) => s.storage_dead += 1,
                StatementKind::FakeRead(_) => s.fake_read += 1,
                StatementKind::Assign(assign_box) => match &assign_box.1 {
                    Rvalue::Use(op, WithRetag::Yes) => {
                        s.with_retag_yes += 1;
                        if matches!(op, Operand::RuntimeChecks(RuntimeChecks::UbChecks)) {
                            s.ub_check_nullop += 1;
                        }
                    }
                    Rvalue::Use(op, WithRetag::No) => {
                        s.with_retag_no += 1;
                        if matches!(op, Operand::RuntimeChecks(RuntimeChecks::UbChecks)) {
                            s.ub_check_nullop += 1;
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        if let Some(term) = &bb.terminator {
            match &term.kind {
                TerminatorKind::SwitchInt { targets, .. } => {
                    s.switchint += 1;
                    let otherwise = targets.otherwise();
                    if targets.all_targets().iter().all(|&t| t == otherwise) {
                        s.equal_target_switchint += 1;
                    }
                }
                TerminatorKind::Assert { msg, .. } => {
                    if matches!(
                        msg.as_ref(),
                        AssertKind::Overflow(..) | AssertKind::OverflowNeg(..)
                    ) {
                        s.assert_overflow += 1;
                    }
                }
                TerminatorKind::Unreachable => s.unreachable_term += 1,
                TerminatorKind::InlineAsm { .. } => s.inline_asm += 1,
                TerminatorKind::Call { func, .. } => {
                    if let Some((def_id, _)) = func.const_fn_def() {
                        if tcx.intrinsic(def_id).is_some() {
                            s.intrinsic_calls += 1;
                        }
                        if tcx.is_foreign_item(def_id) {
                            s.foreign_calls += 1;
                        }
                        if !def_id.is_local() {
                            s.external_calls += 1;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    s
}

fn inspect_place(place: &Place<'_>) -> (bool, bool) {
    let mut saw_deref = false;
    let mut field_or_index_after_deref = false;
    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Deref => saw_deref = true,
            ProjectionElem::Field(_, _)
            | ProjectionElem::Index(_)
            | ProjectionElem::ConstantIndex { .. }
            | ProjectionElem::Subslice { .. } => {
                if saw_deref {
                    field_or_index_after_deref = true;
                }
            }
            _ => {}
        }
    }
    (saw_deref, field_or_index_after_deref)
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

fn stats_to_json(s: &BodyStats) -> String {
    format!(
        "{{\"phase\":{},\"bb_count\":{},\"cleanup_bb_count\":{},\"stmt_count\":{},\"place_mention\":{},\"place_mention_deref\":{},\"place_mention_deref_field\":{},\"switchint\":{},\"equal_target_switchint\":{},\"storage_live\":{},\"storage_dead\":{},\"fake_read\":{},\"with_retag_yes\":{},\"with_retag_no\":{},\"assert_overflow\":{},\"ub_check_nullop\":{},\"unreachable_term\":{},\"inline_asm\":{},\"intrinsic_calls\":{},\"foreign_calls\":{},\"external_calls\":{}}}",
        json_escape(&s.phase),
        s.bb_count,
        s.cleanup_bb_count,
        s.stmt_count,
        s.place_mention,
        s.place_mention_deref,
        s.place_mention_deref_field,
        s.switchint,
        s.equal_target_switchint,
        s.storage_live,
        s.storage_dead,
        s.fake_read,
        s.with_retag_yes,
        s.with_retag_no,
        s.assert_overflow,
        s.ub_check_nullop,
        s.unreachable_term,
        s.inline_asm,
        s.intrinsic_calls,
        s.foreign_calls,
        s.external_calls,
    )
}

type OrigMirFn = for<'tcx> fn(
    TyCtxt<'tcx>,
    LocalDefId,
) -> &'tcx rustc_data_structures::steal::Steal<Body<'tcx>>;

extern crate rustc_data_structures;

static ORIG_MIR_DROPS: OnceLock<OrigMirFn> = OnceLock::new();
static CAPTURED_POSTCLEANUP: OnceLock<Mutex<BTreeMap<u32, (String, BodyStats)>>> = OnceLock::new();
static CLONE_BODIES: OnceLock<bool> = OnceLock::new();

fn captured_map() -> &'static Mutex<BTreeMap<u32, (String, BodyStats)>> {
    CAPTURED_POSTCLEANUP.get_or_init(|| Mutex::new(BTreeMap::new()))
}

fn hooked_mir_drops<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
) -> &'tcx rustc_data_structures::steal::Steal<Body<'tcx>> {
    let orig = ORIG_MIR_DROPS.get().expect("orig mir_drops installed");
    let steal = orig(tcx, def);
    {
        let guard = steal.borrow();
        let stats = if *CLONE_BODIES.get().unwrap_or(&false) {
            let cloned: Body<'tcx> = (*guard).clone();
            analyze_body(tcx, &cloned)
        } else {
            analyze_body(tcx, &guard)
        };
        let name = tcx.def_path_str(def.to_def_id());
        captured_map()
            .lock()
            .unwrap()
            .insert(def.local_def_index.as_u32(), (name, stats));
    }
    steal
}

fn override_queries(_sess: &rustc_session::Session, providers: &mut Providers) {
    let _ = ORIG_MIR_DROPS.set(providers.queries.mir_drops_elaborated_and_const_checked);
    providers.queries.mir_drops_elaborated_and_const_checked = hooked_mir_drops;
}

struct ProbeCallbacks {
    mode: String,
    preserve_ub: bool,
    continue_codegen: bool,
    compare_opt: bool,
    include_per_fn: bool,
    out_path: Option<String>,
    target_crate: Option<String>,
}

impl Callbacks for ProbeCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        if self.preserve_ub {
            config.opts.unstable_opts.mir_preserve_ub = true;
        }
        if self.mode == "ub" || self.mode == "completeness" || self.mode == "codegen_hash" {
            config.override_queries = Some(override_queries);
        }
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        match self.mode.as_str() {
            "ub" | "codegen_hash" => self.run_ub_mode(tcx),
            "completeness" => self.run_completeness_mode(tcx),
            "crosscrate" => self.run_crosscrate_mode(tcx),
            "proc_macro_host" => {}
            _ => {}
        }
        if self.continue_codegen {
            Compilation::Continue
        } else {
            Compilation::Stop
        }
    }
}

impl ProbeCallbacks {
    fn run_ub_mode<'tcx>(&self, tcx: TyCtxt<'tcx>) {
        let keys = tcx.mir_keys(());
        let mut def_kind_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut ctor_count = 0usize;
        let mut promoted_total = 0usize;
        let mut ctfe_checked = 0usize;
        let mut ctfe_ok = 0usize;
        let mut opt_stats: BTreeMap<String, BodyStats> = BTreeMap::new();

        for &local_def in keys.iter() {
            let def_id = local_def.to_def_id();
            let dk = tcx.def_kind(def_id);
            *def_kind_counts.entry(format!("{dk:?}")).or_insert(0) += 1;
            let name = tcx.def_path_str(def_id);

            if matches!(dk, DefKind::Ctor(..)) {
                ctor_count += 1;
                let body = tcx.optimized_mir(def_id);
                let st = analyze_body(tcx, body);
                captured_map()
                    .lock()
                    .unwrap()
                    .insert(local_def.local_def_index.as_u32(), (name.clone(), st));
            } else {
                // Force mir_drops_elaborated_and_const_checked so our pre-steal hook runs.
                let _ = tcx.mir_drops_elaborated_and_const_checked(local_def);
                promoted_total += tcx.promoted_mir(def_id).len();
            }

            // Exercise mir_for_ctfe for consts / const fns / statics when non-trivial.
            if matches!(
                dk,
                DefKind::Const | DefKind::AssocConst | DefKind::AnonConst | DefKind::Static { .. }
            ) || (matches!(dk, DefKind::Fn | DefKind::AssocFn) && tcx.is_const_fn(def_id))
            {
                if !tcx.is_trivial_const(local_def) {
                    ctfe_checked += 1;
                    let _ = tcx.mir_for_ctfe(def_id);
                    ctfe_ok += 1;
                }
            }

            if self.compare_opt
                && matches!(
                    dk,
                    DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::SyntheticCoroutineBody
                )
                && !matches!(
                    tcx.constness(local_def),
                    rustc_hir::Constness::Const { always: true }
                )
            {
                let ob = tcx.optimized_mir(def_id);
                opt_stats.insert(name, analyze_body(tcx, ob));
            }
        }

        let captured = captured_map().lock().unwrap().clone();
        let mut agg = BodyStats::default();
        let mut bodies_with_pm = 0usize;
        let mut bodies_with_eq_sw = 0usize;
        for (_, st) in captured.values() {
            agg.bb_count += st.bb_count;
            agg.cleanup_bb_count += st.cleanup_bb_count;
            agg.stmt_count += st.stmt_count;
            agg.place_mention += st.place_mention;
            agg.place_mention_deref += st.place_mention_deref;
            agg.place_mention_deref_field += st.place_mention_deref_field;
            agg.switchint += st.switchint;
            agg.equal_target_switchint += st.equal_target_switchint;
            agg.storage_live += st.storage_live;
            agg.storage_dead += st.storage_dead;
            agg.fake_read += st.fake_read;
            agg.with_retag_yes += st.with_retag_yes;
            agg.with_retag_no += st.with_retag_no;
            agg.assert_overflow += st.assert_overflow;
            agg.ub_check_nullop += st.ub_check_nullop;
            agg.unreachable_term += st.unreachable_term;
            agg.inline_asm += st.inline_asm;
            agg.intrinsic_calls += st.intrinsic_calls;
            agg.foreign_calls += st.foreign_calls;
            agg.external_calls += st.external_calls;
            if st.place_mention > 0 {
                bodies_with_pm += 1;
            }
            if st.equal_target_switchint > 0 {
                bodies_with_eq_sw += 1;
            }
        }

        let dk_json: Vec<String> = def_kind_counts
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();

        let per_fn_json = if self.include_per_fn {
            let post_entries: Vec<String> = captured
                .values()
                .map(|(k, v)| format!("{}:{}", json_escape(k), stats_to_json(v)))
                .collect();
            let opt_entries: Vec<String> = opt_stats
                .iter()
                .map(|(k, v)| format!("{}:{}", json_escape(k), stats_to_json(v)))
                .collect();
            format!(
                ",\"per_fn_postcleanup\":{{{}}},\"per_fn_optimized\":{{{}}}",
                post_entries.join(","),
                opt_entries.join(",")
            )
        } else {
            String::new()
        };

        let out = format!(
            "{{\"crate_name\":{},\"mir_preserve_ub\":{},\"mir_opt_level\":{},\"overflow_checks\":{},\"ub_checks\":{},\"total_mir_keys\":{},\"captured_bodies\":{},\"ctor_count\":{},\"promoted_total\":{},\"ctfe_checked\":{},\"ctfe_ok\":{},\"bodies_with_pm\":{},\"bodies_with_eq_sw\":{},\"def_kinds\":{{{}}},\"aggregate_postcleanup\":{}{}}}",
            json_escape(tcx.crate_name(LOCAL_CRATE).as_str()),
            tcx.sess.opts.unstable_opts.mir_preserve_ub,
            tcx.sess.mir_opt_level(),
            tcx.sess.overflow_checks(),
            tcx.sess.ub_checks(),
            keys.len(),
            captured.len(),
            ctor_count,
            promoted_total,
            ctfe_checked,
            ctfe_ok,
            bodies_with_pm,
            bodies_with_eq_sw,
            dk_json.join(","),
            stats_to_json(&agg),
            per_fn_json
        );
        self.write_out(&out);
    }

    fn run_completeness_mode<'tcx>(&self, tcx: TyCtxt<'tcx>) {
        let keys = tcx.mir_keys(());
        let mut def_kind_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut trivial_const_count = 0usize;
        let mut promoted_total = 0usize;
        let mut promoted_owners = 0usize;
        let mut total_inline_asm = 0usize;
        let mut total_intrinsic_calls = 0usize;
        let mut total_foreign_calls = 0usize;
        let mut total_external_calls = 0usize;
        let mut mir_key_names: Vec<String> = Vec::new();
        let mut intrinsic_names: BTreeMap<String, usize> = BTreeMap::new();

        for &local_def in keys.iter() {
            let def_id = local_def.to_def_id();
            let dk = tcx.def_kind(def_id);
            *def_kind_counts.entry(format!("{dk:?}")).or_insert(0) += 1;
            let name = tcx.def_path_str(def_id);
            if self.include_per_fn {
                mir_key_names.push(name.clone());
            }
            if tcx.is_trivial_const(local_def) {
                trivial_const_count += 1;
            }
            if matches!(dk, DefKind::Ctor(..)) {
                let b = tcx.optimized_mir(def_id);
                let st = analyze_body(tcx, b);
                total_inline_asm += st.inline_asm;
                total_intrinsic_calls += st.intrinsic_calls;
                total_foreign_calls += st.foreign_calls;
                total_external_calls += st.external_calls;
            } else {
                let _ = tcx.mir_drops_elaborated_and_const_checked(local_def);
                let prom = tcx.promoted_mir(def_id);
                if !prom.is_empty() {
                    promoted_owners += 1;
                    promoted_total += prom.len();
                }
            }
        }
        {
            let captured = captured_map().lock().unwrap();
            for (_, st) in captured.values() {
                total_inline_asm += st.inline_asm;
                total_intrinsic_calls += st.intrinsic_calls;
                total_foreign_calls += st.foreign_calls;
                total_external_calls += st.external_calls;
            }
        }
        // Scan intrinsic call targets across local non-ctor bodies using captured/optimized info
        for &local_def in keys.iter() {
            let def_id = local_def.to_def_id();
            if matches!(tcx.def_kind(def_id), DefKind::Ctor(..)) {
                continue;
            }
            let steal = tcx.mir_drops_elaborated_and_const_checked(local_def);
            if !steal.is_stolen() {
                let b = steal.borrow();
                for bb in b.basic_blocks.iter() {
                    if let Some(term) = &bb.terminator {
                        if let TerminatorKind::Call { func, .. } = &term.kind {
                            if let Some((callee, _)) = func.const_fn_def() {
                                if tcx.intrinsic(callee).is_some() {
                                    *intrinsic_names
                                        .entry(tcx.def_path_str(callee))
                                        .or_insert(0) += 1;
                                }
                            }
                        }
                    }
                }
            }
        }

        // HIR crate items
        let hir_items = tcx.hir_crate_items(());
        let mut hir_global_asm = 0usize;
        let mut hir_foreign_mods = 0usize;
        let mut hir_foreign_items = 0usize;
        let mut hir_statics = 0usize;
        let mut hir_naked_fns: Vec<String> = Vec::new();
        let mut hir_link_sections: Vec<String> = Vec::new();
        let mut hir_no_mangle: Vec<String> = Vec::new();
        let mut hir_extern_abi_fns: Vec<String> = Vec::new();
        let mut hir_body_owners_count = 0usize;
        for _ in tcx.hir_body_owners() {
            hir_body_owners_count += 1;
        }
        for _ in hir_items.foreign_items() {
            hir_foreign_items += 1;
        }
        for item_id in hir_items.free_items() {
            let item = tcx.hir_item(item_id);
            let ldid = item_id.owner_id.def_id;
            let did = ldid.to_def_id();
            match item.kind {
                ItemKind::GlobalAsm { .. } => hir_global_asm += 1,
                ItemKind::ForeignMod { .. } => hir_foreign_mods += 1,
                ItemKind::Static(..) => {
                    hir_statics += 1;
                    let attrs = tcx.codegen_fn_attrs(did);
                    if let Some(sec) = attrs.link_section {
                        hir_link_sections.push(format!("{}@{}", tcx.def_path_str(did), sec.as_str()));
                    }
                    if attrs.symbol_name.is_some() {
                        hir_no_mangle.push(tcx.def_path_str(did));
                    }
                }
                ItemKind::Fn { sig, .. } => {
                    let attrs = tcx.codegen_fn_attrs(did);
                    if attrs.flags.contains(CodegenFnAttrFlags::NAKED) {
                        hir_naked_fns.push(tcx.def_path_str(did));
                    }
                    if let Some(sec) = attrs.link_section {
                        hir_link_sections.push(format!("{}@{}", tcx.def_path_str(did), sec.as_str()));
                    }
                    if attrs.symbol_name.is_some() {
                        hir_no_mangle.push(tcx.def_path_str(did));
                    }
                    let abi = format!("{:?}", sig.header.abi);
                    if abi != "Rust" {
                        hir_extern_abi_fns.push(format!("{}:{}", tcx.def_path_str(did), abi));
                    }
                }
                _ => {}
            }
        }

        // Mono items (collect_and_partition_mono_items)
        let mut mono_kind_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut mono_instance_mir_ok = 0usize;
        let mut mono_instance_mir_phases: BTreeMap<String, usize> = BTreeMap::new();
        let mut mono_total = 0usize;
        let mut mono_static = 0usize;
        let mut mono_global_asm = 0usize;
        let mut mono_local_items = 0usize;
        let mut mono_external_items = 0usize;
        let mut mono_shim_samples: Vec<String> = Vec::new();

        let mono_partitions = tcx.collect_and_partition_mono_items(());
        for cgu in mono_partitions.codegen_units.iter() {
            for (mono_item, _) in cgu.items().iter() {
                mono_total += 1;
                match mono_item {
                    MonoItem::Static(_) => {
                        mono_static += 1;
                        *mono_kind_counts.entry("MonoStatic".to_string()).or_insert(0) += 1;
                    }
                    MonoItem::GlobalAsm(_) => {
                        mono_global_asm += 1;
                        *mono_kind_counts.entry("MonoGlobalAsm".to_string()).or_insert(0) += 1;
                    }
                    MonoItem::Fn(inst) => {
                        let label = match inst.def {
                            InstanceKind::Item(did) => {
                                if did.is_local() {
                                    mono_local_items += 1;
                                    "Item(Local)".to_string()
                                } else {
                                    mono_external_items += 1;
                                    "Item(External)".to_string()
                                }
                            }
                            InstanceKind::Intrinsic(_) => "Intrinsic".to_string(),
                            InstanceKind::LlvmIntrinsic(_) => "LlvmIntrinsic".to_string(),
                            InstanceKind::Virtual(_, _) => "Virtual".to_string(),
                            InstanceKind::Shim(shim) => {
                                let slabel = match shim {
                                    ShimKind::VTable(_) => "Shim::VTable",
                                    ShimKind::Reify(_, _) => "Shim::Reify",
                                    ShimKind::FnPtr(_, _) => "Shim::FnPtr",
                                    ShimKind::ClosureOnce { .. } => "Shim::ClosureOnce",
                                    ShimKind::ConstructCoroutineInClosure { .. } => {
                                        "Shim::ConstructCoroutineInClosure"
                                    }
                                    ShimKind::ThreadLocal(_) => "Shim::ThreadLocal",
                                    ShimKind::FutureDropPoll(_, _, _) => "Shim::FutureDropPoll",
                                    ShimKind::DropGlue(_, _) => "Shim::DropGlue",
                                    ShimKind::Clone(_, _) => "Shim::Clone",
                                    ShimKind::FnAddrAsPtr(_, _) => "Shim::FnAddrAsPtr",
                                    ShimKind::FnPtrFromPtr(_, _) => "Shim::FnPtrFromPtr",
                                    ShimKind::AsyncDropGlueCtor(_, _) => "Shim::AsyncDropGlueCtor",
                                    ShimKind::AsyncDropGlue(_, _) => "Shim::AsyncDropGlue",
                                };
                                if mono_shim_samples.len() < 40 {
                                    mono_shim_samples.push(format!("{} -> {}", slabel, inst));
                                }
                                slabel.to_string()
                            }
                        };
                        *mono_kind_counts.entry(label).or_insert(0) += 1;

                        if !matches!(
                            inst.def,
                            InstanceKind::Intrinsic(_)
                                | InstanceKind::LlvmIntrinsic(_)
                                | InstanceKind::Virtual(_, _)
                        ) {
                            let b = tcx.instance_mir(inst.def);
                            mono_instance_mir_ok += 1;
                            *mono_instance_mir_phases
                                .entry(format!("{:?}", b.phase))
                                .or_insert(0) += 1;
                        }
                    }
                }
            }
        }

        let dk_json: Vec<String> = def_kind_counts
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();
        let mk_json: Vec<String> = mono_kind_counts
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();
        let mp_json: Vec<String> = mono_instance_mir_phases
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();
        let intr_json: Vec<String> = intrinsic_names
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();
        let str_arr = |v: &[String]| -> String {
            format!(
                "[{}]",
                v.iter().map(|s| json_escape(s)).collect::<Vec<_>>().join(",")
            )
        };

        let out = format!(
            "{{\"crate_name\":{},\"total_mir_keys\":{},\"hir_body_owners\":{},\"trivial_const_count\":{},\"def_kinds\":{{{}}},\"promoted_owners\":{},\"promoted_total\":{},\"mir_inline_asm\":{},\"mir_intrinsic_calls\":{},\"mir_foreign_calls\":{},\"mir_external_calls\":{},\"intrinsics_called\":{{{}}},\"hir_global_asm\":{},\"hir_foreign_mods\":{},\"hir_foreign_items\":{},\"hir_statics\":{},\"hir_naked_fns\":{},\"hir_link_sections\":{},\"hir_no_mangle\":{},\"hir_extern_abi_fns\":{},\"mono_total\":{},\"mono_local_items\":{},\"mono_external_items\":{},\"mono_static\":{},\"mono_global_asm\":{},\"mono_kinds\":{{{}}},\"mono_instance_mir_ok\":{},\"mono_instance_mir_phases\":{{{}}},\"mono_shim_samples\":{}}}",
            json_escape(tcx.crate_name(LOCAL_CRATE).as_str()),
            keys.len(),
            hir_body_owners_count,
            trivial_const_count,
            dk_json.join(","),
            promoted_owners,
            promoted_total,
            total_inline_asm,
            total_intrinsic_calls,
            total_foreign_calls,
            total_external_calls,
            intr_json.join(","),
            hir_global_asm,
            hir_foreign_mods,
            hir_foreign_items,
            hir_statics,
            str_arr(&hir_naked_fns),
            str_arr(&hir_link_sections),
            str_arr(&hir_no_mangle),
            str_arr(&hir_extern_abi_fns),
            mono_total,
            mono_local_items,
            mono_external_items,
            mono_static,
            mono_global_asm,
            mk_json.join(","),
            mono_instance_mir_ok,
            mp_json.join(","),
            str_arr(&mono_shim_samples),
        );
        self.write_out(&out);
    }

    fn run_crosscrate_mode<'tcx>(&self, tcx: TyCtxt<'tcx>) {
        let target_name = self.target_crate.as_deref().unwrap_or("lib_a");
        let mut target_cnum: Option<CrateNum> = None;
        let mut loaded_crates: Vec<String> = Vec::new();
        for &cnum in tcx.crates(()).iter() {
            let cname = tcx.crate_name(cnum).as_str().to_string();
            loaded_crates.push(cname.clone());
            if cname == target_name {
                target_cnum = Some(cnum);
            }
        }

        let mut records: Vec<String> = Vec::new();
        let mut total_fns = 0usize;
        let mut mir_avail = 0usize;
        let mut ctfe_avail = 0usize;
        let mut phase_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut opt_mir_panic_on_unavail = false;

        if let Some(cnum) = target_cnum {
            let num_defs = tcx.num_extern_def_ids(cnum);
            for idx in 0..num_defs {
                let def_id = DefId {
                    krate: cnum,
                    index: rustc_hir::def_id::DefIndex::from_usize(idx),
                };
                let dk = tcx.def_kind(def_id);
                if !matches!(
                    dk,
                    DefKind::Fn | DefKind::AssocFn | DefKind::Const | DefKind::AssocConst | DefKind::Ctor(..)
                ) {
                    continue;
                }
                if tcx.is_foreign_item(def_id) || tcx.intrinsic(def_id).is_some() {
                    continue;
                }
                total_fns += 1;
                let avail = tcx.is_mir_available(def_id);
                let ctfe = matches!(
                    dk,
                    DefKind::Const | DefKind::AssocConst | DefKind::Ctor(..)
                ) || (matches!(dk, DefKind::Fn | DefKind::AssocFn) && tcx.is_const_fn(def_id));
                if avail {
                    mir_avail += 1;
                }
                if ctfe {
                    ctfe_avail += 1;
                }
                let mut phase_str = String::from("none");
                let mut pm_count = 0usize;
                if avail && matches!(dk, DefKind::Fn | DefKind::AssocFn) {
                    let b = tcx.optimized_mir(def_id);
                    phase_str = format!("{:?}", b.phase);
                    *phase_counts.entry(phase_str.clone()).or_insert(0) += 1;
                    pm_count = analyze_body(tcx, b).place_mention;
                } else if !avail && !opt_mir_panic_on_unavail && target_name != "core" && matches!(dk, DefKind::Fn) {
                    // Verify that calling optimized_mir on an unavailable external fn panics!
                    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let _ = tcx.optimized_mir(def_id);
                    }));
                    if res.is_err() {
                        opt_mir_panic_on_unavail = true;
                    }
                }
                if records.len() < 40 {
                    records.push(format!(
                        "{{\"name\":{},\"kind\":{},\"is_mir_available\":{},\"is_ctfe_mir_available\":{},\"phase\":{},\"place_mention\":{}}}",
                        json_escape(&tcx.def_path_str(def_id)),
                        json_escape(&format!("{dk:?}")),
                        avail,
                        ctfe,
                        json_escape(&phase_str),
                        pm_count,
                    ));
                }
            }
        }

        let ph_json: Vec<String> = phase_counts
            .iter()
            .map(|(k, v)| format!("{}:{}", json_escape(k), v))
            .collect();
        let out = format!(
            "{{\"target_crate\":{},\"found\":{},\"total_items\":{},\"mir_available\":{},\"ctfe_mir_available\":{},\"phases\":{{{}}},\"opt_mir_panics_when_unavailable\":{},\"samples\":[{}]}}",
            json_escape(target_name),
            target_cnum.is_some(),
            total_fns,
            mir_avail,
            ctfe_avail,
            ph_json.join(","),
            opt_mir_panic_on_unavail,
            records.join(","),
        );
        self.write_out(&out);
    }

    fn write_out(&self, content: &str) {
        if let Some(p) = &self.out_path {
            fs::write(p, content).expect("write probe output");
        } else {
            println!("{content}");
        }
    }
}

fn crate_name_from_args(args: &[String]) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--crate-name" && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
        if let Some(rest) = args[i].strip_prefix("--crate-name=") {
            return Some(rest.to_string());
        }
        i += 1;
    }
    None
}

fn main() {
    let raw_args: Vec<String> = env::args().collect();
    // Support running either directly or as RUSTC_WRAPPER (where args[1] is the rustc path).
    let (is_wrapper, real_rustc, compiler_args) = if raw_args.len() >= 2
        && (raw_args[1].ends_with("/rustc") || raw_args[1] == "rustc")
    {
        let mut v = vec![raw_args[1].clone()];
        v.extend_from_slice(&raw_args[2..]);
        (true, Some(raw_args[1].clone()), v)
    } else {
        (false, None, raw_args.clone())
    };

    if let Ok(filter) = env::var("PROBE_CRATE_FILTER") {
        let cname = crate_name_from_args(&compiler_args);
        if cname.as_deref() != Some(filter.as_str()) {
            if is_wrapper {
                let status = Command::new(real_rustc.unwrap())
                    .args(&compiler_args[1..])
                    .status()
                    .expect("exec real rustc");
                std::process::exit(status.code().unwrap_or(1));
            }
        }
    }

    // If proc_macro_host mode: open a secret file and keep FD open in driver address space,
    // export ONLY the FD number and PID (NOT the file path!) to verify proc-macro shares
    // the driver's PID, /proc/self/maps, and open file descriptor table.
    let _secret_file_guard: Option<File> = if let Ok(secret_path) = env::var("PROBE_DRIVER_SECRET_FILE") {
        let mut f = File::open(&secret_path).expect("open driver secret file");
        let _ = f.flush();
        let fd = f.as_raw_fd();
        unsafe {
            env::set_var("PROBE_DRIVER_PID", std::process::id().to_string());
            env::set_var("PROBE_DRIVER_SECRET_FD", fd.to_string());
        }
        Some(f)
    } else {
        None
    };

    let mode = env::var("PROBE_MODE").unwrap_or_else(|_| "ub".to_string());
    let preserve_ub = env::var("PROBE_PRESERVE_UB").as_deref() == Ok("1");
    let continue_codegen = env::var("PROBE_CONTINUE").as_deref() == Ok("1");
    let compare_opt = env::var("PROBE_COMPARE_OPT").as_deref() == Ok("1");
    let include_per_fn = env::var("PROBE_PER_FN").as_deref() == Ok("1");
    let clone_bodies = env::var("PROBE_CLONE_BODIES").as_deref() == Ok("1");
    let _ = CLONE_BODIES.set(clone_bodies);
    let out_path = env::var("PROBE_OUT").ok();
    let target_crate = env::var("PROBE_TARGET_CRATE").ok();

    let mut cb = ProbeCallbacks {
        mode,
        preserve_ub,
        continue_codegen,
        compare_opt,
        include_per_fn,
        out_path,
        target_crate,
    };

    rustc_driver::compiler_entrypoint(&compiler_args, &mut cb);
}
