#![feature(rustc_private)]

//! Standalone `rustc_private` MIR-presence census driver for rustc 1.102.
//! Walks local `tcx.mir_keys(())` (using `mir_for_ctfe` for constants/statics and
//! `optimized_mir` for functions/closures) and computes direct + transitive external
//! callee MIR availability vs. irreducible leaves (intrinsics, foreign externs,
//! inline assembly, and trait method declarations without default bodies).

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::{BTreeMap, HashSet, VecDeque};

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{Body, Location, Operand, Terminator, TerminatorKind};
use rustc_middle::ty::{self, TyCtxt};

struct FnRefCollector<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    callees: HashSet<DefId>,
    has_inline_asm: bool,
}

impl<'tcx, 'a> Visitor<'tcx> for FnRefCollector<'tcx, 'a> {
    fn visit_operand(&mut self, operand: &Operand<'tcx>, _location: Location) {
        let ty = operand.ty(self.body, self.tcx);
        if let ty::FnDef(did, _) = *ty.kind() {
            self.callees.insert(did);
        }
    }

    fn visit_terminator(&mut self, terminator: &Terminator<'tcx>, location: Location) {
        if matches!(terminator.kind, TerminatorKind::InlineAsm { .. }) {
            self.has_inline_asm = true;
        }
        self.super_terminator(terminator, location);
    }
}

fn classify_external(tcx: TyCtxt<'_>, did: DefId) -> &'static str {
    if tcx.intrinsic(did).is_some() {
        return "intrinsic";
    }
    if tcx.is_foreign_item(did) {
        return "foreign_extern";
    }
    let dk = tcx.def_kind(did);
    if matches!(dk, DefKind::Ctor(..)) {
        return "ctor";
    }
    if matches!(dk, DefKind::AssocFn) && tcx.trait_of_assoc(did).is_some() {
        if !tcx.defaultness(did).has_value() {
            return "trait_decl_no_default";
        }
    }
    if tcx.is_mir_available(did) {
        return "concrete_mir_available";
    }
    "concrete_mir_missing"
}

fn get_mir_body<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> Option<&'tcx Body<'tcx>> {
    if tcx.intrinsic(did).is_some() || tcx.is_foreign_item(did) {
        return None;
    }
    match tcx.def_kind(did) {
        DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::AnonConst
        | DefKind::Static { .. } => {
            if tcx.is_mir_available(did) {
                Some(tcx.mir_for_ctfe(did))
            } else {
                None
            }
        }
        DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::SyntheticCoroutineBody => {
            if tcx.is_mir_available(did) {
                Some(tcx.optimized_mir(did))
            } else {
                None
            }
        }
        _ => None,
    }
}

struct CensusCallbacks {
    target_crate_filter: Option<String>,
}

impl rustc_driver::Callbacks for CensusCallbacks {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        if let Some(ref want) = self.target_crate_filter {
            if &crate_name != want {
                return rustc_driver::Compilation::Continue;
            }
        }

        let mir_keys = tcx.mir_keys(());
        let mut direct_ext: HashSet<DefId> = HashSet::new();
        let mut local_inline_asm = 0usize;
        let mut local_bodies_inspected = 0usize;

        for &ldid in mir_keys.iter() {
            let did = ldid.to_def_id();
            let Some(body) = get_mir_body(tcx, did) else {
                continue;
            };
            local_bodies_inspected += 1;
            let mut vis = FnRefCollector {
                tcx,
                body,
                callees: HashSet::new(),
                has_inline_asm: false,
            };
            vis.visit_body(body);
            if vis.has_inline_asm {
                local_inline_asm += 1;
            }
            for callee in vis.callees {
                if !callee.is_local() {
                    direct_ext.insert(callee);
                }
            }
        }

        let mut direct_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
        for &did in &direct_ext {
            *direct_counts.entry(classify_external(tcx, did)).or_default() += 1;
        }

        let mut visited: HashSet<DefId> = HashSet::new();
        let mut queue: VecDeque<DefId> = VecDeque::new();
        for &did in &direct_ext {
            if visited.insert(did) {
                queue.push_back(did);
            }
        }

        let mut trans_counts: BTreeMap<&'static str, usize> = BTreeMap::new();
        let mut trans_inline_asm: Vec<String> = Vec::new();
        let mut trans_missing: Vec<String> = Vec::new();
        let mut trans_foreign: Vec<String> = Vec::new();

        while let Some(did) = queue.pop_front() {
            let cls = classify_external(tcx, did);
            *trans_counts.entry(cls).or_default() += 1;
            let path = tcx.def_path_str(did);
            match cls {
                "concrete_mir_missing" => trans_missing.push(path),
                "foreign_extern" => trans_foreign.push(path),
                "concrete_mir_available" => {
                    if let Some(body) = get_mir_body(tcx, did) {
                        let mut vis = FnRefCollector {
                            tcx,
                            body,
                            callees: HashSet::new(),
                            has_inline_asm: false,
                        };
                        vis.visit_body(body);
                        if vis.has_inline_asm {
                            trans_inline_asm.push(path);
                        }
                        for next in vis.callees {
                            if !next.is_local() && visited.insert(next) {
                                queue.push_back(next);
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        eprintln!("MIR_CENSUS_START");
        eprintln!("crate={crate_name}");
        eprintln!("local_mir_keys={}", mir_keys.len());
        eprintln!("local_bodies_inspected={local_bodies_inspected}");
        eprintln!("local_inline_asm={local_inline_asm}");
        eprintln!("direct_counts={direct_counts:?}");
        eprintln!("trans_counts={trans_counts:?}");
        eprintln!("trans_inline_asm_count={}", trans_inline_asm.len());
        eprintln!("trans_missing_count={}", trans_missing.len());
        eprintln!("trans_missing_sample={:?}", &trans_missing[..trans_missing.len().min(30)]);
        eprintln!("trans_foreign_list={trans_foreign:?}");
        eprintln!("MIR_CENSUS_END");

        if self.target_crate_filter.is_some() {
            rustc_driver::Compilation::Stop
        } else {
            rustc_driver::Compilation::Continue
        }
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    if args.len() >= 2 && (args[1].ends_with("rustc") || args[1].contains("/rustc")) {
        args.remove(1);
    }
    let filter = std::env::var("MIR_CENSUS_CRATE").ok();
    let mut callbacks = CensusCallbacks {
        target_crate_filter: filter,
    };
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut callbacks);
    })
}
