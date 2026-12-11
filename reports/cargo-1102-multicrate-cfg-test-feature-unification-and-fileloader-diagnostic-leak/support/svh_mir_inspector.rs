#![feature(rustc_private)]

//! Standalone `rustc_private` RUSTC_WRAPPER inspector for Cargo multi-crate feature unification.
//! Records crate_name, crate_types, -C metadata, -C extra-filename, --cfg flags,
//! StableCrateId, dependency Svh (crate_hash) & StableCrateId, local mir_keys count,
//! and resolved concrete DropGlue shims.

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::BTreeSet;
use std::fs::OpenOptions;
use std::io::Write;

use rustc_hir::def::DefKind;
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::ty::{Instance, TyCtxt, TypeVisitableExt};

struct InspectorCb {
    args: Vec<String>,
    log_path: Option<String>,
}

impl rustc_driver::Callbacks for InspectorCb {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        let stable_id = format!("{:?}", tcx.stable_crate_id(LOCAL_CRATE));
        let crate_types = format!("{:?}", tcx.crate_types());
        let mir_keys = tcx.mir_keys(());

        let mut c_metadata = Vec::new();
        let mut c_extra = Vec::new();
        let mut cfgs = Vec::new();
        let mut i = 0;
        while i < self.args.len() {
            let a = &self.args[i];
            if a == "-C" && i + 1 < self.args.len() {
                let next = &self.args[i + 1];
                if let Some(v) = next.strip_prefix("metadata=") {
                    c_metadata.push(v.to_string());
                } else if let Some(v) = next.strip_prefix("extra-filename=") {
                    c_extra.push(v.to_string());
                }
                i += 2;
                continue;
            } else if let Some(v) = a.strip_prefix("-Cmetadata=") {
                c_metadata.push(v.to_string());
            } else if let Some(v) = a.strip_prefix("-Cextra-filename=") {
                c_extra.push(v.to_string());
            } else if a == "--cfg" && i + 1 < self.args.len() {
                cfgs.push(self.args[i + 1].clone());
                i += 2;
                continue;
            }
            i += 1;
        }

        let mut deps = Vec::new();
        for &cnum in tcx.crates(()).iter() {
            let dname = tcx.crate_name(cnum).to_string();
            if matches!(
                dname.as_str(),
                "core" | "alloc" | "std" | "compiler_builtins" | "panic_unwind" | "panic_abort"
                    | "libc" | "cfg_if" | "hashbrown" | "rustc_demangle" | "std_detect"
                    | "unwind" | "rustc_std_workspace_core" | "rustc_std_workspace_alloc"
                    | "rustc_std_workspace_std" | "adler2" | "miniz_oxide" | "memchr"
                    | "addr2line" | "gimli" | "object" | "test" | "getopts" | "proc_macro"
                    | "rustc_literal_escaper"
            ) {
                continue;
            }
            let dsvh = tcx.crate_hash(cnum).to_string();
            let dsid = format!("{:?}", tcx.stable_crate_id(cnum));
            deps.push(format!("{dname}(cnum={},svh={dsvh},sid={dsid})", cnum.as_u32()));
        }
        deps.sort();

        let mut drop_glues: BTreeSet<String> = BTreeSet::new();
        for &ldid in mir_keys.iter() {
            let did = ldid.to_def_id();
            if tcx.intrinsic(did).is_some()
                || !tcx.is_mir_available(did)
                || !matches!(
                    tcx.def_kind(did),
                    DefKind::Fn | DefKind::AssocFn | DefKind::Closure
                )
            {
                continue;
            }
            let body = tcx.optimized_mir(did);
            for bb in body.basic_blocks.iter() {
                if let Some(term) = &bb.terminator {
                    if let TerminatorKind::Drop { place, .. } = &term.kind {
                        let ty = place.ty(body, tcx).ty;
                        if !ty.has_param() {
                            let drop_inst = Instance::resolve_drop_glue(tcx, ty);
                            let def_str = format!("{:?}", drop_inst.def);
                            let has_real_drop = def_str.contains("Some(");
                            let drop_mir = tcx.instance_mir(drop_inst.def);
                            drop_glues.insert(format!(
                                "{ty}=>real_drop:{has_real_drop},bbs:{}",
                                drop_mir.basic_blocks.len()
                            ));
                        }
                    }
                }
            }
        }

        let record = format!(
            "INSPECT|crate={crate_name}|types={crate_types}|metadata={c_metadata:?}|extra={c_extra:?}|cfgs={cfgs:?}|stable_id={stable_id}|mir_keys={}|deps={deps:?}|drop_glues={:?}\n",
            mir_keys.len(),
            drop_glues.into_iter().collect::<Vec<_>>(),
        );

        if let Some(ref lp) = self.log_path {
            if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(lp) {
                let _ = f.write_all(record.as_bytes());
            }
        } else {
            eprint!("{record}");
        }
        rustc_driver::Compilation::Continue
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    if args.len() >= 2 && (args[1].ends_with("rustc") || args[1].contains("/rustc")) {
        args.remove(1);
    }
    let log_path = std::env::var("SVH_INSPECT_LOG").ok();
    let mut cb = InspectorCb {
        args: args.clone(),
        log_path,
    };
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut cb);
    })
}
