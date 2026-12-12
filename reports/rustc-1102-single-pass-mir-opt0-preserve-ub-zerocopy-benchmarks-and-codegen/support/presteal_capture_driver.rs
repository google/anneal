#![feature(rustc_private)]

//! Single-process `rustc_driver::Callbacks` pre-steal MIR capture driver for
//! `rustc 1.102.0-nightly`. Hooks `providers.queries.mir_drops_elaborated_and_const_checked`
//! to borrow unoptimized MIR before `optimized_mir` steals and optimizes it,
//! allowing `mir-opt-level=2` and LLVM `-O3` codegen to proceed unchanged.
//!
//! Compile against `rustc-dev`:
//!   SR="$(rustc +nightly --print sysroot)"
//!   rustc +nightly --edition=2024 -O \
//!     -L "dependency=${SR}/lib/rustlib/x86_64-unknown-linux-gnu/lib" \
//!     -C "link-arg=-Wl,--disable-new-dtags,-rpath,${SR}/lib" \
//!     -o /tmp/presteal_capture_driver presteal_capture_driver.rs

extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::fs::OpenOptions;
use std::io::Write;
use std::sync::atomic::{AtomicPtr, Ordering};

use rustc_data_structures::steal::Steal;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{Body, Location, Operand, RuntimeChecks, StatementKind, TerminatorKind};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;

type OrigMirDropsFn = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<Body<'tcx>>;
static ORIG_MIR_DROPS: AtomicPtr<()> = AtomicPtr::new(std::ptr::null_mut());

struct PreStealCounter {
    place_mentions: usize,
    ub_checks: usize,
    switch_ints: usize,
}

impl<'tcx> Visitor<'tcx> for PreStealCounter {
    fn visit_operand(&mut self, operand: &Operand<'tcx>, _loc: Location) {
        if matches!(operand, Operand::RuntimeChecks(RuntimeChecks::UbChecks)) {
            self.ub_checks += 1;
        }
    }
}

fn hooked_mir_drops_elaborated<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
) -> &'tcx Steal<Body<'tcx>> {
    let orig_ptr = ORIG_MIR_DROPS.load(Ordering::Relaxed);
    let orig: OrigMirDropsFn = unsafe { std::mem::transmute(orig_ptr) };
    let stolen = orig(tcx, def_id);

    let body = stolen.borrow();
    let mut counter = PreStealCounter { place_mentions: 0, ub_checks: 0, switch_ints: 0 };
    counter.visit_body(&body);
    let mut stmt_count = 0usize;
    for bb in body.basic_blocks.iter() {
        for s in &bb.statements {
            stmt_count += 1;
            if matches!(s.kind, StatementKind::PlaceMention(_)) {
                counter.place_mentions += 1;
            }
        }
        if let Some(t) = &bb.terminator {
            if matches!(t.kind, TerminatorKind::SwitchInt { .. }) {
                counter.switch_ints += 1;
            }
        }
    }
    let dpath = tcx.def_path_str(def_id.to_def_id());
    if let Ok(log_path) = std::env::var("PRESTEAL_LOG") {
        if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(log_path) {
            let _ = writeln!(
                f,
                "PRESTEAL|def={dpath}|bbs={}|stmts={stmt_count}|place_mentions={}|ub_checks={}|switch_ints={}",
                body.basic_blocks.len(),
                counter.place_mentions,
                counter.ub_checks,
                counter.switch_ints,
            );
        }
    }
    drop(body);
    stolen
}

struct PreStealCb;

impl rustc_driver::Callbacks for PreStealCb {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        config.override_queries = Some(|_sess, providers: &mut Providers| {
            let orig: OrigMirDropsFn = providers.queries.mir_drops_elaborated_and_const_checked;
            ORIG_MIR_DROPS.store(orig as *mut (), Ordering::Relaxed);
            providers.queries.mir_drops_elaborated_and_const_checked = hooked_mir_drops_elaborated;
        });
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    if args.len() >= 2 && (args[1].ends_with("rustc") || args[1].contains("/rustc")) {
        args.remove(1);
    }
    let mut cb = PreStealCb;
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut cb);
    })
}
