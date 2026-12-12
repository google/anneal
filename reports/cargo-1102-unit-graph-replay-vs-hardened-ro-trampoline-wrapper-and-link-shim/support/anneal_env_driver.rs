#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use rustc_driver::Compilation;
use rustc_hir::intravisit::{self, Visitor};
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;
use std::fs;
use std::path::PathBuf;

struct EnvFileCallbacks {
    injected_keys: Vec<(String, String)>,
    report_unsafe_path: Option<PathBuf>,
}

struct UnsafeFinder<'tcx> {
    tcx: TyCtxt<'tcx>,
    findings: Vec<String>,
}

impl<'tcx> Visitor<'tcx> for UnsafeFinder<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_block(&mut self, b: &'tcx rustc_hir::Block<'tcx>) {
        if matches!(
            b.rules,
            rustc_hir::BlockCheckMode::UnsafeBlock(rustc_hir::UnsafeSource::UserProvided)
        ) {
            let loc = self.tcx.sess.source_map().span_to_diagnostic_string(b.span);
            self.findings.push(format!("unsafe_block:{loc}"));
        }
        intravisit::walk_block(self, b);
    }

    fn visit_fn(
        &mut self,
        fk: intravisit::FnKind<'tcx>,
        fd: &'tcx rustc_hir::FnDecl<'tcx>,
        body_id: rustc_hir::BodyId,
        _span: rustc_span::Span,
        local_def_id: rustc_hir::def_id::LocalDefId,
    ) {
        if let Some(header) = fk.header() {
            if header.is_unsafe() {
                let path = self.tcx.def_path_str(local_def_id);
                self.findings.push(format!("unsafe_fn:{path}"));
            }
        }
        intravisit::walk_fn(self, fk, fd, body_id, local_def_id);
    }
}

impl rustc_driver::Callbacks for EnvFileCallbacks {
    fn config(&mut self, _config: &mut interface::Config) {
        // Inject user/Cargo/build-script env vars ONLY after rustc_driver startup,
        // before macro expansion runs `env!()` / `option_env!()`.
        for (k, v) in &self.injected_keys {
            unsafe {
                std::env::set_var(k, v);
            }
        }
    }

    fn after_expansion<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        // Scrub ALL injected user env vars immediately after expansion,
        // BEFORE codegen and BEFORE invoking the linker driver.
        for (k, _) in &self.injected_keys {
            unsafe {
                std::env::remove_var(k);
            }
        }
        if let Some(ref out_path) = self.report_unsafe_path {
            let mut finder = UnsafeFinder {
                tcx,
                findings: Vec::new(),
            };
            tcx.hir_visit_all_item_likes_in_crate(&mut finder);
            let body = finder.findings.join("\n");
            let _ = fs::write(out_path, body);
        }
        Compilation::Continue
    }
}

fn parse_env_file(path: &str) -> Vec<(String, String)> {
    let raw = fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("anneal-env-driver: failed to read {path}: {e}");
        std::process::exit(2);
    });
    let mut pairs = Vec::new();
    // Format: NUL-delimited KEY=VALUE records (supports arbitrary newlines in values)
    for rec in raw.split('\0') {
        if rec.is_empty() {
            continue;
        }
        if let Some((k, v)) = rec.split_once('=') {
            pairs.push((k.to_string(), v.to_string()));
        }
    }
    pairs
}

fn main() {
    let raw_args: Vec<String> = std::env::args().collect();
    let mut rustc_args = Vec::with_capacity(raw_args.len());
    let mut env_file: Option<String> = None;
    let mut report_unsafe: Option<PathBuf> = None;

    let mut i = 0;
    while i < raw_args.len() {
        if raw_args[i] == "--anneal-user-env-file" && i + 1 < raw_args.len() {
            env_file = Some(raw_args[i + 1].clone());
            i += 2;
        } else if let Some(rest) = raw_args[i].strip_prefix("--anneal-user-env-file=") {
            env_file = Some(rest.to_string());
            i += 1;
        } else if raw_args[i] == "--anneal-report-unsafe" && i + 1 < raw_args.len() {
            report_unsafe = Some(PathBuf::from(&raw_args[i + 1]));
            i += 2;
        } else {
            rustc_args.push(raw_args[i].clone());
            i += 1;
        }
    }

    let injected_keys = env_file.map(|p| parse_env_file(&p)).unwrap_or_default();
    let mut cb = EnvFileCallbacks {
        injected_keys,
        report_unsafe_path: report_unsafe,
    };
    rustc_driver::compiler_entrypoint(&rustc_args, &mut cb);
}
