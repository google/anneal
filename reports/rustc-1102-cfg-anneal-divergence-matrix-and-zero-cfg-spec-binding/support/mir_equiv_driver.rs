#![feature(rustc_private)]

//! `rustc_private` MIR, `StableCrateId`, `TypeId`, `DefPathHash`, and `mono_items`
//! capture driver for dual-`cfg` MIR equivalence gating on `rustc 1.102.0-nightly`.
//!
//! Compile against `rustc-dev`:
//!   SR="$(rustc +nightly --print sysroot)"
//!   rustc +nightly --edition=2024 -O \
//!     -L "dependency=${SR}/lib/rustlib/x86_64-unknown-linux-gnu/lib" \
//!     -C "link-arg=-Wl,--disable-new-dtags,-rpath,${SR}/lib" \
//!     -o /tmp/mir_equiv_driver mir_equiv_driver.rs
//!
//! Invoke as `RUSTC_WRAPPER=/tmp/mir_equiv_driver` with `MIR_CAPTURE_OUT_DIR=/tmp/out`
//! and optional `MIR_CAPTURE_CRATE=<crate_name>`.

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Write;
use std::path::PathBuf;

use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{Body, Location, Operand, RuntimeChecks, StatementKind};
use rustc_middle::ty::{TyCtxt, TypeVisitableExt, TypingEnv};

fn fnv1a_128(data: &[u8]) -> u128 {
    let mut h: u128 = 0x6c62272e07bb014262b821756295c58d;
    for &b in data {
        h ^= b as u128;
        h = h.wrapping_mul(0x0000000001000000000000000000013b);
    }
    h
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

fn get_mir_body<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> Option<&'tcx Body<'tcx>> {
    if tcx.intrinsic(did).is_some() || tcx.is_foreign_item(did) || !tcx.is_mir_available(did) {
        return None;
    }
    match tcx.def_kind(did) {
        DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::AnonConst
        | DefKind::Static { .. } => Some(tcx.mir_for_ctfe(did)),
        DefKind::Fn
        | DefKind::AssocFn
        | DefKind::Closure
        | DefKind::SyntheticCoroutineBody => Some(tcx.optimized_mir(did)),
        _ => None,
    }
}

struct OpCounter {
    const_operand_count: usize,
    ub_checks_count: usize,
}

impl<'tcx> Visitor<'tcx> for OpCounter {
    fn visit_operand(&mut self, operand: &Operand<'tcx>, _location: Location) {
        match operand {
            Operand::Constant(_) => self.const_operand_count += 1,
            Operand::RuntimeChecks(RuntimeChecks::UbChecks) => self.ub_checks_count += 1,
            _ => {}
        }
    }
}

/// Strip `LocalDefIndex` digits from `DefId(krate:idx ~ ...)` to separate benign
/// `LocalDefIndex` permutations from semantic MIR differences.
fn strip_def_indices(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"DefId(") {
            out.push_str("DefId(");
            i += 6;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                out.push(bytes[i] as char);
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b':' {
                out.push(':');
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                out.push('*');
            }
        } else {
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

struct BodyMetrics {
    bb_count: usize,
    stmt_count: usize,
    term_count: usize,
    place_mention_count: usize,
    ub_checks_count: usize,
    const_operand_count: usize,
    semantic_mir_hash: String,
    canonical_mir_hash: String,
    span_mir_hash: String,
}

fn serialize_body_metrics<'tcx>(body: &Body<'tcx>) -> BodyMetrics {
    let mut bb_count = 0usize;
    let mut stmt_count = 0usize;
    let mut term_count = 0usize;
    let mut place_mention_count = 0usize;
    let mut counter = OpCounter { const_operand_count: 0, ub_checks_count: 0 };
    counter.visit_body(body);

    let mut sem_buf = String::new();
    let mut span_buf = String::new();
    for (local, decl) in body.local_decls.iter_enumerated() {
        sem_buf.push_str(&format!("L{:?}:{:?}:{:?};", local, decl.mutability, decl.ty));
        span_buf.push_str(&format!("L{:?}:{:?};", local, decl.source_info.span));
    }
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        bb_count += 1;
        sem_buf.push_str(&format!("BB{:?}(cleanup={}):", bb, data.is_cleanup));
        for stmt in &data.statements {
            stmt_count += 1;
            if matches!(stmt.kind, StatementKind::PlaceMention(_)) {
                place_mention_count += 1;
            }
            sem_buf.push_str(&format!("{:?};", stmt.kind));
            span_buf.push_str(&format!("{:?};", stmt.source_info.span));
        }
        if let Some(term) = &data.terminator {
            term_count += 1;
            sem_buf.push_str(&format!("T:{:?};", term.kind));
            span_buf.push_str(&format!("T:{:?};", term.source_info.span));
        }
    }

    let canon_buf = strip_def_indices(&sem_buf);
    BodyMetrics {
        bb_count,
        stmt_count,
        term_count,
        place_mention_count,
        ub_checks_count: counter.ub_checks_count,
        const_operand_count: counter.const_operand_count,
        semantic_mir_hash: format!("{:032x}", fnv1a_128(sem_buf.as_bytes())),
        canonical_mir_hash: format!("{:032x}", fnv1a_128(canon_buf.as_bytes())),
        span_mir_hash: format!("{:032x}", fnv1a_128(span_buf.as_bytes())),
    }
}

struct CaptureCb {
    args: Vec<String>,
    out_dir: Option<PathBuf>,
    target_crate: Option<String>,
}

impl rustc_driver::Callbacks for CaptureCb {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        let Some(ref out_dir) = self.out_dir else {
            return rustc_driver::Compilation::Continue;
        };
        let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        if let Some(ref want) = self.target_crate {
            if &crate_name != want {
                return rustc_driver::Compilation::Continue;
            }
        }

        let stable_crate_id = format!("{:?}", tcx.stable_crate_id(LOCAL_CRATE));
        let opts_hash = format!("{:?}", tcx.sess.opts.dep_tracking_hash(false));
        let is_test = self.args.iter().any(|a| a == "--test");

        let mut ext_svhs: BTreeMap<String, String> = BTreeMap::new();
        for &cnum in tcx.crates(()).iter() {
            let dname = tcx.crate_name(cnum).to_string();
            ext_svhs.insert(
                format!("{dname}#{:?}", tcx.stable_crate_id(cnum)),
                tcx.crate_hash(cnum).to_string(),
            );
        }

        let mut adt_type_ids: BTreeMap<String, String> = BTreeMap::new();
        let typing_env = TypingEnv::fully_monomorphized();
        for item_id in tcx.hir_free_items() {
            let did = item_id.owner_id.def_id.to_def_id();
            if matches!(tcx.def_kind(did), DefKind::Struct | DefKind::Enum | DefKind::Union) {
                let raw_ty = tcx.type_of(did).instantiate_identity();
                if !raw_ty.has_param() && !raw_ty.has_escaping_bound_vars() && !raw_ty.has_infer() {
                    let norm_ty = tcx.normalize_erasing_regions(typing_env, raw_ty);
                    let tid = tcx.type_id_hash(norm_ty);
                    adt_type_ids.insert(
                        format!("{}|{:?}", tcx.def_path_str(did), tcx.def_path_hash(did)),
                        format!("{tid:?}"),
                    );
                }
            }
        }

        let mir_keys = tcx.mir_keys(());
        let mut body_entries = Vec::new();
        for &ldid in mir_keys.iter() {
            let did = ldid.to_def_id();
            let Some(body) = get_mir_body(tcx, did) else { continue; };
            let metrics = serialize_body_metrics(body);
            let prom_hashes: Vec<String> = tcx
                .promoted_mir(did)
                .iter_enumerated()
                .map(|(_, pb)| serialize_body_metrics(pb).semantic_mir_hash)
                .collect();
            let raw_ty = tcx.type_of(did).instantiate_identity();
            let fn_tid = if !raw_ty.has_param() && !raw_ty.has_escaping_bound_vars() && !raw_ty.has_infer() {
                let norm_ty = tcx.normalize_erasing_regions(typing_env, raw_ty);
                Some(format!("{:?}", tcx.type_id_hash(norm_ty)))
            } else {
                None
            };
            body_entries.push((
                tcx.def_path_str(did),
                format!("{:?}", tcx.def_path_hash(did)),
                format!("{:?}", tcx.def_kind(did)),
                ldid.local_def_index.as_u32(),
                metrics,
                prom_hashes,
                fn_tid,
            ));
        }
        body_entries.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));

        let mut mono_items_list: Vec<String> = Vec::new();
        let is_metadata_only = self.args.iter().any(|a| a == "--emit=metadata")
            && !self.args.iter().any(|a| a.contains("link"));
        if !is_metadata_only {
            let parts = tcx.collect_and_partition_mono_items(());
            for cgu in parts.codegen_units.iter() {
                for (item, data) in cgu.items().iter() {
                    let sym = item.symbol_name(tcx).name.to_string();
                    mono_items_list.push(format!("{sym}|{:?}|{:?}", data.linkage, data.visibility));
                }
            }
            mono_items_list.sort();
        }

        let _ = fs::create_dir_all(out_dir);
        let tag = if is_test { "test" } else { "lib" };
        let out_path = out_dir.join(format!("{crate_name}_{tag}_{}.json", std::process::id()));
        if let Ok(mut f) = File::create(&out_path) {
            let _ = writeln!(f, "{{");
            let _ = writeln!(f, "  \"crate_name\": {},", json_escape(&crate_name));
            let _ = writeln!(f, "  \"is_test\": {},", is_test);
            let _ = writeln!(f, "  \"stable_crate_id\": {},", json_escape(&stable_crate_id));
            let _ = writeln!(f, "  \"opts_dep_tracking_hash\": {},", json_escape(&opts_hash));
            let _ = writeln!(f, "  \"ext_svhs\": {{");
            for (idx, (k, v)) in ext_svhs.iter().enumerate() {
                let comma = if idx + 1 < ext_svhs.len() { "," } else { "" };
                let _ = writeln!(f, "    {}: {}{}", json_escape(k), json_escape(v), comma);
            }
            let _ = writeln!(f, "  }},");
            let _ = writeln!(f, "  \"adt_type_ids\": {{");
            for (idx, (k, v)) in adt_type_ids.iter().enumerate() {
                let comma = if idx + 1 < adt_type_ids.len() { "," } else { "" };
                let _ = writeln!(f, "    {}: {}{}", json_escape(k), json_escape(v), comma);
            }
            let _ = writeln!(f, "  }},");
            let mono_hash = format!("{:032x}", fnv1a_128(mono_items_list.join("\n").as_bytes()));
            let _ = writeln!(f, "  \"mono_items_count\": {},", mono_items_list.len());
            let _ = writeln!(f, "  \"mono_items_hash\": {},", json_escape(&mono_hash));
            let _ = writeln!(f, "  \"bodies\": [");
            for (idx, (dpath, dph, dkind, def_idx, m, proms, fn_tid)) in body_entries.iter().enumerate() {
                let comma = if idx + 1 < body_entries.len() { "," } else { "" };
                let tid_json = fn_tid.as_ref().map(|t| json_escape(t)).unwrap_or_else(|| "null".to_string());
                let proms_json: Vec<String> = proms.iter().map(|p| json_escape(p)).collect();
                let _ = writeln!(
                    f,
                    "    {{\"def_path\": {}, \"def_path_hash\": {}, \"def_kind\": {}, \"local_def_index\": {}, \"bb_count\": {}, \"stmt_count\": {}, \"term_count\": {}, \"place_mention_count\": {}, \"ub_checks_count\": {}, \"const_operand_count\": {}, \"promoted_hashes\": [{}], \"semantic_mir_hash\": {}, \"canonical_mir_hash\": {}, \"span_mir_hash\": {}, \"fn_type_id\": {}}}{}",
                    json_escape(dpath), json_escape(dph), json_escape(dkind), def_idx,
                    m.bb_count, m.stmt_count, m.term_count, m.place_mention_count,
                    m.ub_checks_count, m.const_operand_count, proms_json.join(", "),
                    json_escape(&m.semantic_mir_hash), json_escape(&m.canonical_mir_hash),
                    json_escape(&m.span_mir_hash), tid_json, comma
                );
            }
            let _ = writeln!(f, "  ]");
            let _ = writeln!(f, "}}");
        }
        rustc_driver::Compilation::Continue
    }
}

fn main() -> std::process::ExitCode {
    let mut args: Vec<String> = std::env::args().collect();
    if args.len() >= 2 && (args[1].ends_with("rustc") || args[1].contains("/rustc")) {
        args.remove(1);
    }
    let out_dir = std::env::var("MIR_CAPTURE_OUT_DIR").ok().map(PathBuf::from);
    let target_crate = std::env::var("MIR_CAPTURE_CRATE").ok();
    let mut cb = CaptureCb { args: args.clone(), out_dir, target_crate };
    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut cb);
    })
}
