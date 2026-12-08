// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end integration tests for the Universal NDJSON Comparator
//! (`5a`/`5b`/`5c`, default-ON on Lean `v4.35.0+`).
//!
//! Exercises live Lean `v4.35.0` `leanexport`, `nanoda_bin`, `con-ron`,
//! `con-leche`, and `lean4lean` through `Checker::run_target` with both
//! positive proofs (including `scalar` and unfolded canonical theorem types)
//! and adversarial negative fixtures (mutated claim, ill-typed export, custom
//! axiom, `opaque` stub, `partial def`, and `sorryAx` with and without
//! `--allow-sorry-in-proof`).
//!
//! The tests live in domain submodules under `tests/ndjson_comparator_e2e/`,
//! which share this file's helpers and imports through `use super::*`.

use std::{
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

use anneal_testkit::ToolchainEnv;
use cargo_anneal::{
    ActiveSandbox, Checker, PINNED_INIT_PRIMITIVES, PINNED_SYSTEM_PLATFORM_DECLS,
    STANDARD_PERMITTED_AXIOMS, SandboxMode, TargetAuditRequest, TargetBindings, TargetModule,
    TargetRole, sha256_bytes,
};
use serde_json::{Value, json};
use tempfile::TempDir;

const SCALAR_SPEC: &str = include_str!("../../../trusted/cargo-anneal/assets/scalar/Spec.lean");
const SCALAR_PROOF: &str = include_str!("../../../trusted/cargo-anneal/assets/scalar/Proof.lean");
const SYNTHETIC_META: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0000000000000000000000000000000000000000","version":"4.35.0"}}}"#;

fn build_init_ndjson(omit_primitive: Option<&str>) -> String {
    let mut init_lines = vec![
        SYNTHETIC_META.to_owned(),
        r#"{"ie":0,"sort":0}"#.to_owned(),
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"ie":1,"sort":1}"#.to_owned(),
    ];
    let mut next_in = 1u64;
    let mut name_ids = std::collections::HashMap::<String, u64>::new();
    let mut intern = |dotted: &str, lines: &mut Vec<String>| -> u64 {
        let mut cur = 0u64;
        let mut pref = String::new();
        for seg in dotted.split('.') {
            if !pref.is_empty() {
                pref.push('.');
            }
            pref.push_str(seg);
            if let Some(&id) = name_ids.get(&pref) {
                cur = id;
            } else {
                let id = next_in;
                next_in += 1;
                lines.push(format!(r#"{{"in":{id},"str":{{"pre":{cur},"str":"{seg}"}}}}"#));
                name_ids.insert(pref.clone(), id);
                cur = id;
            }
        }
        cur
    };
    for prim in PINNED_INIT_PRIMITIVES {
        if omit_primitive == Some(prim) {
            continue;
        }
        let nid = intern(prim, &mut init_lines);
        let line = match prim {
            "Quot" => {
                format!(r#"{{"quot":{{"kind":"type","levelParams":[],"name":{nid},"type":1}}}}"#)
            }
            "Quot.mk" => {
                format!(r#"{{"quot":{{"kind":"ctor","levelParams":[],"name":{nid},"type":1}}}}"#)
            }
            "Quot.lift" => {
                format!(r#"{{"quot":{{"kind":"lift","levelParams":[],"name":{nid},"type":1}}}}"#)
            }
            "Quot.ind" => {
                format!(r#"{{"quot":{{"kind":"ind","levelParams":[],"name":{nid},"type":1}}}}"#)
            }
            _ => format!(
                r#"{{"def":{{"all":[{nid}],"hints":"abbrev","levelParams":[],"name":{nid},"safety":"safe","type":1,"value":0}}}}"#
            ),
        };
        init_lines.push(line);
    }
    for ax in STANDARD_PERMITTED_AXIOMS {
        let nid = intern(ax, &mut init_lines);
        init_lines.push(format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{nid},"type":0}}}}"#
        ));
    }
    for decl in PINNED_SYSTEM_PLATFORM_DECLS {
        let nid = intern(decl, &mut init_lines);
        if decl == "System.Platform.getNumBits" {
            init_lines.push(format!(
                r#"{{"opaque":{{"all":[{nid}],"isUnsafe":false,"levelParams":[],"name":{nid},"type":1,"value":0}}}}"#
            ));
        } else {
            init_lines.push(format!(
                r#"{{"def":{{"all":[{nid}],"hints":"abbrev","levelParams":[],"name":{nid},"safety":"safe","type":1,"value":0}}}}"#
            ));
        }
    }
    init_lines.join("\n") + "\n"
}

fn build_expected_ndjson_lines(tamper_claim: bool) -> Vec<String> {
    let claim_value_expr = if tamper_claim { 10 } else { 17 };
    vec![
        SYNTHETIC_META.to_owned(),
        r#"{"in":10,"str":{"pre":0,"str":"Trusted"}}"#.to_owned(),
        r#"{"in":11,"str":{"pre":10,"str":"MirSemantics"}}"#.to_owned(),
        r#"{"in":12,"str":{"pre":11,"str":"UnitTheorem"}}"#.to_owned(),
        r#"{"in":13,"str":{"pre":11,"str":"Crate"}}"#.to_owned(),
        r#"{"in":14,"str":{"pre":13,"str":"mk"}}"#.to_owned(),
        r#"{"in":15,"str":{"pre":0,"str":"Captured"}}"#.to_owned(),
        r#"{"in":16,"str":{"pre":15,"str":"program"}}"#.to_owned(),
        r#"{"in":17,"str":{"pre":0,"str":"Spec"}}"#.to_owned(),
        r#"{"in":18,"str":{"pre":17,"str":"specs"}}"#.to_owned(),
        r#"{"in":19,"str":{"pre":0,"str":"Expected"}}"#.to_owned(),
        r#"{"in":20,"str":{"pre":19,"str":"claim"}}"#.to_owned(),
        r#"{"ie":10,"sort":0}"#.to_owned(),
        r#"{"ie":11,"const":{"name":12,"us":[]}}"#.to_owned(),
        r#"{"ie":12,"const":{"name":14,"us":[]}}"#.to_owned(),
        r#"{"ie":13,"const":{"name":16,"us":[]}}"#.to_owned(),
        r#"{"ie":14,"const":{"name":18,"us":[]}}"#.to_owned(),
        r#"{"ie":15,"app":{"arg":13,"fn":12}}"#.to_owned(),
        r#"{"ie":16,"app":{"arg":14,"fn":15}}"#.to_owned(),
        r#"{"ie":17,"app":{"arg":16,"fn":11}}"#.to_owned(),
        r#"{"def":{"all":[12],"hints":"abbrev","levelParams":[],"name":12,"safety":"safe","type":10,"value":10}}"#.to_owned(),
        r#"{"def":{"all":[14],"hints":"abbrev","levelParams":[],"name":14,"safety":"safe","type":10,"value":10}}"#.to_owned(),
        r#"{"def":{"all":[16],"hints":"abbrev","levelParams":[],"name":16,"safety":"safe","type":10,"value":10}}"#.to_owned(),
        r#"{"def":{"all":[18],"hints":"abbrev","levelParams":[],"name":18,"safety":"safe","type":10,"value":10}}"#.to_owned(),
        format!(
            r#"{{"def":{{"all":[20],"hints":"abbrev","levelParams":[],"name":20,"safety":"safe","type":10,"value":{claim_value_expr}}}}}"#
        ),
    ]
}

fn build_expected_ndjson(tamper_claim: bool) -> String {
    build_expected_ndjson_lines(tamper_claim).join("\n") + "\n"
}

/// Clean sysroot re-export pinning `sorryAx` as a standard `Init.Prelude`
/// axiom, matching production `plan_sysroot_pin_export` behavior when
/// `sorryAx` appears in `proof_full.ndjson`.
fn build_sysroot_pins_with_sorry() -> String {
    [
        SYNTHETIC_META,
        r#"{"ie":0,"sort":0}"#,
        r#"{"in":1,"str":{"pre":0,"str":"sorryAx"}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
    ]
    .join("\n")
        + "\n"
}

fn repo_root() -> PathBuf {
    ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR")))
        .expect("resolve anneal repository root")
}

/// Return `true` when `lean` is a regular file with sibling `v4.35.0+`
/// comparator binaries (`leanexport`, `nanoda_bin`, `con-ron`).
fn has_v435_comparator_tools(lean: &Path) -> bool {
    lean.is_file()
        && lean.parent().is_some_and(|bin_dir| {
            ["leanexport", "nanoda_bin", "con-ron"]
                .into_iter()
                .all(|tool| bin_dir.join(tool).is_file())
        })
}

/// Pure env-injectable core for locating a Lean `v4.35.0+` binary bundling
/// `leanexport`, `nanoda_bin`, and `con-ron` under `<prefix>/bin/`.
///
/// Fails closed (`Err`) whenever:
/// - `ANNEAL_LEAN_V435` is explicitly set (non-empty) to a missing or
///   incomplete toolchain (even in non-strict local mode), or
/// - EITHER `ANNEAL_CI_STRICT=1` OR `ANNEAL_REQUIRE_V435=1` is set and the
///   comparator tools are unavailable.
///
/// Returns `Ok(None)` only in non-strict local development when
/// `ANNEAL_LEAN_V435` is unset and no default `v4.35.0` toolchain is found.
fn discover_v435_lean_with_env(
    test_name: &str,
    get_env: impl Fn(&str) -> Option<OsString>,
) -> Result<Option<PathBuf>, String> {
    if let Some(raw) = get_env("ANNEAL_LEAN_V435").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(raw);
        if has_v435_comparator_tools(&p) {
            return Ok(Some(p));
        }
        return Err(format!(
            "{test_name}: failing closed because ANNEAL_LEAN_V435={} is missing lean or sibling \
             v4.35.0+ comparator tools (leanexport, nanoda_bin, con-ron)",
            p.display()
        ));
    }

    if let Some(raw) = get_env("ANNEAL_LEAN").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(raw);
        if has_v435_comparator_tools(&p) {
            return Ok(Some(p));
        }
    }

    let reason = if let Some(home) = get_env("HOME").filter(|v| !v.is_empty()) {
        let candidate =
            PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
        if has_v435_comparator_tools(&candidate) {
            return Ok(Some(candidate));
        }
        format!(
            "no Lean v4.35.0+ toolchain with comparator tools (leanexport, nanoda_bin, con-ron) \
             found at {}",
            candidate.display()
        )
    } else {
        "HOME is unset and ANNEAL_LEAN_V435 is unset; cannot locate Lean v4.35.0+ comparator tools"
            .to_owned()
    };

    let ci_strict = get_env("ANNEAL_CI_STRICT").is_some_and(|v| v == "1");
    let require_v435 = get_env("ANNEAL_REQUIRE_V435").is_some_and(|v| v == "1");
    if ci_strict || require_v435 {
        let mut active_gates = Vec::new();
        if ci_strict {
            active_gates.push("ANNEAL_CI_STRICT=1");
        }
        if require_v435 {
            active_gates.push("ANNEAL_REQUIRE_V435=1");
        }
        return Err(format!(
            "{test_name}: failing closed because {} is set, but {reason}",
            active_gates.join(" and ")
        ));
    }
    Ok(None)
}

/// Locate a Lean `v4.35.0+` binary bundling `leanexport`, `nanoda_bin`, and
/// `con-ron` under `<prefix>/bin/`.
///
/// Panics (fails closed) when an explicit `ANNEAL_LEAN_V435` override is
/// missing/incomplete or when `ANNEAL_CI_STRICT=1` / `ANNEAL_REQUIRE_V435=1`
/// is set and comparator tools are unavailable. In non-strict local dev with
/// `ANNEAL_LEAN_V435` unset, emits a standardized skip diagnostic naming both
/// strict variables and returns `None`.
fn require_or_skip_v435_lean(test_name: &str) -> Option<PathBuf> {
    match discover_v435_lean_with_env(test_name, |key| env::var_os(key)) {
        Ok(Some(lean)) => Some(lean),
        Ok(None) => {
            eprintln!(
                "[SKIP] {test_name}: Lean v4.35.0+ comparator tools (lean, leanexport, \
                 nanoda_bin, con-ron) are unavailable (set ANNEAL_CI_STRICT=1 or \
                 ANNEAL_REQUIRE_V435=1 to fail closed instead of skipping)"
            );
            None
        }
        Err(message) => panic!("{message}"),
    }
}

/// Stage a minimal self-contained `scalar` target verification workspace using
/// the canonical `trusted/lean` and `theory/Anneal` sources from the repository
/// plus a synthetic captured `zero()` program matching
/// `fixtures/scalar/lib.rs`.
fn build_scalar_target_request(
    stage_dir: &Path,
    spec_src: &str,
    proof_src: &str,
    allow_sorry_in_proof: bool,
) -> TargetAuditRequest {
    let root = repo_root();
    let mut modules = Vec::new();

    for rel in cargo_anneal::bundle::list_trusted_bundle_sources(&root)
        .expect("load trusted bundle sources")
    {
        if rel.starts_with("trusted/lean/") && rel.ends_with(".lean") {
            let src = root.join(&rel);
            let bytes = fs::read(&src).expect("read trusted lean module");
            modules.push(TargetModule {
                module: rel
                    .trim_start_matches("trusted/lean/")
                    .trim_end_matches(".lean")
                    .replace('/', "."),
                source: src,
                expected_sha256: sha256_bytes(&bytes),
                role: TargetRole::Model,
            });
        }
    }

    let bundled_theory = cargo_anneal::bundle::embedded_theory_bundle().unwrap();
    let theory_dir = stage_dir.join("theory");
    for entry in bundled_theory.modules {
        let dest = theory_dir.join(&entry.path);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(&dest, entry.content.as_bytes()).unwrap();
        modules.push(TargetModule {
            module: entry
                .path
                .trim_start_matches("theory/")
                .trim_end_matches(".lean")
                .replace('/', "."),
            source: dest,
            expected_sha256: entry.sha256,
            role: TargetRole::Proof,
        });
    }

    // Minimal closed `Captured.program` matching `pub fn zero() -> u64 { 0 }`,
    // in the `module` form `rustc-capture` emits.
    let captured_src = "\
module
prelude
public import Trusted.MirAst

@[expose] public section

namespace Captured
open Trusted.MirAst

def program : Program :=
  { bodies := [
      { argumentCount := 0
        locals := [.int .i64 false]
        basicBlocks := [
          { statements := [
              .assign { localId := 0, projection := [] }
                (.use (.constant { ty := .int .i64 false, lit := .scalar (BitVec.ofNat 128 0) }))
            ]
            terminator := .return_
            cleanup := false
          }
        ]
        isUnsafe := false
        identity := \"scalar::zero\"
      }
    ]
    entryDefId := 0
    pointerWidthBits := 64
    mirProfileVersion := 1
    scope := .unit
  }

end Captured

end
";
    let captured_path = stage_dir.join("Captured.lean");
    fs::write(&captured_path, captured_src).unwrap();
    modules.push(TargetModule {
        module: "Captured".to_owned(),
        source: captured_path,
        expected_sha256: sha256_bytes(captured_src.as_bytes()),
        role: TargetRole::Capture,
    });

    let spec_path = stage_dir.join("Spec.lean");
    fs::write(&spec_path, spec_src).unwrap();
    modules.push(TargetModule {
        module: "Spec".to_owned(),
        source: spec_path,
        expected_sha256: sha256_bytes(spec_src.as_bytes()),
        role: TargetRole::Specification,
    });

    // The `module`-mode `Expected.lean` that `cargo anneal verify` emits when
    // `Captured` and the specification are modules.
    let expected_src = "\
module
prelude
public import Trusted.MirSemantics
public import Captured
public import Spec

@[expose] public section

namespace Expected
def claim : Prop := _root_.Trusted.MirSemantics.UnitTheorem (_root_.Trusted.MirSemantics.Crate.mk _root_.Captured.program _root_.Spec.specs)
end Expected

end
";
    let expected_path = stage_dir.join("Expected.lean");
    fs::write(&expected_path, expected_src).unwrap();
    modules.push(TargetModule {
        module: "Expected".to_owned(),
        source: expected_path,
        expected_sha256: sha256_bytes(expected_src.as_bytes()),
        role: TargetRole::Expected,
    });

    let proof_path = stage_dir.join("Proof.lean");
    fs::write(&proof_path, proof_src).unwrap();
    modules.push(TargetModule {
        module: "Proof".to_owned(),
        source: proof_path,
        expected_sha256: sha256_bytes(proof_src.as_bytes()),
        role: TargetRole::Proof,
    });

    let zero_hash = "0".repeat(64);
    TargetAuditRequest {
        modules,
        theorem_module: "Proof".to_owned(),
        theorem_name: "Proof.verify".to_owned(),
        expected_module: "Expected".to_owned(),
        expected_declaration: "Expected.claim".to_owned(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".to_owned(),
        subject_declaration: "Captured.program".to_owned(),
        specification_declaration: "Spec.specs".to_owned(),
        allow_sorry_in_proof,
        bindings: TargetBindings {
            request_sha256: zero_hash.clone(),
            capture_sha256: zero_hash.clone(),
            model_manifest_sha256: zero_hash.clone(),
            specification_manifest_sha256: zero_hash,
        },
    }
}

fn new_v435_checker(lean: &Path) -> Checker {
    let mut checker = Checker::new(&repo_root(), Some(lean)).expect("create checker");
    checker.set_allow_unpinned_lean(true);
    checker.set_sandbox_mode(SandboxMode::PreferBwrapOrLandlock);
    checker.set_use_olean_cache(true);
    if let Some(pb) = anneal_testkit::default_prebuilt_dir_for_lean(lean) {
        checker.set_prebuilt_olean_dir(Some(pb));
    }
    checker
}

/// Create a pinned-mode checker for `lean` when it is one of the pinned
/// `LOCKED_LEAN_SHA256` binaries, whose admission requires and authenticates
/// the bundled comparator binaries; returns `None` for any other toolchain
/// (for example an `ANNEAL_LEAN_V435` override naming a newer release).
fn new_pinned_v435_checker(lean: &Path) -> Option<Checker> {
    let digest = cargo_anneal::sha256_file_deref(lean, "fixture").expect("hash lean");
    if !cargo_anneal::LOCKED_LEAN_SHA256.contains(&digest.as_str()) {
        eprintln!("[SKIP pinned] {} is not a pinned Lean binary ({digest})", lean.display());
        return None;
    }
    let mut checker = Checker::new(&repo_root(), Some(lean)).expect("create checker");
    checker.set_sandbox_mode(SandboxMode::PreferBwrapOrLandlock);
    checker.set_use_olean_cache(true);
    if let Some(pb) = anneal_testkit::default_prebuilt_dir_for_lean(lean) {
        checker.set_prebuilt_olean_dir(Some(pb));
    }
    Some(checker)
}

#[path = "ndjson_comparator_e2e/scalar_and_adversarial_proofs.rs"]
mod scalar_and_adversarial_proofs;
#[path = "ndjson_comparator_e2e/stream_completeness_and_unreached_sorry.rs"]
mod stream_completeness_and_unreached_sorry;
#[cfg(unix)]
#[path = "ndjson_comparator_e2e/synthetic_comparator.rs"]
mod synthetic_comparator;
#[path = "ndjson_comparator_e2e/v435_preflight_and_gates.rs"]
mod v435_preflight_and_gates;
