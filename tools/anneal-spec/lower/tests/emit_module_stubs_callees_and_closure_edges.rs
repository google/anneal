// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_spec_lower` Lean emission and capture
//! closure rendering/validation (`emit` and `closure`).

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::parse_capture_json, lower, lower_with, CapturedProgramSummary, Format, Lowered,
    Options, Scope, Source,
};
use serde_json::{json, Value};

fn src(text: &str) -> [Source; 1] {
    [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_ok(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts)
        .unwrap_or_else(|e| panic!("lowering failed:\n{}", e[0].render(sources)))
}

fn parse_cap(text: &str) -> CapturedProgramSummary {
    parse_capture_json(text).unwrap_or_else(|e| panic!("unexpected cap error: {e}"))
}

fn has_all(hay: &str, needles: &[&str]) {
    for n in needles {
        assert!(hay.contains(n), "missing expected fragment:\n{n}\nin:\n{hay}");
    }
}

fn parse_ret_ty(id: &str, ty_json: &str) -> Result<String, String> {
    let doc = format!(
        "{{\"scope\":\"crate\",\"bodies\":[{{\"identity\":\"{id}\",\
         \"is_unsafe\":false,\"arg_count\":0,\"local_tys\":[{ty_json}]}}]}}"
    );
    parse_cap(&doc).bodies[0].signature.clone().map(|s| s.ret_lean)
}

fn assert_ty_ok(ty_json: &str, expected_lean: &str) {
    assert_eq!(parse_ret_ty("p", ty_json).expect("valid sig"), expected_lean);
}

fn assert_ret_ty_err(ty_json: &str, needle: &str) {
    let err = parse_ret_ty("bad", ty_json).expect_err("expected return type error");
    assert!(err.contains("capture body `rust-path-v1::bad` return type:"), "got: {err}");
    assert!(err.contains(needle), "missing {needle:?} in: {err}");
}

fn assert_cap_err(doc: &str, needle: &str) {
    let err = parse_capture_json(doc).expect_err("expected capture JSON parse failure");
    assert!(err.contains(needle), "missing {needle:?} in: {err}");
}

#[test]
fn v1_v2_module_runtime_defs_helpers_contracts_and_waiver() {
    let s = src("external_spec! {
        #[pure] fn zero_tag() -> usize { 42 }
        #[pure] fn in_bounds(x: i32, ok: bool) -> bool { ok && x >= 0 }
        #[vacuous_ok(reason = \"  line1   line2  \")]
        #[spec(terminates, no_panic, max_steps = n + 4, claim = \"demo_claim\",
               safety_requires(flag && in_bounds(k, flag)),
               requires(n > zero_tag()), ensures(|ret| ret >= 0))]
        unsafe fn checked(flag: bool, n: usize, k: i32) -> i32;
    }");

    let v1 = lower(&s).unwrap_or_else(|e| panic!("V1 failed: {}", e[0].render(&s)));
    assert!(v1.module_path.is_none() && v1.outputs().len() == 3);
    assert!(v1.spec_lean.starts_with("-- Copyright 2026 The Fuchsia Authors\n"));
    assert!(!v1.spec_lean.contains("public import") && !v1.spec_lean.contains("@[expose]"));
    assert!(v1.spec_lean.ends_with("end Spec\n") && !v1.spec_lean.ends_with("end\n"));
    has_all(
        &v1.spec_lean,
        &[
            "\nprelude\nimport Trusted.MirSemantics\nimport Trusted.Framework.Bridge\n",
            "noncomputable def specInt : Val \u{2192} Int\n  \
             | .scalar _s__anneal => scalarAsInt _s__anneal",
            "noncomputable def specNat : Val \u{2192} Nat\n  \
             | .scalar _s__anneal => (scalarAsInt _s__anneal).toNat",
            "noncomputable def specBool : Val \u{2192} Bool\n  \
             | .bool _b__anneal => _b__anneal\n  | _ => false",
            "noncomputable def specArg (_q__anneal : Query) (_i__anneal : Nat) : Val :=\n  \
             match Trusted.MirSemantics.getElem? _q__anneal.args _i__anneal with\n  \
             | some _v__anneal => _v__anneal\n  | none => .unit",
            "deterministic MIR small steps (`Step`)",
            "Step _p__anneal _s__anneal (.done _out__anneal)",
            "Step _p__anneal _s__anneal (.step _sNext__anneal)",
            "ValidEntryArgs _body__anneal _args__anneal",
            "initState (entryProgForBody _p__anneal _defId__anneal)",
            "noncomputable def contractTerminalPost",
            "_c__anneal.effects.noUnwind = false",
            "_c__anneal.effects.noAbort = false",
            "noncomputable def pure_zero_tag : Int :=",
            "noncomputable def pure_in_bounds \
             (\u{00ab}x\u{00bb} : Int) (\u{00ab}ok\u{00bb} : Prop) : Prop :=",
            "noncomputable def fn0_safety (_q__anneal : Query) : Prop :=",
            "noncomputable def fn0_pre (_q__anneal : Query) : Prop :=",
            "noncomputable def fn0_post (_q__anneal : Query)",
            "Deterministic MIR small-step bound of `checked`",
            "noncomputable def fn0_max_steps (_q__anneal : Query) : Nat :=",
            "  safetyPre := fn0_safety\n  behaviorPre := fn0_pre\n  postReturn := fn0_post\n  \
             effects := { terminates := true, noUnwind := true, noAbort := true }",
            "-- vacuous_ok: line1 line2\n    { identity := fn0_id, sig := fn0_sig, \
             contract := fn0_contract, requireInhabited := false }",
            "claimShapes := [.forallSafety, .termination]",
            "gaps := .selectedUnitScope :: .waivedInhabitation fn0_id :: \
             defaultMirDownstreamGaps",
            "stepBounds := fun _p__anneal => [\n    entrySatisfiesStepBound _p__anneal \
             fn0_id fn0_sig fn0_contract fn0_max_steps\n  ]",
        ],
    );
    let sm: Value = serde_json::from_str(&v1.span_map).expect("valid span map JSON");
    assert_eq!(sm["schema_version"], 1);
    assert_eq!(sm["columns"], "1-based Unicode scalar values");
    assert!(!sm["entries"].as_array().expect("entries array").is_empty());

    let opts_v2 = Options {
        format: Format::V2Module,
        crate_slug: Some("demo_crate".into()),
        claim: Some("demo_claim".into()),
        scope: Scope::Unit,
        ..Options::default()
    };
    let v2 = lower_ok(&s, &opts_v2);
    assert_eq!(v2.module_path.as_deref(), Some("Specs/demo_crate/demo_claim.lean"));
    assert!(v2.span_map.is_empty());
    assert_eq!(v2.outputs().len(), 2);
    let v2_hdr = "\nmodule\nprelude\npublic import Trusted.MirSemantics\n\
                  public import Trusted.Framework.Bridge\n\n@[expose] public section\n";
    let v2_end = "end Specs.\u{00ab}demo_crate\u{00bb}.\u{00ab}demo_claim\u{00bb}\n\nend\n";
    assert!(v2.spec_lean.contains(v2_hdr));
    assert!(v2.spec_lean.contains("Specs.\u{00ab}demo_crate\u{00bb}.\u{00ab}demo_claim\u{00bb}\n"));
    assert!(v2.spec_lean.ends_with(v2_end));

    let c: Value = serde_json::from_str(&v2.spec_closure).expect("valid closure JSON");
    let root = &c["root_spec_module"];
    assert_eq!(root["module"], "Specs.demo_crate.demo_claim");
    assert_eq!(root["trailing_newline"], true);
    assert_eq!(root["lines"].as_array().unwrap().len(), v2.spec_lean.lines().count());
    assert_eq!(root["sha256"].as_str().unwrap().len(), 64);
    assert_eq!(c["imported_spec_modules"], json!({}));
    assert_eq!(c["envelope_summary"]["claim_shapes"], json!(["forallSafety", "termination"]));
    assert_eq!(c["envelope_summary"]["has_step_bounds"], true);
    let gaps = c["envelope_summary"]["gaps"].as_array().expect("gaps array");
    assert!(gaps.contains(&json!("selectedUnitScope")));
    assert!(gaps.contains(&json!("waivedInhabitation(rust-path-v1::checked)")));
    let ds = c["user_declarations"].as_array().unwrap();
    assert!(!ds.is_empty() && ds.iter().all(|d| d["module"] == "Specs.demo_crate.demo_claim"));
    assert!(ds.windows(2).all(|w| w[0]["name"].as_str() <= w[1]["name"].as_str()));
}

#[test]
fn minimal_baseline_omits_optional_defs_and_fields() {
    let s = src("external_spec! { #[spec(may_diverge, ensures(|_r| true))] fn plain(); }");
    let opts = Options { scope: Scope::Crate, ..Options::default() };
    let lowered = lower_ok(&s, &opts);
    for item in ["def specInt", "def specNat", "def specBool", "def specArg", "reachesDoneWithin"] {
        assert!(!lowered.spec_lean.contains(item), "unexpected {item}");
    }
    for item in [
        "contractTerminalPost",
        "entrySatisfiesStepBound",
        "stepBounds",
        "safetyPre",
        "behaviorPre",
        "requireInhabited := false",
        "selectedUnitScope",
    ] {
        assert!(!lowered.spec_lean.contains(item), "unexpected {item}");
    }
    assert!(lowered.spec_lean.contains("terminates := false, noUnwind := true, noAbort := true"));
    assert!(lowered.spec_lean.contains("claimShapes := [.forallSafety]"));
    assert!(lowered.spec_lean.contains("gaps := defaultMirDownstreamGaps"));
    let c: Value = serde_json::from_str(&lowered.spec_closure).expect("valid closure JSON");
    assert_eq!(c["envelope_summary"]["has_step_bounds"], false);
    assert_eq!(c["envelope_summary"]["claim_shapes"], json!(["forallSafety"]));
}

#[test]
fn profile_v2_capture_stubs_unannotated_callees_and_gaps() {
    let s = src("external_spec! { #[spec(max_steps = 3, ensures(|r| r >= 0))] fn tgt() -> i32; }");
    let cap = parse_cap(
        "{\"program\":{\"scope\":{\"kind\":\"selected_unit\"},\"mir_profile_version\":2,\
         \"bodies\":[{\"identity\":\"tgt\",\"is_unsafe\":false,\"arg_count\":0,\"local_tys\":\
         [{\"kind\":\"int\",\"width\":\"i32\",\"signed\":true}]},{\"identity\":\"helper_safe\",\
         \"is_unsafe\":false,\"arg_count\":1,\"local_tys\":[{\"kind\":\"unit\"},{\"kind\":\
         \"raw_ptr\",\"mutability\":\"mut\",\"pointee\":{\"kind\":\"int\",\"width\":\"i32\",\
         \"signed\":true}}]},{\"identity\":\"ext_stub\",\"is_unsafe\":true,\"is_external\":true,\
         \"arg_count\":0,\"local_tys\":[{\"kind\":\"bool\"}]}]}}",
    );
    assert_eq!(cap.scope, Scope::Unit);
    assert_eq!(cap.mir_profile_version, 2);

    let opts = Options { scope: Scope::Unit, capture: Some(cap), ..Options::default() };
    let lowered = lower_ok(&s, &opts);
    has_all(
        &lowered.spec_lean,
        &[
            "Profile v2 MIR small steps (`StepV2`)",
            "StepV2 _p__anneal _s__anneal (.done _out__anneal)",
            "StepV2 _p__anneal _s__anneal (.step _sNext__anneal)",
            "ValidEntryArgsV2 _body__anneal _q__anneal",
            "initStateV2 (entryProgForBody _p__anneal _defId__anneal)",
            "Unannotated safe callee `helper_safe`",
            "def callee0_id : String :=\n  \"rust-path-v1::helper_safe\"",
            "def callee0_sig : MirSignature :=",
            "noncomputable def callee0_contract :\n    \
             Trusted.Framework.FnContract Query Val CallerMemory := {\n  \
             effects := { terminates := false, noUnwind := false, noAbort := false }\n}",
            "Assumed external stub `ext_stub`",
            "def stub0_id : String :=\n  \"rust-path-v1::ext_stub\"",
            "def stub0_sig : MirSignature :=",
            "noncomputable def stub0_contract :\n    \
             Trusted.Framework.FnContract Query Val CallerMemory := {\n  \
             effects := { terminates := false, noUnwind := false, noAbort := false }\n}",
            "stubs := [\n    { identity := stub0_id, sig := stub0_sig, \
             contract := stub0_contract }\n  ]",
            "gaps := .selectedUnitScope :: .unbridgedSemantics \"mir_profile_v2\" :: \
         .callerMemoryThreadIsolation \"mir_profile_v2\" :: \
         .callerRawPtrAliasing \"mir_profile_v2\" :: \
         .unverifiedDownstream \"uninspected_stub_body\" :: \
         .assumedExternalCallee stub0_id :: mirProfileV2ModelGaps",
        ],
    );

    let c: Value = serde_json::from_str(&lowered.spec_closure).expect("valid closure JSON");
    assert_eq!(c["envelope_summary"]["stubs"], json!(["rust-path-v1::ext_stub"]));
    let entries = c["envelope_summary"]["entries"].as_array().expect("entries array");
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[1]["identity"], "rust-path-v1::helper_safe");
    assert_eq!(entries[1]["no_abort"], false);
    assert_eq!(c["non_normative_context"]["expanded_contracts"][1]["signature"], "fn helper_safe");
    let gaps = c["envelope_summary"]["gaps"].as_array().expect("gaps array");
    for tag in ["selectedUnitScope", "unbridgedSemantics(mir_profile_v2)"] {
        assert!(gaps.contains(&json!(tag)), "missing gap tag {tag}");
    }
    for tag in [
        "callerMemoryThreadIsolation(mir_profile_v2)",
        "callerRawPtrAliasing(mir_profile_v2)",
        "assumedExternalCallee(rust-path-v1::ext_stub)",
        "panicRuntimeAbstraction(mir_profile_v2)",
        "unverifiedDownstream(uninspected_stub_body)",
    ] {
        assert!(gaps.contains(&json!(tag)), "missing gap tag {tag}");
    }
}

#[test]
fn capture_json_scopes_and_all_supported_types() {
    for (doc, exp_scope, exp_ver) in [
        (r#"{"bodies":[]}"#, Scope::Unit, 1),
        (r#"{"scope":"crate","bodies":[]}"#, Scope::Crate, 1),
        (r#"{"scope":"unit","bodies":[]}"#, Scope::Unit, 1),
        (r#"{"scope":"selected_unit","bodies":[]}"#, Scope::Unit, 1),
        (r#"{"scope":{"kind":"crate"},"bodies":[]}"#, Scope::Crate, 1),
        (r#"{"scope":{"kind":"unit"},"bodies":[]}"#, Scope::Unit, 1),
        (r#"{"program":{"scope":"crate","mir_profile_version":2,"bodies":[]}}"#, Scope::Crate, 2),
    ] {
        let cap = parse_cap(doc);
        assert_eq!(cap.scope, exp_scope);
        assert_eq!(cap.mir_profile_version, exp_ver);
    }

    for k in ["bool", "char", "ordering", "unit", "never", "str"] {
        assert_ty_ok(&format!(r#"{{"kind":"{k}"}}"#), &format!(".{k}"));
    }
    for (k, c) in [("slice", ".slice"), ("vec", ".vec"), ("range_to", ".rangeTo")] {
        assert_ty_ok(
            &format!(r#"{{"kind":"{k}","elem":{{"kind":"unit"}}}}"#),
            &format!("{c} (.unit)"),
        );
    }
    for (k, c) in [("range_from", ".rangeFrom"), ("range", ".range"), ("option", ".option")] {
        assert_ty_ok(
            &format!(r#"{{"kind":"{k}","elem":{{"kind":"unit"}}}}"#),
            &format!("{c} (.unit)"),
        );
    }
    for (w, s) in [("i16", true), ("i64", false), ("i128", true), ("isize", false)] {
        let j = format!(r#"{{"kind":"int","width":"{w}","signed":{s}}}"#);
        assert_ty_ok(&j, &format!(".int .{w} {s}"));
    }
    for m in ["shared", "not", "imm"] {
        let j = format!(r#"{{"kind":"ref","mutability":"{m}","pointee":{{"kind":"unit"}}}}"#);
        assert_ty_ok(&j, ".ref .shared (.unit)");
    }
    for (j, e) in [
        (r#"{"kind":"array","elem":{"kind":"unit"},"len":4}"#, ".array (.unit) 4"),
        (r#"{"kind":"box","pointee":{"kind":"unit"}}"#, ".box (.unit)"),
        (r#"{"kind":"tuple","fields":[{"kind":"unit"}]}"#, ".tuple [.unit]"),
        (
            r#"{"kind":"overflow_pair","width":"i32","signed":false}"#,
            ".tuple [.int .i32 false, .bool]",
        ),
        (
            r#"{"kind":"raw_ptr","mutability":"mut","pointee":{"kind":"unit"}}"#,
            ".rawPtr .mut (.unit)",
        ),
        (
            r#"{"kind":"rec_adt","id":9,"defn":{"kind":"rec_self","id":9}}"#,
            ".recAdt 9 (.recSelf 9)",
        ),
        (
            r#"{"kind":"struct","layout":{"id":3,"size":1,"align_log2":0,"field_offsets":[0]},
               "fields":[{"kind":"int","width":"i8","signed":false}]}"#,
            ".struct_ (StructLayout.mk 3 1 0 [0]) [.int .i8 false]",
        ),
        (
            r#"{"kind":"enum","id":1,"discr_width":"i8","discr_signed":false,
               "tag_repr":{"kind":"zero_sized"},"discriminants":[0,"18446744073709551616"]}"#,
            ".enum { id := 1, discrWidth := .i8, discrSigned := false, \
             tagRepr := .zeroSized, discriminants := [0, 18446744073709551616] }",
        ),
        (
            r#"{"kind":"enum","id":1,"discr_width":"i8","discr_signed":false,
               "tag_repr":{"kind":"scalar","width":"i32","signed":true},"discriminants":[7]}"#,
            ".enum { id := 1, discrWidth := .i8, discrSigned := false, \
             tagRepr := .scalar .i32 true, discriminants := [7] }",
        ),
    ] {
        assert_ty_ok(j, e);
    }
}

#[test]
fn capture_json_error_paths_fail_closed() {
    let big_ver = format!(r#"{{"mir_profile_version":{},"bodies":[]}}"#, u64::MAX);
    let fb = r#"{"bodies":[{"identity":"f","is_unsafe":false"#;
    for (doc, msg) in [
        (big_ver.as_str(), "invalid mir_profile_version in capture JSON"),
        ("{bad", "invalid capture JSON:"),
        (r#"{"scope":{"kind":"bad"},"bodies":[]}"#, "unsupported capture scope kind"),
        (r#"{"scope":123,"bodies":[]}"#, "unsupported capture scope"),
        (r#"{"mir_profile_version":"2","bodies":[]}"#, "invalid mir_profile_version"),
        (r#"{"scope":"crate"}"#, "capture JSON missing `bodies` array"),
        (r#"{"bodies":[{"identity":""}]}"#, "capture body #0 missing non-empty `identity`"),
        (r#"{"bodies":[{"identity":"f"}]}"#, "missing boolean `is_unsafe`"),
        (r#"{"bodies":[{"identity":"f","is_unsafe":false}]}"#, "missing `arg_count`"),
    ] {
        assert_cap_err(doc, msg);
    }
    for (tail, msg) in [
        (r#","is_external":"y"}]}"#, "non-boolean `is_external`"),
        (r#","arg_count":0}]}"#, "missing `local_tys` array"),
        (r#","arg_count":1,"local_tys":[{"kind":"unit"}]}]}"#, "has 1 local_tys"),
    ] {
        assert_cap_err(&format!("{fb}{tail}"), msg);
    }

    let p_err = r#"{"bodies":[{"identity":"p","is_unsafe":false,"arg_count":1,
                    "local_tys":[{"kind":"unit"},{"kind":"bad"}]}]}"#;
    let err = parse_cap(p_err).bodies[0].signature.as_ref().unwrap_err().clone();
    has_all(&err, &["capture body `rust-path-v1::p` param #0:", "captured MIR type kind `bad`"]);

    for k in ["slice", "array", "vec", "range_to", "range_from", "range", "option"] {
        assert_ret_ty_err(&format!(r#"{{"kind":"{k}"}}"#), "missing `elem`");
    }
    for (k, f) in [("box", "pointee"), ("rec_adt", "id"), ("rec_self", "id")] {
        assert_ret_ty_err(&format!(r#"{{"kind":"{k}"}}"#), &format!("{k} type missing `{f}`"));
    }
    for (k, f) in [("tuple", "fields"), ("struct", "layout"), ("enum", "id")] {
        assert_ret_ty_err(&format!(r#"{{"kind":"{k}"}}"#), &format!("{k} type missing `{f}`"));
    }
    let st = r#"{"kind":"struct","layout":{"id":1,"size":0,"align_log2":0"#;
    let eb = r#"{"kind":"enum","id":1,"discr_width":"i8","discr_signed":false"#;
    let zs = r#""tag_repr":{"kind":"zero_sized"}"#;
    let sc = r#""tag_repr":{"kind":"scalar","width":"i8"}"#;
    for (ty, msg) in [
        (r#"{}"#, "missing `kind`"),
        (r#"{"kind":"int","width":"i256","signed":true}"#, "unknown integer width"),
        (r#"{"kind":"int","width":"i8"}"#, "int type missing `signed`"),
        (r#"{"kind":"overflow_pair","width":"i8"}"#, "overflow_pair missing `signed`"),
        (r#"{"kind":"ref","mutability":"x","pointee":{"kind":"unit"}}"#, "unknown mutability"),
        (r#"{"kind":"ref","mutability":"shared"}"#, "ref type missing `pointee`"),
        (r#"{"kind":"raw_ptr","mutability":"mut"}"#, "raw_ptr type missing `pointee`"),
        (r#"{"kind":"array","elem":{"kind":"unit"}}"#, "array type missing `len`"),
        (r#"{"kind":"rec_adt","id":1}"#, "rec_adt type missing `defn`"),
        (r#"{"kind":"struct","layout":{}}"#, "struct layout missing `id`"),
        (r#"{"kind":"struct","layout":{"id":1}}"#, "struct layout missing `size`"),
        (r#"{"kind":"struct","layout":{"id":1,"size":0}}"#, "struct layout missing `align_log2`"),
        (r#"{"kind":"enum","id":1,"discr_width":"i8"}"#, "enum type missing `discr_signed`"),
        (r#"{"kind":"enum","id":1,"discr_width":"i8","discr_signed":false}"#, "missing `tag_repr`"),
    ] {
        assert_ret_ty_err(ty, msg);
    }
    for (ty, msg) in [
        (format!("{st}}}}}"), "missing `field_offsets`"),
        (format!(r#"{st},"field_offsets":["x"]}}}}"#), "invalid struct field offset"),
        (format!(r#"{st},"field_offsets":[]}}}}"#), "struct type missing `fields`"),
        (format!(r#"{st},"field_offsets":[0]}},"fields":[]}}"#), "1 field_offsets"),
        (format!("{eb},{zs}}}"), "enum type missing `discriminants`"),
        (format!(r#"{eb},"tag_repr":{{}},"discriminants":[0]}}"#), "missing `kind`"),
        (format!(r#"{eb},"tag_repr":{{"kind":"other"}},"discriminants":[0]}}"#), "kind `other`"),
        (format!(r#"{eb},{sc},"discriminants":[0]}}"#), "scalar enum tag_repr missing `signed`"),
        (format!(r#"{eb},{zs},"discriminants":["12x"]}}"#), "discriminant string"),
        (format!(r#"{eb},{zs},"discriminants":[""]}}"#), "discriminant string"),
        (format!(r#"{eb},{zs},"discriminants":[true]}}"#), "discriminant true"),
    ] {
        assert_ret_ty_err(&ty, msg);
    }
}
