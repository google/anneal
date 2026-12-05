// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_spec_lower` `emit` span mapping, doc-comment
//! wrapping, pure `Int`/`Prop` binders, `mir_ty` widths, V2 step bounds, and
//! `Format::V2Specs` contract emission.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    lower_with, CapturedBodySummary, CapturedProgramSummary, CapturedSignature, Format, Lowered,
    Options, Scope, Source,
};
use serde_json::Value;

fn single_source(text: &str) -> [Source; 1] {
    [Source { label: "spec.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_checked(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts)
        .unwrap_or_else(|errs| panic!("lowering failed:\n{}", errs[0].render(sources)))
}

fn assert_contains_all(context: &str, haystack: &str, needles: &[&str]) {
    for needle in needles {
        assert!(
            haystack.contains(needle),
            "{context}: missing expected fragment:\n{needle}\nin:\n{haystack}"
        );
    }
}

fn make_captured_body(
    def_id: usize,
    path: &str,
    is_unsafe: bool,
    is_external: bool,
    params_lean: Vec<&str>,
    ret_lean: &str,
) -> CapturedBodySummary {
    CapturedBodySummary {
        def_id,
        identity: format!("rust-path-v1::{path}"),
        is_unsafe,
        is_external,
        signature: Ok(CapturedSignature {
            params_lean: params_lean.into_iter().map(str::to_owned).collect(),
            ret_lean: ret_lean.to_owned(),
        }),
        has_raw_ptr_local: false,
    }
}

#[test]
fn span_map_columns_multibyte_utf8_and_doc_wrap_boundary() {
    // Prefix with multi-byte UTF-8 scalars on line 1 (`\u{00e9}`, `\u{03b1}`)
    // so byte offsets exceed 1-based Unicode scalar columns.
    let src_text = "/* \u{00e9}\u{03b1} */ #[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))] \
                    fn utf8_tagged(x: u8) -> u8 { x }\n";
    let sources = single_source(src_text);
    let lowered = lower_checked(&sources, &Options::default());
    let spec_lines: Vec<&str> = lowered.spec_lean.lines().collect();
    let span_doc: Value = serde_json::from_str(&lowered.span_map).expect("parse spec_span_map");
    let entries = span_doc["entries"].as_array().expect("span entries array");
    assert!(!entries.is_empty(), "expected non-empty span_map entries");

    for entry in entries {
        let decl_name = entry["lean_decl"].as_str().expect("lean_decl");
        let start = entry["lean_line_start"].as_u64().expect("lean_line_start") as usize;
        let end = entry["lean_line_end"].as_u64().expect("lean_line_end") as usize;
        assert!(start >= 1 && end >= start && end <= spec_lines.len(), "{decl_name}");
        let slice = &spec_lines[start - 1..end];
        assert!(
            slice[0].starts_with("/-- ")
                || slice[0].starts_with("noncomputable def ")
                || slice[0].starts_with("def "),
            "{decl_name}: unexpected start line {:?}",
            slice[0]
        );
        let short = decl_name.rsplit('.').next().expect("short decl");
        assert!(
            slice.iter().any(|l| l.contains(short)),
            "{decl_name}: span lines {start}..={end} missing decl header"
        );
        // Following line (after `end`) must be blank or the closing `end Spec`.
        let next_line = spec_lines.get(end).copied().unwrap_or("");
        assert!(
            next_line.is_empty() || next_line == "end Spec",
            "{decl_name}: lean_line_end={end} followed by unexpected line {next_line:?}"
        );

        let rust = &entry["rust"];
        let start_byte = rust["start_byte"].as_u64().expect("start_byte") as usize;
        let end_byte = rust["end_byte"].as_u64().expect("end_byte") as usize;
        assert_eq!(rust["lo_line"].as_u64(), Some(1), "{decl_name}");
        assert_eq!(rust["hi_line"].as_u64(), Some(1), "{decl_name}");
        let expected_lo_col = src_text[..start_byte].chars().count() + 1;
        let expected_hi_col = src_text[..end_byte].chars().count() + 1;
        assert_eq!(
            rust["lo_col"].as_u64(),
            Some(expected_lo_col as u64),
            "{decl_name}: lo_col mismatch"
        );
        assert_eq!(
            rust["hi_col"].as_u64(),
            Some(expected_hi_col as u64),
            "{decl_name}: hi_col mismatch"
        );
    }

    // The path word follows a 21-column prefix (`/-- MIR signature of `) and
    // adds 6 characters, so len 53 ends at col 80 and len 54 would reach col
    // 81 (wraps).
    let path_53 = format!("m_{}", "a".repeat(51));
    let path_54 = format!("m_{}", "b".repeat(52));
    assert_eq!(path_53.len(), 53);
    assert_eq!(path_54.len(), 54);
    let doc_src = single_source(&format!(
        "anneal::external_spec! {{\n\
         #[spec(ensures(|r| r == 0))] fn {path_53}() -> u8;\n\
         #[spec(ensures(|r| r == 0))] fn {path_54}() -> u8;\n\
         }}"
    ));
    let wrapped = lower_checked(&doc_src, &Options::default());
    let line_80 = format!("/-- MIR signature of `{path_53}`. -/");
    let wrapped_81 = format!("/-- MIR signature of\n`{path_54}`. -/");
    assert_eq!(line_80.len(), 80);
    assert_contains_all("doc wrap 80 vs 81", &wrapped.spec_lean, &[&line_80, &wrapped_81]);
}

#[test]
fn helper_prop_int_mir_widths_and_captured_unsafe_stub_edges() {
    let sources = single_source(
        "anneal::external_spec! {
            #[pure] fn int_id(n: i32) -> i32 { n }
            #[pure] fn bool_flag(b: bool) -> bool { b }
            #[spec(requires(a > 0 && bool_flag(int_id(0) == 0)), ensures(|r| r == d))]
            fn widths_16_64(a: i16, b: u16, c: i64, d: u64) -> u64;
            #[spec(ensures(|r| r == 1))]
            fn widths_32_128(a: i32, b: u32, c: i128, d: u128) -> u128;
        }
        #[cfg_attr(anneal, anneal::spec(ensures(|r| r == 0)))]
        fn caller_entry() -> u16 { 0 }",
    );

    let capture = CapturedProgramSummary {
        scope: Scope::Crate,
        mir_profile_version: 1,
        bodies: vec![
            make_captured_body(
                0,
                "widths_16_64",
                false,
                false,
                vec![".int .i16 true", ".int .i16 false", ".int .i64 true", ".int .i64 false"],
                ".int .i64 false",
            ),
            make_captured_body(
                1,
                "widths_32_128",
                false,
                false,
                vec![".int .i32 true", ".int .i32 false", ".int .i128 true", ".int .i128 false"],
                ".int .i128 false",
            ),
            make_captured_body(2, "caller_entry", false, false, vec![], ".int .i16 false"),
            make_captured_body(
                3,
                "safe_callee",
                false,
                false,
                vec![".int .i16 false"],
                ".int .i16 false",
            ),
            make_captured_body(
                4,
                "unsafe_stub",
                true,
                true,
                vec![".int .i64 true"],
                ".int .i64 false",
            ),
        ],
    };
    let opts = Options { scope: Scope::Crate, capture: Some(capture), ..Options::default() };
    let lowered = lower_checked(&sources, &opts);

    assert_contains_all(
        "pure binders, mir_ty widths, and captured stub unsafety",
        &lowered.spec_lean,
        &[
            "noncomputable def pure_int_id (\u{00ab}n\u{00bb} : Int) : Int :=",
            "noncomputable def pure_bool_flag (\u{00ab}b\u{00bb} : Prop) : Prop :=",
            "params := [.int .i16 true, .int .i16 false, .int .i64 true, .int .i64 false], \
             ret := .int .i64 false",
            "params := [.int .i32 true, .int .i32 false, .int .i128 true, .int .i128 false], \
             ret := .int .i128 false",
            "def callee0_sig : MirSignature :=\n  \
             { isUnsafe := false, abi := .rust, params := [.int .i16 false], \
             ret := .int .i16 false }",
            "def stub0_sig : MirSignature :=\n  \
             { isUnsafe := true, abi := .rust, params := [.int .i64 true], \
             ret := .int .i64 false }",
        ],
    );
}

#[test]
fn profile_v1_v2_reaches_done_within_and_entry_step_bound() {
    let sources = single_source(
        "#[cfg_attr(anneal, anneal::spec(max_steps = n + 2, ensures(|ret| ret == n)))]
         fn bounded(n: usize) -> usize { n }",
    );
    let capture_v2 = CapturedProgramSummary {
        scope: Scope::Unit,
        mir_profile_version: 2,
        bodies: vec![make_captured_body(
            0,
            "bounded",
            false,
            false,
            vec![".int .isize false"],
            ".int .isize false",
        )],
    };
    let v1_over_v2 = lower_checked(
        &sources,
        &Options {
            format: Format::V1,
            scope: Scope::Unit,
            capture: Some(capture_v2.clone()),
            ..Options::default()
        },
    );
    let v2_specs = lower_checked(
        &sources,
        &Options {
            format: Format::V2Specs,
            scope: Scope::Unit,
            capture: Some(capture_v2),
            ..Options::default()
        },
    );

    assert_contains_all(
        "V1 over Profile v2 reachesDoneWithin & entrySatisfiesStepBound",
        &v1_over_v2.spec_lean,
        &[
            "noncomputable def specNat : Val \u{2192} Nat\n  \
             | .scalar _s__anneal => (scalarAsInt _s__anneal).toNat\n  \
             | _ => 0",
            "@Nat.rec (fun _ => State \u{2192} Prop)\n    \
             (fun _ => False)",
            "StepV2 _p__anneal _s__anneal (.done _out__anneal) \u{2227}",
            "_post__anneal _out__anneal) \u{2228}\n      \
             (\u{2203} _sNext__anneal : State,",
            "StepV2 _p__anneal _s__anneal (.step _sNext__anneal) \u{2227}",
            "stringBeq _body__anneal.identity _identity__anneal = true \u{2227}",
            "bodyMatchesMirSignature _body__anneal _sig__anneal = true \u{2227}",
            "_c__anneal.effectiveBehaviorPre _body__anneal.isUnsafe _q__anneal \u{2192}",
        ],
    );
    assert!(
        !v1_over_v2.spec_lean.contains("Step _p__anneal"),
        "Profile v2 reachesDoneWithin must emit StepV2, not Step:\n{}",
        v1_over_v2.spec_lean
    );
    assert_contains_all(
        "V2Specs reachesDoneWithin base and step disjunction",
        &v2_specs.spec_lean,
        &[
            "@Nat.rec (fun _ => State \u{2192} Prop)\n    \
             (fun _ => False)",
            "StepV2 _p__anneal _s__anneal (.done _out__anneal) \u{2227}",
            "_post__anneal _out__anneal) \u{2228}\n      \
             (\u{2203} _sNext__anneal : State,",
            "StepV2 _p__anneal _s__anneal (.step _sNext__anneal) \u{2227}",
        ],
    );
}

#[test]
fn format_v2_specs_sig_bounds_def_id_pre_safety_and_vacuous_ok() {
    let sources = single_source(
        "#[cfg_attr(anneal, anneal::spec(
             max_steps = 10,
             requires(x > 0),
             ensures(|r| r >= x)
         ))]
         fn safe_checked(x: i32) -> i32 { x }

         #[cfg_attr(anneal, anneal::vacuous_ok(reason = \"  first   second  \"))]
         #[cfg_attr(anneal, anneal::spec(ensures(|r| r == y)))]
         unsafe fn unsafe_post_only(y: u8) -> u8 { y }

         #[cfg_attr(anneal, anneal::spec(
             safety_requires(y > 1),
             ensures(|r| r == y)
         ))]
         unsafe fn unsafe_with_safety(y: u8) -> u8 { y }",
    );
    let capture_v2 = CapturedProgramSummary {
        scope: Scope::Unit,
        mir_profile_version: 2,
        bodies: vec![
            make_captured_body(0, "unrelated_first", false, false, vec![], ".unit"),
            make_captured_body(
                1,
                "safe_checked",
                false,
                false,
                vec![".int .i32 true"],
                ".int .i32 true",
            ),
            make_captured_body(
                2,
                "unsafe_post_only",
                true,
                false,
                vec![".int .i8 false"],
                ".int .i8 false",
            ),
            make_captured_body(
                3,
                "unsafe_with_safety",
                true,
                false,
                vec![".int .i8 false"],
                ".int .i8 false",
            ),
        ],
    };
    let lowered = lower_checked(
        &sources,
        &Options {
            format: Format::V2Specs,
            scope: Scope::Unit,
            capture: Some(capture_v2),
            ..Options::default()
        },
    );

    let span_doc: Value = serde_json::from_str(&lowered.span_map).expect("parse V2Specs span_map");
    let entries = span_doc["entries"].as_array().expect("V2Specs span entries");
    let decls: Vec<&str> = entries.iter().filter_map(|e| e["lean_decl"].as_str()).collect();
    for expected_decl in ["Spec.fn0_id", "Spec.fn0_defId", "Spec.fn0_contract"] {
        assert!(
            decls.contains(&expected_decl),
            "V2Specs span_map missing {expected_decl} in {decls:?}"
        );
    }

    assert_contains_all(
        "Format::V2Specs runtime defs, DefId, preconditions, safety, and vacuous_ok",
        &lowered.spec_lean,
        &[
            "((_body__anneal.locals.drop 1).take _body__anneal.argumentCount)",
            "| [] => False",
            "ValidEntryArgsV2 _body__anneal _q__anneal \u{2192}\n    \
             _contract__anneal.behaviorPre _q__anneal \u{2192}\n    \
             \u{2203} _s0__anneal : State,\n      \
             initStateV2 (entryProgForBody _p__anneal _defId__anneal)",
            "bodyMatchesSpecSigV2 _body__anneal false [.int .i32 true] (.int .i32 true)",
            "bodyMatchesSpecSigV2 _body__anneal true [.int .i8 false] (.int .i8 false)",
            "bodySatisfiesSafeStepBoundV2 _p__anneal fn0_defId _body__anneal fn0_contract \
             fn0_max_steps",
            "def fn0_defId : DefId :=\n  1",
            "noncomputable def fn0_pre (_q__anneal : Query) : Prop :=\n  \
             ((specInt (specArg _q__anneal 0)) > (0 : Int))",
            "def fn1_defId : DefId :=\n  2",
            "noncomputable def fn1_contract : SafeContractV2 := {\n  \
             behaviorPre := fun _ => True",
            "-- vacuous_ok: first second\n",
            "noncomputable def fn0_nonVacuous (_body__anneal : Body) : Prop :=",
            "noncomputable def fn2_safety (_q__anneal : Query) : Prop :=",
            "noncomputable def fn2_contract : SafeContractV2 := {\n  \
             behaviorPre := fn2_safety",
            "match Trusted.MirSemantics.getElem? _p__anneal.bodies fn0_defId with\n  \
             | none => False",
        ],
    );
    assert!(
        !lowered.spec_lean.contains("fn1_safety"),
        "unsafe fn without safety_pre must not emit fn1_safety:\n{}",
        lowered.spec_lean
    );
    assert!(
        !lowered.spec_lean.contains("fn1_nonVacuous"),
        "vacuous_ok item must omit fn1_nonVacuous:\n{}",
        lowered.spec_lean
    );
}
