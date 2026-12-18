// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering Lean char-literal and guillemet-escaped
//! identifier parsing, balanced-parenthesis and binder-guard filtering on
//! `post_return`, duplicate `specification_envelope` and bound
//! `envelope_summary` mergers, and unwind-mode termination resolution.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{RenderInputs, build_statement, sha256::sha256_hex};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-parse-env-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().unwrap().join(p);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture_pair() -> (Value, Value) {
    let r = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let i = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    (r, i)
}

fn write_pair(dir: &Path, tag: &str, raw: &Value, mut insp: Value) -> (PathBuf, PathBuf) {
    let bytes = serde_json::to_vec_pretty(raw).unwrap();
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha256_hex(&bytes)));
    let (rp, ip) = (dir.join(format!("{tag}_r.json")), dir.join(format!("{tag}_i.json")));
    fs::write(&rp, bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    (rp, ip)
}

fn write_bound_closure(
    dir: &Path,
    tag: &str,
    raw: &mut Value,
    insp: &mut Value,
    closure: &Value,
) -> PathBuf {
    let bytes = serde_json::to_vec(closure).unwrap();
    let sha = sha256_hex(&bytes);
    let path = dir.join(format!("{tag}_sc.json"));
    fs::write(&path, &bytes).unwrap();
    raw.as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(sha));
    insp["receipt"].as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(sha));
    path
}

fn sync_envelope(raw: &mut Value, insp: &mut Value, env_obj: Value) {
    raw["audit"].as_object_mut().unwrap().insert("specificationEnvelope".into(), env_obj.clone());
    insp["receipt"].as_object_mut().unwrap().insert("specification_envelope".into(), env_obj);
}

fn env_entry(
    id: &str,
    is_unsafe: Option<bool>,
    terminates: bool,
    no_unwind: bool,
    no_abort: bool,
    require_inhabited: bool,
) -> Value {
    json!({
        "identity": id,
        "is_unsafe": is_unsafe,
        "terminates": terminates,
        "no_unwind": no_unwind,
        "no_abort": no_abort,
        "require_inhabited": require_inhabited,
    })
}

fn expanded_contract_json(
    id: &str,
    terminates: bool,
    no_unwind: bool,
    no_abort: bool,
    require_inhabited: bool,
    max_steps: Option<&str>,
) -> Value {
    json!({
        "identity": id,
        "is_unsafe": Value::Null,
        "effects": {
            "terminates": terminates,
            "no_unwind": no_unwind,
            "no_abort": no_abort,
        },
        "require_inhabited": require_inhabited,
        "max_steps": max_steps,
    })
}

fn mk_inputs(rp: PathBuf, ip: Option<PathBuf>) -> RenderInputs {
    RenderInputs {
        receipt_path: rp,
        inspect_json_path: ip,
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    }
}

#[test]
fn lean_char_literal_end_and_guillemet_segment_splitting() {
    let tmp = TempDir::new("lean-parse");
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(&tmp.0, "lean", &raw, insp);
    let lean_src = [
        "def Foo.'a' : Nat := 0\n",
        "def 'b' : Nat := 0\n",
        "def q : Char := '\"'\n",
        "/-\n",
        "def leaked_after_q : Nat := 0\n",
        "-/\n",
        "def \u{00ab}Pkg.Hints.Item\u{00bb}.keep : Nat := 0\n",
        "def Pkg.Hints.drop : Nat := 0\n",
        "namespace \u{00ab}Outer.Sub\u{00bb}\n",
        "def inside : Nat := 0\n",
        "end \u{00ab}Outer.Sub\u{00bb}\n",
    ]
    .concat();
    let sl = tmp.0.join("Spec.lean");
    fs::write(&sl, lean_src).unwrap();
    let mut inp = mk_inputs(rp, Some(ip));
    inp.spec_lean_path = Some(sl);
    let stmt = build_statement(&inp).unwrap();

    for expected in [
        "Foo.'a'",
        "'b'",
        "q",
        "\u{00ab}Pkg.Hints.Item\u{00bb}.keep",
        "Pkg.Hints.drop",
        "\u{00ab}Outer.Sub\u{00bb}.inside",
    ] {
        assert!(
            stmt.claim.lean_names.iter().any(|n| n == expected),
            "missing `{expected}` in {:?}",
            stmt.claim.lean_names
        );
    }
    assert!(
        !stmt.claim.lean_names.iter().any(|n| n.contains("leaked_after_q")),
        "char literal '\"' must not swallow comment: {:?}",
        stmt.claim.lean_names
    );
    assert!(
        stmt.claim.hint_lean_names.iter().any(|n| n == "Pkg.Hints.drop"),
        "expected unescaped Hints decl in {:?}",
        stmt.claim.hint_lean_names
    );
    assert!(
        !stmt.claim.hint_lean_names.iter().any(|n| n == "\u{00ab}Pkg.Hints.Item\u{00bb}.keep"),
        "guillemet-escaped Hints segment must not split: {:?}",
        stmt.claim.hint_lean_names
    );
}

#[test]
fn post_return_balanced_parens_and_trivial_binder_guards() {
    let tmp = TempDir::new("post-ret");

    // Nested balanced parens around `True` must strip down to trivial.
    let (mut raw_triv, mut insp_triv) = fixture_pair();
    let triv_id = "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked";
    let sc_triv = json!({
        "non_normative_context": {
            "expanded_contracts": [{"identity": triv_id, "post_return": "((True))"}]
        }
    });
    let sc_triv_path = write_bound_closure(&tmp.0, "triv", &mut raw_triv, &mut insp_triv, &sc_triv);
    let (rp_t, ip_t) = write_pair(&tmp.0, "triv", &raw_triv, insp_triv);
    let mut inp_t = mk_inputs(rp_t, Some(ip_t));
    inp_t.spec_closure_path = Some(sc_triv_path);
    let stmt_t = build_statement(&inp_t).unwrap();
    assert!(stmt_t.claim.non_normative_kinds.is_empty(), "{:?}", stmt_t.claim.non_normative_kinds);

    // Unbalanced parens and guarded binders must stay non-trivial.
    let clauses = [
        ("id::unbal_close", "(fun ) => True)"),
        ("id::unbal_open", "(fun (x => True)"),
        ("id::pipe", "fun x | y => True"),
        ("id::and", "fun h : a \u{2227} b => True"),
        ("id::or", "fun h : a \u{2228} b => True"),
        ("id::arrow", "fun h : a \u{2192} b => True"),
        ("id::eq", "fun h : a = b => True"),
    ];
    let entries: Vec<Value> =
        clauses.iter().map(|(id, _)| env_entry(id, Some(false), true, true, true, true)).collect();
    let contracts: Vec<Value> =
        clauses.iter().map(|(id, pr)| json!({"identity": id, "post_return": pr})).collect();

    let (mut raw_nt, mut insp_nt) = fixture_pair();
    sync_envelope(
        &mut raw_nt,
        &mut insp_nt,
        json!({
            "entries": entries,
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forall_safety"],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false,
        }),
    );
    let sc_nt = json!({"non_normative_context": {"expanded_contracts": contracts}});
    let sc_nt_path = write_bound_closure(&tmp.0, "nontriv", &mut raw_nt, &mut insp_nt, &sc_nt);
    let (rp_n, ip_n) = write_pair(&tmp.0, "nontriv", &raw_nt, insp_nt);
    let mut inp_n = mk_inputs(rp_n, Some(ip_n));
    inp_n.spec_closure_path = Some(sc_nt_path);
    let stmt_n = build_statement(&inp_n).unwrap();
    assert_eq!(stmt_n.claim.non_normative_kinds, vec!["functional (non-normative)"]);
}

#[test]
fn duplicate_envelope_entries_and_bound_envelope_summary_mergers() {
    let tmp = TempDir::new("env-merge");

    // Duplicate entries in `specification_envelope.entries` merge fail-closed.
    // Set `panic = "unwind"` so `no_abort = false` does not mask `terminates`.
    let (mut raw_dup, mut insp_dup) = fixture_pair();
    raw_dup["configuration"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    insp_dup["receipt"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    sync_envelope(
        &mut raw_dup,
        &mut insp_dup,
        json!({
            "entries": [
                env_entry("id::unsafe_mix", Some(true), true, true, true, true),
                env_entry("id::unsafe_mix", Some(false), true, true, true, true),
                env_entry("id::safe_both", Some(false), true, true, true, true),
                env_entry("id::safe_both", Some(false), true, true, true, true),
                env_entry("id::eff_tighten", Some(false), true, true, true, true),
                env_entry("id::eff_tighten", Some(false), false, false, false, false),
                env_entry("id::eff_rev", Some(false), false, false, false, false),
                env_entry("id::eff_rev", Some(false), true, true, true, true),
            ],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forall_safety"],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false,
        }),
    );
    let sc_dup = json!({
        "non_normative_context": {
            "expanded_contracts": [
                expanded_contract_json("id::unsafe_mix", true, true, true, true, None),
                expanded_contract_json("id::safe_both", true, true, true, true, None),
                expanded_contract_json("id::eff_tighten", true, true, true, true, None),
                expanded_contract_json("id::eff_rev", true, true, true, true, None),
            ]
        }
    });
    let sc_dup_path = write_bound_closure(&tmp.0, "dup", &mut raw_dup, &mut insp_dup, &sc_dup);
    let (rp_d, ip_d) = write_pair(&tmp.0, "dup", &raw_dup, insp_dup);
    let mut inp_d = mk_inputs(rp_d, Some(ip_d));
    inp_d.spec_closure_path = Some(sc_dup_path);
    let stmt_d = build_statement(&inp_d).unwrap();
    let by_id = |id: &str| {
        stmt_d.claim.expanded_contracts.iter().find(|c| c.identity == id).unwrap().clone()
    };
    assert_eq!(by_id("id::unsafe_mix").is_unsafe, Some(true));
    assert_eq!(by_id("id::safe_both").is_unsafe, Some(false));
    for id in ["id::eff_tighten", "id::eff_rev"] {
        let eff = by_id(id);
        assert!(!eff.terminates && !eff.no_unwind && !eff.no_abort && !eff.require_inhabited);
    }

    // Bound `envelope_summary` cannot override `has_step_bounds` when the
    // receipt already supplies an envelope, yet still tightens effects.
    let (mut raw_sum, mut insp_sum) = fixture_pair();
    raw_sum["configuration"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    insp_sum["receipt"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    sync_envelope(
        &mut raw_sum,
        &mut insp_sum,
        json!({
            "entries": [
                env_entry("id::keep_bounds", Some(false), true, true, true, true),
                env_entry("id::sum_tighten", Some(false), true, true, true, true),
                env_entry("id::sum_rev", Some(false), false, false, false, false),
            ],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forall_safety"],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false,
        }),
    );
    let sc_sum = json!({
        "envelope_summary": {
            "has_step_bounds": true,
            "entries": [
                env_entry("id::keep_bounds", Some(false), true, true, true, true),
                env_entry("id::sum_tighten", Some(false), false, false, false, false),
                env_entry("id::sum_rev", Some(false), true, true, true, true),
            ],
        },
        "non_normative_context": {
            "expanded_contracts": [
                expanded_contract_json("id::keep_bounds", true, true, true, true, Some("10")),
                expanded_contract_json("id::sum_tighten", true, true, true, true, None),
                expanded_contract_json("id::sum_rev", true, true, true, true, None),
            ]
        }
    });
    let sc_sum_path = write_bound_closure(&tmp.0, "sum", &mut raw_sum, &mut insp_sum, &sc_sum);
    let (rp_s, ip_s) = write_pair(&tmp.0, "sum", &raw_sum, insp_sum);
    let mut inp_s = mk_inputs(rp_s, Some(ip_s));
    inp_s.spec_closure_path = Some(sc_sum_path);
    let stmt_s = build_statement(&inp_s).unwrap();
    let find_s = |id: &str| {
        stmt_s.claim.expanded_contracts.iter().find(|c| c.identity == id).unwrap().clone()
    };
    let kb = find_s("id::keep_bounds");
    assert!(kb.max_steps.is_none(), "expected receipt has_step_bounds=false to gate max_steps");
    for id in ["id::sum_tighten", "id::sum_rev"] {
        let st = find_s(id);
        assert!(!st.terminates && !st.no_unwind && !st.no_abort && !st.require_inhabited);
    }
}

#[test]
fn unwind_panic_termination_and_require_inhabited_narrowing() {
    let tmp = TempDir::new("unwind-term");
    let (mut raw, mut insp) = fixture_pair();
    raw["configuration"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    insp["receipt"].as_object_mut().unwrap().insert("panic".into(), json!("unwind"));
    sync_envelope(
        &mut raw,
        &mut insp,
        json!({
            "entries": [
                env_entry("id::unwind_term", Some(false), true, true, false, false),
                env_entry("id::unwind_nonterm", Some(false), false, true, true, true),
            ],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forall_safety", "termination"],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false,
        }),
    );
    let sc = json!({
        "non_normative_context": {
            "expanded_contracts": [
                expanded_contract_json("id::unwind_term", true, true, false, true, None),
                expanded_contract_json("id::unwind_nonterm", true, true, true, true, None),
            ]
        }
    });
    let sc_path = write_bound_closure(&tmp.0, "uw", &mut raw, &mut insp, &sc);
    let (rp, ip) = write_pair(&tmp.0, "uw", &raw, insp);
    let mut inp = mk_inputs(rp, Some(ip));
    inp.spec_closure_path = Some(sc_path);
    let stmt = build_statement(&inp).unwrap();
    assert_eq!(stmt.claim.expanded_contracts.len(), 2);
    let c = &stmt.claim.expanded_contracts[0];
    assert_eq!(c.normative_verified, Some(true));
    assert!(c.terminates);
    assert!(!c.no_abort);
    assert!(!c.require_inhabited);
    let nt = &stmt.claim.expanded_contracts[1];
    assert!(!nt.terminates);
}
