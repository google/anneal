// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering `SpecSource` equality and lowered digest
//! bindings (`binding.rs` / `input.rs`), `path_parse.rs` raw-segment splitting,
//! `generic_args.rs` const-bool and compiler-only expression boundaries,
//! `ty.rs` recursion limits and `NonZero` path matching, and `compat.rs`.

#![forbid(unsafe_code)]

use anneal_obligations::{build, spec_inputs, Input, LabeledInput, Receipt, SpecSource, Tier};
use anneal_spec_lower::{lower_with, Format, Options, SafetyDocsPolicy, Source};
use serde_json::{json, Value};

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (slot, word) in w[..16].iter_mut().zip(chunk.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let (s1, ch) =
                (e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25), (e & f) ^ ((!e) & g));
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let (s0, maj) = (
                a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22),
                (a & b) ^ (a & c) ^ (b & c),
            );
            (hh, g, f, e, d, c, b, a) =
                (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(s0).wrapping_add(maj));
        }
        for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *dst = dst.wrapping_add(add);
        }
    }
    h.iter().map(|word| format!("{word:08x}")).collect()
}

fn manifest_sha256(specification: &str, module_name: &str, lean_source: &str) -> String {
    let lean_sha = sha256_hex(lean_source.as_bytes());
    let pretty = serde_json::to_vec_pretty(&json!({
        "sources": { module_name: lean_sha },
        "specification": specification,
    }))
    .unwrap();
    sha256_hex(&pretty)
}

fn src(label: &str, text: &str) -> Source {
    Source { label: label.to_owned(), text: text.to_owned(), module: Vec::new() }
}

fn labeled_receipt(label: &str, crate_name: &str, functions: &[&str], spec: &str) -> LabeledInput {
    let census: Vec<Value> = functions
        .iter()
        .enumerate()
        .map(|(i, p)| {
            json!({"def_id": (i + 1) as u64, "path": p, "kind": "Fn", "has_body": true,
                   "selected": true, "required": false})
        })
        .collect();
    let selected: Vec<Value> = functions
        .iter()
        .enumerate()
        .map(|(i, p)| json!({"def_id": (i + 1) as u64, "path": p, "body_index": 0}))
        .collect();
    let doc = json!({
        "schema_version": 3,
        "status": "crate_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": {"kind": "crate"},
        "configuration": {"crate_name": crate_name},
        "correspondence_provenance": {"schema_version": 1},
        "specification_manifest_sha256": spec,
        "census": census,
        "selected": selected,
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true
        }
    });
    LabeledInput { label: label.into(), input: Input::Receipt(Receipt::from_json(&doc).unwrap()) }
}

fn inst_receipt_args(
    crate_name: &str,
    fn_path: &str,
    args: &[&str],
    selected_path: &str,
) -> Result<Receipt, String> {
    let doc = json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": fn_path, "args": args}],
        },
        "configuration": {"crate_name": crate_name},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{"def_id": 1, "path": fn_path, "kind": "Fn", "has_body": true,
                    "selected": false, "required": true}],
        "selected": [{"def_id": 1, "path": selected_path, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true
        }
    });
    Receipt::from_json(&doc)
}

fn inst_receipt(crate_name: &str, arg: &str, selected_path: &str) -> Result<Receipt, String> {
    let fn_path = format!("{crate_name}::f");
    inst_receipt_args(crate_name, &fn_path, &[arg], selected_path)
}

#[test]
fn spec_source_eq_and_safety_docs_allow_manifest_bindings() {
    let a_src = "#[anneal::spec(claim = \"c1\", ensures(true))]\nfn foo() {}";
    let a_in = spec_inputs(&[src("a.rs", a_src)]).unwrap();
    let a_again = spec_inputs(&[src("a.rs", a_src)]).unwrap();
    let b_in =
        spec_inputs(&[src("b.rs", "#[anneal::spec(claim = \"c2\", ensures(true))]\nfn foo() {}")])
            .unwrap();
    let Input::Spec(src_a) = &a_in[0].input else { unreachable!() };
    let Input::Spec(src_a_again) = &a_again[0].input else { unreachable!() };
    let Input::Spec(src_b) = &b_in[0].input else { unreachable!() };
    assert_eq!(src_a, src_a_again);
    assert_ne!(src_a, src_b);
    assert_ne!(SpecSource::targets(["foo"]), SpecSource::targets(["bar"]));

    // `u` lacks `/// # Safety` doc comments; digest binding must still allow
    // `SafetyDocsPolicy::Allow` across whole-crate v1, single-file v1, and
    // `V2Module` (`Specs.demo.<claim>`).
    let s1_txt = "#[cfg_attr(anneal, anneal::spec(claim = \"c1\", safety_requires(x != 0u8)))]\n\
                  pub unsafe fn u(x: u8) -> u8 { x }\n\
                  #[cfg_attr(anneal, anneal::spec(claim = \"c2\", ensures(|r| r == y)))]\n\
                  pub fn g(y: u8) -> u8 { y }\n";
    let s2_txt = "#[cfg_attr(anneal, anneal::spec(claim = \"c3\", ensures(true)))]\n\
                  pub fn h() {}\n";
    let sources = [src("s1.rs", s1_txt), src("s2.rs", s2_txt)];
    let allow = Options { safety_docs: SafetyDocsPolicy::Allow, ..Options::default() };

    let whole_sha = manifest_sha256(
        "Spec.specs",
        "Spec",
        &lower_with(&sources, &allow).ok().unwrap().spec_lean,
    );
    let single_sha = manifest_sha256(
        "Spec.specs",
        "Spec",
        &lower_with(&sources[..1], &allow).ok().unwrap().spec_lean,
    );
    let v2_opts = Options {
        claim: Some("c1".into()),
        format: Format::V2Module,
        crate_slug: Some("demo".into()),
        ..allow
    };
    let v2_sha = manifest_sha256(
        "Specs.demo.c1.specs",
        "Specs.demo.c1",
        &lower_with(&sources, &v2_opts).ok().unwrap().spec_lean,
    );

    let specs = spec_inputs(&sources).unwrap();
    for (label, target, sha) in
        [("whole_v1", "h", &whole_sha), ("single_v1", "g", &single_sha), ("v2_c1", "u", &v2_sha)]
    {
        let mut inputs = specs.clone();
        inputs.push(labeled_receipt(label, "demo", &[target], sha));
        let ledger = build(&inputs, None, false).unwrap();
        let entry = ledger.items.get(&format!("rust-path-v1::{target}")).unwrap();
        assert_eq!(entry.tier, Tier::ProvenClosed, "{label}");
    }
}

#[test]
fn path_parse_and_compiler_only_expr_edges() {
    inst_receipt("demo", "u8", "demo::f::<u8>").expect("single turbofish baseline");
    for bad_sel in ["demo::f::::<u8>", "demo::f::<u8>::<u16>"] {
        assert!(inst_receipt("demo", "u8", bad_sel).is_err(), "{bad_sel}");
    }
    for bad_sel in [
        "demo::f::<{1",
        "demo::f::<{1 + (2}>",
        "demo::f::<[u8; [1, 2]>",
        "demo::f::<dyn Fn(u8>",
        "demo::f::<dyn A<B>",
        "demo::f::<dyn A<[u8>",
    ] {
        assert!(inst_receipt("demo", "1", bad_sel).is_err(), "{bad_sel}");
    }

    inst_receipt_args("demo", "demo::f", &[], "demo::f::<>")
        .expect("empty turbofish selected path");
    assert!(inst_receipt_args("demo", "demo::<{1 as Tr>::f", &["u8"], "demo::<{1 as Tr>::f::<u8>")
        .is_err());
    inst_receipt_args("demo", "demo::f", &["1", "2"], "demo::f::<{ 1 }, { 2 }>")
        .expect("two comma-separated compiler-only const args");

    for ok_sel in [
        "demo::f::<{(1, 2)}>",
        "demo::f::<{[1, 2]}>",
        "demo::f::<{a::<1, 2>}>",
        "demo::f::<dyn Fn(u8, u16)>",
        "demo::f::<[u8; [1, 2][0]]>",
    ] {
        inst_receipt("demo", "1", ok_sel)
            .unwrap_or_else(|e| panic!("expected valid `{ok_sel}`: {e}"));
    }
}

#[test]
fn arg_parser_const_bool_recursion_nonzero_and_compat_edges() {
    // Bool `true`/`false` must not match `"crate::true"`/`"crate::false"` or
    // each other.
    for (b_str, other_str) in [("true", "false"), ("false", "true")] {
        let sel = format!("demo::f::<{b_str}>");
        assert!(inst_receipt("demo", b_str, &sel).is_ok(), "{b_str} match");
        assert!(
            inst_receipt("demo", &format!("crate::{b_str}"), &sel).is_err(),
            "crate::{b_str} mismatch"
        );
        assert!(inst_receipt("demo", other_str, &sel).is_err(), "{other_str} vs {b_str} mismatch");
    }

    // 34-level tuple, array, and raw-pointer recursion exceed depth 32.
    let tup_34 = format!("{}u8{}", "(u8, ".repeat(34), ")".repeat(34));
    let arr_34 = format!("{}u8{}", "[".repeat(34), "; 1]".repeat(34));
    let ptr_34 = format!("{}u8", "*const ".repeat(34));
    for deep in [&tup_34, &arr_34, &ptr_34] {
        let sel = format!("demo::f::<{deep}>");
        let err = inst_receipt("demo", deep, &sel).unwrap_err();
        assert!(
            err.contains("neither a selected census function"),
            "expected depth failure: {err}"
        );
    }

    // `core::foo::NonZeroU8` must not normalize to `core::num::NonZero<u8>`.
    assert!(
        inst_receipt("demo", "core::foo::NonZeroU8", "demo::f::<core::num::NonZero<u8>>").is_err()
    );

    // `adt_paths_compatible`: `mycrate::Foo` vs `Foo` (`crate_name="mycrate"`)
    // and `::mycrate::Foo` vs `mycrate::Foo` unify, while `::mycrate::sub::Foo`
    // must not strip into a false match against `mycrate::Foo`.
    for (req_arg, sel_arg) in [("mycrate::Foo", "Foo"), ("::mycrate::Foo", "mycrate::Foo")] {
        inst_receipt("mycrate", req_arg, &format!("mycrate::f::<{sel_arg}>"))
            .unwrap_or_else(|e| panic!("expected `{req_arg}` == `{sel_arg}`: {e}"));
    }
    assert!(inst_receipt("mycrate", "::mycrate::sub::Foo", "mycrate::f::<mycrate::Foo>").is_err());
}
