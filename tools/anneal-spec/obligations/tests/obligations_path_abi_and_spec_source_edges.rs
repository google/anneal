// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_obligations`: `fn` pointer ABI escapes and
//! variadics, array-length parsing, `path_parse` segment and trait-header
//! guards, `TyAlias` stdlib-root isolation, and `SpecSource` equality and
//! single-file `claim` fallback.

#![forbid(unsafe_code)]

use anneal_obligations::{
    build, spec_inputs, Input, LabeledInput, Ledger, Receipt, Request, SpecSource, Tier,
};
use anneal_spec_lower::{lower_with, Options, Source};
use serde_json::{json, Value};

const UNMATCHED: &str = "neither a selected census function nor an instantiation";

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

fn manifest_sha256(module_name: &str, lean_source: &str) -> String {
    let lean_sha = sha256_hex(lean_source.as_bytes());
    let pretty = serde_json::to_vec_pretty(&json!([[module_name, lean_sha]])).unwrap();
    sha256_hex(&pretty)
}

fn inst_receipt_full(
    krate: &str,
    census: Value,
    selected: &str,
    inst_path: &str,
    args: &[&str],
) -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": inst_path, "args": args}],
        },
        "configuration": {"crate_name": krate},
        "correspondence_provenance": {"schema_version": 1},
        "census": census,
        "selected": [{"def_id": 1, "path": selected, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn inst_receipt(cen: &str, sel: &str, inst: &str, args: &[&str]) -> Value {
    let census = json!([{
        "def_id": 1, "path": cen, "kind": "Fn", "has_body": true,
        "selected": false, "required": true,
    }]);
    inst_receipt_full("demo", census, sel, inst, args)
}

fn request_with_inst(krate: &str, path: &str, args: &[&str]) -> Request {
    let val = json!({
        "schema_version": 1,
        "compilation": {"crate_name": krate},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": path, "args": args}],
        },
    });
    Request::from_json(&val).expect("valid request")
}

#[test]
fn fn_ptr_abi_escapes_variadics_and_array_len_edges() {
    for (arg, sel) in [
        ("extern \"C\" fn(...)", "demo::f::<extern \"C\" fn(...)>"),
        ("extern \"C\" fn()", "demo::f::<extern \"\\u{43}\" fn()>"),
        ("extern \"C-unwind\" fn()", "demo::f::<extern \"C-unwind\" fn()>"),
        ("[u8; 5]", "demo::f::<[u8; N + 1]>"),
        ("NonZeroU8", "demo::f::<core::num::NonZero<u8>>"),
    ] {
        let rec = inst_receipt("demo::f", sel, "demo::f", &[arg]);
        Receipt::from_json(&rec)
            .unwrap_or_else(|e| panic!("expected `{arg}` == `{sel}` to match: {e}"));
    }

    for (arg, sel, ctx) in [
        ("fn(...)", "demo::f::<fn(...)>", "Rust-ABI variadic fn ptr"),
        ("extern \"C\" fn(..., u8)", "demo::f::<extern \"C\" fn(..., u8)>", "post-variadic arg"),
        ("extern \"C\" fn()", "demo::f::<extern \"\\u443}\" fn()>", "unbraced \\u ABI"),
        ("extern \"C\" fn()", "demo::f::<extern \"\\u{0000043}\" fn()>", "7-hex ABI escape"),
        ("extern \"C\" fn()", "demo::f::<extern \"\\C\" fn()>", "unknown escape ABI"),
        ("extern \"\" fn()", "demo::f::<extern \"\" fn()>", "empty ABI string"),
        ("extern \"C!\" fn()", "demo::f::<extern \"C!\" fn()>", "punctuation ABI"),
        ("[u8; 5]", "demo::f::<[u8; N + 1>", "unclosed compiler [T; expr]"),
        ("::NonZeroU8", "demo::f::<core::num::NonZero<u8>>", "leading :: NonZeroU8"),
    ] {
        let err =
            Receipt::from_json(&inst_receipt("demo::f", sel, "demo::f", &[arg])).expect_err(ctx);
        assert!(err.contains(UNMATCHED), "{ctx}: {err}");
    }

    // Request mode rejects suffixed array-length literals (`[u8; 4u32]`).
    let rec =
        Receipt::from_json(&inst_receipt("demo::f", "demo::f::<[u8; 4]>", "demo::f", &["[u8; 4]"]))
            .unwrap();
    let req_ok = request_with_inst("demo", "demo::f", &["[u8; 4]"]);
    let req_bad = request_with_inst("demo", "demo::f", &["[u8; 4u32]"]);
    let l_ok = build(
        &[
            LabeledInput { label: "r.json".into(), input: Input::Receipt(rec.clone()) },
            LabeledInput { label: "q.json".into(), input: Input::Request(req_ok) },
        ],
        None,
        false,
    )
    .unwrap();
    assert!(l_ok.items["rust-path-v1::demo::f::<[u8; 4]>"].contracts.contains("request:q.json"));
    let l_bad = build(
        &[
            LabeledInput { label: "r.json".into(), input: Input::Receipt(rec) },
            LabeledInput { label: "q.json".into(), input: Input::Request(req_bad) },
        ],
        None,
        false,
    )
    .unwrap();
    assert!(!l_bad.items["rust-path-v1::demo::f::<[u8; 4]>"].contracts.contains("request:q.json"));
}

#[test]
fn path_parse_segment_trait_header_and_char_escape_edges() {
    let assoc_receipt = |cen: &str, sel: &str, inst: &str, args: &[&str]| {
        let census = json!([{
            "def_id": 1, "path": cen, "kind": "AssocFn", "has_body": true,
            "selected": false, "required": true,
        }]);
        inst_receipt_full("demo", census, sel, inst, args)
    };
    for (cen, sel, inst, args) in [
        ("demo::Tr::f", "<u8 as demo::Tr>::f", "demo::Tr::f", &["u8"][..]),
        ("demo::f", "demo::f::<u8>", "demo::f", &["u8"][..]),
        (
            "demo::Tr::Sub::f",
            "<u8 as demo::Tr::Sub::<u8>>::f",
            "demo::Tr::Sub::f",
            &["u8", "u8"][..],
        ),
        ("demo::f", "demo::f::<'\\u{43}'>", "demo::f", &["'C'"][..]),
    ] {
        Receipt::from_json(&assoc_receipt(cen, sel, inst, args))
            .unwrap_or_else(|e| panic!("expected `{sel}` to match: {e}"));
    }

    for (cen, sel, inst, args, ctx) in [
        ("demo::f", "demo::f::<u8> ", "demo::f", &["u8"][..], "trailing space after <...>"),
        (
            "demo::Tr::Sub::f",
            "<u8 as demo::Tr::<u8>::Sub>::f",
            "demo::Tr::Sub::f",
            &["u8", "u8"][..],
            "non-final trait segment generic args",
        ),
        ("demo::f", "demo::f::<'\\x80'>", "demo::f", &["'\\u{80}'"][..], "non-ascii \\x80 char"),
        ("demo::f", "demo::f::<'\\u443}'>", "demo::f", &["'C'"][..], "unbraced \\u char"),
        ("demo::f", "demo::f::<'\\u{0000043}'>", "demo::f", &["'C'"][..], "7-hex \\u char"),
    ] {
        let err = Receipt::from_json(&assoc_receipt(cen, sel, inst, args)).expect_err(ctx);
        assert!(err.contains(UNMATCHED), "{ctx}: {err}");
    }
}

#[test]
fn ty_alias_stdlib_root_isolation_edges() {
    let census = json!([
        {"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
        {"def_id": 2, "path": "std::Alias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
        {"def_id": 3, "path": "local_mod::Alias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
        {"def_id": 4, "path": "local_mod::Shadowed", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
        {"def_id": 5, "path": "Shadowed", "kind": "Struct", "has_body": false,
         "selected": false, "required": false},
        {"def_id": 6, "path": "local_mod::Unshadowed", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
    ]);
    let rec_demo =
        Receipt::from_json(&inst_receipt_full("demo", census, "demo::f::<u8>", "demo::f", &["u8"]))
            .unwrap();
    let census_std = json!([
        {"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
        {"def_id": 2, "path": "std::StdOnlyAlias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
    ]);
    let rec_std = Receipt::from_json(&inst_receipt_full(
        "std",
        census_std.clone(),
        "demo::f::<u8>",
        "demo::f",
        &["u8"],
    ))
    .unwrap();
    let rec_demo_std_only = Receipt::from_json(&inst_receipt_full(
        "demo",
        census_std,
        "demo::f::<u8>",
        "demo::f",
        &["u8"],
    ))
    .unwrap();
    let census_no_std_alias = json!([
        {"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
        {"def_id": 2, "path": "other::StdOnlyAlias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
    ]);
    let rec_std_absent = Receipt::from_json(&inst_receipt_full(
        "std",
        census_no_std_alias,
        "demo::f::<u8>",
        "demo::f",
        &["u8"],
    ))
    .unwrap();

    let run = |rec: &Receipt, krate: &str, alias: &str| -> Ledger {
        let req = request_with_inst(krate, "demo::f", &[alias]);
        build(
            &[
                LabeledInput { label: "r.json".into(), input: Input::Receipt(rec.clone()) },
                LabeledInput { label: "q.json".into(), input: Input::Request(req) },
            ],
            None,
            false,
        )
        .unwrap()
    };

    // Outside crate `std`, `std::Alias` and `crate::std::StdOnlyAlias` must
    // NOT bind to `demo::f::<u8>`. Likewise, concrete `Struct` path `Shadowed`
    // blocks short-name `Shadowed` from resolving to `local_mod::Shadowed`,
    // unlike `Unshadowed`.
    let l_blocked = run(&rec_demo, "demo", "std::Alias");
    assert!(!l_blocked.items["rust-path-v1::demo::f::<u8>"].contracts.contains("request:q.json"));
    let l_blocked_std_only = run(&rec_demo_std_only, "demo", "crate::std::StdOnlyAlias");
    assert!(!l_blocked_std_only.items["rust-path-v1::demo::f::<u8>"]
        .contracts
        .contains("request:q.json"));
    let l_shadowed = run(&rec_demo, "demo", "Shadowed");
    assert!(!l_shadowed.items["rust-path-v1::demo::f::<u8>"].contracts.contains("request:q.json"));

    let l_unshadowed = run(&rec_demo, "demo", "Unshadowed");
    assert!(l_unshadowed.items["rust-path-v1::demo::f::<u8>"].contracts.contains("request:q.json"));
    let l_local = run(&rec_demo, "demo", "local_mod::Alias");
    assert!(l_local.items["rust-path-v1::demo::f::<u8>"].contracts.contains("request:q.json"));

    // Inside crate `std`, `crate::std::StdOnlyAlias` strips `crate::` to
    // 2-segment `std::StdOnlyAlias`, reaching the std-root exemption, and
    // fails when `std::StdOnlyAlias` is absent from the census.
    let l_std = run(&rec_std, "std", "crate::std::StdOnlyAlias");
    assert!(l_std.items["rust-path-v1::demo::f::<u8>"].contracts.contains("request:q.json"));
    let l_std_absent = run(&rec_std_absent, "std", "crate::std::StdOnlyAlias");
    assert!(!l_std_absent.items["rust-path-v1::demo::f::<u8>"]
        .contracts
        .contains("request:q.json"));
}

#[test]
fn spec_source_equality_and_claim_single_file_fallback_edges() {
    let valid_text = "external_spec! { \
        #[spec(claim = \"core\", requires(x > 0))] fn keep(x: u8) -> u8; \
        #[spec(claim = \"core\", requires(z > 0))] fn keep2(z: u8) -> u8; \
        #[spec(requires(w > 0))] fn other(w: u8) -> u8; }";
    let broken_text = "external_spec! { \
        #[spec(claim = \"core\", requires(true + 1))] fn bad(y: u8) -> u8; }";
    let src = [
        Source { label: "a.rs".into(), text: valid_text.into(), module: Vec::new() },
        Source { label: "b.rs".into(), text: broken_text.into(), module: Vec::new() },
    ];
    let inputs = spec_inputs(&src).expect("list_targets succeeds on both files");
    let spec_a = match &inputs[0].input {
        Input::Spec(s) => s.clone(),
        _ => panic!("expected Input::Spec"),
    };
    assert_ne!(spec_a, SpecSource::targets(["keep", "keep2", "other"]));

    let claim_opts = Options { claim: Some("core".into()), ..Options::default() };
    let claim_lean = lower_with(&src[..1], &claim_opts).ok().unwrap().spec_lean;
    let claim_sha = manifest_sha256("Spec", &claim_lean);
    let rec = Receipt::from_json(&json!({
        "schema_version": 3,
        "status": "crate_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "specification_manifest_sha256": claim_sha,
        "scope": {"kind": "crate"},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{"def_id": 1, "path": "keep", "kind": "Fn", "has_body": true,
                    "selected": true, "required": true}],
        "selected": [{"def_id": 1, "path": "keep", "body_index": 0}],
        "audit": {"canonicalRoot": "Trusted.MirSemantics.CrateTheorem", "axioms": ["propext"],
                  "sorryDeclarations": [], "replay": true, "exactType": true},
    }))
    .unwrap();

    let ledger = build(
        &[
            inputs[0].clone(),
            inputs[1].clone(),
            LabeledInput { label: "r_claim.json".into(), input: Input::Receipt(rec) },
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(ledger.items["rust-path-v1::keep"].tier, Tier::ProvenClosed);
    assert_eq!(ledger.items["rust-path-v1::other"].tier, Tier::Deferred);
    assert_eq!(ledger.items["rust-path-v1::bad"].tier, Tier::Deferred);
}
