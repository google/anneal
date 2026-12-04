// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for instantiation segment binding, single-instantiation
//! dispatch checks, `SpecSource` lowering fallbacks, and control escaping.

#![forbid(unsafe_code)]

use anneal_obligations::{
    build, escape_controls, spec_inputs, Entry, Input, LabeledInput, Ledger, Receipt, ScopeKind,
    SpecSource, Tier,
};
use anneal_spec_lower::{lower_with, Format, Options, Source};
use serde_json::{json, Value};

const UNMATCHED_NEEDLE: &str = "neither a selected census function nor an instantiation";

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

fn base_receipt(krate: &str, st: &str, scope: Value, census: Value, selected: Value) -> Value {
    let root = if st.starts_with("crate") { "CrateTheorem" } else { "UnitTheorem" };
    let canonical_root = format!("Trusted.MirSemantics.{root}");
    json!({
        "schema_version": 3, "status": st, "taint_reasons": [], "experimental": false,
        "spec_warnings": [], "scope": scope, "configuration": {"crate_name": krate},
        "correspondence_provenance": {"schema_version": 1}, "census": census,
        "selected": selected,
        "audit": {
            "canonicalRoot": canonical_root,
            "axioms": ["propext"], "sorryDeclarations": [], "replay": true, "exactType": true,
        },
    })
}

fn receipt_with_instantiation(
    cen: &str,
    sel: &str,
    inst: &str,
    args: &[&str],
) -> Result<Receipt, String> {
    let kind = if cen.contains('<') || cen.contains("::") { "AssocFn" } else { "Fn" };
    let scope = json!({
        "kind": "selected_unit", "roots": [], "instantiations": [{"path": inst, "args": args}]
    });
    let census = json!([{
        "def_id": 1, "path": cen, "kind": kind,
        "has_body": true, "selected": false, "required": false
    }]);
    let selected = json!([{"def_id": 1, "path": sel, "body_index": 0}]);
    Receipt::from_json(&base_receipt("demo", "selected_unit_verified", scope, census, selected))
}

fn assert_instantiation_matches(cen: &str, sel: &str, inst: &str, args: &[&str]) {
    let receipt = receipt_with_instantiation(cen, sel, inst, args)
        .unwrap_or_else(|e| panic!("expected match ({cen}, {sel}, {inst}, {args:?}): {e}"));
    assert!(receipt.selected.contains(sel), "{receipt:?}");
    let expected = (inst.to_owned(), args.iter().map(|s| (*s).to_owned()).collect());
    let producers = receipt.instances.get(sel).unwrap_or_else(|| panic!("{sel}: {receipt:?}"));
    assert!(producers.contains(&expected), "{producers:?}");
}

fn assert_instantiation_rejected(cen: &str, sel: &str, inst: &str, args: &[&str]) {
    let err = receipt_with_instantiation(cen, sel, inst, args)
        .expect_err(&format!("expected rejection ({cen}, {sel}, {inst})"));
    assert!(err.contains(UNMATCHED_NEEDLE), "unexpected error: {err}");
}

fn labeled_receipt(
    label: &str,
    crate_name: &str,
    functions: &[&str],
    spec: Option<&str>,
) -> LabeledInput {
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
    let mut doc = base_receipt(
        crate_name,
        "crate_verified",
        json!({"kind": "crate"}),
        json!(census),
        json!(selected),
    );
    if let Some(digest) = spec {
        doc.as_object_mut().unwrap().insert("specification_manifest_sha256".into(), json!(digest));
    }
    LabeledInput { label: label.into(), input: Input::Receipt(Receipt::from_json(&doc).unwrap()) }
}

#[test]
fn instantiation_segments_direct_args_and_prefix_matching() {
    let boxed_cen = "demo::<impl demo::Boxed<T>>::get";
    let boxed_sel = "demo::<impl demo::Boxed<u8>>::get::<u16>";
    let map_cen = "demo::<impl demo::Map<K> for demo::Table<V>>::fetch";
    let map_sel = "demo::<impl demo::Map<u8> for demo::Table<u16>>::fetch::<bool>";
    let qual_cen = "<demo::Wrap<T> as demo::Marker>::tag";
    let qual_sel = "<demo::Wrap<u8> as demo::Marker>::tag";
    let wild_cen = "demo::<impl demo::Map<K> for demo::Table>::get";
    let wild_sel = "demo::<impl demo::Map for demo::Table>::get";

    let mrk_cen = "demo::<impl demo::Marker for demo::Wrap<T>>::tag";
    let mrk_sel = "<demo::Wrap<u8> as demo::Marker>::tag";
    let dm_sel = "<demo::Wrap as demo::Marker>::tag";

    let direct_ok: &[(&str, &str, &str, &[&str])] = &[
        (boxed_cen, boxed_sel, boxed_cen, &["u8", "u16"]),
        (map_cen, map_sel, map_cen, &["u8", "u16", "bool"]),
        (qual_cen, qual_sel, qual_cen, &["u8"]),
        (wild_cen, wild_sel, wild_cen, &["u8"]),
        (mrk_cen, mrk_sel, mrk_cen, &["u8"]),
        ("demo::Marker::tag", dm_sel, "demo::Marker::tag", &["demo::Wrap"]),
    ];
    for &(cen, sel, inst, args) in direct_ok {
        assert_instantiation_matches(cen, sel, inst, args);
    }

    let tag_cen = "demo::<impl demo::Tag<T> for demo::Item>::tag";
    let tag_sel = "demo::<impl demo::Tag<u8, u16> for demo::Item>::tag::<bool>";
    let direct_err: &[(&str, &str, &str, &[&str])] = &[
        ("demo::pair", "demo::pair::<u8, u16>", "demo::pair", &["u8"]),
        (boxed_cen, boxed_sel, boxed_cen, &["u32", "u16"]),
        (boxed_cen, "demo::<impl demo::Boxed<u8>>::get", boxed_cen, &["u8", "u16"]),
        (map_cen, map_sel, map_cen, &["u32", "u16", "bool"]),
        (map_cen, map_sel, map_cen, &["u8", "u32", "bool"]),
        (qual_cen, qual_sel, qual_cen, &["u32"]),
        (tag_cen, tag_sel, tag_cen, &["u8", "bool"]),
    ];
    for &(cen, sel, inst, args) in direct_err {
        assert_instantiation_rejected(cen, sel, inst, args);
    }

    // Module-prefixed ImplTrait vs QualifiedAs across all AST self-types.
    let prefix_cen = "demo::sub::<impl demo::sub::Marker for T>::tag";
    let prefix_tys = "\
        demo::sub::Wrap<u8>|core::option::Option<demo::sub::Wrap<u8>>|\
        (u8, demo::sub::Item)|[demo::sub::Item; 4]|[demo::sub::Item]|\
        &demo::sub::Item|*const demo::sub::Item|fn(demo::sub::Item) -> u8|\
        fn(u8) -> demo::sub::Item";
    for self_ty in prefix_tys.split('|') {
        let sel = format!("<{self_ty} as demo::sub::Marker>::tag");
        assert_instantiation_matches(prefix_cen, &sel, "demo::sub::Marker::tag", &[self_ty]);
    }
    let ok_q = "<demo::sub::Wrap<u8> as demo::sub::Marker>::tag";
    let gen_mod_cen = "demo::<T>::<impl demo::sub::Marker for demo::sub::Wrap<T>>::tag";
    let wild_cen = "_::<impl demo::sub::Marker for _::Wrap<T>>::tag";
    let wild_sel = "<_::Wrap<u8> as demo::sub::Marker>::tag";
    let bad_prefix: &[(&str, &str, &str)] = &[
        (prefix_cen, "<other::Wrap<u8> as demo::sub::Marker>::tag", "other::Wrap<u8>"),
        (prefix_cen, "<::demo::sub::Wrap<u8> as demo::sub::Marker>::tag", "::demo::sub::Wrap<u8>"),
        (prefix_cen, "<demo::sub as demo::sub::Marker>::tag", "demo::sub"),
        (prefix_cen, "<(u8, u16) as demo::sub::Marker>::tag", "(u8, u16)"),
        (prefix_cen, "<demo::sub::Wrap<u8> as demo::sub::Other>::tag", "demo::sub::Wrap<u8>"),
        (prefix_cen, "<demo::sub::Wrap<u8> as demo::sub::Marker>::other", "demo::sub::Wrap<u8>"),
        (gen_mod_cen, ok_q, "demo::sub::Wrap<u8>"),
        (wild_cen, wild_sel, "_::Wrap<u8>"),
    ];
    for &(cen, sel, arg) in bad_prefix {
        assert_instantiation_rejected(cen, sel, "demo::sub::Marker::tag", &[arg]);
    }
}

#[test]
fn instantiation_single_dispatch_and_region_boundaries() {
    // Zero-arg and `'_'`-only entries normalize to the monomorphic path.
    for args in [&[][..], &["'_"][..]] {
        let receipt = receipt_with_instantiation("demo::leaf", "demo::leaf", "demo::leaf", args)
            .expect("monomorphic instantiation");
        assert!(receipt.selected.contains("demo::leaf") && receipt.instances.is_empty());
    }
    let q_wrap = "<demo::Wrap as demo::Marker>::tag";
    assert_instantiation_matches(q_wrap, q_wrap, "demo::Marker::tag", &["demo::Wrap"]);

    // Region-only cross-path dispatch, non-canonical `'a`, missing `<`, and
    // structural trait-dispatch mismatches must fail closed.
    let mk_cen = "demo::<impl demo::Marker for demo::Wrap>::tag";
    let oth_cen = "demo::<impl demo::Other for demo::Wrap>::tag";
    let oth_sel = "<demo::Wrap as demo::Other>::tag";
    let rejections: &[(&str, &str, &str, &[&str])] = &[
        ("demo::leaf", "demo::leaf", "demo::Trait::leaf", &["'_"]),
        ("demo::leaf", "demo::leaf::<'_>", "demo::leaf", &["'a"]),
        ("demo::gen", "demo::other", "demo::gen", &["u8"]),
        (
            "demo::Marker::tag",
            "<demo::Wrap as demo::Other>::tag",
            "demo::Marker::tag",
            &["demo::Wrap"],
        ),
        (
            "demo::Marker::tag",
            "<demo::Wrap as demo::Marker>::other",
            "demo::Marker::tag",
            &["demo::Wrap"],
        ),
        (mk_cen, q_wrap, "demo::Marker::<u8>::tag", &["demo::Wrap"]),
        (mk_cen, q_wrap, "Marker", &["demo::Wrap"]),
        (mk_cen, q_wrap, "demo::Marker::other", &["demo::Wrap"]),
        (mk_cen, oth_sel, "demo::Marker::tag", &["demo::Wrap"]),
        (mk_cen, "<demo::Wrap as demo::Marker>::other", "demo::Marker::tag", &["demo::Wrap"]),
        (
            "demo::<impl demo::Wrap>::tag",
            "demo::<impl demo::Wrap>::tag",
            "demo::Marker::tag",
            &["demo::Wrap"],
        ),
        (oth_cen, oth_sel, "demo::Marker::tag", &["demo::Wrap"]),
    ];
    for &(cen, sel, inst, args) in rejections {
        assert_instantiation_rejected(cen, sel, inst, args);
    }
}

#[test]
fn spec_source_targets_v2_module_digest_and_fallback() {
    let manual = SpecSource::targets(["alpha", "beta"]);
    assert_eq!(manual.target_paths(), ["alpha", "beta"]);
    assert_eq!(manual, SpecSource::from(vec!["alpha".to_owned(), "beta".to_owned()]));

    let manual_ledger: Ledger = build(
        &[
            LabeledInput { label: "manual.rs".into(), input: Input::Spec(manual) },
            labeled_receipt("r.json", "demo", &["alpha"], None),
        ],
        None,
        false,
    )
    .expect("build with unbound SpecSource::targets");
    let alpha_manual: &Entry = manual_ledger.items.get("rust-path-v1::alpha").unwrap();
    assert_eq!(alpha_manual.tier, Tier::Deferred);
    assert!(alpha_manual.contracts.contains("spec:manual.rs"));
    assert!(alpha_manual.conditions.is_empty() && alpha_manual.evidence.is_none());

    // Multi-file `spec_inputs`: file 0 lowers cleanly while file 1 breaks
    // whole-set lowering, exercising single-file V1 and V2Module fallbacks.
    let valid_text = "external_spec! { \
        #[spec(claim = \"core\", requires(x > 0))] fn keep(x: u8) -> u8; \
        #[spec(claim = \"core\", requires(z > 0))] fn extra(z: u8) -> u8; \
        #[spec(requires(w > 0))] fn solo(w: u8) -> u8; }";
    let broken_text = "external_spec! { \
        #[spec(claim = \"core\", requires(missing_helper(y)))] fn drop_fn(y: u8) -> u8; }";
    let src = [
        Source { label: "a.rs".into(), text: valid_text.into(), module: Vec::new() },
        Source { label: "b.rs".into(), text: broken_text.into(), module: Vec::new() },
    ];
    let inputs = spec_inputs(&src).expect("list_targets succeeds");
    assert_eq!(inputs.len(), 2);

    let digest = |opts: Options| {
        let mod_name = if opts.format == Format::V2Module { "Specs.demo.core" } else { "Spec" };
        let spec_decl = format!("{mod_name}.specs");
        manifest_sha256(&spec_decl, mod_name, &lower_with(&src[..1], &opts).ok().unwrap().spec_lean)
    };
    let v2_opts = Options {
        claim: Some("core".into()),
        format: Format::V2Module,
        crate_slug: Some("demo".into()),
        ..Options::default()
    };
    let v2_digest = digest(v2_opts);
    let target_digest = digest(Options { targets: vec!["extra".into()], ..Options::default() });
    let solo_digest = digest(Options::default());

    let ledger = build(
        &[
            inputs[0].clone(),
            inputs[1].clone(),
            labeled_receipt("r_v2.json", "demo", &["keep"], Some(&v2_digest)),
            labeled_receipt("r_t.json", "demo", &["extra"], Some(&target_digest)),
            labeled_receipt("r_s.json", "demo", &["solo"], Some(&solo_digest)),
        ],
        None,
        false,
    )
    .expect("V2Module, single-file V1, and target-V1 fallbacks discharge items");
    let keep = ledger.items.get("rust-path-v1::keep").unwrap();
    assert_eq!((keep.tier, keep.evidence.as_deref()), (Tier::ProvenClosed, Some("r_v2.json")));
    assert_eq!(ledger.items.get("rust-path-v1::extra").unwrap().tier, Tier::ProvenClosed);
    assert_eq!(ledger.items.get("rust-path-v1::solo").unwrap().tier, Tier::ProvenClosed);
    assert_eq!(ledger.items.get("rust-path-v1::drop_fn").unwrap().tier, Tier::Deferred);
}

#[test]
fn tier_helpers_diagnostic_escaping_and_unify_crate_controls() {
    let tier_names = "\
        uncontracted,deferred,assumed,runtime_checked,\
        checked_fuzz,envelope_minted,proven_conditional,proven_closed";
    for (tier, expected) in Tier::ALL.into_iter().zip(tier_names.split(',')) {
        assert_eq!(tier.name(), expected);
        assert_eq!(Tier::from_name(expected), Some(tier));
        assert_eq!(tier.is_proven(), matches!(tier, Tier::ProvenConditional | Tier::ProvenClosed));
    }
    assert_eq!(Tier::from_name("unknown_tier"), None);
    assert!(ScopeKind::SelectedUnit < ScopeKind::Crate);

    let nasty =
        "ab\x00\n\r\u{001b}\u{061c}\u{200e}\u{200f}\u{2028}\u{2029}\u{202e}\u{2066}c\u{00e9}";
    let escaped = escape_controls(nasty);
    for ch in "\x00\n\r\u{001b}\u{061c}\u{200e}\u{200f}\u{2028}\u{2029}\u{202e}\u{2066}".chars() {
        assert!(!escaped.contains(ch), "{escaped}");
    }
    assert!(escaped.ends_with("c\u{00e9}"), "{escaped}");

    let bad = Source {
        label: "bad\u{202e}\u{001b}.rs".into(),
        text: "external_spec! { /* \u{202e}\u{001b} */ fn b( ".into(),
        module: Vec::new(),
    };
    let diag_err = spec_inputs(&[bad]).expect_err("broken syntax fails spec_inputs");
    assert!(diag_err.contains('\n'), "expected preserved newlines in {diag_err}");
    assert!(!diag_err.contains('\u{202e}') && !diag_err.contains('\u{001b}'), "{diag_err}");

    let crate_err = build(
        &[
            labeled_receipt("one.json", "one", &["a"], None),
            labeled_receipt("two\u{001b}.json", "two\u{001b}[31m\u{202e}", &["a"], None),
        ],
        None,
        false,
    )
    .expect_err("mismatched crate names fail");
    assert!(crate_err.contains("is for crate"), "{crate_err}");
    assert!(!crate_err.contains('\u{001b}') && !crate_err.contains('\u{202e}'), "{crate_err}");
}

#[test]
fn spec_inputs_retains_manifest_digests_with_undocumented_unsafe_sibling() {
    let text = "\
#[cfg_attr(anneal, anneal::spec(claim = \"core\", ensures(|r| r == x)))]
pub fn documented_safe(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::spec(claim = \"other\", safety_requires(x != 0u8)))]
pub unsafe fn undocumented_sibling(x: u8) -> u8 { x }
";
    let src = [Source { label: "lib.rs".into(), text: text.into(), module: Vec::new() }];
    let inputs = spec_inputs(&src).expect("spec_inputs succeeds despite missing # Safety doc");
    let digest_opts =
        Options { safety_docs: anneal_spec_lower::SafetyDocsPolicy::Allow, ..Options::default() };
    let expected_digest = manifest_sha256(
        "Spec.specs",
        "Spec",
        &lower_with(&src, &digest_opts).ok().unwrap().spec_lean,
    );
    let ledger = build(
        &[
            inputs[0].clone(),
            labeled_receipt("r.json", "demo", &["documented_safe"], Some(&expected_digest)),
        ],
        None,
        false,
    )
    .expect("ledger build succeeds");
    assert_eq!(ledger.items.get("rust-path-v1::documented_safe").unwrap().tier, Tier::ProvenClosed);
}
