// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_obligations` SHA-256 remainder length blocks,
//! `opt_sha256_field` validation, `parse_angle_args` and `parse_char_lit_at`
//! escapes, `split_callable_owner`, `segments` / `single` instantiation
//! dispatch matching, CLI `--spec` deduplication and `--spec-src-root`
//! derivation, plus duplicate `--receipt` / `--request` smoke checks.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_obligations::{build, spec_inputs, Input, LabeledInput, Receipt, Request, Tier};
use anneal_spec_lower::{lower_with, Options, Source};
use serde_json::{json, Value};

const UNMATCHED_MSG: &str = "neither a selected census function nor an instantiation";
static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
        let name = format!("anneal-obligations-{tag}-{}-{id}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path).expect("create exclusive temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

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
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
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
    json!({
        "schema_version": 3, "status": st, "taint_reasons": [], "experimental": false,
        "spec_warnings": [], "scope": scope, "configuration": {"crate_name": krate},
        "correspondence_provenance": {"schema_version": 1}, "census": census,
        "selected": selected,
        "audit": {
            "canonicalRoot": format!("Trusted.MirSemantics.{root}"),
            "axioms": ["propext"], "sorryDeclarations": [], "replay": true, "exactType": true,
        },
    })
}

fn receipt_with_inst(cen: &str, sel: &str, inst: &str, args: &[&str]) -> Result<Receipt, String> {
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

#[test]
fn sha256_remainder_and_opt_sha256_field_edges() {
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    );
    // Find a spec whose lowered Lean text has `len % 64 >= 56` so `sha256_hex`
    // writes `bit_len` into the second 64-byte block (`tail[120..128]`).
    let mut padded = None;
    for pad in 0..64 {
        let name = format!("f_{}", "x".repeat(pad));
        let text = format!("external_spec! {{ #[spec(requires(true))] fn {name}() -> u8; }}");
        let src = [Source { label: "s.rs".into(), text, module: Vec::new() }];
        let lean = lower_with(&src, &Options::default()).ok().unwrap().spec_lean;
        if lean.len() % 64 >= 56 {
            padded = Some((name, src, lean));
            break;
        }
    }
    let (fn_name, src, lean) = padded.expect("found >=56 remainder Lean source");
    assert!(lean.len() % 64 >= 56);
    let digest = manifest_sha256("Spec.specs", "Spec", &lean);
    let inputs = spec_inputs(&src).unwrap();
    let mut rdoc = base_receipt(
        "demo",
        "crate_verified",
        json!({"kind": "crate"}),
        json!([{"def_id": 1, "path": fn_name, "kind": "Fn", "has_body": true, "selected": true}]),
        json!([{"def_id": 1, "path": fn_name, "body_index": 0}]),
    );
    rdoc.as_object_mut().unwrap().insert("specification_manifest_sha256".into(), json!(digest));
    let receipt = LabeledInput {
        label: "r.json".into(),
        input: Input::Receipt(Receipt::from_json(&rdoc).unwrap()),
    };
    let ledger = build(&[inputs[0].clone(), receipt], None, false).unwrap();
    assert_eq!(ledger.items[&format!("rust-path-v1::{fn_name}")].tier, Tier::ProvenClosed);

    // `opt_sha256_field` must reject non-string values and non-64-hex strings.
    for (key, bad_val) in [
        ("request_sha256", json!(123)),
        ("specification_manifest_sha256", json!(true)),
        ("request_sha256", json!("abcd")),
    ] {
        let mut bad =
            base_receipt("demo", "crate_verified", json!({"kind": "crate"}), json!([]), json!([]));
        bad.as_object_mut().unwrap().insert(key.into(), bad_val);
        let err = Receipt::from_json(&bad).unwrap_err();
        assert!(
            err.contains(&format!("/{key} must be a 64-character hex SHA-256 string")),
            "unexpected err: {err}"
        );
    }
}

#[test]
fn path_parse_angle_args_and_char_escapes_edges() {
    // `parse_angle_args` must return `Some(vec![])` on empty `<>`.
    let empty_angle = receipt_with_inst(
        "demo::<impl demo::Tr for demo::S>::m",
        "demo::<demo::S as demo::Tr<>>::m",
        "demo::Tr::m",
        &["demo::S"],
    )
    .unwrap();
    assert!(empty_angle.selected.contains("demo::<demo::S as demo::Tr<>>::m"));

    // `parse_char_lit_at` must decode `\r` (0x0d) and `\\` (0x5c) as well as
    // base-16 `\u{...}` and `\xHH` escapes.
    let ok_cr = receipt_with_inst("demo::f", "demo::f::<'\\r'>", "demo::f", &["'\\u{d}'"]).unwrap();
    assert!(ok_cr.selected.contains("demo::f::<'\\r'>"));

    let ok_bs = receipt_with_inst("demo::f", "demo::f::<'\\\\'>", "demo::f", &["'\\x5c'"]).unwrap();
    assert!(ok_bs.selected.contains("demo::f::<'\\\\'>"));

    for (sel, arg) in [("demo::f::<'?'>", "'\\r'"), ("demo::f::<'?'>", "'\\\\'")] {
        let err = receipt_with_inst("demo::f", sel, "demo::f", &[arg]).unwrap_err();
        assert!(err.contains(UNMATCHED_MSG), "got {err}");
    }
}

#[test]
fn instantiation_split_owner_segments_and_trait_dispatch_edges() {
    // `split_callable_owner` must return `None` for single-segment `TyParam`.
    let single_seg = base_receipt(
        "demo",
        "selected_unit_verified",
        json!({
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": "f", "args": ["'static"]}],
        }),
        json!([
            {"def_id": 1, "path": "f", "kind": "Fn", "has_body": true, "selected": false},
            {"def_id": 2, "path": "f", "kind": "TyParam", "has_body": false, "selected": false},
        ]),
        json!([{"def_id": 1, "path": "f", "body_index": 0}]),
    );
    let parsed = Receipt::from_json(&single_seg).unwrap();
    assert!(parsed.selected.contains("f"));

    // Positive trait-dispatch baseline for `match_trait_dispatch_args`.
    let ok_disp = receipt_with_inst(
        "demo::Tr::m",
        "<demo::S as demo::Tr>::m::<u8>",
        "demo::Tr::m",
        &["demo::S", "u8"],
    )
    .unwrap();
    assert!(ok_disp.selected.contains("<demo::S as demo::Tr>::m::<u8>"));

    // Negative rejections covering:
    // - `direct_args_match_segments`: trailing method generic arg mismatch,
    // - `direct_args_match_segments`: impl trait generic arg unification fail,
    // - `segments_match_same_def`: `ImplInherent` vs `QualifiedAs` mismatch,
    // - `match_trait_dispatch_args`: arity shorter than `1 + trait_args + m`,
    // - `match_trait_dispatch_args`: method generic arg mismatch.
    for (cen, sel, inst, args) in [
        (
            "demo::<impl demo::S>::m",
            "demo::<impl demo::S>::m::<u16>",
            "demo::<impl demo::S>::m",
            &["u8"][..],
        ),
        (
            "demo::<impl demo::Tr<u8> for T>::m",
            "demo::<demo::S as demo::Tr<u16>>::m",
            "demo::<impl demo::Tr<u8> for T>::m",
            &["demo::S"][..],
        ),
        ("<impl T>::m", "<demo::S as demo::Tr>::m", "<impl T>::m", &["demo::S"][..]),
        ("demo::Tr::m", "<demo::S as demo::Tr<u8>>::m", "demo::Tr::m", &["demo::S"][..]),
        ("demo::Tr::m", "<demo::S as demo::Tr>::m::<u16>", "demo::Tr::m", &["demo::S", "u8"][..]),
    ] {
        let err = receipt_with_inst(cen, sel, inst, args).unwrap_err();
        assert!(err.contains(UNMATCHED_MSG), "({cen}, {sel}): {err}");
    }
}

#[test]
fn cli_dedup_and_spec_src_root_module_path_edges() {
    let dir = TempDir::new("cli-edges");
    let src_root = dir.0.join("src");
    let spec_rel = "sub/mod_a.rs";
    fs::create_dir_all(src_root.join("sub")).unwrap();
    let spec_ns = "anneal";
    let spec_text = format!("#[{spec_ns}::spec(requires(true))]\nfn foo() -> u8 {{ 1 }}\n");
    fs::write(src_root.join(spec_rel), &spec_text).unwrap();

    let src = [Source {
        label: spec_rel.into(),
        text: spec_text,
        module: vec!["sub".into(), "mod_a".into()],
    }];
    let lean = lower_with(&src, &Options::default()).ok().unwrap().spec_lean;
    let digest = manifest_sha256("Spec.specs", "Spec", &lean);

    let r_path = dir.0.join("receipt.json");
    let q_path = dir.0.join("request.json");
    let q_val = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs", "crate_name": "demo",
            "crate_type": "lib", "panic": "unwind", "overflow_checks": true,
            "edition": "2024", "target": "x86_64-unknown-linux-gnu", "cfg": [],
            "env": {}, "source_files": ["src/lib.rs"], "stdlib_crate": "core"
        },
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": "lean", "specification": "Spec.specs", "theorem": "Proof.verify",
            "specification_module": "Specs.demo.Main", "theorem_module": null,
            "spec_closure": "closure_v1",
            "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
        }
    });
    let req_sha = Request::from_json(&q_val).unwrap().request_sha256.unwrap();
    let mut rdoc = base_receipt(
        "demo",
        "crate_verified",
        json!({"kind": "crate"}),
        json!([{
            "def_id": 1, "path": "sub::mod_a::foo", "kind": "Fn",
            "has_body": true, "selected": true
        }]),
        json!([{"def_id": 1, "path": "sub::mod_a::foo", "body_index": 0}]),
    );
    let r_obj = rdoc.as_object_mut().unwrap();
    r_obj.insert("specification_manifest_sha256".into(), json!(digest));
    r_obj.insert("request_sha256".into(), json!(req_sha));
    fs::write(&r_path, serde_json::to_vec(&rdoc).unwrap()).unwrap();
    fs::write(&q_path, serde_json::to_vec(&q_val).unwrap()).unwrap();

    let r_str = r_path.to_str().unwrap();
    let q_str = q_path.to_str().unwrap();
    let root_str = src_root.to_str().unwrap();
    let bin = env!("CARGO_BIN_EXE_cargo-anneal-obligations");

    // `--spec` deduplicates (`sources.len() == 3`) and `--spec-src-root`
    // derives `sub::mod_a`; duplicate `--receipt`/`--request` are accepted
    // (smoke check; `main.rs` dedup is masked by `ledger::build`).
    let out = Command::new(bin)
        .args([
            "--format",
            "json",
            "--crate",
            "demo",
            "--receipt",
            r_str,
            "--receipt",
            r_str,
            "--request",
            q_str,
            "--request",
            q_str,
            "--spec-src-root",
            root_str,
            "--spec",
            spec_rel,
            "--spec",
            spec_rel,
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let ledger: Value = serde_json::from_slice(&out.stdout).unwrap();
    let items = ledger["items"].as_array().unwrap();
    assert_eq!(items.len(), 1, "unexpected extra items: {items:?}");
    let entry = &items[0];
    assert_eq!(entry["id"], "rust-path-v1::sub::mod_a::foo");
    assert_eq!(entry["tier"], "proven_closed");
    assert!(entry["contracts"].as_array().unwrap().iter().any(|c| c == "spec:sub/mod_a.rs"));
    assert_eq!(ledger["sources"].as_array().unwrap().len(), 3);
}
