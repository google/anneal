// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify ADT `abbrev ty_<k>` deduplication, topological order, per-shard
//! type scoping, post-move single-field downcast discriminants, `Vec`-to-slice
//! coercions, and `Body.abi` / `--overflow-checks` metadata reflection.

#![forbid(unsafe_code)]
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

fn run_capture(cwd: &Path, source: &str, out_dir: &Path, extra: &[&str]) -> Output {
    let lib_rs = cwd.join("lib.rs");
    std::fs::write(&lib_rs, source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(cwd)
        .arg("capture")
        .arg("--crate-root")
        .arg(&lib_rs)
        .arg("--crate-name=adt_meta")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(out_dir)
        .arg("--sysroot")
        .arg(sysroot())
        .arg("--source-file")
        .arg(&lib_rs)
        .args(extra)
        .output()
        .unwrap()
}

fn parse_ty_abbrevs(lean: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut cursor = 0usize;
    while let Some(rel) = lean[cursor..].find("abbrev ty_") {
        let start = cursor + rel;
        let after_prefix = start + "abbrev ty_".len();
        let ws = lean[after_prefix..].find(' ').unwrap();
        let idx: usize = lean[after_prefix..after_prefix + ws].parse().unwrap();
        let rhs_marker = " : Trusted.MirAst.MirTy :=\n  ";
        let rhs_rel = lean[after_prefix..].find(rhs_marker).unwrap();
        let rhs_start = after_prefix + rhs_rel + rhs_marker.len();
        let rhs_len = lean[rhs_start..].find("\n\n").unwrap_or(lean.len() - rhs_start);
        out.push((idx, lean[rhs_start..rhs_start + rhs_len].to_owned()));
        cursor = rhs_start + rhs_len;
    }
    out
}

fn assert_ty_abbrevs_valid(label: &str, lean: &str, leaked_names: &[&str]) -> Vec<(usize, String)> {
    for name in leaked_names {
        assert!(!lean.contains(name), "{label}: Rust name {name:?} leaked into Lean:\n{lean}");
    }
    let abbrevs = parse_ty_abbrevs(lean);
    assert!(!abbrevs.is_empty(), "{label}: expected abbrev ty_<k> defs in:\n{lean}");
    let mut seen_rhs = BTreeSet::new();
    for (pos, (idx, rhs)) in abbrevs.iter().enumerate() {
        assert_eq!(*idx, pos, "{label}: non-sequential ty_{idx} at pos {pos}");
        assert!(seen_rhs.insert(rhs.clone()), "{label}: duplicate abbrev rhs for ty_{idx}:\n{rhs}");
        for word in rhs.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if let Some(num) = word.strip_prefix("ty_").and_then(|s| s.parse::<usize>().ok()) {
                assert!(num < *idx, "{label}: ty_{idx} references later/self ty_{num}:\n{rhs}");
            }
        }
    }
    if let Some(body_pos) = lean.find("def body_0 : Trusted.MirAst.Body :=") {
        let body_section = &lean[body_pos..];
        for inline in ["MirTy.struct_", "MirTy.adtEnum", "MirTy.enum", "MirTy.recAdt"] {
            assert!(
                !body_section.contains(inline),
                "{label}: body section inlined {inline}:\n{body_section}"
            );
        }
    }
    abbrevs
}

#[test]
fn adt_abbrev_dedup_topo_order_and_sharded_isolation() {
    let source = r#"
#[derive(Clone, Copy)]
pub struct Inner {
    pub a: u32,
    pub b: u8,
}
pub enum Choice {
    First(Inner),
    Second(u16),
}
pub struct RecNode {
    pub val: u32,
    pub next: Option<Box<RecNode>>,
}
pub struct Outer {
    pub inner: Inner,
    pub choice: Choice,
    pub node: Option<RecNode>,
}
const DEFAULT_INNER: Inner = Inner { a: 1, b: 2 };
pub fn use_outer(o: Outer, i: Inner, c: Choice) -> u32 {
    let extra = DEFAULT_INNER;
    let sum = o.inner.a.wrapping_add(i.a).wrapping_add(extra.a);
    match c {
        Choice::First(x) => sum.wrapping_add(x.a),
        Choice::Second(y) => sum.wrapping_add(y as u32),
    }
}
pub fn touch_rec(n: RecNode, again: Inner) -> u32 {
    let base = n.val.wrapping_add(again.a);
    match n.next {
        Some(_child) => base.wrapping_add(1),
        None => base,
    }
}
pub fn just_inner(x: Inner) -> u8 {
    x.b
}
"#;
    let leaked = ["Inner", "Choice", "RecNode", "Outer", "use_outer", "touch_rec", "just_inner"];
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();

    // Unsharded capture deduplicates ADTs across bodies, constants, and locals.
    let unsharded_dir = base.join("out-unsharded");
    let out = run_capture(&base, source, &unsharded_dir, &["--panic=abort", "--scope=crate"]);
    assert!(
        out.status.success(),
        "unsharded failed: {} {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = std::fs::read_to_string(unsharded_dir.join("Captured.lean")).unwrap();
    let abbrevs = assert_ty_abbrevs_valid("unsharded", &lean, &leaked);
    assert!(abbrevs.len() >= 5, "expected Inner, Choice, RecNode struct+recAdt, Outer: {lean}");
    assert!(
        abbrevs.iter().any(|(_, r)| r.contains("MirTy.struct_") && r.contains("ty_")),
        "expected Outer struct abbrev to reference earlier abbrev(s): {lean}"
    );
    assert!(
        abbrevs.iter().any(|(_, r)| r.contains("MirTy.recAdt") && r.contains("ty_")),
        "expected RecNode recAdt abbrev to reference inner struct abbrev: {lean}"
    );

    // Sharded capture scopes `abbrev ty_<k>` independently to each shard.
    let sharded_dir = base.join("out-sharded");
    let sout = run_capture(
        &base,
        source,
        &sharded_dir,
        &["--panic=abort", "--scope=crate", "--shard-min-bodies=1", "--shard-max-bodies=1"],
    );
    assert!(
        sout.status.success(),
        "sharded failed: {} {}",
        String::from_utf8_lossy(&sout.stdout),
        String::from_utf8_lossy(&sout.stderr)
    );
    let root_lean = std::fs::read_to_string(sharded_dir.join("Captured.lean")).unwrap();
    assert!(!root_lean.contains("abbrev ty_"), "sharded root must not hold abbrevs: {root_lean}");
    assert!(root_lean.contains("public import Captured.Shard_000"), "{root_lean}");
    let shards_json: Value =
        serde_json::from_slice(&std::fs::read(sharded_dir.join("capture_shards.json")).unwrap())
            .unwrap();
    let shards = shards_json["shards"].as_array().unwrap();
    assert_eq!(shards.len(), 4, "{shards_json}");
    for idx in 0..shards.len() {
        let shard_lean =
            std::fs::read_to_string(sharded_dir.join(format!("Captured/Shard_{idx:03}.lean")))
                .unwrap();
        assert_ty_abbrevs_valid(&format!("shard_{idx:03}"), &shard_lean, &leaked);
    }
}

#[test]
fn moved_enum_discr_vec_to_slice_owned_tree_and_multifield_refusal() {
    let positive = r#"
pub enum RecEnum {
    Node(Box<RecEnum>),
    Leaf(u32),
}
pub enum TagPayload {
    A(u32),
    B(u16),
}
pub fn opt_box_unwrap(o: Option<Box<u32>>) -> u32 {
    match o {
        Some(b) => *b,
        None => 0,
    }
}
pub fn res_box_try(r: Result<Box<u32>, u8>) -> Result<u32, u8> {
    let b = r?;
    Ok(*b)
}
pub fn rec_enum_depth(e: RecEnum) -> u32 {
    match e {
        RecEnum::Node(_inner) => 1,
        RecEnum::Leaf(v) => v,
    }
}
pub fn vec_slice_tree(opt_v: Option<Vec<u8>>, items: &Vec<TagPayload>) -> usize {
    let head = match opt_v {
        Some(v) => v.len(),
        None => 0,
    };
    let s: &[TagPayload] = items;
    head.saturating_add(s.len())
}
"#;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let pos_dir = base.join("out-pos");
    let pos_out = run_capture(&base, positive, &pos_dir, &["--panic=abort", "--scope=crate"]);
    assert!(
        pos_out.status.success(),
        "positive failed: {} {}",
        String::from_utf8_lossy(&pos_out.stdout),
        String::from_utf8_lossy(&pos_out.stderr)
    );
    let lean = std::fs::read_to_string(pos_dir.join("Captured.lean")).unwrap();
    assert!(lean.contains("ProjectionElem.downcast"), "{lean}");
    assert!(lean.contains("Rvalue.discriminant"), "{lean}");
    assert!(lean.contains("MirTy.vec"), "{lean}");
    assert!(lean.contains("MirTy.slice"), "{lean}");
    assert!(lean.contains("MirTy.recAdt"), "{lean}");

    // Multi-field immediate enum variant downcast move must fail closed.
    let negative = r#"
pub enum Pair {
    Two(Box<u32>, u32),
    Empty,
}
pub fn bad_pair(p: Pair) -> u32 {
    match p {
        Pair::Two(b, n) => (*b).wrapping_add(n),
        Pair::Empty => 0,
    }
}
"#;
    let neg_dir = base.join("out-neg");
    let neg_out = run_capture(&base, negative, &neg_dir, &["--panic=abort", "--select=bad_pair"]);
    assert_eq!(neg_out.status.code(), Some(1), "{neg_out:?}");
    let failure: Value = serde_json::from_slice(&neg_out.stdout).unwrap();
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("projected move operands other than a field chain"),
        "{failure}"
    );
    assert!(std::fs::symlink_metadata(neg_dir.join("capture.json")).is_err());
}

#[test]
fn body_abi_and_overflow_checks_match_manifest_lean_and_ffi_exports() {
    let source = r#"
pub fn rust_add(a: u32, b: u32) -> u32 {
    a + b
}
#[unsafe(no_mangle)]
pub extern "C" fn c_add(a: u32, b: u32) -> u32 {
    a + b
}
#[unsafe(no_mangle)]
pub extern "system" fn sys_id(x: u32) -> u32 {
    x
}
"#;
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();

    for (label, extra, expected_overflow) in [
        ("default-no-overflow", vec!["--scope=crate", "--allow-foreign-exports"], false),
        (
            "with-overflow-checks",
            vec!["--scope=crate", "--allow-foreign-exports", "--overflow-checks"],
            true,
        ),
    ] {
        let out_dir = base.join(format!("out-{label}"));
        let res = run_capture(&base, source, &out_dir, &extra);
        assert!(
            res.status.success(),
            "{label}: {} {}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
        let receipt: Value = serde_json::from_slice(&res.stdout).unwrap();
        assert_eq!(receipt["ffi_export_count"], 2, "{label}: {receipt}");

        let manifest: Value =
            serde_json::from_slice(&std::fs::read(out_dir.join("capture.json")).unwrap()).unwrap();
        assert_eq!(manifest["configuration"]["overflow_checks"], expected_overflow);
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        assert_eq!(bodies.len(), 3, "{manifest}");
        assert!(
            bodies.iter().any(|b| b["identity"] == "rust-path-v1::rust_add" && b["abi"].is_null())
        );
        assert!(bodies.iter().any(|b| {
            b["identity"] == "rust-path-v1::c_add"
                && b["abi"]["kind"] == "c"
                && b["abi"]["unwind"] == false
        }));
        assert!(bodies.iter().any(|b| {
            b["identity"] == "rust-path-v1::sys_id"
                && b["abi"]["kind"] == "system"
                && b["abi"]["unwind"] == false
        }));

        let exports: Value =
            serde_json::from_slice(&std::fs::read(out_dir.join("ffi_exports.json")).unwrap())
                .unwrap();
        let ex_arr = exports["exports"].as_array().unwrap();
        assert_eq!(ex_arr.len(), 2, "{exports}");
        assert!(ex_arr.iter().any(|e| e["symbol"] == "c_add" && e["abi"]["kind"] == "c"));
        assert!(ex_arr.iter().any(|e| e["symbol"] == "sys_id" && e["abi"]["kind"] == "system"));

        let lean = std::fs::read_to_string(out_dir.join("Captured.lean")).unwrap();
        assert!(lean.contains("abi := Trusted.MirAst.AbiKind.rust"), "{lean}");
        assert!(lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{lean}");
        assert!(lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{lean}");
        assert!(lean.contains(&format!("overflowChecks := {expected_overflow}")), "{lean}");
        assert_eq!(lean.contains("TerminatorKind.assert"), expected_overflow, "{lean}");
    }
}
