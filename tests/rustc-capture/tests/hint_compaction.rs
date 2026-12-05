// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `--hint-mode compact`, `--hint-marker-path`, and
//! the `mir_span_map.json` sideband.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

struct CaptureFixture {
    dir: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl CaptureFixture {
    fn new(source: &str) -> Self {
        let dir = tempfile::tempdir().expect("create fixture tempdir");
        let source_path = dir.path().join("input.rs");
        std::fs::write(&source_path, source.as_bytes()).expect("write source");
        let output = dir.path().join("output");
        Self { dir, source: source_path, output }
    }

    fn cmd(&self, select: &str) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command
            .current_dir(self.dir.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot())
            .arg("--source-file")
            .arg(&self.source)
            .arg("--source-root")
            .arg(self.dir.path())
            .arg(format!("--select={select}"));
        command
    }

    fn run_ok(&self, mut cmd: Command) -> Value {
        let out = cmd.output().expect("run anneal-rustc-capture");
        assert!(
            out.status.success(),
            "expected success, got status={:?}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        serde_json::from_slice(&out.stdout).expect("parse cli json")
    }

    fn run_err(&self, mut cmd: Command) -> (Output, Value) {
        let out = cmd.output().expect("run anneal-rustc-capture");
        assert!(
            !out.status.success(),
            "expected failure, got success\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        for name in ["capture.json", "Captured.lean", "mir_span_map.json"] {
            assert!(
                std::fs::symlink_metadata(self.output.join(name)).is_err(),
                "artifact {name} should not exist after failure"
            );
        }
        let val = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| {
            panic!("expected json error on stdout, got: {}", String::from_utf8_lossy(&out.stdout))
        });
        (out, val)
    }

    fn read_json(&self, name: &str) -> Value {
        let bytes = std::fs::read(self.output.join(name)).expect("read output json");
        serde_json::from_slice(&bytes).expect("parse output json")
    }

    fn read_bytes(&self, name: &str) -> Vec<u8> {
        std::fs::read(self.output.join(name)).expect("read output bytes")
    }

    fn exists(&self, name: &str) -> bool {
        Path::new(&self.output).join(name).exists()
    }
}

#[test]
fn compact_mode_bare_unit_marker_is_byte_identical_to_baseline() {
    let baseline_src = r#"
pub fn selected(x: u32, y: u32) -> u32 {
    let a = x.wrapping_add(1);
    let b = a.wrapping_add(y);
    b
}
"#;
    // `{{}}` lowers to `ConstLit::ZeroSized` (Profile v1), so compaction stays
    // inside Profile v1 and emits byte-identical `Captured.lean`.
    let hinted_v1_src = r#"
macro_rules! internal_marker {
    ($($t:tt)*) => { { {} } };
}

pub fn selected(x: u32, y: u32) -> u32 {
    let a = x.wrapping_add(1);
    internal_marker!(a >= x || a == 0);
    let b = a.wrapping_add(y);
    b
}
"#;
    // Bare `()` lowers to `Rvalue::AggregateTuple([])` (Profile v2), so
    // compaction keeps `program.bodies` identical to baseline while preserving
    // `mir_profile_version == 2` (no unproven v2->v1 cross-profile downgrade).
    let hinted_tuple_src = r#"
macro_rules! internal_marker {
    ($($t:tt)*) => { () };
}

pub fn selected(x: u32, y: u32) -> u32 {
    let a = x.wrapping_add(1);
    internal_marker!(a >= x || a == 0);
    let b = a.wrapping_add(y);
    b
}
"#;

    let base = CaptureFixture::new(baseline_src);
    let base_resp = base.run_ok(base.cmd("selected"));
    assert_eq!(base_resp["status"], "captured");
    assert!(base_resp.get("mir_span_map").is_none());
    assert!(!base.exists("mir_span_map.json"));

    let hinted = CaptureFixture::new(hinted_v1_src);
    let mut cmd = hinted.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::internal_marker");
    let hinted_resp = hinted.run_ok(cmd);
    assert_eq!(hinted_resp["status"], "captured");
    assert_eq!(hinted_resp["elided_hint_count"], 1);
    assert!(hinted_resp.get("mir_span_map").is_some());
    assert!(hinted.exists("mir_span_map.json"));

    let base_manifest = base.read_json("capture.json");
    let hinted_manifest = hinted.read_json("capture.json");
    assert_eq!(hinted_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(
        base_manifest["program"]["bodies"], hinted_manifest["program"]["bodies"],
        "compacted program.bodies must match hint-free baseline identically"
    );
    assert_eq!(
        base.read_bytes("Captured.lean"),
        hinted.read_bytes("Captured.lean"),
        "compacted Captured.lean must be byte-identical to hint-free baseline"
    );

    let hinted_tuple = CaptureFixture::new(hinted_tuple_src);
    let mut cmd_tuple = hinted_tuple.cmd("selected");
    cmd_tuple.arg("--hint-mode=compact").arg("--hint-marker-path=session::internal_marker");
    let tuple_resp = hinted_tuple.run_ok(cmd_tuple);
    assert_eq!(tuple_resp["status"], "captured");
    assert_eq!(tuple_resp["elided_hint_count"], 1);
    let tuple_manifest = hinted_tuple.read_json("capture.json");
    assert_eq!(
        tuple_manifest["program"]["mir_profile_version"], 2,
        "eliding Profile v2 AggregateTuple([]) marker must preserve mir_profile_version == 2"
    );
    assert_eq!(
        base_manifest["program"]["bodies"], tuple_manifest["program"]["bodies"],
        "compacted program.bodies for tuple marker must match hint-free baseline identically"
    );

    let hinted_src = hinted_v1_src;

    let span_map = hinted.read_json("mir_span_map.json");
    assert_eq!(span_map["schema_version"], 2);
    assert_eq!(span_map["hint_mode"], "compact");
    let body_spans = span_map["captured_body_spans"].as_array().expect("captured_body_spans array");
    assert_eq!(body_spans.len(), 1);
    assert_eq!(body_spans[0]["body"], "rust-path-v1::selected");
    assert_eq!(body_spans[0]["file"], "input.rs");
    let body_lo = body_spans[0]["lo"].as_u64().unwrap() as usize;
    let body_hi = body_spans[0]["hi"].as_u64().unwrap() as usize;
    assert!(hinted_src[body_lo..body_hi].starts_with('{'));
    assert!(hinted_src[body_lo..body_hi].contains("internal_marker!(a >= x || a == 0)"));

    let entries = span_map["entries"].as_array().expect("entries array");
    assert_eq!(entries.len(), 1);
    let entry = &entries[0];
    assert_eq!(entry["body"], "rust-path-v1::selected");
    // `x.wrapping_add(1)` terminates bb0 with a sysroot call; bb1 begins with
    // the call-argument `StorageDead` before the marker at statement index 1.
    assert_eq!(entry["block"], 1);
    assert_eq!(entry["stmt"], 1);
    assert_eq!(entry["macro_path"], "session::internal_marker");
    assert_eq!(entry["macro_ordinal"], 0);
    assert_eq!(entry["expansion_depth"], 1);
    assert_eq!(entry["hint_invocation_span"], entry["call_site"]);
    assert_eq!(entry["macro_def_site"]["file"], "input.rs");

    let cs = &entry["call_site"];
    assert_eq!(cs["file"], "input.rs");
    let lo = cs["lo"].as_u64().unwrap() as usize;
    let hi = cs["hi"].as_u64().unwrap() as usize;
    assert_eq!(
        &hinted_src[lo..hi],
        "internal_marker!(a >= x || a == 0)",
        "call_site [lo..hi] must slice the exact marker invocation"
    );
    assert_eq!(cs["line"], 8);
    assert_eq!(cs["col"], 5);

    let locals = entry["in_scope_locals"].as_array().expect("in_scope_locals array");
    let find_local = |name: &str| locals.iter().find(|l| l["name"] == name);
    let lx = find_local("x").expect("x in scope");
    assert_eq!(lx["status"], "ok");
    assert_eq!(lx["is_arg"], true);
    assert!(lx["arg_projection"].is_null());
    assert_eq!(lx["init_state"], "initialized");
    assert_eq!(lx["local_id"], lx["ty_index"]);
    let ly = find_local("y").expect("y in scope");
    assert_eq!(ly["status"], "ok");
    assert_eq!(ly["is_arg"], true);
    let la = find_local("a").expect("a in scope");
    assert_eq!(la["status"], "ok");
    assert_eq!(la["is_arg"], false);
    assert_eq!(la["init_state"], "initialized");
    assert!(find_local("b").is_none(), "`b` is declared after the hint and must not be in scope");
}

#[test]
fn compact_mode_block_unit_marker_and_multi_block_loop_are_byte_identical() {
    // Exercises a zerocopy-style alignment/padding calculation with a loop and
    // multiple Profile v1 (`ConstLit::ZeroSized`) marker macros across blocks.
    let baseline_src = r#"
pub fn align_up_loop(mut cur: usize, align: usize, steps: usize) -> usize {
    let mut i: usize = 0;
    while i < steps {
        let rem = if align == 0 { 0 } else { cur % align };
        if rem != 0 {
            cur = cur.wrapping_add(align.wrapping_sub(rem));
        }
        i = i.wrapping_add(1);
    }
    cur
}
"#;
    let hinted_src = r#"
macro_rules! marker_a {
    ($($t:tt)*) => { { {} } };
}
macro_rules! marker_b {
    ($($t:tt)*) => { { { {} } } };
}

pub fn align_up_loop(mut cur: usize, align: usize, steps: usize) -> usize {
    let mut i: usize = 0;
    marker_a!(entry);
    while i < steps {
        marker_a!(loop_inv_1);
        marker_b!(loop_inv_2);
        let rem = if align == 0 { 0 } else { cur % align };
        if rem != 0 {
            marker_b!(nonzero_rem);
            cur = cur.wrapping_add(align.wrapping_sub(rem));
        }
        i = i.wrapping_add(1);
    }
    marker_a!(exit);
    cur
}
"#;

    let base = CaptureFixture::new(baseline_src);
    let _ = base.run_ok(base.cmd("align_up_loop"));

    let hinted = CaptureFixture::new(hinted_src);
    let mut cmd = hinted.cmd("align_up_loop");
    cmd.arg("--hint-mode=compact")
        .arg("--hint-marker-path=session::marker_a")
        .arg("--hint-marker-path=session::marker_b");
    let resp = hinted.run_ok(cmd);
    assert_eq!(resp["elided_hint_count"], 5);

    let base_manifest = base.read_json("capture.json");
    let hinted_manifest = hinted.read_json("capture.json");
    assert_eq!(hinted_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(base_manifest["program"]["bodies"], hinted_manifest["program"]["bodies"]);
    assert_eq!(base.read_bytes("Captured.lean"), hinted.read_bytes("Captured.lean"));

    let span_map = hinted.read_json("mir_span_map.json");
    let entries = span_map["entries"].as_array().expect("entries array");
    assert_eq!(entries.len(), 5);
    let bodies = hinted_manifest["program"]["bodies"].as_array().expect("bodies");
    let blocks = bodies[0]["blocks"].as_array().expect("blocks");
    for entry in entries {
        let b = entry["block"].as_u64().unwrap() as usize;
        let s = entry["stmt"].as_u64().unwrap() as usize;
        assert!(b < blocks.len(), "block {b} out of bounds");
        let stmts = blocks[b]["statements"].as_array().unwrap();
        assert!(s <= stmts.len(), "stmt {s} > len {}", stmts.len());
    }
}

#[test]
fn compact_mode_on_hint_free_baseline_emits_empty_span_map() {
    let src = r#"
macro_rules! internal_marker {
    () => { () };
}

pub fn selected(x: u32) -> u32 {
    x.wrapping_add(7)
}
"#;
    let base = CaptureFixture::new(src);
    let _ = base.run_ok(base.cmd("selected"));

    let compact = CaptureFixture::new(src);
    let mut cmd = compact.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::internal_marker");
    let resp = compact.run_ok(cmd);
    assert_eq!(resp["elided_hint_count"], 0);
    assert_eq!(base.read_bytes("Captured.lean"), compact.read_bytes("Captured.lean"));
    let span_map = compact.read_json("mir_span_map.json");
    assert_eq!(span_map["entries"].as_array().unwrap().len(), 0);
}

#[test]
fn compact_mode_fails_closed_on_malformed_marker_expansions() {
    let bad_cases: [(&str, &str); 7] = [
        (
            "block_with_semicolon",
            r#"
macro_rules! bad_marker { () => { { (); } }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x
}
"#,
        ),
        (
            "let_binding_defers_storage_dead",
            r#"
macro_rules! bad_marker { () => { let _hint = (); }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x.wrapping_add(1)
}
"#,
        ),
        (
            "multi_statement_marker",
            r#"
macro_rules! bad_marker { () => { let _x: u32 = 1; () }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x
}
"#,
        ),
        (
            "double_unit_triple_in_one_expansion",
            r#"
macro_rules! bad_marker { () => { (); () }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x
}
"#,
        ),
        (
            "non_unit_local_marker",
            r#"
macro_rules! bad_marker { () => { 1u32 }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x
}
"#,
        ),
        (
            "terminator_emitting_marker",
            r#"
macro_rules! bad_marker { () => { return 0; }; }
pub fn selected(x: u32) -> u32 {
    bad_marker!();
    x
}
"#,
        ),
        (
            "tail_return_place_marker",
            r#"
macro_rules! bad_marker { () => { () }; }
pub fn selected() {
    bad_marker!()
}
"#,
        ),
    ];

    for (name, src) in bad_cases {
        let fix = CaptureFixture::new(src);
        let mut cmd = fix.cmd("selected");
        cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::bad_marker");
        let (_out, val) = fix.run_err(cmd);
        assert_eq!(
            val["status"], "unsupported",
            "case `{name}` should fail closed as unsupported, got {val}"
        );
    }
}

#[test]
fn hint_cli_flag_validation_fails_closed() {
    let src = "pub fn selected(x: u32) -> u32 { x }\n";

    // --hint-mode=compact without any --hint-marker-path
    let fix1 = CaptureFixture::new(src);
    let mut cmd1 = fix1.cmd("selected");
    cmd1.arg("--hint-mode=compact");
    let (_, val1) = fix1.run_err(cmd1);
    assert_eq!(val1["status"], "tool_failed");

    // --hint-mode=none with --hint-marker-path
    let fix2 = CaptureFixture::new(src);
    let mut cmd2 = fix2.cmd("selected");
    cmd2.arg("--hint-mode=none").arg("--hint-marker-path=session::m");
    let (_, val2) = fix2.run_err(cmd2);
    assert_eq!(val2["status"], "tool_failed");

    // Invalid empty segment, single-segment, and leading `crate::` paths
    for bad in ["session::::m", "solo", "crate::m"] {
        let fix3 = CaptureFixture::new(src);
        let mut cmd3 = fix3.cmd("selected");
        cmd3.arg("--hint-mode=compact").arg(format!("--hint-marker-path={bad}"));
        let (_, val3) = fix3.run_err(cmd3);
        assert_eq!(val3["status"], "tool_failed", "expected `{bad}` to fail as tool_failed");
    }
}

#[test]
fn compact_mode_records_configuration_and_unnormalizes_crlf_spans() {
    let src = "macro_rules! crlf_hint {\r\n    ($($t:tt)*) => { () };\r\n}\r\n\r\npub fn selected(x: u32) -> u32 {\r\n    crlf_hint!(x > 0);\r\n    x.wrapping_add(1)\r\n}\r\n";
    let fix = CaptureFixture::new(src);
    let mut cmd = fix.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::crlf_hint");
    let _cli = fix.run_ok(cmd);

    let capture = fix.read_json("capture.json");
    assert_eq!(capture["configuration"]["hint_mode"], "compact");
    assert_eq!(
        capture["configuration"]["hint_marker_paths"],
        serde_json::json!(["session::crlf_hint"])
    );

    let span_map = fix.read_json("mir_span_map.json");
    let entries = span_map["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    let lo = entries[0]["call_site"]["lo"].as_u64().unwrap() as usize;
    let hi = entries[0]["call_site"]["hi"].as_u64().unwrap() as usize;
    assert_eq!(&src.as_bytes()[lo..hi], b"crlf_hint!(x > 0)");

    // Default `--hint-mode none` omits `hint_mode` and `hint_marker_paths`
    let base_src = "pub fn selected(x: u32) -> u32 { x.wrapping_add(1) }\n";
    let base_fix = CaptureFixture::new(base_src);
    let _base_cli = base_fix.run_ok(base_fix.cmd("selected"));
    let base_cap = base_fix.read_json("capture.json");
    assert!(base_cap["configuration"].get("hint_mode").is_none());
    assert!(base_cap["configuration"].get("hint_marker_paths").is_none());
}

#[test]
fn compact_mode_profile_v2_ref_slice_loop_is_byte_identical_to_baseline() {
    // Exercises Profile v2 (`&[u8]` slice indexing + `&mut u32` accumulator +
    // loop, shaped like zerocopy byte-slice loops) under `--hint-mode compact`.
    let baseline_src = r#"
pub fn sum_prefix(bytes: &[u8], out: &mut u32) -> u32 {
    let mut i: usize = 0;
    let mut acc: u32 = *out;
    while i < bytes.len() {
        acc = acc.wrapping_add(bytes[i] as u32);
        i = i.wrapping_add(1);
    }
    *out = acc;
    acc
}
"#;
    let hinted_src = r#"
macro_rules! internal_marker { ($($t:tt)*) => { () }; }
macro_rules! block_marker { ($($t:tt)*) => { { () } }; }

pub fn sum_prefix(bytes: &[u8], out: &mut u32) -> u32 {
    let mut i: usize = 0;
    let mut acc: u32 = *out;
    internal_marker!(i == 0);
    while i < bytes.len() {
        block_marker!(i <= bytes.len());
        acc = acc.wrapping_add(bytes[i] as u32);
        i = i.wrapping_add(1);
    }
    *out = acc;
    internal_marker!(acc == *out);
    acc
}
"#;
    let base = CaptureFixture::new(baseline_src);
    let _ = base.run_ok(base.cmd("sum_prefix"));

    let hinted = CaptureFixture::new(hinted_src);
    let mut cmd = hinted.cmd("sum_prefix");
    cmd.arg("--hint-mode=compact")
        .arg("--hint-marker-path=session::internal_marker")
        .arg("--hint-marker-path=session::block_marker");
    let resp = hinted.run_ok(cmd);
    assert_eq!(resp["elided_hint_count"], 3);

    let base_manifest = base.read_json("capture.json");
    let hinted_manifest = hinted.read_json("capture.json");
    assert_eq!(hinted_manifest["program"]["mir_profile_version"], 2);
    assert_eq!(
        base_manifest["program"]["bodies"], hinted_manifest["program"]["bodies"],
        "compacted Profile v2 program.bodies must match hint-free baseline identically"
    );
    assert_eq!(
        base.read_bytes("Captured.lean"),
        hinted.read_bytes("Captured.lean"),
        "compacted Profile v2 Captured.lean must be byte-identical to hint-free baseline"
    );

    let span_map = hinted.read_json("mir_span_map.json");
    assert_eq!(span_map["schema_version"], 2);
    let entries = span_map["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 3);
    let local_tys = hinted_manifest["program"]["bodies"][0]["local_tys"].as_array().unwrap();
    for entry in entries {
        for loc in entry["in_scope_locals"].as_array().unwrap() {
            if loc["status"] == "ok" {
                let id = loc["local_id"].as_u64().unwrap() as usize;
                assert!(id < local_tys.len(), "compacted local_id {id} out of bounds");
            }
        }
    }
}

#[test]
fn compact_mode_schema_v2_repair_b_desugaring_poison_and_shadowing() {
    let src = r#"
macro_rules! hint { ($($t:tt)*) => { () }; }
macro_rules! def_macro_local {
    ($v:expr) => {
        let poisoned = $v;
    };
}

pub fn selected(n: u32, opt: Option<u32>) -> Option<u32> {
    let shadowed = n;
    let poisoned = n.wrapping_add(1);
    let mut acc = opt?;
    let mut k: u32 = 0;
    while k < n {
        let shadowed = k.wrapping_add(10);
        def_macro_local!(k);
        hint!(check);
        acc = acc.wrapping_add(shadowed).wrapping_add(poisoned);
        k = k.wrapping_add(1);
    }
    Some(acc.wrapping_add(shadowed).wrapping_add(poisoned))
}
"#;
    let fix = CaptureFixture::new(src);
    let mut cmd = fix.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::hint");
    let _ = fix.run_ok(cmd);

    let span_map = fix.read_json("mir_span_map.json");
    let entries = span_map["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    let locals = entries[0]["in_scope_locals"].as_array().unwrap();
    let find_local = |name: &str| locals.iter().find(|l| l["name"] == name);

    // Compiler desugarings (`for`-loop `iter`, `?` `residual`) must be dropped.
    assert!(find_local("iter").is_none(), "for-loop desugaring `iter` must be excluded");
    assert!(find_local("residual").is_none(), "try desugaring `residual` must be excluded");

    // Macro-introduced binding poisons `poisoned` (blocking silent fall-through
    // to outer `poisoned`).
    let poisoned = find_local("poisoned").expect("poisoned entry present");
    assert_eq!(poisoned["status"], "poisoned_macro_binding");

    // Inner `shadowed` wins over outer `shadowed` (only one entry per name,
    // inner scope > 0).
    let shadowed_matches: Vec<_> = locals.iter().filter(|l| l["name"] == "shadowed").collect();
    assert_eq!(shadowed_matches.len(), 1);
    assert_eq!(shadowed_matches[0]["status"], "ok");
    assert!(shadowed_matches[0]["scope"].as_u64().unwrap() > 0);
}

#[test]
fn compact_mode_schema_v2_init_state_and_partial_move() {
    let src = r#"
macro_rules! hint { ($($t:tt)*) => { () }; }

pub struct BoxedVal(pub u32);

fn consume(v: BoxedVal) -> u32 {
    v.0
}

pub fn selected(x: u32, flag: bool) -> u32 {
    let mut maybe_u: u32;
    if flag {
        maybe_u = x;
    }
    let pair = (BoxedVal(x), BoxedVal(x.wrapping_add(1)));
    let a = consume(pair.0);
    hint!(after_partial_move);
    let b = consume(pair.1);
    maybe_u = a;
    let _ = maybe_u;
    a.wrapping_add(b)
}
"#;
    let fix = CaptureFixture::new(src);
    let mut cmd = fix.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::hint");
    let _ = fix.run_ok(cmd);

    let span_map = fix.read_json("mir_span_map.json");
    let entries = span_map["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 1);
    let locals = entries[0]["in_scope_locals"].as_array().unwrap();
    let find_local = |name: &str| locals.iter().find(|l| l["name"] == name).unwrap();

    assert_eq!(find_local("x")["init_state"], "initialized");
    assert_eq!(find_local("a")["init_state"], "initialized");
    assert_eq!(find_local("maybe_u")["init_state"], "maybe_uninit");
    let pair = find_local("pair");
    assert_eq!(pair["init_state"], "partially_uninit");
    assert_eq!(pair["uninit_projections"], serde_json::json!([".0"]));
}

#[test]
fn compact_mode_schema_v2_destructured_param_arg_projection() {
    let src = r#"
macro_rules! hint { ($($t:tt)*) => { () }; }

pub fn destructured((a, b): (u32, u32), extra: u32) -> u32 {
    hint!(check_args);
    a.wrapping_add(b).wrapping_add(extra)
}
"#;
    let fix = CaptureFixture::new(src);
    let mut cmd = fix.cmd("destructured");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::hint");
    let _ = fix.run_ok(cmd);

    let span_map = fix.read_json("mir_span_map.json");
    let locals = span_map["entries"][0]["in_scope_locals"].as_array().unwrap();
    let find_local = |name: &str| locals.iter().find(|l| l["name"] == name).unwrap();

    let la = find_local("a");
    assert_eq!(la["is_arg"], true);
    assert_eq!(la["arg_projection"], serde_json::json!({"param_local": 1, "fields": [0]}));

    let lb = find_local("b");
    assert_eq!(lb["is_arg"], true);
    assert_eq!(lb["arg_projection"], serde_json::json!({"param_local": 1, "fields": [1]}));

    let lextra = find_local("extra");
    assert_eq!(lextra["is_arg"], true);
    assert!(lextra["arg_projection"].is_null());
}

#[test]
fn compact_mode_schema_v2_macro_repetition_ordinal_and_depth() {
    let src = r#"
macro_rules! internal_marker { ($($t:tt)*) => { () }; }
macro_rules! multi_hint {
    ($($e:expr),* $(,)?) => {
        $(internal_marker!($e);)*
    };
}

pub fn selected(x: u32) -> u32 {
    multi_hint!(x > 0, x < 100);
    x.wrapping_add(1)
}
"#;
    let fix = CaptureFixture::new(src);
    let mut cmd = fix.cmd("selected");
    cmd.arg("--hint-mode=compact").arg("--hint-marker-path=session::internal_marker");
    let resp = fix.run_ok(cmd);
    assert_eq!(resp["elided_hint_count"], 2);

    let span_map = fix.read_json("mir_span_map.json");
    let entries = span_map["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0]["expansion_depth"], 2);
    assert_eq!(entries[1]["expansion_depth"], 2);
    assert_eq!(entries[0]["call_site"], entries[1]["call_site"]);
    assert_eq!(entries[0]["hint_invocation_span"], entries[1]["hint_invocation_span"]);
    assert_ne!(entries[0]["call_site"], entries[0]["hint_invocation_span"]);
    let mut ordinals: Vec<u64> =
        entries.iter().map(|e| e["macro_ordinal"].as_u64().unwrap()).collect();
    ordinals.sort();
    assert_eq!(ordinals, vec![0, 1]);
}
