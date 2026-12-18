// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::process::Output;

use super::*;

fn sysroot() -> std::path::PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned sysroot")
}

fn run_cap_in(
    dir: &Path,
    sys: &Path,
    out_sub: &str,
    extra: &[&str],
    env_kv: Option<(&str, &str)>,
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    cmd.current_dir(dir)
        .args(["capture", "--crate-root", "lib.rs", "--crate-name=edges"])
        .args(["--crate-type=lib", "--edition=2024"])
        .args(["--target=x86_64-unknown-linux-gnu", "--source-file", "lib.rs"])
        .args(["--out-dir", out_sub])
        .arg("--sysroot")
        .arg(sys)
        .args(extra);
    if let Some((k, v)) = env_kv {
        cmd.env(k, v);
    }
    cmd.output().expect("invoke anneal-rustc-capture-test-bin")
}

fn run_cap(
    src: &str,
    out_sub: &str,
    extra: &[&str],
    env_kv: Option<(&str, &str)>,
) -> (tempfile::TempDir, Output) {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("lib.rs"), src).expect("write lib.rs");
    let out = run_cap_in(dir.path(), &sysroot(), out_sub, extra, env_kv);
    (dir, out)
}

fn assert_fail(out: &Output, dir: &Path, sub: &str, rc: i32, st: &str, pat: &str) {
    let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(rc), "stdout={so} stderr={se}");
    assert!(std::fs::symlink_metadata(dir.join(sub).join("capture.json")).is_err());
    if rc == 1 {
        let v: Value = serde_json::from_slice(&out.stdout).expect("parse failure JSON");
        assert_eq!(v["status"], st, "{v}");
        let joined = v.to_string();
        assert!(joined.contains(pat), "missing {pat:?} in {joined}");
    } else {
        let all = format!("{so}{se}");
        assert!(all.contains(pat), "missing {pat:?} in {all}");
    }
}

#[test]
fn schema_v5_ctfe_rodata_mono_and_identity_positive_edges() {
    let src = r#"#![no_std]

#[derive(Clone, Copy)]
pub struct Marker;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Padded {
    pub a: u8,
    pub b: u16,
}

pub trait Mark {
    fn mark() -> u8;
}

impl Mark for Padded {
    fn mark() -> u8 { 9 }
}

impl Padded {
    pub fn inherent(self) -> u16 {
        self.b.wrapping_add(self.a as u16)
    }
}

pub fn empty_rodata() -> &'static [u8] {
    b""
}

pub fn padded_and_zst() -> (Padded, Marker, &'static [u16; 2]) {
    const P: Padded = Padded { a: 1, b: 0x1234 };
    const M: Marker = Marker;
    (P, M, &[10, 20])
}

#[inline(never)]
pub fn non_gen(v: u8) -> u8 {
    v.wrapping_add(1)
}

pub fn mono_entry<T: Copy>(x: T, v: u8) -> (T, u8) {
    (x, non_gen(v))
}

pub fn caller(v: u8) -> u8 {
    const P: Padded = Padded { a: 1, b: 2 };
    (P.inherent() as u8) ^ <Padded as Mark>::mark() ^ non_gen(v)
}
"#;
    let extra = [
        "--select=empty_rodata",
        "--select=padded_and_zst",
        "--select=Padded::inherent",
        "--select=<Padded as Mark>::mark",
        "--select=caller",
        "--instantiate",
        r#"{"path":"mono_entry","args":["(u8, u16)"]}"#,
        "--instantiate",
        r#"{"path":"mono_entry","args":["[u32; 2]"]}"#,
    ];
    let (dir, out) = run_cap(src, "out1", &extra, None);
    let (so, se) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "stdout={so} stderr={se}");
    let raw1 = std::fs::read(dir.path().join("out1/capture.json")).expect("capture.json");
    let mut m1: Value = serde_json::from_slice(&raw1).expect("parse capture.json");
    assert_eq!(m1["schema_version"], 5);
    assert_eq!(m1["unsupported"], serde_json::json!([]));

    let mut top_keys: Vec<&str> = m1.as_object().unwrap().keys().map(String::as_str).collect();
    top_keys.sort_unstable();
    let exp_top = [
        "census",
        "compiler",
        "configuration",
        "program",
        "schema_version",
        "selected",
        "source_files",
        "unsupported",
    ];
    assert_eq!(top_keys, exp_top);
    let mut prog_keys: Vec<&str> =
        m1["program"].as_object().unwrap().keys().map(String::as_str).collect();
    prog_keys.sort_unstable();
    let exp_prog = [
        "bodies",
        "has_local_panic_handler",
        "mir_profile_version",
        "overflow_checks",
        "panic",
        "scope",
    ];
    assert_eq!(prog_keys, exp_prog);

    let sel = m1["selected"].as_array().unwrap();
    let bodies = m1["program"]["bodies"].as_array().unwrap();
    assert_eq!(sel.len(), 7, "selected={sel:?}");
    assert_eq!(bodies.len(), 8, "bodies={}", bodies.len());
    for entry in sel {
        assert!((entry["body_index"].as_u64().unwrap() as usize) < bodies.len());
    }

    let ids: Vec<&str> = bodies.iter().map(|b| b["identity"].as_str().unwrap()).collect();
    for expected in [
        "rust-path-v1::Padded::inherent",
        "rust-path-v1::<Padded as Mark>::mark",
        "rust-path-v1::mono_entry::<(u8, u16)>",
        "rust-path-v1::mono_entry::<[u32; 2]>",
        "rust-path-v1::non_gen",
    ] {
        assert!(ids.contains(&expected), "missing {expected} in {ids:?}");
    }
    let sel_paths: Vec<&str> = sel.iter().map(|s| s["path"].as_str().unwrap()).collect();
    assert!(sel_paths.contains(&"mono_entry::<(u8, u16)>"), "{sel_paths:?}");
    assert!(!sel_paths.contains(&"non_gen"));

    // Verify Schema v5 literals for empty rodata, padded uninit byte, and ZST.
    let pad_body = bodies.iter().find(|b| b["identity"] == "rust-path-v1::padded_and_zst").unwrap();
    let pad_str = pad_body.to_string();
    assert!(pad_str.contains(r#""kind":"zero_sized""#), "{pad_str}");
    assert!(pad_str.contains(r#""kind":"uninit""#), "{pad_str}");
    assert!(pad_str.contains(r#""kind":"rodata_bytes""#), "{pad_str}");
    assert!(pad_str.contains(r#""align_log2":1"#), "{pad_str}");

    let emp_body = bodies.iter().find(|b| b["identity"] == "rust-path-v1::empty_rodata").unwrap();
    let emp_str = emp_body.to_string();
    assert!(emp_str.contains(r#""kind":"rodata_ref""#), "{emp_str}");
    assert!(emp_str.contains(r#""bytes":[]"#), "{emp_str}");

    // Verify deterministic manifest across repeated invocation.
    let out2 = run_cap_in(dir.path(), &sysroot(), "out2", &extra, None);
    assert!(out2.status.success());
    let raw2 = std::fs::read(dir.path().join("out2/capture.json")).unwrap();
    let mut m2: Value = serde_json::from_slice(&raw2).unwrap();
    assert_and_normalize_host_fields(&mut m1, &dir.path().join("lib.rs"));
    assert_and_normalize_host_fields(&mut m2, &dir.path().join("lib.rs"));
    assert_eq!(m1, m2);
}

#[test]
fn ctfe_refuses_static_vtable_track_caller_and_const_eval_fail() {
    let cases = [
        (
            "#![no_std]\nstatic S: u8 = 7;\npub fn rd() -> u8 { const R: &u8 = &S; *R }\n",
            "--select=rd",
            "unsupported",
            "static",
        ),
        (
            "#![no_std]\npub trait T { fn f(&self) -> u8; }\nimpl T for u8 {\
             fn f(&self) -> u8 { 1 } }\npub fn vt() -> u8 { const V: &dyn T = &1u8; V.f() }\n",
            "--select=vt",
            "unsupported",
            "vtable",
        ),
        (
            "#![no_std]\n#[track_caller]\nconst fn tc() -> u32 { 1 }\n\
             pub fn use_tc() -> u32 { const { tc() } }\n",
            "--select=use_tc",
            "unsupported",
            "#[track_caller]",
        ),
        (
            "#![no_std]\npub fn div0() -> usize { const { 1usize / 0 } }\n",
            "--select=div0",
            "compiler_failed",
            "rustc rejected the compilation",
        ),
    ];
    for (src, sel, st, pat) in cases {
        let (dir, out) = run_cap(src, "out", &[sel], None);
        assert_fail(&out, dir.path(), "out", 1, st, pat);
        if st == "compiler_failed" {
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains("E0080") || err.contains("attempt to divide"), "{err}");
        }
    }
}

#[test]
fn mono_selection_loader_env_and_sysroot_fail_closed_edges() {
    let src = r#"#![no_std]
pub struct St { pub x: u8 }
pub struct Uncopy(u8);
pub fn ok() {}
pub fn need_c<T: Copy>(x: T) -> T { x }
pub fn cg<const N: usize>() -> usize { N }
pub fn gen_pair<A, B>(a: A) -> A { a }
"#;
    // Pre-compiler CLI, loader-env, and sysroot validation failures.
    let (d0, o0) = run_cap(src, "o0", &[], None);
    assert_fail(&o0, d0.path(), "o0", 2, "", "required arguments were not provided");

    let (d1, o1) = run_cap(src, "o1", &["--instantiate", "{bad"], None);
    assert_fail(&o1, d1.path(), "o1", 2, "", "invalid --instantiate JSON");

    let sc_args = ["--instantiate", r#"{"path":"ok","args":[]}"#, "--scope", "crate"];
    let (d2, o2) = run_cap(src, "o2", &sc_args, None);
    assert_fail(&o2, d2.path(), "o2", 2, "", "cannot be used with");

    let (d3, o3) = run_cap(src, "o3", &["--select=ok"], Some(("LD_PRELOAD", "")));
    assert_fail(&o3, d3.path(), "o3", 1, "tool_failed", "LD_PRELOAD");

    let sys_f = d0.path().join("not_a_dir");
    std::fs::write(&sys_f, b"x").unwrap();
    let o_sys = run_cap_in(d0.path(), &sys_f, "o_sys", &["--select=ok"], None);
    assert_fail(&o_sys, d0.path(), "o_sys", 1, "tool_failed", "sysroot path is not a directory");

    // Selection missing/non-callable checks.
    let (d4, o4) = run_cap(src, "o4", &["--select=does_not_exist"], None);
    assert_fail(&o4, d4.path(), "o4", 1, "unsupported", "selected definitions not found");

    let (d5, o5) = run_cap(src, "o5", &["--select=St"], None);
    assert_fail(&o5, d5.path(), "o5", 1, "unsupported", "must be callable");

    // Batch 7 distinct `mono.rs` validation errors in one compiler run.
    let bad_insts = [
        "--instantiate",
        r#"{"path":"missing","args":["u8"]}"#,
        "--instantiate",
        r#"{"path":"gen_pair","args":["u8"]}"#,
        "--instantiate",
        r#"{"path":"need_c","args":["Uncopy"]}"#,
        "--instantiate",
        r#"{"path":"cg","args":["-1"]}"#,
        "--instantiate",
        r#"{"path":"gen_pair","args":["::no_such_krate::X","u8"]}"#,
        "--instantiate",
        r#"{"path":"gen_pair","args":["*u8","u8"]}"#,
        "--instantiate",
        r#"{"path":"cg","args":["1u8"]}"#,
    ];
    let (d6, o6) = run_cap(src, "o6", &bad_insts, None);
    for pat in [
        "was not found",
        "expects 2 generic arguments",
        "trait or well-formedness predicates unsatisfied",
        "negative literal for unsigned",
        "unknown crate",
        "expected `const` or `mut` after `*`",
        "const integer suffix does not match",
    ] {
        assert_fail(&o6, d6.path(), "o6", 1, "unsupported", pat);
    }
}
