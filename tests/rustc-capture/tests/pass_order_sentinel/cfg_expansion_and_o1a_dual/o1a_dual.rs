// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `O1a-Dual` adversarial CLI cases: ill-formed `#[repr(...)]` and
//! dead-branch generic PME checks.

use super::*;

/// `O1a-Dual` CLI-level ill-formedness and dead-branch PME tests: conflicting
/// `#[repr(...)]` attributes fail compilation with the expected rustc error
/// codes and zero artifacts, and instantiated dead-branch `SizeEq` PMEs fail
/// closed during capture (`eval_required_consts`).
#[test]
fn o1a_dual_ill_formed_repr_and_dead_branch_pme_refused() {
    let repr_cases: &[(&str, &[u8], &str)] = &[
        (
            "repr(C, packed) + align conflict",
            b"#[repr(C, packed)]\n\
              #[repr(align(8))]\n\
              pub struct Bad { pub x: u32 }\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0587",
        ),
        (
            "duplicate repr(transparent)",
            b"#[repr(transparent, transparent)]\n\
              pub struct Dup(pub u32);\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0692",
        ),
        (
            "multi-field repr(transparent)",
            b"#[repr(transparent)]\n\
              pub struct Multi { pub a: u32, pub b: u32 }\n\
              pub fn selected(x: u64) -> u64 { x }\n",
            "E0690",
        ),
    ];

    for (label, src, code) in repr_cases {
        let fixture = Capture::new(src);
        let out = fixture.command().arg("--scope=crate").output().expect("capture ill-formed repr");
        assert_refused(label, &fixture, &out, "compiler_failed", "rustc rejected the compilation");
        let err = stderr(&out);
        assert!(
            err.contains(code),
            "{label}: expected rustc error code {code} in stderr, got:\n{err}"
        );
    }

    // Dead-branch generic `SizeEq` PME (`if false { ... }`): even though the
    // const assertion sits in a dead branch, instantiating `bad::<u8, u16>`
    // must fail closed via `eval_required_consts` during capture.
    let pme_src = b"pub fn bad<T, U>(x: u64) -> u64 {\n\
        if false {\n\
            const { assert!(core::mem::size_of::<T>() == core::mem::size_of::<U>()) }\n\
        }\n\
        x\n\
    }\n";
    let pme_ok = Capture::new(pme_src);
    let pme_ok_out = pme_ok
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"bad","args":["u16","u16"]}"#)
        .output()
        .expect("capture matching dead-branch PME instantiation");
    assert!(pme_ok_out.status.success(), "{pme_ok_out:?}");

    let pme_fail = Capture::new(pme_src);
    let pme_fail_out = pme_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"bad","args":["u8","u16"]}"#)
        .output()
        .expect("capture failing dead-branch PME instantiation");
    assert_eq!(pme_fail_out.status.code(), Some(1), "{pme_fail_out:?}");
    let pme_status = status(&pme_fail_out);
    assert!(
        matches!(pme_status["status"].as_str(), Some("compiler_failed") | Some("unsupported")),
        "expected failing dead-branch PME to fail closed, got {pme_status}"
    );
    pme_fail.assert_no_capture_artifacts();
}

// O1a-Dual unselected codegen PME, unmonomorphized CTFE, attribute/repr, and
// crate-level refusal boundaries.
#[test]
fn o1a_dual_emit_obj_ctfe_repr_and_crate_gates() {
    let ok_lib = Capture::new(b"#![crate_type = \"lib\"]\npub fn selected(x: u64) -> u64 { x }\n");
    assert!(ok_lib.selected_command().output().unwrap().status.success());

    type Case<'a> = (&'a str, &'a [u8], &'a [&'a str], &'a str, &'a str);
    let cases: &[Case<'_>] = &[
        (
            "dead caller codegen PME",
            b"pub fn selected(x: u64) -> u64 { x }\n\
              pub fn bad<T, U>() { if false { const {\n\
                assert!(core::mem::size_of::<T>() == core::mem::size_of::<U>())\n\
              } } }\n\
              pub fn dead_caller() { bad::<u8, u16>(); }\n",
            &["--select=selected"],
            "compiler_failed",
            "rustc rejected",
        ),
        (
            "uninstantiated generic CTFE track_caller",
            b"#[track_caller] const fn tc() -> usize { 0 }\n\
              pub fn selected(x: u64) -> u64 { x }\n\
              pub fn dead_g<T>() { const { let _ = tc(); } }\n",
            &["--select=selected"],
            "unsupported",
            "track_caller",
        ),
        (
            "crate_type dylib",
            b"#![crate_type = \"dylib\"]\npub fn selected(x: u64) -> u64 { x }\n",
            &["--select=selected"],
            "unsupported",
            "crate-level #![crate_type]",
        ),
        (
            "cfg_attr crate_type",
            b"#![cfg_attr(all(), crate_type = \"lib\")]\npub fn selected(x: u64) -> u64 { x }\n",
            &["--select=selected"],
            "unsupported",
            "crate-level #![crate_type]",
        ),
        (
            "rustc_private feature",
            b"#![feature(rustc_private)]\npub fn selected(x: u64) -> u64 { x }\n",
            &["--select=selected"],
            "unsupported",
            "#![feature(rustc_private)]",
        ),
        (
            "ambient file! macro",
            b"pub fn selected(x: u64) -> u64 { let _ = file!(); x }\n",
            &["--select=selected"],
            "unsupported",
            "built-in `file!()` macro",
        ),
        (
            "native link library",
            b"#[link(name = \"c\")] unsafe extern \"C\" {}\npub fn selected(x: u64) -> u64 { x }\n",
            &["--select=selected"],
            "unsupported",
            "native libraries are unsupported",
        ),
        (
            "repr(packed) struct",
            b"#[repr(packed)] pub struct P(pub u8);\npub fn selected(x: u64) -> u64 { x }\n",
            &["--scope=crate"],
            "unsupported",
            "packed, simd, or scalable struct",
        ),
        (
            "missing selected root",
            b"pub fn selected(x: u64) -> u64 { x }\n",
            &["--select=missing"],
            "unsupported",
            "selected definitions not found",
        ),
    ];
    for (label, src, args, want_status, needle) in cases {
        let f = Capture::new(src);
        let out = f.command().args(*args).output().unwrap();
        assert_refused(label, &f, &out, want_status, needle);
    }
}

// Monomorphization `--instantiate` and CLI scope/env/path admission gates.
#[test]
fn o1a_dual_instantiate_and_cli_gate_boundaries() {
    let mono_src = b"pub trait Marker {}\n\
        pub fn req<T: Marker>(x: u64) -> u64 { x }\n\
        pub fn impl_trait(x: impl Copy) -> u64 { let _ = x; 1 }\n\
        pub fn lt_ty<'a: 'a, T>(x: &'a u64) -> u64 { *x }\n\
        pub fn selected(x: u64) -> u64 { x }\n";
    for (label, json, needle) in [
        ("unsatisfied where bound", r#"{"path":"req","args":["u8"]}"#, "predicates unsatisfied"),
        (
            "synthetic impl Trait param",
            r#"{"path":"impl_trait","args":["u8"]}"#,
            "synthetic `impl Trait`",
        ),
        (
            "lifetime counted against ty_const_count",
            r#"{"path":"lt_ty","args":["'static"]}"#,
            "expects 2 generic arguments",
        ),
        (
            "type passed for lifetime param",
            r#"{"path":"lt_ty","args":["u8","u16"]}"#,
            "expects `'static` or `'_`",
        ),
    ] {
        let f = Capture::new(mono_src);
        let out = f.command().arg("--instantiate").arg(json).output().unwrap();
        assert_refused(label, &f, &out, "unsupported", needle);
    }

    let plain = b"pub fn selected(x: u64) -> u64 { x }\n";
    let empty = Capture::new(plain);
    let e_out = empty.command().output().unwrap();
    assert_eq!(e_out.status.code(), Some(2), "{e_out:?}");
    assert_eq!(status(&e_out)["status"], "tool_failed");
    empty.assert_no_capture_artifacts();

    let unreg = Capture::new(plain);
    let other = unreg.directory.path().join("other.rs");
    std::fs::write(&other, plain).unwrap();
    let u_out = unreg
        .command_with("sentinel", false)
        .args(["--scope=crate", "--source-file"])
        .arg(&other)
        .output()
        .unwrap();
    assert_refused("undeclared crate root", &unreg, &u_out, "unsupported", "--crate-root is not");

    let dup_env = Capture::new(plain);
    let d_out = dup_env.selected_command().args(["--env=A=1", "--env=A=2"]).output().unwrap();
    assert_refused("duplicate --env", &dup_env, &d_out, "tool_failed", "duplicate --env binding");

    let bad_root = Capture::new(plain);
    let r_out =
        bad_root.selected_command().arg("--source-root").arg(&bad_root.source).output().unwrap();
    assert_refused("non-dir source root", &bad_root, &r_out, "unsupported", "not a directory");

    let esc = Capture::new(plain);
    let sub = esc.directory.path().join("sub");
    std::fs::create_dir_all(&sub).unwrap();
    let esc_out = esc.selected_command().arg("--source-root").arg(&sub).output().unwrap();
    assert_refused("source escapes root", &esc, &esc_out, "unsupported", "escapes --source-root");

    let ex = Capture::new(plain);
    let ex_out = ex.selected_command().arg("--exclude-trait=Drop").output().unwrap();
    assert_refused("exclude-trait without crate", &ex, &ex_out, "unsupported", "only with --scope");

    let env_ok =
        Capture::new(b"pub fn selected() -> Option<&'static str> { option_env!(\"DECL\") }\n");
    assert!(env_ok.selected_command().arg("--env=DECL=1").output().unwrap().status.success());
    let env_bad =
        Capture::new(b"pub fn selected() -> Option<&'static str> { option_env!(\"UNDECL\") }\n");
    let eb_out = env_bad.selected_command().output().unwrap();
    assert_refused("undeclared option_env!", &env_bad, &eb_out, "unsupported", "UNDECL");
}
