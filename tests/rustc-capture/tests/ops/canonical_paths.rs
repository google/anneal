// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Canonical item identities, impl ordering stability, and path collision fail-
//! closed checks.

use crate::common::*;

#[test]
fn unicode_function_identity_is_data_in_the_captured_subject() {
    // The manifest keeps UTF-8 text while Lean receives numeric character data.
    // Check both representations at a non-ASCII boundary used by real names.
    let fixture = Capture::new("pub unsafe fn café() -> u64 { 0 }\n".as_bytes());
    let output = fixture
        .command()
        .arg("--select=café")
        .output()
        .expect("capture a Unicode function identity");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["bodies"][0]["identity"], "rust-path-v1::café");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(!lean.contains("café"));
    assert!(lean.contains("(_root_.Char.ofNat 233)"));
}

#[test]
fn function_identities_survive_unrelated_impl_insertion_and_reordering() {
    // Impl ordinals change when another impl is inserted. The same method name
    // on different self types must keep its own semantic owner in the key.
    let before = Capture::new(
        b"pub struct A; pub struct B;\n\
          impl A { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl B { pub unsafe fn entry() -> u64 { 0 } }\n",
    );
    let after = Capture::new(
        b"pub struct A; pub struct B; pub struct C;\n\
          impl C { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl B { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl A { pub unsafe fn entry() -> u64 { 0 } }\n",
    );
    let identities = |fixture: &Capture| {
        let output = fixture
            .command()
            .args(["--select=A::entry", "--select=B::entry"])
            .output()
            .expect("capture selected associated functions");
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .map(|selected| {
                let index = selected["body_index"].as_u64().unwrap() as usize;
                (
                    selected["path"].as_str().unwrap().to_owned(),
                    manifest["program"]["bodies"][index]["identity"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let expected = std::collections::BTreeMap::from([
        ("A::entry".to_owned(), "rust-path-v1::A::entry".to_owned()),
        ("B::entry".to_owned(), "rust-path-v1::B::entry".to_owned()),
    ]);
    assert_eq!(identities(&before), expected);
    assert_eq!(identities(&after), expected);
}

#[test]
fn trait_impl_identity_uses_the_semantic_owner() {
    // Trait members can share a name across impls. Their contract keys must
    // retain the self/trait owner rather than collapse to that member name.
    let fixture = Capture::new(
        b"pub struct A; pub struct B;\n\
          pub trait T { unsafe fn entry() -> u64; }\n\
          impl T for A { unsafe fn entry() -> u64 { 0 } }\n\
          impl T for B { unsafe fn entry() -> u64 { 0 } }\n",
    );
    let output = fixture
        .command()
        .args(["--select=<A as T>::entry", "--select=<B as T>::entry"])
        .output()
        .expect("capture selected trait-implementation functions");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let identities: std::collections::BTreeSet<_> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|body| body["identity"].as_str().unwrap())
        .collect();
    assert_eq!(
        identities,
        std::collections::BTreeSet::from([
            "rust-path-v1::<A as T>::entry",
            "rust-path-v1::<B as T>::entry",
        ])
    );
}

#[test]
fn canonical_path_printing_ignores_visible_reexports_and_matches_body_identity() {
    let source = br#"
pub use ::core::cmp::PartialEq as Alias;

pub struct Foo(pub u32);

impl ::core::cmp::PartialEq for Foo {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

macro_rules! dup_const_fn {
    () => {
        const _: () = {
            #[allow(dead_code)]
            fn _macro_helper() -> u32 { 0 }
        };
    };
}
dup_const_fn!();
dup_const_fn!();

pub fn selected(x: u32) -> u32 { x }
"#;

    // Positive control 1: canonical defining path selects the trait impl even
    // when visible re-exports (`Alias`, `std::cmp::PartialEq`) exist, and
    // manifest `selected`, `census`, and Lean `Body.identity` all agree.
    let canonical = "<Foo as core::cmp::PartialEq>::eq";
    let select_fix = Capture::new(source);
    let select_out = select_fix.command().arg(format!("--select={canonical}")).output().unwrap();
    assert!(
        select_out.status.success(),
        "canonical path selection must succeed:\n{}\n{}",
        stdout(&select_out),
        stderr(&select_out)
    );
    let manifest = select_fix.manifest();
    assert_eq!(manifest["selected"][0]["path"], canonical, "{manifest}");
    assert_eq!(
        manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canonical}"),
        "{manifest}"
    );
    let census_hit = manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["selected"] == true)
        .expect("expected selected item in census");
    assert_eq!(census_hit["path"], canonical, "{census_hit}");

    // Positive control 2: `--instantiate` resolves the same canonical path.
    let inst_fix = Capture::new(source);
    let inst_out = inst_fix
        .command()
        .args(["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#])
        .output()
        .unwrap();
    assert!(
        inst_out.status.success(),
        "canonical path instantiation must succeed:\n{}\n{}",
        stdout(&inst_out),
        stderr(&inst_out)
    );
    let inst_manifest = inst_fix.manifest();
    assert_eq!(inst_manifest["selected"][0]["path"], canonical, "{inst_manifest}");
    assert_eq!(
        inst_manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canonical}"),
        "{inst_manifest}"
    );

    // Positive control 3: unreferenced colliding callables inside macro
    // `const _` blocks do not block selecting an unrelated function.
    let unrelated_fix = Capture::new(source);
    let unrelated_out = unrelated_fix.selected_command().output().unwrap();
    assert!(
        unrelated_out.status.success(),
        "unrelated selection must not fail on unreferenced const-block helpers:\n{}\n{}",
        stdout(&unrelated_out),
        stderr(&unrelated_out)
    );

    // Positive control 4: unambiguous untrimmed visible re-export selectors
    // (matching legacy `#![no_std]` proof requests using `core::num::NonZero`,
    // `core::num::Wrapping`, `core::ptr::NonNull`, etc.) resolve cleanly when
    // no collision exists, preserving `scope.roots` parity on `selected[]` and
    // `census[]` while still emitting canonical `Body.identity`.
    let nostd_reexport_source = br#"#![no_std]
pub trait Marker {
    fn tag() {}
}
impl Marker for core::num::NonZero<u8> {
    fn tag() {}
}
impl<T> Marker for core::num::Wrapping<T> {
    fn tag() {}
}
"#;
    let visible_sel = "<core::num::NonZero<u8> as Marker>::tag";
    let canon_sel = "<core::num::nonzero::NonZero<u8> as Marker>::tag";
    let vis_fix = Capture::new(nostd_reexport_source);
    let vis_out = vis_fix.command().arg(format!("--select={visible_sel}")).output().unwrap();
    assert!(
        vis_out.status.success(),
        "unambiguous visible re-export root must succeed:\n{}\n{}",
        stdout(&vis_out),
        stderr(&vis_out)
    );
    let vis_manifest = vis_fix.manifest();
    assert_eq!(vis_manifest["selected"][0]["path"], visible_sel, "{vis_manifest}");
    assert_eq!(
        vis_manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canon_sel}"),
        "{vis_manifest}"
    );
    let vis_census_hit = vis_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["selected"] == true)
        .expect("expected selected item in census");
    assert_eq!(vis_census_hit["path"], visible_sel, "{vis_census_hit}");

    // `--instantiate` also accepts unambiguous untrimmed visible re-export
    // paths, preserving visible `census[].path` parity for downstream receipt
    // validation while emitting canonical `selected[].path` (`instance_path`).
    let wrap_inst_fix = Capture::new(nostd_reexport_source);
    let wrap_inst_out = wrap_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as Marker>::tag","args":["u8"]}"#,
        ])
        .output()
        .unwrap();
    assert!(
        wrap_inst_out.status.success(),
        "unambiguous visible re-export instantiation must succeed:\n{}\n{}",
        stdout(&wrap_inst_out),
        stderr(&wrap_inst_out)
    );
    let wrap_manifest = wrap_inst_fix.manifest();
    assert_eq!(
        wrap_manifest["selected"][0]["path"], "<core::num::wrapping::Wrapping<u8> as Marker>::tag",
        "{wrap_manifest}"
    );
    let wrap_def_id = wrap_manifest["selected"][0]["def_id"].as_u64().unwrap();
    let wrap_census = wrap_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["def_id"].as_u64() == Some(wrap_def_id))
        .expect("expected instantiated def in census");
    assert_eq!(wrap_census["path"], "<core::num::Wrapping<T> as Marker>::tag", "{wrap_census}");
    // Impl-level `TyParam` census entries must stay synchronized with their
    // visible-reexport `AssocFn` owner path so `anneal-obligations` never loses
    // generic-owner tracking.
    let wrap_ty_param = wrap_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| {
            item["kind"] == "TyParam"
                && item["path"].as_str().is_some_and(|p| p.contains("Wrapping"))
        })
        .expect("expected Wrapping impl TyParam in census");
    assert_eq!(wrap_ty_param["path"], "<core::num::Wrapping<T> as Marker>::T", "{wrap_ty_param}");

    // Monomorphic visible re-export `--instantiate` also preserves
    // `census[].path` parity for `anneal-spec-obligations` receipt validation.
    let mono_vis_fix = Capture::new(nostd_reexport_source);
    let mono_vis_out = mono_vis_fix
        .command()
        .args(["--instantiate", &format!(r#"{{"path":"{visible_sel}","args":[]}}"#)])
        .output()
        .unwrap();
    assert!(
        mono_vis_out.status.success(),
        "monomorphic visible re-export instantiation must succeed:\n{}\n{}",
        stdout(&mono_vis_out),
        stderr(&mono_vis_out)
    );
    let mono_vis_manifest = mono_vis_fix.manifest();
    assert_eq!(mono_vis_manifest["selected"][0]["path"], canon_sel, "{mono_vis_manifest}");
    let mono_def_id = mono_vis_manifest["selected"][0]["def_id"].as_u64().unwrap();
    let mono_census = mono_vis_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["def_id"].as_u64() == Some(mono_def_id))
        .expect("expected monomorphic instantiated def in census");
    assert_eq!(mono_census["path"], visible_sel, "{mono_census}");

    // Positive control 5: `--assume-stub` with an unambiguous untrimmed visible
    // re-export path records the exact matched selector in both
    // `configuration.assumed_stubs` and `manifest.census` (in both selected and
    // whole-crate scopes).
    let stub_reexport_source = br#"#![no_std]
pub trait Marker {
    fn tag();
}
impl Marker for core::num::NonZero<u8> {
    fn tag() {}
}
pub fn caller() {
    <core::num::NonZero<u8> as Marker>::tag();
}
"#;
    for &(label, extra_args) in &[
        ("selected-visible-stub", &["--select=caller"][..]),
        ("crate-visible-stub", &["--scope=crate"][..]),
    ] {
        let stub_fix = Capture::new(stub_reexport_source);
        let stub_out = stub_fix
            .command()
            .args(extra_args)
            .arg(format!("--assume-stub={visible_sel}"))
            .output()
            .unwrap();
        assert!(
            stub_out.status.success(),
            "{label} must succeed:\n{}\n{}",
            stdout(&stub_out),
            stderr(&stub_out)
        );
        let stub_manifest = stub_fix.manifest();
        assert_eq!(
            stub_manifest["configuration"]["assumed_stubs"],
            serde_json::json!([visible_sel]),
            "{label}: {stub_manifest}"
        );
        let stub_census = stub_manifest["census"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["assumed_stub_reason"].is_string())
            .expect("expected stubbed census entry");
        assert_eq!(stub_census["path"], visible_sel, "{label}: {stub_census}");
        assert_eq!(stub_census["selected"], false, "{label}: {stub_census}");
    }

    // Positive control 6: a trait method declaration (`Tr::f`) and a same-
    // module blanket impl (`impl<T> Tr for T`) have distinct owner kinds and
    // must not collide when instantiating `<T as Tr>::f`, `Tr::f`, or
    // capturing the whole crate.
    let blanket_source = br#"
pub trait Tr {
    fn f(&self) -> u32 {
        0
    }
}
impl<T> Tr for T {
    fn f(&self) -> u32 {
        1
    }
}
"#;
    for &(label, args) in &[
        (
            "blanket-impl-direct",
            &["--instantiate", r#"{"path":"<T as Tr>::f","args":["u32"]}"#][..],
        ),
        (
            "blanket-impl-trait-dispatch",
            &["--instantiate", r#"{"path":"Tr::f","args":["u32"]}"#][..],
        ),
    ] {
        let blanket_fix = Capture::new(blanket_source);
        let blanket_out = blanket_fix.command().args(args).output().unwrap();
        assert!(
            blanket_out.status.success(),
            "{label} must succeed:\n{}\n{}",
            stdout(&blanket_out),
            stderr(&blanket_out)
        );
        let blanket_manifest = blanket_fix.manifest();
        assert_eq!(
            blanket_manifest["selected"][0]["path"], "<u32 as Tr>::f",
            "{label}: {blanket_manifest}"
        );
    }

    // Negative controls: passing both canonical and visible selectors for the
    // same definition fails closed for `--select` and `--instantiate`.
    let dup_fix = Capture::new(nostd_reexport_source);
    let dup_out = dup_fix
        .command()
        .args([format!("--select={canon_sel}"), format!("--select={visible_sel}")])
        .output()
        .unwrap();
    assert_eq!(dup_out.status.code(), Some(1), "duplicate root selector: {dup_out:?}");
    let dup_body = status(&dup_out);
    assert_eq!(dup_body["status"], "unsupported", "duplicate root selector: {dup_body}");
    assert!(
        dup_body.to_string().contains("duplicate root selector"),
        "duplicate root selector: {dup_body}"
    );
    dup_fix.assert_no_capture_artifacts();

    let dup_inst_sel_fix = Capture::new(nostd_reexport_source);
    let dup_inst_sel_out = dup_inst_sel_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::wrapping::Wrapping<T> as Marker>::tag","args":["u8"]}"#,
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as Marker>::tag","args":["u16"]}"#,
        ])
        .output()
        .unwrap();
    assert_eq!(dup_inst_sel_out.status.code(), Some(1), "dup inst selector: {dup_inst_sel_out:?}");
    let dup_inst_sel_body = status(&dup_inst_sel_out);
    assert_eq!(
        dup_inst_sel_body["status"], "unsupported",
        "dup inst selector: {dup_inst_sel_body}"
    );
    assert!(
        dup_inst_sel_body.to_string().contains("duplicate instantiation target selector"),
        "dup inst selector: {dup_inst_sel_body}"
    );
    dup_inst_sel_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_collisions_fail_closed_across_select_stub_instantiate_callee_and_crate_scope() {
    let colliding_source = br#"
pub use ::core::cmp::PartialEq as Alias;

pub struct Foo(pub u32);

impl ::core::cmp::PartialEq for Foo {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

pub fn call_decoy(a: &Foo, b: &Foo) -> bool {
    core::cmp::PartialEq::eq(a, b)
}
"#;

    let cases: &[(&str, &[&str], &str)] = &[
        (
            "select-colliding-canonical-path",
            &["--select=<Foo as core::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        (
            "select-visible-alias-path-with-decoy",
            &["--select=<Foo as Alias>::eq"],
            "selected definitions not found",
        ),
        (
            "select-std-reexport-path-with-decoy",
            &["--select=<Foo as std::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        ("crate-scope-colliding-impls", &["--scope=crate"], "canonical path collision"),
        ("transitive-callee-colliding-decoy", &["--select=call_decoy"], "canonical path collision"),
        (
            "assume-stub-colliding-canonical-path",
            &["--select=call_decoy", "--assume-stub=<Foo as core::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        (
            "instantiate-direct-colliding-impl",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#],
            "resolved ambiguously",
        ),
        (
            "instantiate-indirect-decoy-trait-dispatch",
            &["--instantiate", r#"{"path":"core::cmp::PartialEq::eq","args":["Foo"]}"#],
            "leading segment `core` names an external crate",
        ),
    ];

    for &(label, args, needle) in cases {
        let fixture = Capture::new(colliding_source);
        let out = fixture.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains(needle), "{label}: expected `{needle}` in {body}");
        fixture.assert_no_capture_artifacts();
    }

    // Alpha-renamed generic impls (`T` vs `U`) must still collide and fail
    // closed under `--instantiate` regardless of which parameter name is used.
    let alpha_generic_colliding_source = br#"
pub struct Boxed<T>(pub T);

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for (label, inst_arg, needle) in [
        (
            "alpha-generic-real-param",
            r#"{"path":"<Boxed<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            "canonical path collision",
        ),
        (
            "alpha-generic-decoy-param",
            r#"{"path":"<Boxed<U> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            "canonical path collision",
        ),
        (
            "alpha-generic-ext-crate-trait-dispatch",
            r#"{"path":"core::cmp::PartialEq::eq","args":["Boxed<u32>"]}"#,
            "leading segment `core` names an external crate",
        ),
    ] {
        let gen_fix = Capture::new(alpha_generic_colliding_source);
        let gen_out =
            gen_fix.command().args(["--panic=abort", "--instantiate", inst_arg]).output().unwrap();
        assert_eq!(gen_out.status.code(), Some(1), "{label}: {gen_out:?}");
        let gen_body = status(&gen_out);
        assert_eq!(gen_body["status"], "unsupported", "{label}: {gen_body}");
        assert!(
            gen_body.to_string().contains(needle),
            "{label}: expected `{needle}` in {gen_body}"
        );
        gen_fix.assert_no_capture_artifacts();
    }

    // Concrete real impl vs generic local decoy impl, reverse generic real impl
    // vs concrete local decoy impl, and lifetime-parameterized alpha renames
    // (`'a` vs `'b` vs `'_`) must all fail closed.
    let concrete_vs_generic_source = br#"
pub struct Boxed<T>(pub T);
pub struct Wrap<T>(pub T);
pub struct Ref<'a>(pub &'a u32);

impl ::core::cmp::PartialEq for Boxed<u32> {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Wrap<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

impl<'a> ::core::cmp::PartialEq for Ref<'a> {
    fn eq(&self, other: &Self) -> bool {
        *self.0 != *other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl core::cmp::PartialEq for Wrap<u32> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<'b> core::cmp::PartialEq for Ref<'b> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for &(label, args, needle) in &[
        (
            "generic-decoy-inst-colliding-with-concrete-real",
            &[
                "--instantiate",
                r#"{"path":"<Boxed<U> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            ][..],
            "canonical path collision",
        ),
        (
            "concrete-real-select-with-generic-decoy",
            &["--select=<Boxed<u32> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "generic-real-inst-colliding-with-concrete-decoy",
            &[
                "--instantiate",
                r#"{"path":"<Wrap<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            ][..],
            "canonical path collision",
        ),
        (
            "concrete-decoy-select-with-generic-real",
            &["--select=<Wrap<u32> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "alpha-lifetime-decoy-select",
            &["--select=<Ref<'b> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "alpha-lifetime-decoy-instantiate",
            &["--instantiate", r#"{"path":"<Ref<'b> as core::cmp::PartialEq>::eq","args":[]}"#][..],
            "canonical path collision",
        ),
    ] {
        let fix = Capture::new(concrete_vs_generic_source);
        let out = fix.command().arg("--panic=abort").args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains(needle), "{label}: expected `{needle}` in {body}");
        fix.assert_no_capture_artifacts();
    }

    // Two distinct monomorphic instances of the same generic function sharing
    // an `instance_path` must fail closed.
    let dup_inst_path_source = br#"
mod core {
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

pub fn id<T>(x: T) -> T {
    x
}
"#;
    let dup_inst_fix = Capture::new(dup_inst_path_source);
    let dup_inst_out = dup_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"id","args":["::core::num::Wrapping<u8>"]}"#,
            "--instantiate",
            r#"{"path":"id","args":["crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ])
        .output()
        .unwrap();
    assert_eq!(dup_inst_out.status.code(), Some(1), "dup inst_path: {dup_inst_out:?}");
    let dup_inst_body = status(&dup_inst_out);
    assert_eq!(dup_inst_body["status"], "unsupported", "dup inst_path: {dup_inst_body}");
    assert!(
        dup_inst_body.to_string().contains("distinct monomorphic instances share canonical path"),
        "dup inst_path: {dup_inst_body}"
    );
    dup_inst_fix.assert_no_capture_artifacts();

    // External-crate-prefixed relative selectors must fail closed even when no
    // local colliding counterpart exists.
    let ext_shadow_source = br#"
mod core {
    pub mod ptr {
        pub fn read() -> u32 {
            0
        }
    }
}

pub fn selected() -> u32 {
    crate::core::ptr::read()
}
"#;
    for &(label, args) in &[
        ("select-ext-crate-prefix", &["--select=core::ptr::read"][..]),
        ("stub-ext-crate-prefix", &["--select=selected", "--assume-stub=core::ptr::read"][..]),
        (
            "instantiate-ext-crate-prefix",
            &["--instantiate", r#"{"path":"core::ptr::read","args":[]}"#][..],
        ),
    ] {
        let fix = Capture::new(ext_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("leading segment `core` names an external crate"),
            "{label}: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Whole-crate `--exclude-trait=core::fmt::Debug` must still refuse a local
    // shadowing `core::fmt::Debug` impl whose canonical path collides with the
    // excluded sysroot `::core::fmt::Debug` impl.
    let excluded_collision_source = br#"
pub struct Item(pub u32);

impl ::core::fmt::Debug for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

mod core {
    pub mod fmt {
        pub trait Debug {
            fn fmt(&self) -> u32;
        }
    }
}

impl core::fmt::Debug for Item {
    fn fmt(&self) -> u32 {
        self.0
    }
}
"#;
    let excl_fix = Capture::new(excluded_collision_source);
    let excl_out = excl_fix
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_eq!(excl_out.status.code(), Some(1), "excluded collision: {excl_out:?}");
    let excl_body = status(&excl_out);
    assert_eq!(excl_body["status"], "unsupported", "excluded collision: {excl_body}");
    assert!(
        excl_body.to_string().contains("canonical path collision"),
        "excluded collision: {excl_body}"
    );
    excl_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_shadowed_impl_headers_and_reordered_params_fail_closed() {
    // Standalone crate-local `mod core` trait impl and `mod core` Self ADT
    // impl (with NO real local counterpart) must fail closed across `--select`,
    // `--assume-stub`, `--instantiate`, and `--scope=crate`.
    let standalone_shadow_source = br#"
pub struct Foo(pub u32);
pub trait Marker {
    fn tag() -> u32;
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Marker for core::num::wrapping::Wrapping<u8> {
    fn tag() -> u32 {
        1
    }
}

pub fn call_trait(a: &Foo, b: &Foo) -> bool {
    core::cmp::PartialEq::eq(a, b)
}

pub fn call_adt() -> u32 {
    <core::num::wrapping::Wrapping<u8> as Marker>::tag()
}
"#;
    for &(label, args) in &[
        ("standalone-trait-select", &["--select=<Foo as core::cmp::PartialEq>::eq"][..]),
        (
            "standalone-trait-instantiate",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#][..],
        ),
        (
            "standalone-trait-stub",
            &["--select=call_trait", "--assume-stub=<Foo as core::cmp::PartialEq>::eq"][..],
        ),
        ("standalone-trait-callee", &["--select=call_trait"][..]),
        (
            "standalone-adt-select",
            &["--select=<core::num::wrapping::Wrapping<u8> as Marker>::tag"][..],
        ),
        (
            "standalone-adt-instantiate",
            &[
                "--instantiate",
                r#"{"path":"<core::num::wrapping::Wrapping<u8> as Marker>::tag","args":[]}"#,
            ][..],
        ),
        ("standalone-adt-callee", &["--select=call_adt"][..]),
    ] {
        let fix = Capture::new(standalone_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label}: expected external crate shadowing in {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Whole-crate capture with a standalone crate-local `mod core` trait impl
    // (no generic structs blocking admission) must also fail closed on external
    // crate shadowing.
    let standalone_crate_shadow_source = br#"
pub struct Foo(pub u32);
mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    let sc_fix = Capture::new(standalone_crate_shadow_source);
    let sc_out = sc_fix.command().arg("--scope=crate").output().unwrap();
    assert_eq!(sc_out.status.code(), Some(1), "standalone-crate-scope: {sc_out:?}");
    let sc_body = status(&sc_out);
    assert_eq!(sc_body["status"], "unsupported", "standalone-crate-scope: {sc_body}");
    assert!(
        sc_body.to_string().contains("external crate shadowing"),
        "standalone-crate-scope: expected external crate shadowing in {sc_body}"
    );
    sc_fix.assert_no_capture_artifacts();

    // Visible-reexport trait shadowing (`mod std::cmp::PartialEq` alongside
    // `::core::cmp::PartialEq`, and `#![no_std]` `mod core::ops::Deref`
    // alongside `::core::ops::Deref`) must fail closed for both concrete and
    // alpha-renamed generic decoys.
    let std_reexport_shadow_source = br#"
pub struct Boxed<T>(pub T);

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

mod std {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> std::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "std-reexport-real-target",
            r#"{"path":"<Boxed<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
        ),
        (
            "std-reexport-decoy-target",
            r#"{"path":"<Boxed<U> as std::cmp::PartialEq>::eq","args":["u32"]}"#,
        ),
    ] {
        let std_fix = Capture::new(std_reexport_shadow_source);
        let std_out =
            std_fix.command().args(["--panic=abort", "--instantiate", inst_arg]).output().unwrap();
        assert_eq!(std_out.status.code(), Some(1), "{label}: {std_out:?}");
        let std_body = status(&std_out);
        assert_eq!(std_body["status"], "unsupported", "{label}: {std_body}");
        assert!(
            std_body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {std_body}"
        );
        std_fix.assert_no_capture_artifacts();
    }

    let nostd_deref_shadow_source = br#"#![no_std]
pub struct Boxed<T>(pub T);

impl<T> ::core::ops::Deref for Boxed<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

mod core {
    pub mod ops {
        pub trait Deref {
            fn deref(&self) -> u32;
        }
    }
}

impl<U> core::ops::Deref for Boxed<U> {
    fn deref(&self) -> u32 {
        0
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "nostd-deref-real-target",
            r#"{"path":"<Boxed<T> as core::ops::deref::Deref>::deref","args":["u32"]}"#,
        ),
        (
            "nostd-deref-decoy-target",
            r#"{"path":"<Boxed<U> as core::ops::Deref>::deref","args":["u32"]}"#,
        ),
    ] {
        let deref_fix = Capture::new(nostd_deref_shadow_source);
        let deref_out = deref_fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(deref_out.status.code(), Some(1), "{label}: {deref_out:?}");
        let deref_body = status(&deref_out);
        assert_eq!(deref_body["status"], "unsupported", "{label}: {deref_body}");
        assert!(
            deref_body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {deref_body}"
        );
        deref_fix.assert_no_capture_artifacts();
    }

    // Empty/default-method excluded trait impl (`impl ::core::error::Error`)
    // alongside an empty local `mod core::error::Error` decoy (with zero
    // generic default bodies that would fail independently) must fail closed
    // under `--scope=crate` with `--exclude-trait=core::error::Error`.
    let empty_error_decoy_source = br#"
pub struct Item;

impl ::core::fmt::Debug for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

impl ::core::fmt::Display for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

impl ::core::error::Error for Item {}

mod core {
    pub mod error {
        pub trait Error {}
    }
}

impl core::error::Error for Item {}
"#;
    let empty_err_fix = Capture::new(empty_error_decoy_source);
    let empty_err_out = empty_err_fix
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .unwrap();
    assert_eq!(empty_err_out.status.code(), Some(1), "empty error decoy: {empty_err_out:?}");
    let empty_err_body = status(&empty_err_out);
    assert_eq!(empty_err_body["status"], "unsupported", "empty error decoy: {empty_err_body}");
    assert!(
        empty_err_body.to_string().contains("canonical path collision"),
        "empty error decoy must fail specifically on canonical path collision: {empty_err_body}"
    );
    empty_err_fix.assert_no_capture_artifacts();

    // Shadowed Self ADT with swapped generic parameter order
    // (`impl<B, A> Marker for crate::core::result::Result<A, B>` alongside
    // `impl<T, E> Marker for ::core::result::Result<T, E>`) with no `&self`
    // parameter (so `extract::ty` would admit it if guards were off) must fail
    // closed under appearance-order alpha collision and impl-header shadowing.
    let swapped_param_source = br#"
pub trait Marker {
    fn tag() -> u32;
}

impl<T, E> Marker for ::core::result::Result<T, E> {
    fn tag() -> u32 {
        1
    }
}

mod core {
    pub mod result {
        pub enum Result<T, E> {
            Ok(T),
            Err(E),
        }
    }
}

impl<B, A> Marker for core::result::Result<A, B> {
    fn tag() -> u32 {
        2
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "swapped-param-real-target",
            r#"{"path":"<core::result::Result<T, E> as Marker>::tag","args":["u8","u16"]}"#,
        ),
        (
            "swapped-param-decoy-target",
            r#"{"path":"<core::result::Result<A, B> as Marker>::tag","args":["u16","u8"]}"#,
        ),
    ] {
        let fix = Capture::new(swapped_param_source);
        let out =
            fix.command().args(["--panic=abort", "--instantiate", inst_arg]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn canonical_path_instantiation_args_and_unstable_shadowing_fail_closed() {
    // Instantiating a generic function or an empty default-method trait impl
    // with crate-local types under `mod core` (directly or through a type
    // alias) must fail closed on `resolved.instance.args` shadowing.
    let inst_args_shadow_source = br#"
mod core {
    pub mod cmp {
        #[derive(Clone, Copy)]
        pub struct Ordering(pub u8);
    }
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

pub type LocalOrd = crate::core::cmp::Ordering;

pub fn id<T>(x: T) -> T {
    x
}

pub trait Marker {
    fn tag() -> u32 {
        1
    }
}
impl<T> Marker for ::core::num::Wrapping<T> {
    fn tag() -> u32 {
        2
    }
}
impl<T> Marker for crate::core::num::wrapping::Wrapping<T> {}

pub trait GenTrait<X> {
    fn tag() -> u32 {
        3
    }
}
impl<T> GenTrait<crate::core::num::wrapping::Wrapping<T>> for u32 {}
"#;
    for &(label, inst_arg) in &[
        ("inst-free-fn-shadowed-arg", r#"{"path":"id","args":["crate::core::cmp::Ordering"]}"#),
        ("inst-free-fn-shadowed-alias-arg", r#"{"path":"id","args":["LocalOrd"]}"#),
        (
            "inst-empty-default-impl-shadowed-self",
            r#"{"path":"Marker::tag","args":["crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ),
        (
            "inst-empty-default-impl-shadowed-trait-arg",
            r#"{"path":"GenTrait::tag","args":["u32","crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ),
    ] {
        let fix = Capture::new(inst_args_shadow_source);
        let out =
            fix.command().args(["--panic=abort", "--instantiate", inst_arg]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Unstable `auto_traits` (`dyn core::marker::Send` /
    // `dyn LocalTrait + core::marker::Send`) and `extern_types`
    // (`core::ffi::c_void`) impl headers under local `mod core` must also fail
    // closed on external crate shadowing.
    let auto_trait_shadow_source = br#"#![feature(auto_traits)]
pub trait LocalTrait {}
pub trait Marker {
    fn tag() -> u32;
}
mod core {
    pub mod marker {
        pub auto trait Send {}
    }
}
impl Marker for dyn core::marker::Send {
    fn tag() -> u32 {
        1
    }
}
impl Marker for dyn LocalTrait + core::marker::Send {
    fn tag() -> u32 {
        2
    }
}
"#;
    for &(label, sel) in &[
        ("auto-trait-dyn-only", "--select=<(dyn core::marker::Send + 'static) as Marker>::tag"),
        (
            "auto-trait-dyn-plus-principal",
            "--select=<(dyn LocalTrait + core::marker::Send + 'static) as Marker>::tag",
        ),
    ] {
        let fix = Capture::new(auto_trait_shadow_source);
        let out =
            fix.command().args(["--allow-unstable-feature=auto_traits", sel]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    let extern_type_shadow_source = br#"#![feature(extern_types)]
pub trait Marker {
    fn tag() -> u32;
}
mod core {
    pub mod ffi {
        unsafe extern "C" {
            pub type c_void;
        }
    }
}
impl Marker for *const core::ffi::c_void {
    fn tag() -> u32 {
        1
    }
}
"#;
    let ext_ty_fix = Capture::new(extern_type_shadow_source);
    let ext_ty_out = ext_ty_fix
        .command()
        .args([
            "--allow-unstable-feature=extern_types",
            "--select=<*const core::ffi::c_void as Marker>::tag",
        ])
        .output()
        .unwrap();
    assert_eq!(ext_ty_out.status.code(), Some(1), "extern-type shadow: {ext_ty_out:?}");
    let ext_ty_body = status(&ext_ty_out);
    assert_eq!(ext_ty_body["status"], "unsupported", "extern-type shadow: {ext_ty_body}");
    assert!(
        ext_ty_body.to_string().contains("external crate shadowing"),
        "extern-type shadow must fail on external crate shadowing: {ext_ty_body}"
    );
    ext_ty_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_nested_impl_items_and_anon_const_shadowing_fail_closed() {
    // Nested `DefKind::Fn` items and local types inside shadowed trait and
    // inherent impls must fail closed across `--select`, `--assume-stub`,
    // `--instantiate`, and transitive calls.
    let nested_impl_source = br#"
pub struct Foo(pub u32);
mod core {
    pub struct LocalTy(pub u32);
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            true
        }
        pub struct NestedInShadowedImpl(pub u8);
        impl NestedInShadowedImpl {
            #[inline(never)]
            pub fn tag() -> u8 {
                1
            }
        }
        let _ = NestedInShadowedImpl::tag();
        inner()
    }
}
impl core::LocalTy {
    pub fn m() -> u32 {
        #[inline(never)]
        fn inner() -> u32 {
            1
        }
        inner()
    }
}
pub fn call_nested_inherent() -> u32 {
    core::LocalTy::m()
}
"#;
    for &(label, args, needle) in &[
        (
            "nested-trait-impl-select",
            &["--select=<Foo as core::cmp::PartialEq>::eq::inner"][..],
            "external crate shadowing",
        ),
        (
            "nested-struct-inherent-impl-select",
            &["--select=<Foo as core::cmp::PartialEq>::eq::NestedInShadowedImpl::tag"][..],
            "external crate shadowing",
        ),
        (
            "nested-trait-impl-instantiate",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq::inner","args":[]}"#]
                [..],
            "external crate shadowing",
        ),
        (
            "nested-trait-impl-stub",
            &[
                "--select=<Foo as core::cmp::PartialEq>::eq",
                "--assume-stub=<Foo as core::cmp::PartialEq>::eq::inner",
            ][..],
            "external crate shadowing",
        ),
        (
            "nested-inherent-impl-select",
            &["--select=core::LocalTy::m::inner"][..],
            "leading segment `core` names an external crate",
        ),
        (
            "nested-inherent-impl-callee",
            &["--select=call_nested_inherent"][..],
            "external crate shadowing",
        ),
    ] {
        let fix = Capture::new(nested_impl_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains(needle), "{label} must fail on `{needle}`: {body}");
        fix.assert_no_capture_artifacts();
    }

    // Alpha-renamed nested `DefKind::Fn` helpers inside generic real vs decoy
    // impls (`impl<T>` vs `impl<U>`) must collide under enclosing-impl alpha
    // normalization and trait-path collision checks even when selecting the
    // real impl's nested helper.
    let alpha_nested_source = br#"
pub struct Boxed<T>(pub T);
impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            true
        }
        let _ = (self, other);
        inner()
    }
}
mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            false
        }
        inner()
    }
}
"#;
    let alpha_nested_fix = Capture::new(alpha_nested_source);
    let alpha_nested_out = alpha_nested_fix
        .command()
        .arg("--select=<Boxed<T> as core::cmp::PartialEq>::eq::inner")
        .output()
        .unwrap();
    assert_eq!(alpha_nested_out.status.code(), Some(1), "alpha nested: {alpha_nested_out:?}");
    let alpha_nested_body = status(&alpha_nested_out);
    assert_eq!(alpha_nested_body["status"], "unsupported", "alpha nested: {alpha_nested_body}");
    assert!(
        alpha_nested_body.to_string().contains("canonical path collision"),
        "alpha nested real helper must fail on canonical path collision: {alpha_nested_body}"
    );
    alpha_nested_fix.assert_no_capture_artifacts();

    // Anonymous const expressions in trait impl headers referencing local items
    // under `mod core` (`{ core::c() }`, `{ core::C }`,
    // `{ Holder::<core::ShadowedStruct>::V }`) must fail closed on external
    // crate shadowing.
    let anon_const_shadow_source = br#"
pub struct Local;
pub struct Holder<T>(pub T);
impl<T> Holder<T> {
    pub const V: usize = 1;
}
pub trait ConstTr<const N: usize> {
    fn tag() -> u32;
}
mod core {
    pub const C: usize = 2;
    pub const fn c() -> usize {
        3
    }
    pub struct ShadowedStruct;
}
impl ConstTr<{ core::c() }> for Local {
    fn tag() -> u32 {
        1
    }
}
impl ConstTr<{ core::C }> for u16 {
    fn tag() -> u32 {
        2
    }
}
impl ConstTr<{ Holder::<core::ShadowedStruct>::V }> for u8 {
    fn tag() -> u32 {
        3
    }
}
impl ConstTr<{ const { core::c() } }> for u32 {
    fn tag() -> u32 {
        4
    }
}
impl ConstTr<{ const X: usize = core::C; X }> for u64 {
    fn tag() -> u32 {
        5
    }
}
impl ConstTr<{ [0u8; core::C].len() }> for i16 {
    fn tag() -> u32 {
        6
    }
}
impl ConstTr<{ const fn f() -> usize { core::c() } f() }> for i32 {
    fn tag() -> u32 {
        7
    }
}
"#;
    for &(label, sel) in &[
        ("anon-const-fn-call", "--select=<Local as ConstTr<{ core::c() }>>::tag"),
        ("anon-const-item-ref", "--select=<u16 as ConstTr<{ core::C }>>::tag"),
        (
            "anon-const-holder-adt",
            "--select=<u8 as ConstTr<{ Holder::<core::ShadowedStruct>::V }>>::tag",
        ),
        ("anon-const-inline-const", "--select=<u32 as ConstTr<{ const { core::c() } }>>::tag"),
        (
            "anon-const-nested-const-item",
            "--select=<u64 as ConstTr<{ const X: usize = core::C; X }>>::tag",
        ),
        ("anon-const-nested-array-len", "--select=<i16 as ConstTr<{ [0u8; core::C].len() }>>::tag"),
        (
            "anon-const-nested-const-fn",
            "--select=<i32 as ConstTr<{ const fn f() -> usize { core::c() } f() }>>::tag",
        ),
    ] {
        let fix = Capture::new(anon_const_shadow_source);
        let out = fix.command().arg(sel).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Crate-root `ForeignMod` items (`unsafe extern "C" { pub type core; }` and
    // `unsafe extern "C" { #[anneal::assume_stub(...)] pub fn core(); }`) have
    // a transparent `DefKind::ForeignMod` parent and must fail closed on
    // external crate shadowing rather than printing `core::...` or `core`.
    let extern_type_shadow_source = br#"#![feature(extern_types)]
pub trait Marker {
    fn tag() -> u32;
}
unsafe extern "C" {
    pub type core;
}
impl core {
    pub fn read() -> u32 {
        0
    }
}
impl Marker for *const core {
    fn tag() -> u32 {
        1
    }
}
pub fn caller() -> u32 {
    core::read()
}
"#;
    for &(label, sel) in &[
        ("extern-type-inherent-callee", "--select=caller"),
        ("extern-type-ptr-impl", "--select=<*const core as Marker>::tag"),
    ] {
        let fix = Capture::new(extern_type_shadow_source);
        let out =
            fix.command().args(["--allow-unstable-feature=extern_types", sel]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    let extern_fn_shadow_source = br#"#![feature(register_tool)]
#![register_tool(anneal)]
unsafe extern "C" {
    #[anneal::assume_stub(reason = "external shadow probe")]
    pub fn core();
}
pub fn caller() {
    unsafe { core(); }
}
"#;
    for &(label, args) in &[
        (
            "extern-fn-attr-stub-crate",
            &["--allow-unstable-feature=register_tool", "--scope=crate"][..],
        ),
        (
            "extern-fn-attr-stub-select",
            &["--allow-unstable-feature=register_tool", "--select=caller"][..],
        ),
    ] {
        let fix = Capture::new(extern_fn_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Multi-method impl visible-path parity:
    // (1) In `--scope=crate`, stubbing one method by its untrimmed visible
    //     path must succeed and align all sibling methods and `TyParam`s on
    //     that impl to the visible owner prefix;
    // (2) In `--instantiate`, naming method `a` by its visible path while
    //     instantiating sibling `b` via trait dispatch must keep `b`, `a`, and
    //     `T` on the same visible owner prefix in `census[]`.
    let multi_method_crate_source = br#"#![no_std]
pub trait MultiMarker {
    fn a(x: u8) -> u8;
    fn b(x: u8) -> u8;
}
impl MultiMarker for core::num::Wrapping<u8> {
    fn a(x: u8) -> u8 {
        x
    }
    fn b(x: u8) -> u8 {
        x.wrapping_add(1)
    }
}
"#;
    let crate_stub_fix = Capture::new(multi_method_crate_source);
    let crate_stub_out = crate_stub_fix
        .command()
        .args(["--scope=crate", "--assume-stub=<core::num::Wrapping<u8> as MultiMarker>::a"])
        .output()
        .unwrap();
    assert!(
        crate_stub_out.status.success(),
        "whole-crate visible stub on multi-method impl must succeed:\n{}\n{}",
        stdout(&crate_stub_out),
        stderr(&crate_stub_out)
    );
    let crate_manifest = crate_stub_fix.manifest();
    assert_eq!(
        crate_manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["<core::num::Wrapping<u8> as MultiMarker>::a"])
    );
    let crate_census = crate_manifest["census"].as_array().unwrap();
    assert!(
        crate_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::a"),
        "stubbed method `a` must emit visible path in census: {crate_manifest}"
    );
    assert!(
        crate_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::b"
                && item["selected"] == true),
        "sibling method `b` must share visible owner prefix in census: {crate_manifest}"
    );
    assert!(
        crate_manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::b"),
        "sibling method `b` must share visible owner prefix in selected[]: {crate_manifest}"
    );

    let multi_method_generic_source = br#"#![no_std]
pub struct T;
pub trait MultiGeneric {
    fn a() -> u8;
    fn b() -> u8;
}
impl<T> MultiGeneric for core::num::Wrapping<T> {
    fn a() -> u8 {
        1
    }
    fn b() -> u8 {
        2
    }
}
"#;
    let sibling_inst_fix = Capture::new(multi_method_generic_source);
    let sibling_inst_out = sibling_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as MultiGeneric>::a","args":["u8"]}"#,
            "--instantiate",
            r#"{"path":"MultiGeneric::b","args":["core::num::Wrapping<T>"]}"#,
        ])
        .output()
        .unwrap();
    assert!(
        sibling_inst_out.status.success(),
        "visible method + trait-dispatch sibling instantiation must succeed:\n{}\n{}",
        stdout(&sibling_inst_out),
        stderr(&sibling_inst_out)
    );
    let sibling_manifest = sibling_inst_fix.manifest();
    let sibling_census = sibling_manifest["census"].as_array().unwrap();
    for expected in [
        "<core::num::Wrapping<T> as MultiGeneric>::T",
        "<core::num::Wrapping<T> as MultiGeneric>::a",
        "<core::num::Wrapping<T> as MultiGeneric>::b",
    ] {
        assert!(
            sibling_census.iter().any(|item| item["path"] == expected),
            "expected `{expected}` in census for owner parity: {sibling_manifest}"
        );
    }

    // Selecting a nested `DefKind::Fn` inside an `AssocFn` by its visible path
    // must not insert the enclosing `AssocFn` into `visible_param_owners`:
    // both the enclosing `AssocFn` and its `TyParam` stay on the same
    // canonical owner prefix in `census[]`.
    let nested_visible_source = br#"#![no_std]
pub trait NestedOwnerMarker {
    fn a<U>(_x: U) -> u8;
}
impl NestedOwnerMarker for core::num::Wrapping<u8> {
    fn a<U>(_x: U) -> u8 {
        #[inline(never)]
        fn inner() -> u8 {
            1
        }
        inner()
    }
}
"#;
    let nested_vis_fix = Capture::new(nested_visible_source);
    let nested_vis_out = nested_vis_fix
        .command()
        .arg("--select=<core::num::Wrapping<u8> as NestedOwnerMarker>::a::inner")
        .output()
        .unwrap();
    assert!(
        nested_vis_out.status.success(),
        "selecting nested fn by visible path must succeed:\n{}\n{}",
        stdout(&nested_vis_out),
        stderr(&nested_vis_out)
    );
    let nested_vis_manifest = nested_vis_fix.manifest();
    let nested_vis_census = nested_vis_manifest["census"].as_array().unwrap();
    for expected in [
        "<core::num::Wrapping<u8> as NestedOwnerMarker>::a::inner",
        "<core::num::wrapping::Wrapping<u8> as NestedOwnerMarker>::a",
        "<core::num::wrapping::Wrapping<u8> as NestedOwnerMarker>::a::U",
    ] {
        assert!(
            nested_vis_census.iter().any(|item| item["path"] == expected),
            "expected `{expected}` in census without enclosing AssocFn pollution: \
             {nested_vis_manifest}"
        );
    }
    assert!(
        !nested_vis_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as NestedOwnerMarker>::a::U"),
        "nested fn visible selector must not pollute enclosing AssocFn TyParam: \
         {nested_vis_manifest}"
    );
}
