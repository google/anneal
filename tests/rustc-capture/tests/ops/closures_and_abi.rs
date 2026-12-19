// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static non-escaping closures, outgoing `extern "C"` stubs, and
//! entry/fallback ABI boundaries.

use crate::common::*;

#[test]
fn intrinsic_fallback_bodies_are_refused_in_selected_and_crate_scope() {
    // On normal crates, `#![feature(intrinsics)]` is refused before macro
    // expansion by the closed positive feature allowlist.
    let source = b"#![feature(intrinsics)]\n\
        #![allow(internal_features)]\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    for scope in ["--select=unreachable", "--scope=crate"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{scope}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{scope}: {failure}");
        assert!(
            failure.to_string().contains("#![feature(intrinsics)] is unsupported"),
            "{scope}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Under `--stdlib-crate=core` (where `intrinsics` is in the pinned
    // allowlist), `extract::body` still refuses `#[rustc_intrinsic]` fallback
    // bodies directly: rustc lowers calls to `Unreachable`, so capturing the
    // benign loop fallback body would verify code no caller executes.
    let core_intrinsic = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    let fixture = Capture::new(core_intrinsic);
    let output = fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=unreachable"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("intrinsic `unreachable` is unsupported"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn entry_conditions_outside_the_scalar_model_are_refused() {
    // Each selected body is otherwise admissible scalar MIR, so the refusal
    // must come from its entry condition (or the closed feature allowlist for
    // `c_variadic`, with `signature.c_variadic()` retained as defense in
    // depth).
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "generic",
            b"pub fn selected<T>(value: u64) -> u64 { value }\n",
            "generic functions require quantified instantiation obligations",
        ),
        (
            "extern_c",
            b"pub extern \"C\" fn selected(value: u64) -> u64 { value }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "c_variadic",
            b"#![feature(c_variadic)]\n\
              pub unsafe extern \"C\" fn selected(value: i32, mut args: ...) -> i32 { value }\n",
            "#![feature(c_variadic)] is unsupported during capture",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn target_feature_bodies_record_required_features_in_profile_v2() {
    // A `#[target_feature]` definition is captured with the features (and the
    // features they imply) recorded in `Body.requiredTargetFeatures`, sorted
    // and deduplicated. Recording any such body places the program in Profile
    // v2, which checks the features at each call; bodies without target
    // features record nothing.
    let source = br#"#![no_std]
#[target_feature(enable = "avx2")]
pub fn safe_avx2(x: u64) -> u64 { x.wrapping_add(1) }

#[target_feature(enable = "pclmulqdq")]
pub unsafe fn unsafe_pclmulqdq(x: u64) -> u64 { x ^ 1 }

pub fn portable(x: u64) -> u64 { x }
"#;
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing body {name}: {manifest}"))
    };
    let avx2 = body("::safe_avx2");
    assert_eq!(
        avx2["required_target_features"],
        serde_json::json!(["avx", "avx2", "sse", "sse2", "sse3", "sse4.1", "sse4.2", "ssse3"]),
        "{avx2}"
    );
    // rustc gives a safe `#[target_feature]` function an `unsafe` signature
    // (RFC 2396), but the semantics enforces the feature obligation itself, so
    // the body keeps its declared safety.
    assert_eq!(avx2["is_unsafe"], false, "{avx2}");
    let pclmulqdq = body("::unsafe_pclmulqdq");
    assert_eq!(
        pclmulqdq["required_target_features"],
        serde_json::json!(["pclmulqdq", "sse", "sse2"]),
        "{pclmulqdq}"
    );
    assert_eq!(pclmulqdq["is_unsafe"], true, "{pclmulqdq}");
    let portable = body("::portable");
    assert!(portable.get("required_target_features").is_none(), "{portable}");
    let lean_src = fixture.lean_source();
    assert_eq!(lean_src.matches("requiredTargetFeatures := [").count(), 2, "{lean_src}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));

    // A generic `#[target_feature]` function records the same features on
    // each explicitly instantiated body.
    let generic = Capture::new(
        b"#[target_feature(enable = \"avx2\")]\n\
          pub fn generic_tf<T>(x: u64) -> u64 { x }\n",
    );
    let output = generic
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_tf","args":["usize"]}"#)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let manifest = generic.manifest();
    let body = &manifest["program"]["bodies"][0];
    assert_eq!(
        body["required_target_features"],
        serde_json::json!(["avx", "avx2", "sse", "sse2", "sse3", "sse4.1", "sse4.2", "ssse3"]),
        "{manifest}"
    );
}

#[test]
fn profile_v2_admits_outgoing_extern_c_stubs_and_rejects_variadic_or_unwinding() {
    let ok_src = br#"#![no_std]
unsafe extern "C" {
    pub fn c_add_one(x: u32) -> u32;
}

unsafe extern "system" {
    pub fn sys_tag(x: u8) -> u8;
}

pub unsafe fn caller(x: u32, y: u8) -> u32 {
    let a = unsafe { c_add_one(x) };
    let b = unsafe { sys_tag(y) };
    a.wrapping_add(b as u32)
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture
        .command()
        .arg("--scope=crate")
        .arg("--assume-stub=c_add_one")
        .arg("--assume-stub=sys_tag")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().unwrap();
    let c_stub =
        bodies.iter().find(|b| b["identity"].as_str().unwrap().contains("c_add_one")).unwrap();
    assert_eq!(c_stub["is_external"], true, "{c_stub}");
    assert_eq!(c_stub["abi"], serde_json::json!({"kind": "c", "unwind": false}), "{c_stub}");
    let lean_src = fixture.lean_source();
    assert!(lean_src.contains("Trusted.MirAst.AbiKind.c false"), "{lean_src}");

    // Negative: C-variadic and C-unwind extern fns stay refused even with
    // `--assume-stub`.
    for (name, src, flag, needle) in [
        (
            "variadic-extern-c",
            &b"#![no_std]\nunsafe extern \"C\" { pub fn v(x: u32, ...); }\npub fn p() {}\n"[..],
            "--assume-stub=v",
            "C-variadic",
        ),
        (
            "c-unwind-stub",
            &b"#![no_std]\nunsafe extern \"C-unwind\" { pub fn u(x: u32) -> u32; }\npub fn p() {}\n"[..],
            "--assume-stub=u",
            "only non-variadic Rust and non-unwinding",
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg("--scope=crate").arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(needle),
            "{name}: expected unsupported[0].reason containing {needle:?}, got {fail}"
        );
    }
}

#[test]
fn static_non_escaping_closures_lower_to_upvar_structs_and_direct_calls() {
    // Each closure is built and called in the body that defines it, with a
    // statically resolved `Fn*` call: `Fn::call` (`&C` environment),
    // `FnMut::call_mut` (`&mut C`), and `FnOnce::call_once` (`C` by value),
    // with zero, one, and two untupled arguments, and with owned upvars.
    for (name, src) in [
        (
            "fn-one-arg",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
        ),
        (
            "fn-two-args",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32, z: u8| x.wrapping_add(y).wrapping_add(z as u32);\n\
                   f(3, 4)\n\
               }\n"[..],
        ),
        (
            "fn-zero-args-no-captures",
            &b"pub fn selected() -> u32 {\n\
                   let f = || 7u32;\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "fn-mut-owned-state",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let mut acc = y;\n\
                   let mut f = move |x: u32| { acc = acc.wrapping_add(x); acc };\n\
                   let a = f(1);\n\
                   a.wrapping_add(f(2))\n\
               }\n"[..],
        ),
        (
            "fn-once-moves-owned-upvar",
            &b"pub struct S(pub u32);\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let s = S(y);\n\
                   let f = move || { let t = s; t.0 };\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "nested-closure-called-in-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| { let g = move |z: u32| z.wrapping_mul(2); g(x).wrapping_add(y) };\n\
                   f(5)\n\
               }\n"[..],
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap.selected_command().output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        let closure_bodies: Vec<_> = bodies
            .iter()
            .filter(|b| b["identity"].as_str().unwrap_or("").contains("{closure#"))
            .collect();
        assert!(!closure_bodies.is_empty(), "{name}: no closure body captured: {manifest}");
        // The closure body is captured as an ordinary callee, never a root.
        let selected = manifest["selected"].as_array().expect("selected");
        assert_eq!(selected.len(), 1, "{name}: {manifest}");
        // The call is lowered to a direct `call` terminator.
        let calls = bodies
            .iter()
            .flat_map(|b| b["blocks"].as_array().unwrap().iter())
            .filter(|blk| blk["terminator"]["kind"] == "call")
            .count();
        assert!(calls >= 1, "{name}: no direct call terminator: {manifest}");
        let lean = cap.lean_source();
        assert!(lean.contains("Trusted.MirAst.TerminatorKind.call"), "{name}: {lean}");
    }
}

#[test]
fn static_closures_admit_cross_trait_adapters_borrowing_fnonce_and_generic_hofs() {
    // Cross-trait `Fn` -> `FnMut` reborrows and drop-free `ClosureOnceShim`
    // (`Fn` -> `FnOnce`, `FnMut` -> `FnOnce`) lower via `ClosureTemps`
    // preludes directly to the closure body without new IR or Lean AST nodes.
    for (name, src) in [
        (
            "fn-called-via-fnmut",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let mut f = move |x: u32| x.wrapping_add(y);\n\
                   core::ops::FnMut::call_mut(&mut f, (3,))\n\
               }\n"[..],
        ),
        (
            "fn-called-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| x.wrapping_add(y);\n\
                   core::ops::FnOnce::call_once(f, (3,))\n\
               }\n"[..],
        ),
        (
            "fnmut-called-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected(mut y: u32) -> u32 {\n\
                   let f = move |x: u32| { y = y.wrapping_add(x); y };\n\
                   core::ops::FnOnce::call_once(f, (3,))\n\
               }\n"[..],
        ),
        (
            "zero-capture-fn-via-fnonce-shim",
            &b"#![feature(fn_traits, unboxed_closures)]\n\
               pub fn selected() -> u32 {\n\
                   let f = || 7u32;\n\
                   core::ops::FnOnce::call_once(f, ())\n\
               }\n"[..],
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap
            .selected_command()
            .arg("--panic=abort")
            .arg("--allow-unstable-feature=fn_traits")
            .arg("--allow-unstable-feature=unboxed_closures")
            .output()
            .unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
            "{name}: missing closure body: {manifest}"
        );
    }

    // Borrowing `FnOnce` upvars (including `&usize`, `&[u8]`, `&mut u32`) and
    // monomorphized crate-local generic HOF closure passing (`map_split`-style
    // over `&[u8]` and `&mut [u8]`, plus cross-trait HOF adapters) capture
    // end-to-end with span-free `{closure@<path>}` instance identities.
    for (name, src, expect_mono_identity) in [
        (
            "fnonce-direct-borrowing-upvar",
            &b"pub struct Token(pub usize);\n\
               pub fn selected(s: &[u8], mid: usize) -> usize {\n\
                   let tok = Token(1);\n\
                   let f = |x: &[u8]| {\n\
                       let t = tok;\n\
                       x.len().wrapping_add(mid).wrapping_add(t.0)\n\
                   };\n\
                   f(s)\n\
               }\n"[..],
            false,
        ),
        (
            "map-split-style-shared-slice",
            &b"fn map_split_local<'a, F>(slice: &'a [u8], f: F) -> (&'a [u8], &'a [u8])\n\
               where\n\
                   F: FnOnce(&'a [u8]) -> (&'a [u8], &'a [u8]),\n\
               {\n\
                   f(slice)\n\
               }\n\
               pub fn selected<'a>(slice: &'a [u8], mid: usize) -> (&'a [u8], &'a [u8]) {\n\
                   map_split_local(slice, |s| s.split_at(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "map-split-style-mut-slice",
            &b"fn map_split_mut_local<'a, F>(\n\
                   slice: &'a mut [u8],\n\
                   f: F,\n\
               ) -> (&'a mut [u8], &'a mut [u8])\n\
               where\n\
                   F: FnOnce(&'a mut [u8]) -> (&'a mut [u8], &'a mut [u8]),\n\
               {\n\
                   f(slice)\n\
               }\n\
               pub fn selected<'a>(\n\
                   slice: &'a mut [u8],\n\
                   mid: usize,\n\
               ) -> (&'a mut [u8], &'a mut [u8]) {\n\
                   map_split_mut_local(slice, |s| s.split_at_mut(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "map-split-wrapper-struct-and-trait",
            &b"pub struct LocalRef<'a>(&'a [u8]);\n\
               impl<'a> LocalRef<'a> {\n\
                   fn map_split<F>(self, f: F) -> (Self, Self)\n\
                   where\n\
                       F: FnOnce(&'a [u8]) -> (&'a [u8], &'a [u8]),\n\
                   {\n\
                       let (l, r) = f(self.0);\n\
                       (LocalRef(l), LocalRef(r))\n\
                   }\n\
               }\n\
               pub fn selected<'a>(r: LocalRef<'a>, mid: usize) -> (LocalRef<'a>, LocalRef<'a>) {\n\
                   r.map_split(|s| s.split_at(mid))\n\
               }\n"[..],
            true,
        ),
        (
            "generic-hof-fn-and-fnmut-via-adapters",
            &b"fn apply_fn<F: Fn(u32) -> u32>(f: &F, x: u32) -> u32 { f(x) }\n\
               fn apply_mut<F: FnMut(u32) -> u32>(f: &mut F, x: u32) -> u32 { f(x) }\n\
               fn apply_once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let mut f = move |x: u32| x.wrapping_add(y);\n\
                   let a = apply_fn(&f, 1);\n\
                   let b = apply_mut(&mut f, 2);\n\
                   let c = apply_once(f, 3);\n\
                   a.wrapping_add(b).wrapping_add(c)\n\
               }\n"[..],
            true,
        ),
        (
            "generic-hof-fnmut-via-fnonce",
            &b"fn apply_once<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }\n\
               pub fn selected(mut y: u32) -> u32 {\n\
                   let f = move |x: u32| { y = y.wrapping_add(x); y };\n\
                   apply_once(f, 4)\n\
               }\n"[..],
            true,
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
            "{name}: missing closure body: {manifest}"
        );
        if expect_mono_identity {
            let mono_ids: Vec<&str> = bodies
                .iter()
                .filter_map(|b| b["identity"].as_str())
                .filter(|id| id.contains("{closure@"))
                .collect();
            assert!(!mono_ids.is_empty(), "{name}: missing instantiated HOF body: {manifest}");
            for id in mono_ids {
                assert!(!id.contains(".rs:"), "{name}: instance identity leaked source span: {id}");
                assert!(
                    id.contains("{closure@selected::{closure#"),
                    "{name}: expected span-free closure def path in {id}"
                );
            }
        }
    }
}

#[test]
fn static_closures_admit_whole_crate_scope_when_their_function_is_captured() {
    let cap = Capture::new(
        b"pub fn selected(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              f(3)\n\
          }\n\
          pub fn unused_closure() -> u32 {\n\
              let _f = || 9u32;\n\
              1\n\
          }\n",
    );
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let census = manifest["census"].as_array().expect("census");
    let closures: Vec<_> = census.iter().filter(|item| item["kind"] == "Closure").collect();
    assert_eq!(closures.len(), 2, "{manifest}");
    for item in closures {
        assert_eq!(item["required"], true, "{item}");
    }
    // Every admitted closure body, called or not, is captured and audited.
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    for identity in ["selected::{closure#0}", "unused_closure::{closure#0}"] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").ends_with(identity)),
            "missing captured closure body {identity}: {manifest}"
        );
    }

    // An uncalled closure body is still audited: inline assembly in it is
    // refused even though no captured body calls it.
    let asm = Capture::new(
        b"pub fn selected() -> u32 {\n\
              let _f = || unsafe { core::arch::asm!(\"nop\") };\n\
              1\n\
          }\n",
    );
    let out = asm.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().to_lowercase().contains("asm"), "{fail}");
    assert!(
        fail["unsupported"]
            .as_array()
            .expect("unsupported obligations")
            .iter()
            .any(|item| item["path"] == "selected::{closure#0}"
                && item["reason"].as_str().unwrap_or("").to_lowercase().contains("asm")),
        "{fail}"
    );
    asm.assert_no_capture_artifacts();
}

#[test]
fn closures_inside_stubbed_functions_stay_uncaptured_in_whole_crate_scope() {
    // A stubbed function's closures are body-internal children of the stub:
    // neither the admitted static closure nor the by-reference one (which
    // would be refused if captured) enters `program.bodies`.
    let cap = Capture::new(
        b"pub fn stubbed(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              let g = |x: u32| x.wrapping_add(y);\n\
              f(1).wrapping_add(g(2))\n\
          }\n\
          pub fn selected() -> u32 {\n\
              1\n\
          }\n",
    );
    let out = cap.command().args(["--scope=crate", "--assume-stub=stubbed"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    assert!(
        !bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
        "closures of a stubbed function must not be captured: {manifest}"
    );
    let census = manifest["census"].as_array().expect("census");
    for item in census.iter().filter(|item| item["kind"] == "Closure") {
        assert_eq!(item["selected"], false, "{item}");
    }
}

#[test]
fn closure_argument_tuples_must_be_fresh_temporaries() {
    // A tuple passed through an explicit `Fn*` call must be a fresh
    // temporary built by a tuple aggregate in the call's block; a tuple local
    // (here one whose field address is taken) moved into the call's
    // temporary is refused.
    let bad = Capture::new(
        b"#![feature(fn_traits, unboxed_closures)]\n\
          pub struct S(pub u32);\n\
          pub fn selected() -> u32 {\n\
              let k = S(2);\n\
              let f = move |x: S| { let k = k; x.0.wrapping_add(k.0) };\n\
              let mut t = (S(1),);\n\
              let p = &raw mut t.0;\n\
              let _ = p;\n\
              core::ops::FnOnce::call_once(f, t)\n\
          }\n",
    );
    let out = bad
        .selected_command()
        .arg("--panic=abort")
        .arg("--allow-unstable-feature=fn_traits")
        .arg("--allow-unstable-feature=unboxed_closures")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().contains("is not built in the call's block"), "{fail}");
    bad.assert_no_capture_artifacts();
}

#[test]
fn closures_that_escape_or_leave_the_admitted_fragment_fail_closed() {
    for (name, src, needle) in [
        (
            "by-reference-capture-fn",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
            "by-reference or raw-pointer upvars are unsupported for Fn closures",
        ),
        (
            "by-reference-capture-fnmut",
            &b"pub fn selected(mut y: u32) -> u32 {\n\
                   let mut f = |x: u32| { y = y.wrapping_add(x); y };\n\
                   f(3)\n\
               }\n"[..],
            "by-reference or raw-pointer upvars are unsupported for FnMut closures",
        ),
        (
            "escapes-into-external-call",
            &b"pub fn selected(y: u32) -> Option<u32> {\n\
                   Some(3u32).map(move |x| x.wrapping_add(y))\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "returned-closure",
            &b"pub fn selected(y: u32) -> impl Fn(u32) -> u32 {\n\
                   move |x| x.wrapping_add(y)\n\
               }\n"[..],
            "returning a closure",
        ),
        (
            "fn-pointer-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let f: fn(u32) -> u32 = |x| x.wrapping_add(1);\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "dyn-fn-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let c = |x: u32| x.wrapping_add(1);\n\
                   let f: &dyn Fn(u32) -> u32 = &c;\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "stored-in-tuple",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let p = (move || y, 1u8);\n\
                   (p.0)()\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "generic-hof-returns-closure",
            &b"fn id<F>(f: F) -> F { f }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let g = id(move || y);\n\
                   g()\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "generic-hof-wraps-closure-in-option",
            &b"fn wrap<F>(f: F) -> bool {\n\
                   let o = Some(f);\n\
                   o.is_some()\n\
               }\n\
               pub fn selected(y: u32) -> bool {\n\
                   wrap(move || y)\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "generic-hof-diverging-call",
            &b"fn diverge<F: FnOnce()>(f: F) -> ! {\n\
                   let _ = f;\n\
                   loop {}\n\
               }\n\
               pub fn selected(y: u32) -> ! {\n\
                   diverge(move || { let _ = y; })\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "closure-captures-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let g = move || y;\n\
                   let h = move || g();\n\
                   h()\n\
               }\n"[..],
            "closures capturing closures are unsupported",
        ),
        (
            "closure-with-drop-glue",
            &b"extern crate alloc;\n\
               pub fn selected() -> usize {\n\
                   let v = alloc::vec::Vec::<u8>::new();\n\
                   let f = move || v.len();\n\
                   f()\n\
               }\n"[..],
            "closures with drop glue are unsupported",
        ),
        (
            "closure-in-generic-function",
            &b"fn helper<T: Copy>(_t: T) -> u32 { let f = || 1u32; f() }\n\
               pub fn selected() -> u32 { helper(0u8) }\n"[..],
            "closures in generic functions",
        ),
    ] {
        let bad = Capture::new(src);
        // Under `-Cpanic=abort` a captured `Vec` adds no cleanup block, so
        // the closure type itself is what is refused.
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }

    // Under `--experimental-tree-borrows`, `core::cell::Cell<u32>` is admitted
    // as a standalone local in `selected`, so `closure_ty`'s `!Freeze` check is
    // what rejects capturing it inside a closure.
    let tb_bad = Capture::new(
        b"pub fn selected(y: u32) -> u32 {\n\
              let c = core::cell::Cell::new(y);\n\
              let f = move || c.get();\n\
              f()\n\
          }\n",
    );
    let tb_out = tb_bad
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert_eq!(tb_out.status.code(), Some(1), "interior-mutable-closure: {tb_out:?}");
    let tb_fail = status(&tb_out);
    assert_eq!(tb_fail["status"], "unsupported", "interior-mutable-closure: {tb_fail}");
    assert!(
        tb_fail.to_string().contains("interior-mutable closures are unsupported"),
        "interior-mutable-closure: unexpected {tb_fail}"
    );
    tb_bad.assert_no_capture_artifacts();
}

/// Profile v2 captures concrete `FnDef` values (1-aligned ZSTs) and non-null
/// 64-bit `FnPtr` values: parameters, returns, struct/array/tuple fields,
/// `Option<fn(...)>` null-niche payloads (including `fn(&u8)` / `fn(*const u8)`
/// signatures), 64-bit bit-reinterpreting transmutes, and equal-typed
/// comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), while unsupported casts
/// (`FnPtrToPtr`, raw-ptr/fn-ptr transmutes) stay refused fail-closed.
#[test]
fn profile_v2_captures_fndef_and_fnptr() {
    let source = b"
use core::num::NonZero;

fn target() {}

pub struct Holder {
    pub f: fn(),
    pub opt: Option<fn(&u8) -> *const u8>,
}

pub fn selected(
    f: fn(),
    g: fn(),
    opt: Option<fn(&u8) -> *const u8>,
    bits: usize,
) -> (bool, Holder) {
    let z = target;
    let _z2 = z;
    let _sz = core::mem::size_of_val(&z);
    let h = Holder { f, opt };
    let eq = f == g && f <= g && !(f != g && f > g);
    let nz: NonZero<usize> = unsafe { core::mem::transmute(f) };
    let f2: fn() = unsafe { core::mem::transmute(nz) };
    let _f3: fn(u32) -> u32 = unsafe { core::mem::transmute(f2) };
    let _opt2: Option<fn()> = unsafe { core::mem::transmute(bits) };
    (eq, h)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.MirTy.fnDef"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.fnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.transmute"), "{lean}");

    for (name, bad_src, needle) in [
        (
            "fn_ptr_to_raw_ptr",
            "pub fn selected(f: fn()) -> *const () { f as *const () }\n",
            "FnPtrToPtr",
        ),
        (
            "transmute_raw_ptr_to_fnptr",
            "pub fn selected(p: *const u8) -> fn() { unsafe { core::mem::transmute(p) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "transmute_fnptr_to_raw_ptr",
            "pub fn selected(f: fn()) -> *const u8 { unsafe { core::mem::transmute(f) } }\n",
            "unsupported cast Transmute",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures crate-local Rust-ABI function-pointer reification
/// (`ReifyFnPointer`), `UnsafeFnPointer` widening, pure `const F: fn(...) = f;`
/// constants (`ConstLit::FnPtr`), generic and local trait-impl reification, and
/// indirect `CallIndirect` terminators, while refusing non-Rust ABIs,
/// `#[track_caller]`, `ClosureFnPointer`, external-function reification, and
/// foreign-function reification fail-closed.
#[test]
fn profile_v2_captures_reified_and_indirect_fn_ptr_calls() {
    let source = b"
fn inc(x: u32) -> u32 { x.wrapping_add(1) }
fn dbl(x: u32) -> u32 { x.wrapping_mul(2) }
fn id<T>(x: T) -> T { x }

pub trait Op {
    fn step(x: u32) -> u32;
}
pub struct PlusTwo;
impl Op for PlusTwo {
    fn step(x: u32) -> u32 { x.wrapping_add(2) }
}

pub const CONST_INC: fn(u32) -> u32 = inc;

pub struct Wrapper {
    pub f: fn(u32) -> u32,
}

fn apply(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn selected(flag: bool, x: u32) -> u32 {
    let f: fn(u32) -> u32 = if flag { inc } else { dbl };
    let w = Wrapper { f };
    let a = (w.f)(x);
    let g: fn(u32) -> u32 = id::<u32>;
    let h: fn(u32) -> u32 = PlusTwo::step;
    let uf: unsafe fn(u32) -> u32 = f;
    let b = unsafe { uf(a) };
    let c = apply(g, b);
    let d = CONST_INC(c);
    h(d)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.Rvalue.reifyFnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.unsafeFnPointer"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.ConstLit.fnPtr"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.callIndirect"), "{lean}");

    // Diverging indirect call (`fn() -> !`) lowers cleanly to `Unsupported`
    // (same conservative diverging-call rule as direct diverging calls).
    let div_fix = Capture::new(b"pub fn selected(f: fn() -> !) -> ! { f() }\n");
    let div_out = div_fix.selected_command().output().unwrap();
    assert_eq!(div_out.status.code(), Some(0), "{div_out:?}");
    assert!(div_fix.lean_source().contains("Trusted.MirAst.TerminatorKind.unsupported"));

    for (name, bad_src, needle) in [
        (
            "c_unwind_abi_indirect_call",
            "pub fn selected(f: extern \"C-unwind\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "system_unwind_abi_indirect_call",
            "pub fn selected(f: extern \"system-unwind\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "c_variadic_indirect_call",
            "pub unsafe fn selected(f: unsafe extern \"C\" fn(u32, ...) -> u32, x: u32) -> u32 { unsafe { f(x) } }\n",
            "C-variadic function pointers are unsupported",
        ),
        (
            "exotic_sysv64_indirect_call",
            "pub fn selected(f: extern \"sysv64\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "exotic_win64_indirect_call",
            "pub fn selected(f: extern \"win64\" fn(u32) -> u32, x: u32) -> u32 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "reify_extern_c_fn_without_opt_in",
            "extern \"C\" fn cf(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"C\" fn(u32) -> u32 { cf as extern \"C\" fn(u32) -> u32 }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "reify_c_unwind_fn",
            "extern \"C-unwind\" fn cu(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"C-unwind\" fn(u32) -> u32 { cu }\n",
            "fn-pointer ABI",
        ),
        (
            "reify_sysv64_fn",
            "extern \"sysv64\" fn sv(x: u32) -> u32 { x }\n\
             pub fn selected() -> extern \"sysv64\" fn(u32) -> u32 { sv }\n",
            "fn-pointer ABI",
        ),
        (
            "unsafe_coercion_c_unwind",
            "pub fn selected(f: extern \"C-unwind\" fn(u32) -> u32) -> unsafe extern \"C-unwind\" fn(u32) -> u32 { f }\n",
            "unsupported UnsafeFnPointer coercion",
        ),
        (
            "reify_foreign_fn",
            "unsafe extern \"C\" { fn c_ext(x: u32) -> u32; }\n\
             pub fn selected() -> unsafe extern \"C\" fn(u32) -> u32 { c_ext }\n",
            "reifying foreign function",
        ),
        (
            "reify_track_caller_fn",
            "#[track_caller] fn tc(x: u32) -> u32 { x }\n\
             pub fn selected() -> fn(u32) -> u32 { tc }\n",
            "#[track_caller]",
        ),
        (
            "reify_external_core_fn",
            "pub fn selected() -> fn(u32) { core::mem::drop::<u32> }\n",
            "reifying external function",
        ),
        (
            "closure_fn_pointer_coercion",
            "pub fn selected() -> fn(u32) -> u32 { let c = |x: u32| x; c as fn(u32) -> u32 }\n",
            "closure value escapes",
        ),
        (
            "const_fn_ptr_external",
            "pub const EXT: fn(u32) = core::mem::drop::<u32>;\n\
             pub fn selected() -> fn(u32) { EXT }\n",
            "unsupported",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// Wave-3B Lane `T2-22a`: non-variadic non-unwinding `extern "C"` and Linux
/// `extern "system"` FFI call boundaries across direct intra-crate calls,
/// function-pointer reification, `UnsafeFnPointer` widening, pure `const`
/// function pointers, indirect `CallIndirect` terminators (with pinned
/// `AbiKind`), and `--assume-stub` foreign declarations, while keeping
/// `C-unwind` / `system-unwind`, `c_variadic`, exotic ABIs, and non-Rust
/// `unsafe trait` / `unsafe impl` fail-closed.
#[test]
fn profile_v2_captures_ffi_c_and_system_direct_and_indirect_calls() {
    // 1. Calling an `extern "C"` or `extern "system"` fn-pointer parameter from
    //    a Rust-ABI function succeeds even WITHOUT `--allow-foreign-exports`
    //    (the body itself is Rust ABI; no `ffi_exports.json` is emitted) and
    //    pins the call-site `AbiKind` on `TerminatorKind.callIndirect`.
    let param_only = Capture::new(
        b"pub fn selected(\n\
              fc: extern \"C\" fn(u32) -> u32,\n\
              fs: extern \"system\" fn(u32) -> u32,\n\
              x: u32,\n\
          ) -> u32 {\n\
              let ufc: unsafe extern \"C\" fn(u32) -> u32 = fc;\n\
              let ufs: unsafe extern \"system\" fn(u32) -> u32 = fs;\n\
              unsafe { ufs(ufc(x)) }\n\
          }\n",
    );
    let param_out = param_only.selected_command().output().unwrap();
    assert_eq!(param_out.status.code(), Some(0), "{param_out:?}");
    let param_lean = param_only.lean_source();
    assert!(
        param_lean.contains("Trusted.MirAst.TerminatorKind.callIndirect\n"),
        "{param_lean}"
    );
    assert!(param_lean.contains("(Trusted.MirAst.CallAbi.c false)"), "{param_lean}");
    assert!(param_lean.contains("(Trusted.MirAst.CallAbi.system false)"), "{param_lean}");
    assert!(param_lean.contains("Trusted.MirAst.CastKind.unsafeFnPointer"), "{param_lean}");
    assert!(!param_only.output.join("ffi_exports.json").exists());

    // 2. With `--allow-foreign-exports`, monomorphic crate-local `extern "C"`
    //    and `extern "system"` definitions capture in whole-crate scope across
    //    direct calls, safe trait methods, struct/ref params, reification,
    //    `UnsafeFnPointer` widening, pure `const` fn pointers, and indirect
    //    calls; generic `extern "C"` callees capture via monomorphization in
    //    selected scope.
    let full_src = b"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

extern \"C\" fn c_inc(x: u32) -> u32 { x.wrapping_add(1) }
extern \"system\" fn sys_dbl(x: u32) -> u32 { x.wrapping_mul(2) }
unsafe extern \"C\" fn c_add_pair(p: Pair, r: &u32, out: &mut u32) -> u32 {
    *out = p.a.wrapping_add(p.b);
    out.wrapping_add(*r)
}

pub trait ForeignOp {
    extern \"C\" fn apply(x: u32) -> u32;
}
pub struct PlusFive;
impl ForeignOp for PlusFive {
    extern \"C\" fn apply(x: u32) -> u32 { x.wrapping_add(5) }
}

pub const CONST_C: extern \"C\" fn(u32) -> u32 = c_inc;
pub const CONST_SYS: extern \"system\" fn(u32) -> u32 = sys_dbl;

pub fn selected(flag: bool, x: u32) -> u32 {
    let direct = c_inc(sys_dbl(x));
    let mut slot = 0u32;
    let p_sum = unsafe { c_add_pair(Pair { a: direct, b: 3 }, &x, &mut slot) };
    let tr_v = PlusFive::apply(p_sum);
    let fc: extern \"C\" fn(u32) -> u32 = if flag { c_inc } else { PlusFive::apply };
    let fs: extern \"system\" fn(u32) -> u32 = sys_dbl;
    let ufc: unsafe extern \"C\" fn(u32) -> u32 = fc;
    let ufs: unsafe extern \"system\" fn(u32) -> u32 = fs;
    let a = unsafe { ufc(tr_v) };
    let b = unsafe { ufs(a) };
    CONST_SYS(CONST_C(b))
}
";
    let full = Capture::new(full_src);
    let mut cmd = full.command();
    cmd.arg("--scope=crate").arg("--allow-foreign-exports");
    let full_out = cmd.output().unwrap();
    assert_eq!(full_out.status.code(), Some(0), "{full_out:?}");
    let full_status = status(&full_out);
    assert_eq!(full_status["status"], "captured", "{full_status}");
    let full_lean = full.lean_source();
    assert!(full_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{full_lean}");
    assert!(full_lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.Rvalue.reifyFnPtr"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.ConstLit.fnPtr"), "{full_lean}");
    assert!(full_lean.contains("Trusted.MirAst.TerminatorKind.callIndirect"), "{full_lean}");
    assert!(full.output.join("ffi_exports.json").exists());

    // 2b. Generic `extern "C"` callee monomorphized under selected scope.
    let gen_src = b"
extern \"C\" fn c_id<T>(x: T) -> T { x }
pub fn selected(x: u32) -> u32 { c_id::<u32>(x) }
";
    let gen_fix = Capture::new(gen_src);
    let mut gen_cmd = gen_fix.selected_command();
    gen_cmd.arg("--allow-foreign-exports");
    let gen_out = gen_cmd.output().unwrap();
    assert_eq!(gen_out.status.code(), Some(0), "{gen_out:?}");
    let gen_lean = gen_fix.lean_source();
    assert!(gen_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{gen_lean}");

    // 3. External `--assume-stub` `extern "C"` and `extern "system"` foreign
    //    declarations remain admitted alongside Rust callers.
    let stub_src = b"
unsafe extern \"C\" {
    pub fn ext_c(x: u32) -> u32;
}
unsafe extern \"system\" {
    pub fn ext_sys(x: u32) -> u32;
}
pub fn selected(x: u32) -> u32 {
    unsafe { ext_sys(ext_c(x)) }
}
";
    let stub_fix = Capture::new(stub_src);
    let mut stub_cmd = stub_fix.command();
    stub_cmd
        .arg("--scope=crate")
        .arg("--assume-stub=ext_c")
        .arg("--assume-stub=ext_sys");
    let stub_out = stub_cmd.output().unwrap();
    assert_eq!(stub_out.status.code(), Some(0), "{stub_out:?}");
    let stub_lean = stub_fix.lean_source();
    assert!(stub_lean.contains("isExternal := true"), "{stub_lean}");
    assert!(stub_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{stub_lean}");
    assert!(stub_lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{stub_lean}");

    // 4. Even WITH `--allow-foreign-exports`, `C-unwind`, `system-unwind`,
    //    `c_variadic`, exotic ABIs, and non-Rust `unsafe trait` / `unsafe impl`
    //    remain strictly fail-closed.
    for (name, bad_src, needle) in [
        (
            "c_unwind_direct_with_opt_in",
            "pub extern \"C-unwind\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "system_unwind_direct_with_opt_in",
            "pub extern \"system-unwind\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "exotic_sysv64_direct_with_opt_in",
            "pub extern \"sysv64\" fn bad(x: u32) -> u32 { x }\n",
            "only non-variadic Rust and non-unwinding",
        ),
        (
            "c_unwind_const_fnptr_with_opt_in",
            "pub const BAD: extern \"C-unwind\" fn(u32) -> u32 = { extern \"C-unwind\" fn f(x: u32) -> u32 { x } f };\n\
             pub fn ok() -> u32 { 0 }\n",
            "unsupported",
        ),
        (
            "unsafe_trait_extern_c_with_opt_in",
            "pub unsafe trait BadFfiTrait { extern \"C\" fn f(x: u32) -> u32; }\n\
             pub fn ok() -> u32 { 0 }\n",
            "unsafe trait",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let mut bad_cmd = bad.command();
        bad_cmd.arg("--scope=crate").arg("--allow-foreign-exports");
        let bad_out = bad_cmd.output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().to_lowercase().contains(&needle.to_lowercase()),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn cell_ref_and_ref_mut_map_split_capture_and_fail_closed() {
    // Verbatim `zerocopy` `SplitByteSlice` pattern on `core::cell::Ref` and
    // `core::cell::RefMut`, plus `Ref<'_, str>`, `Fn` move-closure adapter, and
    // crate-local `FnDef` callback — all under `--experimental-tree-borrows`
    // and `--panic=abort`.
    let src = br#"
use core::cell::{Ref, RefMut};

pub unsafe trait SplitByteSlice: Sized {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
}

unsafe impl SplitByteSlice for &[u8] {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        let ptr = self.as_ptr();
        let len = self.len();
        unsafe {
            (
                core::slice::from_raw_parts(ptr, mid),
                core::slice::from_raw_parts(ptr.add(mid), len - mid),
            )
        }
    }
}

unsafe impl SplitByteSlice for &mut [u8] {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        let ptr = self.as_mut_ptr();
        let len = self.len();
        unsafe {
            (
                core::slice::from_raw_parts_mut(ptr, mid),
                core::slice::from_raw_parts_mut(ptr.add(mid), len - mid),
            )
        }
    }
}

unsafe impl SplitByteSlice for Ref<'_, [u8]> {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        Ref::map_split(self, |slice| unsafe { SplitByteSlice::split_at_unchecked(slice, mid) })
    }
}

unsafe impl SplitByteSlice for RefMut<'_, [u8]> {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        RefMut::map_split(self, |slice| unsafe { SplitByteSlice::split_at_unchecked(slice, mid) })
    }
}

pub fn split_str<'a>(r: Ref<'a, str>) -> (Ref<'a, str>, Ref<'a, str>) {
    Ref::map_split(r, |s| (s, s))
}

fn split_via_fn<'a, F: Fn(&[u8]) -> (&[u8], &[u8])>(
    r: Ref<'a, [u8]>,
    f: F,
) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, f)
}

pub fn split_fn_move_closure<'a>(r: Ref<'a, [u8]>, mid: usize) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    split_via_fn(r, move |s| s.split_at(mid))
}

fn split_at_one(s: &[u8]) -> (&[u8], &[u8]) {
    s.split_at(1)
}

pub fn split_fndef<'a>(r: Ref<'a, [u8]>) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, split_at_one)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .arg("--select=<core::cell::Ref<'_, [u8]> as SplitByteSlice>::split_at_unchecked")
        .arg("--select=<core::cell::RefMut<'_, [u8]> as SplitByteSlice>::split_at_unchecked")
        .arg("--select=split_str")
        .arg("--select=split_fn_move_closure")
        .arg("--select=split_fndef")
        .output()
        .unwrap();
    assert!(out.status.success(), "map_split capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3);
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    assert!(
        bodies.iter().any(|b| {
            b["identity"].as_str().unwrap_or("").contains("split_at_unchecked::{closure#0}")
        }),
        "expected closure body in manifest: {manifest}"
    );
    let lean = cap.lean_source();
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.cellGet"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.cellReplace"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.panicAbort"), "{lean}");

    // Fail-closed controls:
    // 1. Default Profile v2 (without --experimental-tree-borrows) refuses.
    let v2_cap = Capture::new(src);
    let v2_out = v2_cap.command().arg("--panic=abort").arg("--select=split_str").output().unwrap();
    assert_eq!(v2_out.status.code(), Some(1), "Profile v2 must refuse Ref::map_split");
    assert_eq!(status(&v2_out)["status"], "unsupported");
    v2_cap.assert_no_capture_artifacts();

    // 2. `-Cpanic=unwind` under Tree Borrows refuses.
    let unwind_cap = Capture::new(src);
    let unwind_out = unwind_cap
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=unwind")
        .arg("--select=split_str")
        .output()
        .unwrap();
    assert_eq!(unwind_out.status.code(), Some(1), "-Cpanic=unwind must refuse Ref::map_split");
    assert_eq!(status(&unwind_out)["status"], "unsupported");
    assert!(
        status(&unwind_out).to_string().contains("cleanup block")
            || status(&unwind_out).to_string().contains("-Cpanic=abort"),
        "expected unwind/cleanup refusal diagnostic: {}",
        status(&unwind_out)
    );
    unwind_cap.assert_no_capture_artifacts();

    // 3. Passing a closure to an unmodeled sysroot `Ref` combinator
    // (`Ref::map`) still fails closed as a closure escape.
    let escape_src = br#"
use core::cell::Ref;
pub fn selected<'a>(r: Ref<'a, [u8]>, mid: usize) -> Ref<'a, [u8]> {
    Ref::map(r, |s| &s[..mid])
}
"#;
    let esc_cap = Capture::new(escape_src);
    let esc_out = esc_cap
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert_eq!(esc_out.status.code(), Some(1), "Ref::map closure must fail closed");
    assert!(
        status(&esc_out).to_string().contains("closure value escapes into a call"),
        "expected closure escape diagnostic: {}",
        status(&esc_out)
    );
    esc_cap.assert_no_capture_artifacts();
}
