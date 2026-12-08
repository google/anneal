// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Vec and Box operations, heap-owning aggregates, anti-spoofing, and allocator
//! restrictions.

use crate::common::*;

#[test]
fn captures_profile_v2_vec_and_box_operations_under_panic_abort() {
    let alloc_src = br#"
        use core::ops::{Deref, DerefMut};

        pub fn vec_with_cap_and_reserve(cap: usize) -> (usize, usize, Vec<u8>) {
            let mut v: Vec<u8> = Vec::with_capacity(cap);
            v.reserve(4);
            v.push(1);
            let n = v.len();
            let sl_len = DerefMut::deref_mut(&mut v).len();
            (n, sl_len, v)
        }

        pub fn vec_full_ops_to_box(ext: &[u8]) -> (usize, u8, Box<[u8]>, Box<[u8]>) {
            let mut v: Vec<u8> = Vec::new();
            v.push(10);
            v.push(20);
            v.resize(4, 7);
            v.extend_from_slice(ext);
            let x0 = v[0];
            v[1] = 42;
            let _sl: &[u8] = v.deref();
            let b: Box<[u8]> = Box::from(v);
            let c: Box<[u8]> = b.clone();
            let b_sl: &[u8] = &*b;
            let n = b_sl.len();
            let d_sl: &[u8] = Deref::deref(&c);
            let _m = d_sl.len();
            (n, x0, b, c)
        }

        pub fn box_new_and_deref(x: u64) -> (u64, Box<u64>) {
            let b: Box<u64> = Box::new(x);
            let y = *b;
            (y, b)
        }

        pub fn box_and_slice_shared_len(s: &[u8], b: &Box<[u8]>) -> (usize, usize) {
            (s.len(), b.len())
        }
    "#;
    let fixture = Capture::new(alloc_src);
    let out = fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "Profile v2 Vec/Box capture should succeed under --panic=abort:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    assert_eq!(manifest["configuration"]["panic"], "abort", "{manifest}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "MirTy.vec",
        "MirTy.box",
        "CastKind.boxAsRef",
        "CoreCallOp.vecNew",
        "CoreCallOp.vecWithCapacity",
        "CoreCallOp.vecLen",
        "CoreCallOp.vecPush",
        "CoreCallOp.vecResize",
        "CoreCallOp.vecExtendFromSlice",
        "CoreCallOp.vecIndex",
        "CoreCallOp.vecIndexMut",
        "CoreCallOp.vecDeref",
        "CoreCallOp.vecDerefMut",
        "CoreCallOp.vecReserve",
        "CoreCallOp.boxFromVec",
        "CoreCallOp.boxDeref",
        "CoreCallOp.boxClone",
        "CoreCallOp.boxNew",
    ] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
}

#[test]
fn profile_v2_refuses_nested_and_unsupported_vec_box_shapes() {
    for (name, source) in [
        ("vec-of-ref", "pub fn selected<'a>(v: Vec<&'a u8>) -> usize { v.len() }\n"),
        ("box-of-ref", "pub fn selected<'a>(b: Box<&'a u8>) -> u8 { **b }\n"),
        (
            "non-box-transmute",
            "pub unsafe fn selected(v: Vec<u8>) -> [u8; 24] {\n\
                 unsafe { core::mem::transmute::<Vec<u8>, [u8; 24]>(v) }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Rust leaves the layout of `Vec` unspecified, so raw pointers to `Vec` or
/// `Box` handles (which could reinterpret the model's handle encoding) are
/// refused, as is `Vec` indexing by anything other than `usize`.
#[test]
fn profile_v2_refuses_vec_box_handle_raw_pointers_and_non_usize_index() {
    for (name, source, needle) in [
        (
            "vec-handle-reinterpret",
            "pub fn selected(v: Vec<u8>) -> (usize, Vec<u8>) {\n\
                 let x = unsafe { *(&raw const v as *const usize) };\n\
                 (x, v)\n\
             }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "box-handle-raw-ptr",
            "pub fn selected(b: Box<u8>) -> u8 {\n\
                 let p = &raw const b;\n\
                 unsafe { **p }\n\
             }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "vec-range-index",
            "pub fn selected(v: &Vec<u8>) -> usize { v[1..].len() }\n",
            "non-`usize` index type",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Owned data: structs with `Box`/`Vec` fields, `Box<[S]>`/`Vec<S>` and `&[S]`
/// of a data struct `S`, nested `Vec<Vec<T>>`, and `Option` of a handle are
/// admitted, mirroring `Trusted.MirSemantics.isOwnedDataTyV2`. A shared
/// `*b` of a projected `Box` field (`&self.hashes`) is promoted to
/// `CastKind::BoxAsRef`.
#[test]
fn profile_v2_admits_owned_heap_field_structs_and_struct_elements() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub struct Hash(pub [u8; 32]);

        pub fn clone_boxed_hashes(hashes: &[Hash]) -> Box<[Hash]> {
            let mut copy = Vec::with_capacity(hashes.len());
            copy.extend_from_slice(hashes);
            <Box<[Hash]> as From<Vec<Hash>>>::from(copy)
        }

        pub struct Verifier {
            hashes: Box<[Hash]>,
        }

        impl Verifier {
            pub fn hash_count(&self) -> usize {
                self.hashes.len()
            }

            pub fn hashes(&self) -> &[Hash] {
                &self.hashes
            }

            pub fn dup(&self) -> Verifier {
                Verifier { hashes: clone_boxed_hashes(&self.hashes) }
            }
        }

        pub struct ReadSized {
            read_size: usize,
            bytes_per_hash: u32,
            hashes: Box<[Hash]>,
        }

        impl ReadSized {
            pub fn read_size(&self) -> usize {
                self.read_size
            }

            pub fn bytes_per_hash(&self) -> u32 {
                self.bytes_per_hash
            }

            pub fn hash_count(&self) -> usize {
                self.hashes.len()
            }
        }

        pub fn nested_len(v: &Vec<Vec<u8>>) -> usize {
            v.len()
        }

        pub fn opt_ref(o: &Option<Box<u8>>) -> &Option<Box<u8>> {
            o
        }

        pub fn opt_move_box(o: Option<Box<u8>>) -> u8 {
            if let Some(b) = o { *b } else { 0 }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "owned heap-field structs should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in ["CastKind.boxAsRef", "MirTy.struct_", "MirTy.box", "MirTy.option"] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
}

/// Owned data that contains a handle stays out of raw-pointer pointees,
/// including as an array element. A `Vec` counts as a reference, so it may
/// not share a body with raw pointers, and a constant of a struct owning a
/// heap buffer is refused. (An `Option` of such a struct is a payload enum.)
#[test]
fn profile_v2_refuses_owned_heap_data_outside_its_fragment() {
    let prelude = "pub struct Verifier { hashes: Box<[u8]> }\n\
                   impl Verifier { pub fn n(&self) -> usize { self.hashes.len() } }\n";
    for (name, body, needle) in [
        (
            "raw-ptr-to-heap-struct",
            "pub fn selected(p: *const Verifier) -> *const Verifier { p }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "raw-ptr-to-array-of-boxes",
            "pub fn selected(p: *const [Box<u8>; 2]) -> *const [Box<u8>; 2] { p }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "vec-with-raw-ptr",
            "pub fn selected(v: Vec<u8>, p: *const u8) -> Vec<u8> { let _q = p; v }\n",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "heap-struct-constant",
            "pub struct Hold { v: Vec<u8> }\n\
             const EMPTY: Hold = Hold { v: Vec::new() };\n\
             pub fn selected() -> Hold { EMPTY }\n",
            "constant of a struct owning a heap buffer",
        ),
        (
            "indirect-option-downcast-move",
            "pub fn selected(o: Option<Box<u8>>) -> Option<Box<u8>> {\n\
                 let r = &o;\n\
                 let _ = matches!(r, Some(_));\n\
                 match o {\n\
                     Some(b) => Some(b),\n\
                     None => None,\n\
                 }\n\
             }\n",
            "projected move operands",
        ),
        (
            "drop-promoted-option-downcast-move",
            "pub fn selected(mut o: Option<Vec<u8>>, flag: bool) -> usize {\n\
                 let mut out = 0;\n\
                 if flag {\n\
                     if let Some(v) = o {\n\
                         out = v.len();\n\
                     }\n\
                 }\n\
                 o = Some(Vec::new());\n\
                 if let Some(v) = o {\n\
                     out += v.len();\n\
                 }\n\
                 out\n\
             }\n",
            "projected move operands",
        ),
        (
            "drop-promoted-option-vec-zst-move",
            "pub fn selected(o: Option<Vec<()>>, flag: bool) -> usize {\n\
                 if flag { match o { Some(v) => v.len(), None => 0 } } else { 1 }\n\
             }\n",
            "projected move operands",
        ),
    ] {
        let fixture = Capture::new(format!("{prelude}{body}").as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `Vec::extend_from_slice`, `Vec::resize`, and `Box<[T]>::clone` are modeled
/// as bitwise element copies, which matches Rust only for `TrivialClone`
/// elements. An enum with a hand-written `Clone` that returns another variant
/// is refused for each operation, with or without `#[derive(Copy)]`; the same
/// enum with `#[derive(Clone, Copy)]` is admitted. (`Box<T>::clone` of such an
/// enum calls its `clone`; see
/// `profile_v2_captures_box_clone_of_local_types_as_a_clone_call`.)
#[test]
fn profile_v2_clone_based_alloc_ops_require_trivial_clone_elements() {
    let manual = "pub enum E { A, B }\n\
                  impl Clone for E { fn clone(&self) -> E { E::B } }\n";
    let derived = "#[derive(Clone, Copy)]\npub enum E { A, B }\n";
    let ops = [
        (
            "extend-from-slice",
            "pub fn selected(v: &mut Vec<E>, s: &[E]) { v.extend_from_slice(s) }\n",
        ),
        ("resize", "pub fn selected(v: &mut Vec<E>, x: E) { v.resize(3, x) }\n"),
        ("boxed-slice-clone", "pub fn selected(b: &Box<[E]>) -> Box<[E]> { b.clone() }\n"),
    ];
    // `Copy` with a hand-written `Clone` is not `TrivialClone` either.
    let copy_manual = "#[derive(Copy)]\npub enum E { A, B }\n\
                       impl Clone for E { fn clone(&self) -> E { E::B } }\n";
    for (name, body) in ops {
        for prefix in [manual, copy_manual] {
            let refused = Capture::new(format!("{prefix}{body}").as_bytes());
            let output = refused.selected_command().arg("--panic=abort").output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
            let failure = status(&output);
            assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
            assert!(
                failure.to_string().contains("which is not `TrivialClone`"),
                "{name}: {failure}"
            );
            refused.assert_no_capture_artifacts();
        }

        let admitted = Capture::new(format!("{derived}{body}").as_bytes());
        let out = admitted.selected_command().arg("--panic=abort").output().unwrap();
        assert!(
            out.status.success(),
            "{name}: derived Clone + Copy element should be admitted:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
    }
}

#[test]
fn profile_v2_promotes_box_shared_deref_and_refuses_genuine_box_raw_ptr_mix() {
    let shared_src = br#"
        use core::ops::Deref;

        pub fn slice_and_box_len(s: &[u8], b: &Box<[u8]>) -> (usize, usize, usize) {
            let bs: &[u8] = &**b;
            let bd: &[u8] = b.deref();
            (s.len(), bs.len(), bd.len())
        }

        pub fn ref_and_box_u64(r: &u64, b: &Box<u64>) -> u64 {
            *r + **b
        }
    "#;
    let ok_fixture = Capture::new(shared_src);
    let ok_out = ok_fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        ok_out.status.success(),
        "shared Box deref alongside &T should succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let ok_lean = std::fs::read_to_string(ok_fixture.output.join("Captured.lean")).unwrap();
    assert!(ok_lean.contains("CastKind.boxAsRef"), "{ok_lean}");
    assert!(!ok_lean.contains("CastKind.boxAsRawPtr"), "{ok_lean}");
    assert!(!ok_lean.contains("MirTy.rawPtr"), "{ok_lean}");

    for (name, bad_src) in [
        (
            "ref-and-box-raw-cast",
            "pub fn selected(s: &[u8], b: &Box<u64>) -> (usize, *const u64) {\n\
                 (s.len(), &**b as *const u64)\n\
             }\n",
        ),
        (
            "ref-and-box-slice-raw-addr",
            "pub fn selected(s: &[u8], b: &Box<[u8]>) -> (usize, *const [u8]) {\n\
                 (s.len(), &raw const **b)\n\
             }\n",
        ),
        // A `Box` counts as a reference, so a raw pointer derived from it mixes
        // even without any `&T` local.
        (
            "box-raw-addr",
            "pub unsafe fn selected(b: Box<u64>) -> (u64, Box<u64>) {\n\
                 let p: *const u64 = &raw const (*b);\n\
                 (unsafe { *p }, b)\n\
             }\n",
        ),
        // Undefined behavior under Stacked and Tree Borrows: the write uses a
        // pointer derived from `b` after `b` was moved, through a `*const` to
        // `*mut` cast.
        (
            "box-write-after-move",
            "pub fn selected() -> Box<u8> {\n\
                 let b = Box::new(1u8);\n\
                 let p = &raw const *b as *mut u8;\n\
                 let c = b;\n\
                 unsafe { *p = 2; }\n\
                 c\n\
             }\n",
        ),
    ] {
        let bad_fixture = Capture::new(bad_src.as_bytes());
        let bad_out = bad_fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("body mixes reference and raw-pointer locals"),
            "{name}: {failure}"
        );
        bad_fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_local_owned_box_lang_item_under_stdlib_crate() {
    // Under `--stdlib-crate=core` a crate may define its own
    // `#[lang = "owned_box"]` item. Only the sysroot `alloc::boxed::Box` is a
    // modeled `Box`, so this look-alike is an unsupported type.
    let source = b"\
        #![feature(no_core, lang_items, rustc_attrs)]\n\
        #![no_core]\n\
        #![rustc_coherence_is_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u64 {}\n\
        #[lang = \"legacy_receiver\"] pub trait LegacyReceiver: PointeeSized {}\n\
        impl<T: PointeeSized> LegacyReceiver for &T {}\n\
        pub struct NonNull<T: ?Sized>(*const T);\n\
        pub struct Unique<T: ?Sized>(NonNull<T>);\n\
        #[lang = \"owned_box\"] pub struct FakeBox<T: ?Sized>(Unique<T>);\n\
        pub fn selected(_b: &FakeBox<u64>) -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected", "--panic=abort"])
        .output()
        .unwrap();
    assert_refused(
        "local owned_box lang item",
        &fixture,
        &output,
        "generic language-item struct types are unsupported",
    );
}

#[test]
fn profile_v2_refuses_local_alloc_vec_look_alike_in_crate_named_alloc() {
    // The local crate is named `alloc` and defines its own `alloc::vec::Vec`.
    // Modeled library items must come from the real `alloc` crate, so this
    // look-alike is an unsupported type rather than a modeled `Vec`.
    let fixture = Capture::new(
        b"pub mod alloc {\n\
              pub mod vec {\n\
                  pub struct Vec<T>(pub T);\n\
                  impl<T> Vec<T> {\n\
                      pub fn new() -> Self where T: Default { Vec(T::default()) }\n\
                  }\n\
              }\n\
          }\n\
          pub fn selected() -> alloc::vec::Vec<u8> { alloc::vec::Vec::new() }\n",
    );
    let out = fixture
        .command_with("alloc", true)
        .args(["--select=selected", "--panic=abort"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("external crate shadowing"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

/// `<Box<T> as Clone>::clone` for a crate-local `T` that is not
/// `TrivialClone` allocates a box, runs `T::clone`, and writes the result into
/// the box. Capture keeps the call, with its argument, as a `call_via`
/// (`box_clone`) naming `T::clone`. A `TrivialClone` `T` stays the bitwise
/// `BoxClone`; a crate-local `#[track_caller]` `clone` is admitted when its
/// body does not observe `Location::caller()`, and refused when it does.
#[test]
fn profile_v2_captures_box_clone_of_local_types_as_a_clone_call() {
    let src = b"\
        pub enum E { A, B }\n\
        impl Clone for E { fn clone(&self) -> E { E::B } }\n\
        pub struct Desc { pub fields: Vec<u32> }\n\
        impl Clone for Desc {\n\
            fn clone(&self) -> Self {\n\
                let mut fields = Vec::new();\n\
                let mut i = 0;\n\
                while i < self.fields.len() { fields.push(self.fields[i]); i += 1; }\n\
                Self { fields }\n\
            }\n\
        }\n\
        #[derive(Clone, Copy)]\n\
        pub struct P(pub u32);\n\
        pub fn dup_e(b: &Box<E>) -> Box<E> { b.clone() }\n\
        pub fn dup_desc(b: &Box<Desc>) -> Box<Desc> { b.clone() }\n\
        pub fn dup_p(b: &Box<P>) -> Box<P> { b.clone() }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(
        out.status.success(),
        "Box::clone capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    for (caller, clone) in [
        ("rust-path-v1::dup_e", "rust-path-v1::<E as core::clone::Clone>::clone"),
        ("rust-path-v1::dup_desc", "rust-path-v1::<Desc as core::clone::Clone>::clone"),
    ] {
        let body = &bodies[index_of(caller)];
        // The return type is `Box<T>`; the call names `T`.
        let pointee = &body["local_tys"][0]["pointee"];
        let blocks = body["blocks"].as_array().unwrap();
        assert_eq!(blocks.len(), 2, "{caller}: {body}");
        let call = &blocks[0]["terminator"];
        assert_eq!(call["kind"], "call_via", "{caller}: {body}");
        assert_eq!(call["via"]["kind"], "box_clone", "{caller}: {body}");
        assert_eq!(&call["via"]["pointee"], pointee, "{caller}: {body}");
        assert_eq!(call["callee"], index_of(clone), "{caller}: {body}");
        assert_eq!(call["args"].as_array().unwrap().len(), 1, "{caller}: {body}");
        assert_eq!(call["dst"], 0, "{caller}: {body}");
    }
    let dup_p = &bodies[index_of("rust-path-v1::dup_p")];
    assert_eq!(dup_p["blocks"][0]["terminator"]["op"]["kind"], "box_clone", "{dup_p}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.CallVia.boxClone "), "{lean}");

    let tracked_ok = Capture::new(
        b"pub struct W(pub u32);\n\
          impl Clone for W { #[track_caller] fn clone(&self) -> W { W(self.0) } }\n\
          pub fn selected(b: &Box<W>) -> Box<W> { b.clone() }\n",
    );
    let tracked_out = tracked_ok.selected_command().arg("--panic=abort").output().unwrap();
    assert!(tracked_out.status.success(), "{tracked_out:?}");

    let refused = Capture::new(
        b"pub struct W(pub u32);\n\
          impl Clone for W {\n\
              #[track_caller]\n\
              fn clone(&self) -> W {\n\
                  let _ = core::panic::Location::caller();\n\
                  W(self.0)\n\
              }\n\
          }\n\
          pub fn selected(b: &Box<W>) -> Box<W> { b.clone() }\n",
    );
    let output = refused.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert!(failure.to_string().contains("Location"), "{failure}");
    refused.assert_no_capture_artifacts();
}

#[test]
fn custom_global_allocator_is_refused_across_lib_bin_and_scopes() {
    let custom_alloc_lib = br#"
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}
"#;

    let custom_alloc_bin = br#"
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}

fn main() {}
"#;

    // Both `lib` and `bin` crates under both `SelectedUnit` and `Crate` scopes
    // must fail closed when declaring `#[global_allocator]`.
    for (label, src, args) in [
        (
            "lib-selected",
            &custom_alloc_lib[..],
            vec!["--crate-type=lib", "--select=heap_roundtrip"],
        ),
        ("lib-crate", &custom_alloc_lib[..], vec!["--crate-type=lib", "--scope=crate"]),
        (
            "bin-selected",
            &custom_alloc_bin[..],
            vec!["--crate-type=bin", "--select=heap_roundtrip"],
        ),
        ("bin-crate", &custom_alloc_bin[..], vec!["--crate-type=bin", "--scope=crate"]),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("#[global_allocator]"),
            "{label}: expected #[global_allocator] refusal, got {body}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn custom_global_allocator_is_refused_across_nostd_nesting_and_macros() {
    // `#![no_std]` library without `extern crate alloc`, `#![no_std]` binary
    // with a crate-local `#[panic_handler]`, module-nested, function-statement,
    // and macro-generated `#[global_allocator]` declarations must all fail
    // closed under `SelectedUnit`.
    let nostd_lib = br#"#![no_std]
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn selected(x: u32) -> u32 { x }
"#;

    let nostd_bin = br#"#![no_std]
#![no_main]
extern crate alloc;
use alloc::boxed::Box;
use core::alloc::{GlobalAlloc, Layout};
use core::panic::PanicInfo;

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! { loop {} }

pub fn selected(x: u32) -> u32 {
    *Box::new(x)
}
"#;

    let nested_mod_fn_macro = [
        (
            "nested-mod",
            &br#"
mod hidden {
    use core::alloc::{GlobalAlloc, Layout};
    struct CustomAlloc;
    unsafe impl GlobalAlloc for CustomAlloc {
        unsafe fn alloc(&self, _layout: Layout) -> *mut u8 { core::ptr::null_mut() }
        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }
    #[global_allocator]
    static ALLOC: CustomAlloc = CustomAlloc;
}
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
        (
            "fn-item-stmt",
            &br#"
fn unused_container() {
    use core::alloc::{GlobalAlloc, Layout};
    struct CustomAlloc;
    unsafe impl GlobalAlloc for CustomAlloc {
        unsafe fn alloc(&self, _layout: Layout) -> *mut u8 { core::ptr::null_mut() }
        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }
    #[global_allocator]
    static ALLOC: CustomAlloc = CustomAlloc;
}
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
        (
            "macro-expanded",
            &br#"
macro_rules! install_alloc {
    () => {
        struct CustomAlloc;
        unsafe impl core::alloc::GlobalAlloc for CustomAlloc {
            unsafe fn alloc(&self, _layout: core::alloc::Layout) -> *mut u8 {
                core::ptr::null_mut()
            }
            unsafe fn dealloc(&self, _ptr: *mut u8, _layout: core::alloc::Layout) {}
        }
        #[global_allocator]
        static ALLOC: CustomAlloc = CustomAlloc;
    };
}
install_alloc!();
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
    ];

    let nostd_lib_fix = Capture::new(nostd_lib);
    let nostd_lib_out =
        nostd_lib_fix.command().args(["--crate-type=lib", "--select=selected"]).output().unwrap();
    assert_eq!(nostd_lib_out.status.code(), Some(1), "{nostd_lib_out:?}");
    let nostd_lib_body = status(&nostd_lib_out);
    assert_eq!(nostd_lib_body["status"], "unsupported", "{nostd_lib_body}");
    assert!(nostd_lib_body.to_string().contains("#[global_allocator]"), "{nostd_lib_body}");
    nostd_lib_fix.assert_no_capture_artifacts();

    let nostd_bin_fix = Capture::new(nostd_bin);
    let nostd_bin_out = nostd_bin_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(nostd_bin_out.status.code(), Some(1), "{nostd_bin_out:?}");
    let nostd_bin_body = status(&nostd_bin_out);
    assert_eq!(nostd_bin_body["status"], "unsupported", "{nostd_bin_body}");
    assert!(nostd_bin_body.to_string().contains("#[global_allocator]"), "{nostd_bin_body}");
    nostd_bin_fix.assert_no_capture_artifacts();

    for (label, src) in nested_mod_fn_macro {
        let fixture = Capture::new(src);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains("#[global_allocator]"), "{label}: {body}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn default_allocator_positive_controls_capture_cleanly() {
    // Positive controls: clean `std` `lib` and `bin` crates using `Box`/`Vec`
    // (without `#[global_allocator]`) and a crate with an inactive
    // `#[cfg(false)] #[global_allocator]` continue to capture cleanly.
    let clean_lib = br#"
#[cfg(false)]
#[global_allocator]
static DISABLED: () = ();

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}
"#;
    let clean_bin = br#"
pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}

fn main() {}
"#;
    for (label, src, args) in [
        (
            "clean-lib-selected",
            &clean_lib[..],
            vec!["--crate-type=lib", "--panic=abort", "--select=heap_roundtrip"],
        ),
        (
            "clean-lib-crate",
            &clean_lib[..],
            vec!["--crate-type=lib", "--panic=abort", "--scope=crate"],
        ),
        (
            "clean-bin-selected",
            &clean_bin[..],
            vec!["--crate-type=bin", "--panic=abort", "--select=heap_roundtrip"],
        ),
        (
            "clean-bin-crate",
            &clean_bin[..],
            vec!["--crate-type=bin", "--panic=abort", "--scope=crate"],
        ),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
    }

    // Also verify default `--panic=unwind` `std` binary capture succeeds
    // (`libstd` provides `#[alloc_error_handler]` `rust_oom`, which is
    // admitted when it comes from verified sysroot `std`).
    let clean_unwind_bin = Capture::new(b"pub fn id(x: u32) -> u32 { x }\nfn main() {}\n");
    let clean_unwind_out =
        clean_unwind_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert!(clean_unwind_out.status.success(), "clean-bin-unwind: {clean_unwind_out:?}");
}

#[test]
fn custom_alloc_error_handler_is_refused_even_when_feature_is_allowed() {
    let oom_lib = br#"#![no_std]
#![feature(alloc_error_handler)]
use core::alloc::Layout;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    let oom_std_lib = br#"#![feature(alloc_error_handler)]
use core::alloc::Layout;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    let oom_bin = br#"#![no_std]
#![no_main]
#![feature(alloc_error_handler)]
use core::alloc::Layout;
use core::panic::PanicInfo;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    for (label, src, args) in [
        (
            "nostd-lib-selected",
            &oom_lib[..],
            vec![
                "--crate-type=lib",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "nostd-lib-crate",
            &oom_lib[..],
            vec![
                "--crate-type=lib",
                "--scope=crate",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "std-lib-selected",
            &oom_std_lib[..],
            vec![
                "--crate-type=lib",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "nostd-bin-selected",
            &oom_bin[..],
            vec![
                "--crate-type=bin",
                "--panic=abort",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("#[alloc_error_handler]"),
            "{label}: expected #[alloc_error_handler] refusal, got {body}"
        );
        fixture.assert_no_capture_artifacts();
    }
}
