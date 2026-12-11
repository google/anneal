// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-corpus-scan-driver` type/layout admission,
//! allocator checks, Box-deref/pointer-metadata exemptions, and enum gates.

#![cfg(feature = "rustc-driver")]
#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_corpus_scan::CrateScanReport;

const DRV: &str = env!("CARGO_BIN_EXE_anneal-corpus-scan-driver");
const UNIMPL: &str = "mir_body_walk_unimplemented";
const B_MIXED: &str = "ty_nested_refs_ptrs_mixed_body";
const B_STRUCT: &str = "ty_struct_packed_simd_unsafecell_ref_fields_drop";
const B_ENUM: &str = "ty_enum_with_payload_or_uninhabited_or_overaligned";
const B_STR: &str = "ty_mut_str_bare_str_nonusize_range";
const B_FNPTR: &str = "ty_closure_or_fnptr";
const B_FLOAT: &str = "ty_floats";
const B_FOREIGN: &str = "ty_foreign_extern_type";
const B_GENERIC: &str = "ty_param_const_generic";

static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScanCtx {
    root: PathBuf,
    rustc: String,
    sysroot_flag: String,
}

impl Drop for ScanCtx {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

impl ScanCtx {
    fn new(tag: &str) -> Self {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let raw = env::temp_dir().join(format!("anneal-cls-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&raw);
        fs::create_dir_all(raw.join("src")).unwrap();
        let root = fs::canonicalize(&raw).unwrap_or(raw);
        let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let out = Command::new(&rustc).args(["--print", "sysroot"]).output().unwrap();
        assert!(out.status.success(), "rustc --print sysroot failed: {out:?}");
        let sysroot = String::from_utf8(out.stdout).unwrap();
        Self { root, rustc, sysroot_flag: format!("--sysroot={}", sysroot.trim()) }
    }

    fn scan_lib(&self, name: &str, src: &str) -> CrateScanReport {
        let src_path = self.root.join("src/lib.rs");
        let out_path = self.root.join(format!("{name}.json"));
        let _ = fs::remove_file(&out_path);
        fs::write(&src_path, src).unwrap();
        let od = self.root.to_str().unwrap();
        let status = Command::new(DRV)
            .current_dir(&self.root)
            .env("CARGO_MANIFEST_DIR", &self.root)
            .env("ANNEAL_CORPUS_SCAN_OUT", &out_path)
            .env("ANNEAL_CORPUS_SCAN_RUSTC", &self.rustc)
            .env("ANNEAL_CORPUS_SCAN_STOP", "1")
            .args([
                "src/lib.rs",
                "--crate-name",
                name,
                "--crate-type=lib",
                "--edition=2024",
                &self.sysroot_flag,
                "--out-dir",
                od,
            ])
            .output()
            .unwrap();
        assert!(status.status.success(), "driver failed for {name}: {status:?}");
        serde_json::from_str(&fs::read_to_string(&out_path).unwrap()).unwrap()
    }
}

fn blockers_of<'a>(rep: &'a CrateScanReport, fn_name: &str) -> &'a [String] {
    &rep.functions
        .iter()
        .find(|f| f.def_path == fn_name || f.def_path.ends_with(&format!("::{fn_name}")))
        .unwrap_or_else(|| panic!("missing fn {fn_name}"))
        .direct_blockers
}

fn assert_admitted(rep: &CrateScanReport, names: &[&str]) {
    for &n in names {
        let bs = blockers_of(rep, n);
        assert_eq!(bs, &[UNIMPL.to_string()], "{n} unexpected blockers: {bs:?}");
    }
}

fn assert_blocked(rep: &CrateScanReport, expected_blocker: &str, names: &[&str]) {
    for &n in names {
        let bs = blockers_of(rep, n);
        assert!(bs.iter().any(|b| b == expected_blocker), "{n} missing {expected_blocker}: {bs:?}");
    }
}

fn assert_not_blocked(rep: &CrateScanReport, forbidden_blocker: &str, names: &[&str]) {
    for &n in names {
        let bs = blockers_of(rep, n);
        assert!(
            !bs.iter().any(|b| b == forbidden_blocker),
            "{n} unexpectedly had {forbidden_blocker}: {bs:?}"
        );
    }
}

#[test]
fn classify_box_slices_deref_patterns_and_fake_meta_edges() {
    let ctx = ScanCtx::new("box_pat");
    let src = r#"
use core::cmp::Ordering;
use core::ops::{Range, RangeFrom, RangeTo, RangeToInclusive};

pub struct Holder(pub Box<u32>);

pub fn ok_box_byte_slice(b: Box<[u8]>) -> usize { b.len() }
pub fn ok_holder_box_deref(h: Holder) -> u32 { let r = &*h.0; *r }
pub fn ok_ref_box_deref(b: &Box<u32>) -> u32 { let r = &**b; *r }
pub fn ok_slice_pat_opt_u8(s: &mut [Option<u8>]) -> bool { matches!(s, []) }
pub fn ok_slice_pat_ordering(s: &mut [Ordering]) -> bool { matches!(s, []) }

pub fn bad_box_float_slice(b: Box<[f64]>) -> usize { b.len() }
pub fn bad_box_ref_slice<'a>(b: Box<[&'a u8]>) -> usize { b.len() }
pub fn bad_box_tuple(b: Box<(u8, u8)>) -> u8 { b.0 }
pub fn bad_box_str(b: Box<str>) -> usize { b.len() }
pub fn bad_box_mut_deref(mut b: Box<u32>, s: &u8) -> u32 {
    let r = &mut *b;
    *r = 9;
    *r + u32::from(*s)
}
pub fn bad_raw_const_box(b: Box<u32>, s: &u8) -> (*const u32, u8) {
    let p = &raw const *b;
    (p, *s)
}
pub fn bad_slice_pat_opt_ord(s: &mut [Option<Ordering>]) -> bool { matches!(s, []) }
pub fn bad_slice_pat_range(s: &mut [Range<usize>]) -> bool { matches!(s, []) }
pub fn bad_slice_pat_arr(s: &mut [[u8; 2]]) -> bool { matches!(s, []) }

pub fn ok_opt_unit(x: Option<()>) -> bool { x.is_some() }
pub fn ok_opt_raw(x: Option<*const u8>) -> bool { matches!(x, Some(_)) }
pub fn ok_ref_opt_unit(x: &Option<()>) -> bool { x.is_some() }
pub fn ok_range_to_from(a: RangeTo<usize>, b: RangeFrom<usize>) -> (usize, usize) {
    (a.end, b.start)
}

pub fn bad_ref_opt_ref<'a>(x: &Option<&'a u8>) -> bool { x.is_some() }
pub fn bad_ref_opt_raw(x: &Option<*const u8>) -> bool { x.is_some() }
pub fn bad_box_opt_ref<'a>(x: Box<Option<&'a u8>>) -> bool { x.is_some() }
pub fn bad_opt_ordering(x: Option<Ordering>) -> bool { x.is_some() }
pub fn bad_vec_opt_u8(v: Vec<Option<u8>>) -> usize { v.len() }
pub fn bad_ref_range(r: &Range<usize>) -> usize { r.start }
pub fn bad_box_range(r: Box<Range<usize>>) -> usize { r.end }
pub fn bad_range_to_inc(r: RangeToInclusive<usize>) -> usize { r.end }
pub fn bad_range_to_u32(r: RangeTo<u32>) -> u32 { r.end }
pub fn bad_range_from_u32(r: RangeFrom<u32>) -> u32 { r.start }
"#;
    let rep = ctx.scan_lib("box_pat", src);
    assert!(!rep.post_write_compiler_error);
    assert!(rep.unit_level_blockers.is_empty(), "{:?}", rep.unit_level_blockers);

    assert_admitted(
        &rep,
        &[
            "ok_box_byte_slice",
            "ok_holder_box_deref",
            "ok_ref_box_deref",
            "ok_slice_pat_opt_u8",
            "ok_slice_pat_ordering",
            "ok_opt_unit",
            "ok_opt_raw",
            "ok_ref_opt_unit",
            "ok_range_to_from",
        ],
    );

    assert_blocked(&rep, B_FLOAT, &["bad_box_float_slice"]);
    assert_blocked(
        &rep,
        B_MIXED,
        &[
            "bad_box_ref_slice",
            "bad_box_mut_deref",
            "bad_raw_const_box",
            "bad_slice_pat_range",
            "bad_slice_pat_arr",
            "bad_ref_range",
        ],
    );
    assert_blocked(&rep, B_STRUCT, &["bad_box_tuple", "bad_box_range"]);
    assert_blocked(
        &rep,
        B_STR,
        &["bad_box_str", "bad_range_to_inc", "bad_range_to_u32", "bad_range_from_u32"],
    );
    assert_blocked(
        &rep,
        B_ENUM,
        &[
            "bad_slice_pat_opt_ord",
            "bad_ref_opt_ref",
            "bad_ref_opt_raw",
            "bad_box_opt_ref",
            "bad_opt_ordering",
            "bad_vec_opt_u8",
        ],
    );
}

#[test]
fn classify_enum_layouts_transparent_fnptr_and_generics() {
    let ctx = ScanCtx::new("enum_fn");
    let src = r#"
pub enum Single { Only }
#[repr(align(8))]
pub enum AlignSingle { Only }
#[repr(C, align(8))]
pub enum AlignEnum { A = 0, B = 1 }
#[repr(transparent)]
pub struct WrapU32(pub u32);
pub struct GenStruct<T>(pub T);

pub fn ok_single_enum(s: Single) -> u8 { match s { Single::Only => 1 } }
pub fn ok_transparent(w: WrapU32) -> u32 { w.0 }
pub fn bad_align_single(s: AlignSingle) -> u8 { match s { AlignSingle::Only => 2 } }
pub fn bad_align_enum(e: AlignEnum) -> u8 { match e { AlignEnum::A => 0, AlignEnum::B => 1 } }
pub fn bad_fnptr(f: fn(u8) -> u8) -> fn(u8) -> u8 { f }
pub fn bad_concrete_generic_struct(g: GenStruct<u32>) -> u32 { g.0 }
pub fn bad_const_generic_arr<const N: usize>(a: [u8; N]) -> usize { a.len() }
"#;
    let rep = ctx.scan_lib("enum_fn", src);
    assert!(!rep.post_write_compiler_error);
    assert!(rep.unit_level_blockers.is_empty(), "{:?}", rep.unit_level_blockers);

    assert_admitted(&rep, &["ok_single_enum", "ok_transparent"]);
    assert_blocked(&rep, B_ENUM, &["bad_align_single", "bad_align_enum"]);
    assert_blocked(&rep, B_FNPTR, &["bad_fnptr"]);
    assert_not_blocked(&rep, B_GENERIC, &["bad_fnptr"]);
    assert_blocked(&rep, B_STRUCT, &["bad_concrete_generic_struct"]);
    assert_blocked(&rep, B_GENERIC, &["bad_const_generic_arr"]);
}

#[test]
fn classify_custom_allocator_and_foreign_extern_type() {
    let ctx = ScanCtx::new("alloc_ext");
    let src = r#"
#![feature(allocator_api, box_as_ptr, extern_types)]

use core::alloc::{AllocError, Allocator, Layout};
use core::ptr::NonNull;
use std::alloc::Global;

#[derive(Clone, Copy)]
pub struct CustomAlloc;

unsafe impl Allocator for CustomAlloc {
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Err(AllocError)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

unsafe extern "C" {
    pub type ForeignTy;
}

pub fn ok_box_global(b: Box<u8, Global>) -> u8 { *b }
pub fn ok_vec_global(v: Vec<u8, Global>) -> usize { v.len() }
pub fn bad_box_custom(b: Box<u8, CustomAlloc>) -> u8 { *b }
pub fn bad_vec_custom(v: Vec<u8, CustomAlloc>) -> usize { v.len() }
pub fn bad_box_as_ptr(b: Box<u32>, s: &u8) -> (*const u32, u8) { (Box::as_ptr(&b), *s) }
pub fn bad_foreign_ptr(p: *const ForeignTy) -> *const ForeignTy { p }
"#;
    let rep = ctx.scan_lib("alloc_ext", src);
    assert!(!rep.post_write_compiler_error);
    assert_admitted(&rep, &["ok_box_global", "ok_vec_global"]);
    assert_blocked(&rep, B_STRUCT, &["bad_box_custom", "bad_vec_custom"]);
    assert_blocked(&rep, B_MIXED, &["bad_box_as_ptr"]);
    assert_blocked(&rep, B_FOREIGN, &["bad_foreign_ptr"]);
}
