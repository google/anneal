// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-corpus-scan-driver` CTFE audit (`ctfe.rs`):
//! intrinsics, allocation provenance, `const` vs `static` roots, function
//! pointer coercions, multi-field unsizing, inline/anon consts, and type const.

#![cfg(feature = "rustc-driver")]
#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_corpus_scan::CrateScanReport;

const DRIVER: &str = env!("CARGO_BIN_EXE_anneal-corpus-scan-driver");
const CTFE_BLK: &str = "ctfe_ambient_location_and_intrinsics";
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct Harness {
    dir: PathBuf,
    rustc: String,
    sysroot_flag: String,
}

impl Drop for Harness {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

impl Harness {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("anneal-ctfe-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).expect("create harness dir");
        let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let sr = Command::new(&rustc).args(["--print", "sysroot"]).output().expect("sysroot");
        let sysroot = String::from_utf8(sr.stdout).expect("utf8 sysroot");
        Self { dir, rustc, sysroot_flag: format!("--sysroot={}", sysroot.trim()) }
    }

    fn scan_lib(&self, src: &str) -> (CrateScanReport, i32) {
        let out = self.dir.join("report.json");
        let _ = fs::remove_file(&out);
        fs::write(self.dir.join("src/lib.rs"), src).expect("write lib.rs");
        let od = self.dir.to_str().expect("utf8 path");
        let status = Command::new(DRIVER)
            .current_dir(&self.dir)
            .env("CARGO_MANIFEST_DIR", &self.dir)
            .env("ANNEAL_CORPUS_SCAN_OUT", &out)
            .env("ANNEAL_CORPUS_SCAN_RUSTC", &self.rustc)
            .env("ANNEAL_CORPUS_SCAN_STOP", "1")
            .args([
                "src/lib.rs",
                "--crate-name",
                "ctfe_edge",
                "--crate-type=lib",
                "--edition=2024",
                &self.sysroot_flag,
                "--out-dir",
                od,
            ])
            .status()
            .expect("run anneal-corpus-scan-driver");
        let raw = fs::read_to_string(&out).expect("read report.json");
        let rep: CrateScanReport = serde_json::from_str(&raw).expect("parse report.json");
        (rep, status.code().unwrap_or(1))
    }
}

fn has_ctfe(rep: &CrateScanReport) -> bool {
    rep.unit_level_blockers.iter().any(|b| b == CTFE_BLK)
}

#[test]
fn ctfe_intrinsics_and_runtime_non_ctfe_boundaries() {
    let h = Harness::new("intr");
    let pos = [
        "#![feature(const_type_name)]\npub const TN: &str = core::any::type_name::<u8>();\n",
        "pub const TID: core::any::TypeId = core::any::TypeId::of::<u8>();\n",
        "#![feature(const_type_name)]\n\
         pub const TNV: &str = core::any::type_name_of_val(&1u8);\n",
        "#![feature(core_intrinsics, const_heap)]\n\
         pub const CA: bool = unsafe { !core::intrinsics::const_allocate(4, 1).is_null() };\n",
        "#![feature(core_intrinsics)]\n\
         pub const PGC: u8 = core::intrinsics::ptr_guaranteed_cmp(\n\
             core::ptr::null::<u8>(),\n\
             core::ptr::null::<u8>(),\n\
         );\n",
        "pub fn rt_tn() -> &'static str { core::any::type_name::<u8>() }\n",
        "pub fn rt_tid() -> core::any::TypeId { core::any::TypeId::of::<u8>() }\n",
    ];
    for src in pos {
        let (rep, rc) = h.scan_lib(src);
        assert_eq!(rc, 0, "compile failed for:\n{src}");
        assert!(has_ctfe(&rep), "expected CTFE blocker for:\n{src}");
        assert_eq!(rep.transitive_admitted_loc, 0);
    }

    let neg = [
        "pub fn rt_null(p: *const u8) -> bool { p.is_null() }\n",
        "#[track_caller]\npub fn rt_tc() -> u32 { core::panic::Location::caller().line() }\n",
        "pub const fn c_add(a: u32, b: u32) -> u32 { a + b }\npub const SUM: u32 = c_add(2, 3);\n",
    ];
    for src in neg {
        let (rep, rc) = h.scan_lib(src);
        assert_eq!(rc, 0, "compile failed for:\n{src}");
        assert!(!has_ctfe(&rep), "unexpected CTFE blocker for:\n{src}");
    }
}

#[test]
fn ctfe_alloc_provenance_static_vs_const_roots() {
    let h = Harness::new("alloc");
    let pos = [
        "pub const SL: &[&dyn core::fmt::Debug] = &[&1u8];\n",
        "fn target() -> u32 { 1 }\npub struct W(pub u8, pub fn() -> u32);\n\
         pub const CW: W = W(7, target);\n",
        "static S: u8 = 5;\npub const CR: &u8 = &S;\n",
        "pub static SB: u32 = core::panic::Location::caller().line();\n",
    ];
    for src in pos {
        let (rep, rc) = h.scan_lib(src);
        assert_eq!(rc, 0, "compile failed for:\n{src}");
        assert!(has_ctfe(&rep), "expected CTFE blocker for:\n{src}");
        assert_eq!(rep.transitive_admitted_loc, 0);
    }

    // Static initializer referencing another static (`allow = true` for
    // `is_static_init`) keeps static metadata without CTFE ambient failure.
    let static_chain = "static S1: u8 = 1;\npub static S2: &u8 = &S1;\npub fn ok() -> u8 { *S2 }\n";
    let (rep, rc) = h.scan_lib(static_chain);
    assert_eq!(rc, 0);
    assert!(!has_ctfe(&rep), "static-to-static ref must not trigger CTFE blocker");
    assert!(rep.crate_level_blockers.iter().any(|b| b == "item_statics_and_static_mut"));
}

#[test]
fn ctfe_fn_ptrs_multifield_unsizing_const_forms_and_type_const() {
    let h = Harness::new("coercions");
    let pos = [
        "pub const CF: fn(u8) -> u8 = |x| x + 1;\n",
        "unsafe fn uf() {}\npub const UF: unsafe fn() = uf;\n",
        "fn f() {}\n\
         pub const TF: fn(u8) = unsafe { core::mem::transmute::<fn(), fn(u8)>(f) };\n",
        "pub const PF: *const fn() = core::ptr::null::<u8>() as *const fn();\n",
        r#"#![feature(coerce_unsized, unsize)]
use core::marker::{PhantomData, Unsize};
use core::ops::CoerceUnsized;
pub struct Pair<T: ?Sized>(pub PhantomData<u8>, pub u8, pub *const T);
impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<Pair<U>> for Pair<T> {}
pub const UP: usize = {
    let p = Pair::<u8>(PhantomData, 1, &2u8) as Pair<dyn core::fmt::Debug>;
    core::mem::size_of_val(&p)
};
"#,
        "pub fn anon() -> [u8; core::panic::Location::caller().line() as usize] { [0; _] }\n",
        "pub fn ic<T>() -> u32 { const { core::panic::Location::caller().line() } }\n",
        "#![feature(min_generic_const_args)]\npub type const TC: usize = 4;\n",
    ];
    for src in pos {
        let (rep, rc) = h.scan_lib(src);
        assert_eq!(rc, 0, "compile failed for:\n{src}");
        assert!(has_ctfe(&rep), "expected CTFE blocker for:\n{src}");
        assert_eq!(rep.transitive_admitted_loc, 0);
    }

    // Multi-field unsizing to `[u8]` (slice, not `dyn Trait`) and clean inline
    // const must not trigger `ctfe_ambient_location_and_intrinsics`.
    let neg_slice_unsize = r#"#![feature(coerce_unsized, unsize)]
use core::marker::{PhantomData, Unsize};
use core::ops::CoerceUnsized;
pub struct Pair<T: ?Sized>(pub PhantomData<u8>, pub u8, pub *const T);
impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<Pair<U>> for Pair<T> {}
pub const US: usize = {
    let p = Pair::<[u8; 2]>(PhantomData, 1, &[2, 3]) as Pair<[u8]>;
    core::mem::size_of_val(&p)
};
pub fn clean_ic() -> u32 { const { 1 + 2 } }
"#;
    let (rep, rc) = h.scan_lib(neg_slice_unsize);
    assert_eq!(rc, 0);
    assert!(!has_ctfe(&rep), "slice unsizing and clean inline const must not trigger CTFE");
}
