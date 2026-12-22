// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-corpus-scan-driver` wrapper dispatch,
//! deterministic report naming, gate/generics walks, and `SpanCtx` accounting.

#![cfg(feature = "rustc-driver")]
#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};

use anneal_corpus_scan::{CrateScanReport, MacroOrigin};

const DRV: &str = env!("CARGO_BIN_EXE_anneal-corpus-scan-driver");
const LIB: &str = "--crate-type=lib";
const FFI_BLK: &str = "item_extern_ffi_and_non_rust_abi";
const CODEGEN_BLK: &str = "crate_gate_codegen_attrs";
const GENERIC_BLK: &str = "ty_param_const_generic";
const UNSAFE_IMPL_BLK: &str = "item_unsafe_trait_or_impl";
static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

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
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("anneal-drv-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let sr = Command::new(&rustc).args(["--print", "sysroot"]).output().unwrap();
        assert!(sr.status.success(), "rustc --print sysroot failed");
        let sysroot = String::from_utf8(sr.stdout).unwrap().trim().to_owned();
        Self { dir, rustc, sysroot_flag: format!("--sysroot={sysroot}") }
    }

    fn run_raw(&self, out: &str, stop: bool, args: &[&str], envs: &[(&str, &str)]) -> i32 {
        let mut cmd = Command::new(DRV);
        cmd.current_dir(&self.dir)
            .env("CARGO_MANIFEST_DIR", &self.dir)
            .env("ANNEAL_CORPUS_SCAN_OUT", out)
            .env("ANNEAL_CORPUS_SCAN_RUSTC", &self.rustc)
            .env("ANNEAL_CORPUS_SCAN_STOP", if stop { "1" } else { "0" })
            .args(args);
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        cmd.output().unwrap().status.code().unwrap_or(1)
    }

    fn scan_lib(&self, src: &str, extra_args: &[&str], envs: &[(&str, &str)]) -> CrateScanReport {
        let out = self.dir.join("report.json");
        let _ = fs::remove_file(&out);
        fs::write(self.dir.join("src/lib.rs"), src).unwrap();
        let od = self.dir.to_str().unwrap();
        let base = [
            "src/lib.rs",
            "--crate-name=sample",
            "--edition=2024",
            LIB,
            &self.sysroot_flag,
            "--out-dir",
            od,
        ];
        let args: Vec<&str> = base.into_iter().chain(extra_args.iter().copied()).collect();
        let rc = self.run_raw(out.to_str().unwrap(), true, &args, envs);
        assert_eq!(rc, 0, "driver scan failed for {src}");
        read_report(&out)
    }
}

fn read_report(path: &Path) -> CrateScanReport {
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

fn list_json_files(dir: &Path) -> BTreeSet<String> {
    fs::read_dir(dir)
        .unwrap()
        .flatten()
        .filter_map(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            name.ends_with(".json").then_some(name)
        })
        .collect()
}

#[test]
fn wrapper_dispatch_stop_zero_allowlist_and_report_hashing() {
    let h = Harness::new("wrap");
    fs::write(h.dir.join("src/lib.rs"), "pub fn add(a: u32, b: u32) -> u32 { a + b }\n").unwrap();
    let od = h.dir.to_str().unwrap();

    // `RUSTC_WRAPPER` mode (`argv[1] = <rustc>`) with `STOP=0` emits `.rlib`.
    let wrap_out = h.dir.join("wrap.json");
    let rc = h.run_raw(
        wrap_out.to_str().unwrap(),
        false,
        &[
            &h.rustc,
            "src/lib.rs",
            "--crate-name=sample",
            "--edition=2024",
            LIB,
            &h.sysroot_flag,
            "--out-dir",
            od,
        ],
        &[],
    );
    assert_eq!(rc, 0);
    assert!(h.dir.join("libsample.rlib").is_file());
    let wrap_rep = read_report(&wrap_out);
    assert_eq!(wrap_rep.rustc_exit_code, 0);
    assert!(!wrap_rep.post_write_compiler_error);

    // Multi-crate allowlist scans `sample` and skips `other` cleanly.
    let allow_env = [("ANNEAL_CORPUS_SCAN_CRATES", "a,sample,b")];
    let skipped = h.dir.join("skipped.json");
    let skip_rc = h.run_raw(
        skipped.to_str().unwrap(),
        true,
        &[
            "src/lib.rs",
            "--crate-name=other",
            "--edition=2024",
            LIB,
            &h.sysroot_flag,
            "--out-dir",
            od,
        ],
        &allow_env,
    );
    assert_eq!(skip_rc, 0);
    assert!(!skipped.exists());

    let kept = h.dir.join("kept.json");
    let keep_rc = h.run_raw(
        kept.to_str().unwrap(),
        true,
        &[
            "src/lib.rs",
            "--crate-name=sample",
            "--edition=2024",
            LIB,
            &h.sysroot_flag,
            "--out-dir",
            od,
        ],
        &allow_env,
    );
    assert_eq!(keep_rc, 0);
    assert_eq!(read_report(&kept).crate_name, "sample");

    // Directory-mode deterministic FNV-1a filenames across variants.
    let out_dir = h.dir.join("out_dir");
    let out_no_slash = out_dir.to_str().unwrap().to_owned();
    let out_slash = format!("{out_no_slash}/");
    for (out_s, extra) in [
        (out_no_slash.as_str(), &["--edition=2021"][..]),
        (out_slash.as_str(), &["--edition=2021"][..]),
        (out_no_slash.as_str(), &["--edition=2024"][..]),
        (out_no_slash.as_str(), &["--edition=2024", "-Cmetadata=a"][..]),
        (out_no_slash.as_str(), &["--edition=2024", "-Cmetadata=b"][..]),
        (out_no_slash.as_str(), &["--edition=2024", "-Cextra-filename=-x"][..]),
    ] {
        let base = ["src/lib.rs", "--crate-name=sample", LIB, &h.sysroot_flag, "--out-dir", od];
        let args: Vec<&str> = base.into_iter().chain(extra.iter().copied()).collect();
        assert_eq!(h.run_raw(out_s, true, &args, &[]), 0);
    }
    let files = list_json_files(&out_dir);
    assert_eq!(files.len(), 5, "expected 5 distinct hashed reports: {files:?}");
    assert!(
        files.iter().all(|f| f.starts_with("sample.lib-") && f.ends_with(".json")),
        "unexpected report filenames: {files:?}"
    );

    // File-mode `--test` rewrites `.json` extension to `.test.json`.
    fs::write(h.dir.join("src/test_lib.rs"), "#[test] fn unit_ok() {}\n").unwrap();
    let file_out = h.dir.join("r.json");
    let test_rc = h.run_raw(
        file_out.to_str().unwrap(),
        true,
        &[
            "src/test_lib.rs",
            "--crate-name=sample",
            "--edition=2024",
            "--test",
            &h.sysroot_flag,
            "--out-dir",
            od,
        ],
        &[],
    );
    assert_eq!(test_rc, 0);
    assert!(!file_out.exists());
    let test_rep = read_report(&h.dir.join("r.test.json"));
    assert_eq!(test_rep.crate_name, "sample");
}

#[test]
fn crate_fn_gates_generics_parent_walk_and_unsafe_impls() {
    let h = Harness::new("gates");
    // `#[inline(always)]` and lifetime-only params stay clear of those gates.
    let clean = h.scan_lib(
        "#[inline(always)] pub fn inl(x: u32) -> u32 { x }\n\
         pub fn lt_only<'a>(x: &'a u8) -> &'a u8 { x }\n",
        &[],
        &[],
    );
    assert!(clean.crate_level_blockers.is_empty());
    let f_inl = clean.functions.iter().find(|f| f.def_path.ends_with("inl")).unwrap();
    let f_lt = clean.functions.iter().find(|f| f.def_path.ends_with("lt_only")).unwrap();
    assert!(!f_inl.direct_blockers.iter().any(|b| b == CODEGEN_BLK));
    assert!(!f_lt.is_generic && !f_lt.direct_blockers.iter().any(|b| b == GENERIC_BLK));

    // `#[unsafe(no_mangle)]` hits `FFI_BLK` without `CODEGEN_BLK`.
    let ffi = h.scan_lib("#[unsafe(no_mangle)] pub fn nm() -> u32 { 1 }\n", &[], &[]);
    let f_nm = ffi.functions.iter().find(|f| f.def_path.ends_with("nm")).unwrap();
    assert!(f_nm.direct_blockers.iter().any(|b| b == FFI_BLK));
    assert!(!f_nm.direct_blockers.iter().any(|b| b == CODEGEN_BLK));

    // `#![no_builtins]` and `#[target_feature]` hit `CODEGEN_BLK`.
    let nb = h.scan_lib("#![no_builtins]\npub fn bare() -> u32 { 1 }\n", &[], &[]);
    let f_bare = nb.functions.iter().find(|f| f.def_path.ends_with("bare")).unwrap();
    assert!(f_bare.direct_blockers.iter().any(|b| b == CODEGEN_BLK));
    if cfg!(target_arch = "x86_64") {
        let tf = h.scan_lib(
            "#[target_feature(enable = \"sse2\")] pub unsafe fn simd_fn() {}\n",
            &[],
            &[],
        );
        let f_tf = tf.functions.iter().find(|f| f.def_path.ends_with("simd_fn")).unwrap();
        assert!(f_tf.direct_blockers.iter().any(|b| b == CODEGEN_BLK));
    }

    // `impl<T> Gen<T>` and `where T: Copy` inherit `GENERIC_BLK`.
    let gens = h.scan_lib(
        "pub struct Gen<T>(pub T);\n\
         impl<T> Gen<T> { pub fn method(&self) -> &T { &self.0 } }\n\
         pub fn with_where<T>(x: T) -> T where T: Copy { x }\n",
        &[],
        &[],
    );
    let f_m = gens.functions.iter().find(|f| f.def_path.ends_with("method")).unwrap();
    let f_w = gens.functions.iter().find(|f| f.def_path.ends_with("with_where")).unwrap();
    assert!(f_m.is_generic && f_m.direct_blockers.iter().any(|b| b == GENERIC_BLK));
    assert!(f_w.is_generic && f_w.direct_blockers.iter().any(|b| b == GENERIC_BLK));

    // Builtin `#[derive(Clone, Copy)]` avoids `item_unsafe_trait_or_impl`,
    // whereas manual `unsafe impl Send` increments the decl counter.
    let drv = h.scan_lib("#[derive(Clone, Copy)] pub struct S(pub u8);\n", &[], &[]);
    assert_eq!(drv.unsafe_trait_or_impl_decls, 0);
    assert!(!drv.crate_level_blockers.iter().any(|b| b == UNSAFE_IMPL_BLK));

    let man = h.scan_lib("pub struct S(pub u8);\nunsafe impl Send for S {}\n", &[], &[]);
    assert_eq!(man.unsafe_trait_or_impl_decls, 1);
    assert!(man.crate_level_blockers.iter().any(|b| b == UNSAFE_IMPL_BLK));
}

#[test]
fn span_ctx_multiline_macro_origins_and_out_dir_loc() {
    let h = Harness::new("spans");
    let od = h.dir.to_str().unwrap();

    // Build proc-macro crate to exercise `MacroOrigin::ExternalMacro`.
    let pm_src = r#"extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro]
pub fn emit_fn(_: TokenStream) -> TokenStream {
    "pub fn ext_gen() -> u32 { 7 }".parse().unwrap()
}"#;
    fs::write(h.dir.join("src/pm.rs"), pm_src).unwrap();
    let pm_status = Command::new(&h.rustc)
        .current_dir(&h.dir)
        .args([
            "src/pm.rs",
            "--crate-name=pm_ext",
            "--crate-type=proc-macro",
            "--edition=2024",
            &h.sysroot_flag,
            "--out-dir",
            od,
        ])
        .status()
        .unwrap();
    assert!(pm_status.success());

    // Stage an `OUT_DIR` generated source file with macro-expanded items.
    let gen_dir = h.dir.join("gen_out");
    fs::create_dir_all(&gen_dir).unwrap();
    fs::write(
        gen_dir.join("generated.rs"),
        "macro_rules! gen_item {\n\
         \t() => {\n\
         \t\tpub fn out_dir_fn() -> u32 {\n\
         \t\t\tlet x = 40;\n\
         \t\t\tx + 2\n\
         \t\t}\n\
         \t};\n\
         }\n\
         gen_item!();\n",
    )
    .unwrap();

    let inc_path = gen_dir.join("generated.rs");
    let src = format!(
        "\
macro_rules! make_local {{
    ($name:ident) => {{
        pub fn $name() -> u32 {{ 1 }}
    }};
}}
extern crate pm_ext;
make_local!(local_gen);
pm_ext::emit_fn!();
include!({inc_path:?});
pub fn multi_line(a: u32) -> u32 {{
    let b = a + 1;
    let c = b + 2;
    c
}}
"
    );
    let rep = h.scan_lib(&src, &["-L", od], &[("OUT_DIR", gen_dir.to_str().unwrap())]);

    let f_multi = rep.functions.iter().find(|f| f.def_path.ends_with("multi_line")).unwrap();
    assert_eq!(f_multi.macro_origin, MacroOrigin::DirectSource);
    for line in 10..=14 {
        assert!(
            f_multi.unique_source_lines.contains(&("src/lib.rs".to_owned(), line)),
            "missing line {line} in {:?}",
            f_multi.unique_source_lines
        );
    }

    let f_loc = rep.functions.iter().find(|f| f.def_path.ends_with("local_gen")).unwrap();
    let f_ext = rep.functions.iter().find(|f| f.def_path.ends_with("ext_gen")).unwrap();
    assert_eq!(f_loc.macro_origin, MacroOrigin::LocalMacro);
    assert_eq!(f_ext.macro_origin, MacroOrigin::ExternalMacro);

    let f_od = rep.functions.iter().find(|f| f.def_path.ends_with("out_dir_fn")).unwrap();
    assert!(f_od.unique_source_lines.is_empty(), "OUT_DIR lines leaked into source lines");
    assert!(rep.out_dir_generated_loc >= 3);
    assert!(rep.scanned_loc > 0 && rep.scanned_loc <= 14);
}
