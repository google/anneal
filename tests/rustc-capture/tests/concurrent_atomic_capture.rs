// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture of `UnsafeCell<T>`, `Atomic<T>`, `Ordering`, atomic operations,
//! `spin_loop`, and `Result::{is_ok, is_err}` under `--concurrent`, plus
//! fail-closed confinement and mutual-exclusion checks.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

struct Capture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl Capture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn from_corpus(rel_path: &str) -> Self {
        let corpus_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../").join(rel_path);
        let source = std::fs::read_to_string(&corpus_path).expect("read corpus file");
        Self::new(&source)
    }

    fn run(&self, extra_args: &[&str]) -> Output {
        let sysroot =
            anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--panic=abort")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot)
            .arg("--source-file")
            .arg(&self.source)
            .args(extra_args)
            .output()
            .expect("run anneal-rustc-capture")
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }
}

/// Elaborate `Captured.lean` against `Trusted.MirAst` with the pinned Lean.
fn elaborate_captured_lean(captured_lean: &Path) {
    let lean_src_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../trusted/lean");
    if !lean_src_root.join("Trusted/MirAst.lean").is_file() {
        return;
    }
    let lean_bin = anneal_testkit::default_lean_path().expect("resolve pinned Lean executable");
    let stage = tempfile::tempdir().expect("create temporary Lean build directory");
    let lean_lib = stage.path().join("lib");
    std::fs::create_dir_all(lean_lib.join("Trusted/MirAst")).unwrap();
    let modules = [
        "Trusted/MirAst/Types",
        "Trusted/MirAst/Places",
        "Trusted/MirAst/Rvalues",
        "Trusted/MirAst/Statements",
        "Trusted/MirAst/Terminators",
        "Trusted/MirAst/Body",
        "Trusted/MirAst",
    ];
    let captured_dir = captured_lean.parent().unwrap().to_path_buf();
    let sources = modules
        .iter()
        .map(|rel| {
            let src = lean_src_root.join(format!("{rel}.lean"));
            (lean_src_root.clone(), src, format!("{rel}.olean"))
        })
        .chain([(captured_dir, captured_lean.to_path_buf(), "Captured.olean".to_owned())]);
    for (dir, src, olean) in sources {
        let out = Command::new(&lean_bin)
            .current_dir(dir)
            .env("LEAN_PATH", &lean_lib)
            .arg("-DwarningAsError=true")
            .arg("-o")
            .arg(lean_lib.join(olean))
            .arg(&src)
            .output()
            .expect("invoke pinned lean");
        assert!(
            out.status.success(),
            "failed compiling {}: {}\n{}",
            src.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn captures_weakmem_corpora_and_elaborates_lean() {
    let seqlock = Capture::from_corpus("tests/corpora/weakmem/seqlock.rs");
    let out = seqlock.run(&["--scope=crate", "--concurrent"]);
    assert!(
        out.status.success(),
        "seqlock capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    let manifest = seqlock.manifest();
    assert_eq!(manifest["configuration"]["concurrent"], Value::Bool(true));
    assert_eq!(manifest["program"]["mir_profile_version"], Value::from(2));
    elaborate_captured_lean(&seqlock.output.join("Captured.lean"));

    let spinlock = Capture::from_corpus("tests/corpora/weakmem/raw_spinlock.rs");
    let out = spinlock.run(&[
        "--concurrent",
        "--select=RawSpinLock::new",
        "--select=RawSpinLock::try_lock",
        "--select=RawSpinLock::lock",
        "--select=RawSpinLock::unlock",
        "--select=RawSpinLock::try_write_guarded",
        "--select=RawSpinLock::try_read_guarded",
        "--select=RawSpinLock::lock_write_unlock",
        "--select=RawSpinLock::lock_read_unlock",
    ]);
    assert!(
        out.status.success(),
        "raw_spinlock capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&spinlock.output.join("Captured.lean"));

    let arc = Capture::from_corpus("tests/corpora/weakmem/arc_count.rs");
    let out = arc.run(&[
        "--concurrent",
        "--select=ArcCountCore::new",
        "--select=ArcCountCore::clone_inc",
        "--select=ArcCountCore::read_and_drop",
    ]);
    assert!(
        out.status.success(),
        "arc_count capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&arc.output.join("Captured.lean"));
}

#[test]
fn captures_atomic_ops_wrappers_and_atomics_ptr() {
    let fixture = Capture::new(
        "use core::cell::UnsafeCell;\n\
         use core::sync::atomic::{AtomicPtr, AtomicU64, Ordering, compiler_fence};\n\
         pub struct ReadOnly<T>(T);\n\
         pub fn ro_cell(r: &ReadOnly<UnsafeCell<u64>>, v: u64) -> u64 {\n\
             unsafe { *r.0.get() = v; *r.0.get() }\n\
         }\n\
         pub fn ro_atomic(r: &ReadOnly<AtomicU64>, v: u64) -> u64 {\n\
             let _ = r.0.fetch_and(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_or(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_xor(v, Ordering::Relaxed);\n\
             let _ = r.0.fetch_max(v, Ordering::Acquire);\n\
             let _ = r.0.fetch_min(v, Ordering::Release);\n\
             compiler_fence(Ordering::AcqRel);\n\
             r.0.swap(v, Ordering::AcqRel)\n\
         }\n\
         pub fn atomic_ptr_ops(a: &AtomicPtr<u64>, p: *mut u64) -> *mut u64 {\n\
             let _ = a.swap(p, Ordering::AcqRel);\n\
             a.load(Ordering::Acquire)\n\
         }\n\
         pub fn atomic_helpers(mut a: AtomicU64, mut c: UnsafeCell<u64>) -> u64 {\n\
             let p = a.as_ptr();\n\
             let _ = p;\n\
             *a.get_mut() = 7;\n\
             *c.get_mut() = 9;\n\
             a.into_inner() + c.into_inner()\n\
         }\n",
    );
    let out = fixture.run(&[
        "--concurrent",
        "--select=ro_cell",
        "--select=ro_atomic",
        "--select=atomic_ptr_ops",
        "--select=atomic_helpers",
    ]);
    assert!(
        out.status.success(),
        "concurrent helpers capture failed: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    elaborate_captured_lean(&fixture.output.join("Captured.lean"));
}

#[test]
fn refuses_concurrent_confinement_violations_and_flag_conflicts() {
    let ptr_add = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub unsafe fn bad(c: &UnsafeCell<u64>) -> *mut u64 {\n\
             unsafe { c.get().add(1) }\n\
         }\n",
    );
    let out = ptr_add.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected PtrAdd confinement refusal");

    let int_to_ptr = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub fn bad(_c: &UnsafeCell<u64>, x: usize) -> *mut u64 {\n\
             x as *mut u64\n\
         }\n",
    );
    let out = int_to_ptr.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected IntToPtr confinement refusal");

    let widen = Capture::new(
        "use core::cell::UnsafeCell;\n\
         pub fn bad(c: &UnsafeCell<u8>) -> *mut u64 {\n\
             c.get() as *mut u64\n\
         }\n",
    );
    let out = widen.run(&["--concurrent", "--select=bad"]);
    assert!(!out.status.success(), "expected widening PtrToPtr refusal");

    let conflict = Capture::new("pub fn ok() -> u8 { 0 }\n");
    let out = conflict.run(&["--concurrent", "--experimental-tree-borrows", "--select=ok"]);
    assert!(!out.status.success(), "expected clap conflict with --experimental-tree-borrows");
}

/// `--concurrent` selection of every `Mutex` method in the futex corpora.
const FUTEX_MUTEX_ARGS: [&str; 8] = [
    "--concurrent",
    "--select=sys::sync::mutex::futex::Mutex::new",
    "--select=sys::sync::mutex::futex::Mutex::try_lock",
    "--select=sys::sync::mutex::futex::Mutex::lock",
    "--select=sys::sync::mutex::futex::Mutex::lock_contended",
    "--select=sys::sync::mutex::futex::Mutex::spin",
    "--select=sys::sync::mutex::futex::Mutex::unlock",
    "--select=sys::sync::mutex::futex::Mutex::wake",
];

#[test]
fn captures_futex_mutex_corpora_as_os_sync_and_elaborates_lean() {
    for corpus in ["futex_mutex.rs", "futex_mutant_lost_wake.rs", "futex_mutant_relaxed.rs"] {
        let fixture = Capture::from_corpus(&format!("tests/corpora/weakmem/{corpus}"));
        let out = fixture.run(&FUTEX_MUTEX_ARGS);
        assert!(
            out.status.success(),
            "{corpus} capture failed: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        let manifest = fixture.manifest();
        assert_eq!(manifest["configuration"]["concurrent"], Value::Bool(true));
        let captured = fixture.output.join("Captured.lean");
        let lean = std::fs::read_to_string(&captured).expect("read Captured.lean");
        for eff in ["futexWait", "futexWake"] {
            let needle =
                format!("Trusted.MirAst.TerminatorKind.osSync Trusted.MirAst.FutexEff.{eff}");
            assert!(lean.contains(&needle), "{corpus}: missing `{needle}`");
        }
        elaborate_captured_lean(&captured);
    }
}

#[test]
fn refuses_futex_calls_outside_concurrent_and_unauthenticated_declarations() {
    // Without `--concurrent`, the futex corpus stays refused.
    let sequential = Capture::from_corpus("tests/corpora/weakmem/futex_mutex.rs");
    let out = sequential.run(&FUTEX_MUTEX_ARGS[1..]);
    assert!(!out.status.success(), "expected sequential futex capture refusal");

    // A declaration at the authenticated path with another signature.
    let mismatched = Capture::new(
        "use core::sync::atomic::AtomicU32;\n\
         pub mod sys {\n\
             pub mod futex {\n\
                 use core::sync::atomic::AtomicU32;\n\
                 unsafe extern \"Rust\" {\n\
                     pub safe fn futex_wait(futex: &AtomicU32, expected: u64) -> bool;\n\
                 }\n\
             }\n\
         }\n\
         pub fn wait(f: &AtomicU32) -> bool {\n\
             sys::futex::futex_wait(f, 2)\n\
         }\n",
    );
    let out = mismatched.run(&["--concurrent", "--select=wait"]);
    assert!(!out.status.success(), "expected mismatched futex signature refusal");

    // The right signature at a path outside `sys::futex`.
    let unauthenticated = Capture::new(
        "use core::sync::atomic::AtomicU32;\n\
         pub mod os {\n\
             use core::sync::atomic::AtomicU32;\n\
             unsafe extern \"Rust\" {\n\
                 pub safe fn futex_wake(futex: &AtomicU32) -> bool;\n\
             }\n\
         }\n\
         pub fn wake(f: &AtomicU32) -> bool {\n\
             os::futex_wake(f)\n\
         }\n",
    );
    let out = unauthenticated.run(&["--concurrent", "--select=wake"]);
    assert!(!out.status.success(), "expected unauthenticated futex path refusal");
}
