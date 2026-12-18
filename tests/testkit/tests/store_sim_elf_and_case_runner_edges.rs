// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge-case tests for `anneal_testkit::store_sim`, `case_runner`,
//! and `process` value types.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

use anneal_testkit::{
    case_runner::{CaseDirectory, RunDirectory, select_cases},
    process::{Invocation, ProcessOutcome, Termination},
    store_sim::{
        Elf64Spec, ElfStoreBuilder, ElfStoreCell, build_elf64_image, inspect_elf64,
        resolve_elf64_dependency_closure,
    },
    workspace::WorkspaceBuilder,
};
use serde_json::json;

fn write_elf(path: &Path, spec: &Elf64Spec) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, build_elf64_image(spec)).unwrap();
}

fn dso_spec(needed: &[&str], runpath: Option<&str>, rpath: Option<&str>) -> Elf64Spec {
    Elf64Spec {
        is_shared_object: true,
        pt_interp: None,
        dt_needed: needed.iter().map(|s| (*s).to_owned()).collect(),
        dt_runpath: runpath.map(str::to_owned),
        dt_rpath: rpath.map(str::to_owned),
    }
}

#[test]
fn elf64_build_inspect_and_dependency_closure_edges() {
    let dir = tempfile::tempdir().unwrap();
    let missing = dir.path().join("does-not-exist.elf");
    let miss_err = inspect_elf64(&missing).unwrap_err();
    assert!(miss_err.contains("read ELF"), "{miss_err}");

    let base_img = build_elf64_image(&Elf64Spec::default());
    let mut bad_cases: Vec<(&str, Vec<u8>)> = vec![("short.elf", b"\x7fELF\x02\x01".to_vec())];
    for (name, idx, val) in [("magic", 0, b'X'), ("class", 4, 1), ("endian", 5, 2)] {
        let mut buf = base_img.clone();
        buf[idx] = val;
        bad_cases.push((name, buf));
    }
    for (name, bytes) in bad_cases {
        let path = dir.path().join(name);
        fs::write(&path, &bytes).unwrap();
        let err = inspect_elf64(&path).unwrap_err();
        assert!(err.contains("not a valid ELF64-LE binary"), "{name}: {err}");
    }

    let mut small_phent = base_img.clone();
    small_phent[54..56].copy_from_slice(&55u16.to_le_bytes());
    let mut trunc_phoff = base_img.clone();
    trunc_phoff[32..40].copy_from_slice(&(base_img.len() as u64).to_le_bytes());
    for (name, bytes) in [("small_phent.elf", small_phent), ("trunc_phoff.elf", trunc_phoff)] {
        let path = dir.path().join(name);
        fs::write(&path, &bytes).unwrap();
        let err = inspect_elf64(&path).unwrap_err();
        assert!(err.contains("truncated ELF program headers"), "{name}: {err}");
    }

    let mut overflow_ph = base_img;
    overflow_ph[32..40].copy_from_slice(&u64::MAX.to_le_bytes());
    let overflow_path = dir.path().join("overflow_ph.elf");
    fs::write(&overflow_path, &overflow_ph).unwrap();
    assert_eq!(inspect_elf64(&overflow_path).unwrap_err(), "ELF program header overflow");

    // Round-trip both ET_EXEC and ET_DYN images with DT_* fields.
    let exe_spec = Elf64Spec {
        is_shared_object: false,
        pt_interp: Some("/nix/store/ld.so".into()),
        dt_needed: vec!["liba.so".into(), "libb.so".into()],
        dt_runpath: Some("$ORIGIN/lib".into()),
        dt_rpath: None,
    };
    let exe_bytes = build_elf64_image(&exe_spec);
    assert_eq!(u16::from_le_bytes(exe_bytes[16..18].try_into().unwrap()), 2);
    let exe_path = dir.path().join("app");
    fs::write(&exe_path, &exe_bytes).unwrap();
    let exe_info = inspect_elf64(&exe_path).unwrap();
    assert!(exe_info.is_executable_or_dyn);
    assert_eq!(exe_info.pt_interp.as_deref(), Some("/nix/store/ld.so"));
    assert_eq!(exe_info.dt_needed, ["liba.so", "libb.so"]);
    assert_eq!(exe_info.dt_runpath.as_deref(), Some("$ORIGIN/lib"));
    assert_eq!(exe_info.dt_rpath, None);

    let dso_path = dir.path().join("liblegacy.so");
    let dso_bytes = build_elf64_image(&dso_spec(&[], None, Some("${ORIGIN}/legacy")));
    assert_eq!(u16::from_le_bytes(dso_bytes[16..18].try_into().unwrap()), 3);
    fs::write(&dso_path, &dso_bytes).unwrap();
    let dso_info = inspect_elf64(&dso_path).unwrap();
    assert!(dso_info.is_executable_or_dyn);
    assert_eq!(dso_info.pt_interp, None);
    assert!(dso_info.dt_needed.is_empty());
    assert_eq!(dso_info.dt_runpath, None);
    assert_eq!(dso_info.dt_rpath.as_deref(), Some("${ORIGIN}/legacy"));

    // Valid transitive $ORIGIN + ${ORIGIN} DT_RUNPATH closure.
    let croot = dir.path().join("closure");
    let sub = croot.join("sub");
    let deep = sub.join("deep");
    let main_exe = croot.join("main");
    let mid_so = sub.join("libmid.so");
    let leaf_so = deep.join("libleaf.so");
    write_elf(&leaf_so, &dso_spec(&[], None, None));
    write_elf(&mid_so, &dso_spec(&["libleaf.so"], Some("${ORIGIN}/deep"), None));
    write_elf(
        &main_exe,
        &Elf64Spec {
            is_shared_object: false,
            pt_interp: Some("/nix/store/ld.so".into()),
            dt_needed: vec!["libmid.so".into()],
            dt_runpath: Some("$ORIGIN/sub:${ORIGIN}/unused".into()),
            dt_rpath: Some("$ORIGIN/ignored".into()),
        },
    );
    let closure = resolve_elf64_dependency_closure(&main_exe).unwrap();
    assert_eq!(closure, vec![mid_so.clone(), leaf_so.clone()]);

    // Removing the transitive DSO fails resolution with actionable context.
    fs::remove_file(&leaf_so).unwrap();
    let err = resolve_elf64_dependency_closure(&main_exe).unwrap_err();
    assert!(err.contains("ELF loader could not resolve libleaf.so"), "{err}");
    assert!(err.contains(&mid_so.display().to_string()), "{err}");
    assert!(err.contains(&deep.display().to_string()), "{err}");
}

#[test]
fn elf_store_builder_five_cell_layout_and_inspect_validation() {
    let mut rw_ws = WorkspaceBuilder::new("anneal-layout-rw-", Duration::from_secs(5)).unwrap();
    let rw_layout = ElfStoreBuilder::new(&mut rw_ws, false).build_five_cell_layout().unwrap();
    let mut ro_ws = WorkspaceBuilder::new("anneal-layout-ro-", Duration::from_secs(5)).unwrap();
    let layout = ElfStoreBuilder::new(&mut ro_ws, true).build_five_cell_layout().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_ne!(fs::metadata(&rw_layout.zlib_dir).unwrap().permissions().mode() & 0o200, 0);
        assert_eq!(fs::metadata(&layout.zlib_dir).unwrap().permissions().mode() & 0o222, 0);
        assert_eq!(fs::metadata(&layout.glibc_dir).unwrap().permissions().mode() & 0o222, 0);
    }

    assert_eq!(layout.loader_path, layout.glibc_dir.join("lib/ld-linux-x86-64.so.2"));
    let loader_str = layout.loader_path.to_str().unwrap();
    for path in [
        &layout.loader_path,
        &layout.gcc_lib_dir.join("lib/libgcc_s.so.1"),
        &layout.zlib_dir.join("lib/libz.so.1"),
    ] {
        let info = inspect_elf64(path).unwrap();
        assert!(info.is_executable_or_dyn, "{}", path.display());
        assert!(info.dt_needed.is_empty(), "{}", path.display());
    }

    let rustc_info = inspect_elf64(&layout.sysroot_dir.join("bin/rustc")).unwrap();
    assert_eq!(rustc_info.pt_interp.as_deref(), Some(loader_str));
    assert_eq!(rustc_info.dt_needed, ["librustc_driver-test.so"]);
    assert_eq!(rustc_info.dt_runpath.as_deref(), Some("$ORIGIN/../lib"));

    let driver_info =
        inspect_elf64(&layout.sysroot_dir.join("lib/librustc_driver-test.so")).unwrap();
    assert_eq!(driver_info.dt_needed, ["libLLVM-21.so", "libgcc_s.so.1"]);
    let expected_driver_rp = format!("$ORIGIN:{}", layout.gcc_lib_dir.join("lib").display());
    assert_eq!(driver_info.dt_runpath.as_deref(), Some(expected_driver_rp.as_str()));

    let llvm_info = inspect_elf64(&layout.sysroot_dir.join("lib/libLLVM-21.so")).unwrap();
    assert_eq!(llvm_info.dt_needed, ["libz.so.1"]);
    assert_eq!(llvm_info.dt_runpath, Some(layout.zlib_dir.join("lib").display().to_string()));

    type C = ElfStoreCell;
    let expected_cells = [
        (C::Cell1NonTransitiveRunpathFailure, "cell1-consumer", &["libmid_runpath.so"][..], true),
        (
            C::Cell2AncestorRpathSuppressedByRunpath,
            "cell2-consumer",
            &["libmid_with_runpath.so"][..],
            false,
        ),
        (C::Cell3AncestorRpathFallback, "cell3-consumer", &["libmid_runpath.so"][..], false),
        (
            C::Cell4PreloadedDtNeeded,
            "cell4-consumer",
            &["libz.so.1", "libmid_runpath.so"][..],
            true,
        ),
        (C::Cell5OriginRelativeAndDedupSymlink, "cell5-consumer", &["libz.so.1"][..], true),
    ];
    for ((cell, bin_path), (exp_cell, exp_name, needed, uses_runpath)) in
        layout.cell_consumers.iter().zip(expected_cells)
    {
        assert_eq!(*cell, exp_cell);
        assert_eq!(bin_path.file_name().and_then(OsStr::to_str), Some(exp_name));
        let info = inspect_elf64(bin_path).unwrap();
        assert!(info.is_executable_or_dyn);
        assert_eq!(info.pt_interp.as_deref(), Some(loader_str));
        assert_eq!(info.dt_needed, needed);
        assert_eq!(info.dt_runpath.is_some(), uses_runpath);
        assert_eq!(info.dt_rpath.is_some(), !uses_runpath);
    }
    let c5 = inspect_elf64(&layout.cell_consumers[4].1).unwrap();
    assert_eq!(c5.dt_runpath.as_deref(), Some("$ORIGIN/../lib"));
    let cells_root = layout.cell_consumers[0].1.parent().unwrap().parent().unwrap();
    let mid_plain = inspect_elf64(&cells_root.join("mid/libmid_runpath.so")).unwrap();
    assert_eq!(
        (mid_plain.dt_needed.as_slice(), mid_plain.dt_runpath),
        (&["libz.so.1".into()][..], None)
    );
    let mid_rp = inspect_elf64(&cells_root.join("mid/libmid_with_runpath.so")).unwrap();
    assert!(mid_rp.dt_needed == ["libz.so.1"] && mid_rp.dt_runpath.is_some());
}

#[test]
fn case_runner_selection_run_owned_write_and_finish_edges() {
    assert_eq!(select_cases(&["z", "a", "m"], None).unwrap(), ["a", "m", "z"]);
    assert_eq!(select_cases(&["z", "a"], Some("z")).unwrap(), ["z"]);
    assert!(select_cases(&[], None).unwrap_err().contains("no integration cases selected"));
    assert_eq!(
        select_cases(&["dup", "a", "dup"], None).unwrap_err(),
        "duplicate integration case name"
    );
    for bad in ["", ".", "..", "/abs", "a/b", "./a"] {
        let err = select_cases(&[bad], None).unwrap_err();
        assert!(err.contains("expected a case name consisting of one filename"), "{bad:?}: {err}");
    }
    let miss = select_cases(&["z", "a"], Some("none")).unwrap_err();
    assert!(miss.contains("no integration cases selected by Some(\"none\")"), "{miss}");
    assert!(miss.contains("a, z"), "{miss}");

    let run = RunDirectory::new("rev-owned", Duration::from_secs(2)).unwrap();
    for (cases, jobs) in [(&["a"][..], 0), (&[][..], 2)] {
        let e = run.run_cases_owned(cases, jobs, |_, _| Ok(())).unwrap_err();
        assert_eq!(e, "case list and worker count must be nonempty");
    }

    let ran = AtomicUsize::new(0);
    assert!(
        run.run_cases_owned(&["pre-ok", "bad/name"], 2, |_, _| {
            ran.fetch_add(1, Ordering::SeqCst);
            Ok(())
        })
        .is_err()
    );
    assert_eq!(ran.load(Ordering::SeqCst), 0);
    assert!(!run.path().join("cases/pre-ok").exists());

    let err = run
        .run_cases_owned(&["ok-case", "z-err", "a-panic", "m-err"], 2, |name, case| match name {
            "ok-case" => case.write("sub/done.txt", b"ok"),
            "z-err" => Err("z-boom".into()),
            "a-panic" => panic!("panic-case"),
            "m-err" => Err("m-boom".into()),
            _ => unreachable!(),
        })
        .unwrap_err();
    assert_eq!(err, "a-panic: case panicked\nm-err: m-boom\nz-err: z-boom");
    assert_eq!(fs::read(run.path().join("cases/ok-case/sub/done.txt")).unwrap(), b"ok");

    run.run_cases_owned(&["p2", "p1"], 2, |name, case: CaseDirectory<'_>| {
        case.write("name.txt", name.as_bytes())
    })
    .unwrap();
    assert_eq!(fs::read(run.path().join("cases/p1/name.txt")).unwrap(), b"p1");

    let dup_case = run.case("unique").unwrap();
    assert!(run.case("unique").err().unwrap().contains("create "));
    assert!(run.case("a\0b").is_err());
    for esc in ["", ".", "..", "/abs", "../out", "a/../b"] {
        let werr = dup_case.write(esc, b"bad").unwrap_err();
        assert!(werr.contains("expected a case-relative path"), "{esc:?}: {werr}");
    }
    #[cfg(unix)]
    {
        let target = tempfile::tempdir().unwrap();
        std::os::unix::fs::symlink(target.path(), dup_case.path().join("sym")).unwrap();
        assert!(dup_case.write("sym/pwn.txt", b"x").is_err());
        assert!(!target.path().join("pwn.txt").exists());
    }

    let diag = tempfile::tempdir().unwrap();
    let ok_run = RunDirectory::new("rev-ok", Duration::from_secs(2)).unwrap();
    let ok_path = ok_run.path().to_path_buf();
    ok_run.finish(Ok(()), Some(diag.path())).unwrap();
    assert!(!ok_path.exists());
    assert_eq!(fs::read_dir(diag.path()).unwrap().count(), 0);

    let fail_run = RunDirectory::new("rev-fail", Duration::from_secs(2)).unwrap();
    let fail_path = fail_run.path().to_path_buf();
    fs::create_dir_all(fail_path.join("installation")).unwrap();
    fs::write(fail_path.join("installation/big.bin"), b"ignored").unwrap();
    let fin_err = fail_run.finish(Err("failed-step".into()), Some(diag.path())).unwrap_err();
    let export_dir = diag.path().join(fail_path.file_name().unwrap());
    assert!(fin_err.contains("failed-step"), "{fin_err}");
    assert!(fin_err.contains(&format!("evidence retained at {}", fail_path.display())));
    assert!(fin_err.contains(&format!("evidence exported to {}", export_dir.display())));
    assert_eq!(fs::read(fail_path.join("failure.txt")).unwrap(), b"failed-step");
    assert_eq!(fs::read(export_dir.join("failure.txt")).unwrap(), b"failed-step");
    assert!(export_dir.join("run.json").exists());
    assert!(!export_dir.join("installation").exists());
    fs::remove_dir_all(&fail_path).unwrap();
}

#[test]
fn process_types_invocation_termination_and_outcome_edges() {
    let inv = Invocation::new("/usr/bin/env", &["-u", "X"]).env("A", "1").arg("true");
    assert_eq!(inv.executable, PathBuf::from("/usr/bin/env"));
    assert_eq!(inv.arguments, [OsString::from("-u"), OsString::from("X"), OsString::from("true")]);
    assert_eq!(inv.environment, BTreeMap::from([(OsString::from("A"), OsString::from("1"))]));

    let os_inv = Invocation::with_os_args("/bin/echo", [OsStr::new("hi"), OsStr::new("there")])
        .env("K", "v1")
        .env("K", "v2")
        .arg("!");
    assert_eq!(
        os_inv.arguments,
        [OsString::from("hi"), OsString::from("there"), OsString::from("!")]
    );
    assert_eq!(os_inv.environment.get(OsStr::new("K")), Some(&OsString::from("v2")));

    let launch_term = Termination::LaunchFailed("enoent".into());
    assert_eq!(launch_term.describe(), "child did not start: enoent");
    assert_eq!(launch_term.metadata(), json!({"kind": "launch_failed", "error": "enoent"}));

    #[cfg(unix)]
    {
        use std::{os::unix::process::ExitStatusExt, process::ExitStatus};

        let (ok_st, err_st, sig_st) =
            (ExitStatus::from_raw(0), ExitStatus::from_raw(7 << 8), ExitStatus::from_raw(9));
        let ex_term = Termination::Exited(err_st);
        assert_eq!(ex_term.describe(), format!("child exited: {err_st}"));
        assert_eq!(
            ex_term.metadata(),
            json!({"kind": "exited", "code": 7, "status": err_st.to_string()})
        );
        assert_eq!(
            Termination::Exited(sig_st).metadata(),
            json!({"kind": "exited", "code": null, "status": sig_st.to_string()})
        );
        let to_term = Termination::TimedOut(sig_st);
        assert_eq!(
            to_term.describe(),
            format!("process timed out; reaped process group: {sig_st}")
        );
        assert_eq!(to_term.metadata(), json!({"kind": "timed_out", "status": sig_st.to_string()}));

        let mk = |invocation, termination| ProcessOutcome {
            invocation,
            working_directory: PathBuf::from("/work"),
            log_dir: PathBuf::from("/logs"),
            termination,
            stdout: b"out".to_vec(),
            stderr: b"err".to_vec(),
        };
        let ok_outcome = mk(inv, Termination::Exited(ok_st));
        ok_outcome.expect_code(0).unwrap();
        let mismatch = ok_outcome.expect_code(2).unwrap_err();
        assert!(mismatch.contains("expected exit code 2: /usr/bin/env"), "{mismatch}");
        assert!(mismatch.contains("in /work: child exited:"), "{mismatch}");
        assert!(mismatch.contains("\nstdout: out\nstderr: err"), "{mismatch}");

        for term in [launch_term, to_term] {
            let desc = term.describe();
            let err = mk(os_inv.clone(), term).expect_code(0).unwrap_err();
            assert!(err.contains("expected exit code 0:") && err.contains(&desc), "{err}");
            assert!(err.contains("stderr: err"), "{err}");
        }
    }
}
