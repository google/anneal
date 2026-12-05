// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsStr,
    fs,
    panic::{AssertUnwindSafe, catch_unwind},
    path::PathBuf,
    sync::{Arc, Barrier, Mutex, mpsc},
};

use cargo_anneal::{
    CandidateFeature, Failure, ImportEdge, LOCKED_LEAN_RUNTIMES, LOCKED_LEAN_X86_64_LINUX_SHA256,
    ParallelDagPlan, TrustTier, default_compile_workers, default_lean_search_bases_from_env,
    parse_trusted_tier_directive, read_regular_file_deref, read_regular_file_strict, regular,
    run_parallel_dag, sha256_bytes, sha256_file, sha256_file_deref, stage_regular_file,
    verify_sysroot_foundation_dir, verify_sysroot_runtime_libs_for_sha,
};

fn edge(module: &str) -> ImportEdge {
    ImportEdge { module: module.to_owned(), import_all: false, is_exported: true, is_meta: false }
}

fn assert_fail<T>(res: Result<T, Failure>, code: i32, phase: &str, needle: &str) {
    let Err(err) = res else {
        panic!("expected Failure({code}, {phase}, {needle:?}), got Ok");
    };
    assert_eq!((err.code, err.phase.as_str()), (code, phase), "{err}");
    assert!(err.message.contains(needle), "expected {needle:?} in {err}");
}

#[test]
fn candidate_feature_and_trust_tier_directive_edges() {
    for (raw, feat) in [
        ("refinement", CandidateFeature::Refinement),
        ("step_result", CandidateFeature::StepResult),
        ("memory", CandidateFeature::Memory),
        ("mir_ast", CandidateFeature::MirAst),
        ("mir_semantics", CandidateFeature::MirSemantics),
        ("rustc_capture", CandidateFeature::RustcCapture),
    ] {
        assert_eq!(CandidateFeature::parse(raw), Some(feat));
        assert_eq!(feat.as_str(), raw);
        let rendered = TrustTier::Candidate(feat).render();
        assert_eq!(rendered, format!("candidate:{raw}"));
        assert_eq!(TrustTier::parse(&rendered), Some(TrustTier::Candidate(feat)));
    }
    for bad in ["", "Refinement", "step-result", "memory ", " memory", "unknown"] {
        assert_eq!(CandidateFeature::parse(bad), None);
        assert_eq!(TrustTier::parse(&format!("candidate:{bad}")), None);
    }
    assert_eq!(TrustTier::Vetted.render(), "vetted");
    assert_eq!(TrustTier::parse("vetted"), Some(TrustTier::Vetted));
    assert_eq!(TrustTier::parse("candidate:"), None);
    assert_eq!(TrustTier::parse("vetted "), None);

    // Spaces, tabs, and CRLF trim around the directive; `\x0c` does not.
    let ok = parse_trusted_tier_directive(
        "Trusted.Demo",
        "\t -- anneal-trust-tier:\t candidate:step_result \t\r\n",
        "tier-check",
    );
    assert_eq!(ok.unwrap(), TrustTier::Candidate(CandidateFeature::StepResult));

    for (src, needle) in [
        ("\x0c-- anneal-trust-tier: vetted\n", "missing `-- anneal-trust-tier: vetted`"),
        ("def x := 1 -- anneal-trust-tier: vetted\n", "missing `-- anneal-trust-tier: vetted`"),
        ("-- anneal-trust-tier vetted\n", "missing `-- anneal-trust-tier: vetted`"),
        ("-- anneal-trust-tier: experimental\n", "invalid trust tier experimental in Trusted.Demo"),
        (
            "-- anneal-trust-tier: bogon\n-- anneal-trust-tier: vetted\n",
            "multiple trust tier directives in Trusted.Demo",
        ),
    ] {
        let r = parse_trusted_tier_directive("Trusted.Demo", src, "tier-check");
        assert_fail(r, 1, "tier-check", needle);
    }
}

#[test]
fn parallel_dag_plan_validation_and_module_order_edges() {
    let f = ParallelDagPlan::from_indexed_edges;
    assert_fail(f(vec![true], vec![vec![], vec![]], "d", "c"), 2, "d", "mismatched parallel DAG");
    assert_fail(f(vec![true, true], vec![vec![2], vec![]], "d", "c"), 2, "d", "out-of-range");
    assert_fail(f(vec![true, true], vec![vec![1], vec![0]], "dag-cyc", "cyc"), 1, "dag-cyc", "cyc");

    // Duplicate edges and inactive nodes leave active_count accurate.
    let plan = f(vec![true, false, true], vec![vec![2, 2], vec![2], vec![]], "d", "c").unwrap();
    assert_eq!(plan.active_count(), 2);

    let mo = ParallelDagPlan::from_module_order;
    let a_only = BTreeMap::from([("A".to_owned(), vec![])]);
    let (dup, ab) = (["A".into(), "A".into()], ["A".into(), "B".into()]);
    assert_fail(mo(&dup, &a_only, "m", "c"), 1, "m", "duplicate module in compile order");
    assert_fail(mo(&ab, &a_only, "m", "c"), 2, "m", "missing import inventory for B");
    let cyc_map = BTreeMap::from([("A".into(), vec![edge("B")]), ("B".into(), vec![edge("A")])]);
    assert_fail(mo(&ab, &cyc_map, "mod-cyc", "import cycle"), 1, "mod-cyc", "import cycle");

    // External imports (Init.Core) are ignored; B waits for A (A -> B).
    let imports =
        BTreeMap::from([("A".into(), vec![edge("Init.Core")]), ("B".into(), vec![edge("A")])]);
    let mod_plan = mo(&ab, &imports, "d", "c").unwrap();
    assert_eq!(mod_plan.active_count(), 2);
    let mut trace = Vec::new();
    let res = run_parallel_dag(
        &mod_plan,
        0,
        "p",
        "msg",
        &mut trace,
        |_, i| Ok(i),
        |_, i| Ok(i),
        |s, _, o| {
            s.push(o);
            Ok(())
        },
    );
    res.unwrap();
    assert_eq!(trace, vec![0, 1]);
}

#[test]
fn run_parallel_dag_scheduling_precedence_and_panic_edges() {
    let idle =
        ParallelDagPlan::from_indexed_edges(vec![false, false], vec![vec![1], vec![]], "d", "c")
            .unwrap();
    assert_eq!(idle.active_count(), 0);
    run_parallel_dag(
        &idle,
        0,
        "p",
        "msg",
        &mut (),
        |_, _| -> Result<(), Failure> { panic!("prepare ran") },
        |_, ()| -> Result<(), Failure> { panic!("run ran") },
        |_, _, ()| -> Result<(), Failure> { panic!("commit ran") },
    )
    .unwrap();

    // Concurrent code != 1 outranks code == 1; failed 0 halts descendant 2.
    let f = ParallelDagPlan::from_indexed_edges;
    let plan = f(vec![true; 3], vec![vec![2], vec![], vec![]], "d", "c").unwrap();
    let gate = Arc::new(Barrier::new(2));
    let (tx, rx) = mpsc::channel();
    let rx = Mutex::new(rx);
    let visited = Mutex::new(Vec::new());
    let err = run_parallel_dag(
        &plan,
        2,
        "dag-panic",
        "worker panic",
        &mut (),
        |_, i| Ok(i),
        |_, i| -> Result<(), Failure> {
            visited.lock().unwrap().push(i);
            match i {
                0 => {
                    gate.wait();
                    tx.send(()).unwrap();
                    Err(Failure::policy("p0", "policy-0"))
                }
                1 => {
                    gate.wait();
                    rx.lock().unwrap().recv().unwrap();
                    Err(Failure::operational("p1", "op-1"))
                }
                2 => Err(Failure::operational("p2", "descendant-2-ran")),
                _ => unreachable!(),
            }
        },
        |_, _, ()| Ok(()),
    );
    assert_fail(err, 2, "p1", "op-1");
    let got: BTreeSet<_> = visited.into_inner().unwrap().into_iter().collect();
    assert_eq!(got, BTreeSet::from([0, 1]));

    // Later error keeps earlier root unblocked and halts descendants.
    let chain = f(vec![true; 3], vec![vec![2], vec![], vec![]], "d", "c").unwrap();
    let mut commit_seen = Vec::new();
    let commit_err = run_parallel_dag(
        &chain,
        2,
        "p",
        "msg",
        &mut commit_seen,
        |_, i| Ok(i),
        |_, i| {
            assert_ne!(i, 2, "descendant 2 ran");
            if i == 0 {
                rx.lock().unwrap().recv().unwrap();
            }
            Ok(i)
        },
        |s, i, _| {
            s.push(i);
            if i == 1 {
                tx.send(()).unwrap();
                Err(Failure::policy("commit", "commit-fail"))
            } else {
                Ok(())
            }
        },
    );
    assert_fail(commit_err, 1, "commit", "commit-fail");
    assert_eq!(commit_seen, vec![1, 0]);

    let panic_res = catch_unwind(AssertUnwindSafe(|| {
        run_parallel_dag(
            &chain,
            2,
            "dag-panic",
            "worker crashed inside dag",
            &mut (),
            |_, i| Ok(i),
            |_, i| -> Result<(), Failure> {
                assert_ne!(i, 0, "boom");
                Ok(())
            },
            |_, _, ()| Ok(()),
        )
    }));
    assert!(panic_res.is_err());
}

#[test]
fn env_search_bases_and_compile_worker_defaults() {
    let bases = |x: Option<&str>, h: Option<&str>| {
        default_lean_search_bases_from_env(x.map(OsStr::new), h.map(OsStr::new))
    };
    let pair = |a, b| [PathBuf::from(a), PathBuf::from(b)];
    #[cfg(not(target_os = "macos"))]
    {
        assert_eq!(
            bases(Some("/xdg"), Some("/h")),
            pair("/xdg/anneal/toolchain", "/h/anneal/toolchain")
        );
        // Empty or relative XDG_CACHE_HOME falls back to $HOME/.cache.
        for bad_xdg in [None, Some(""), Some("rel/cache")] {
            assert_eq!(
                bases(bad_xdg, Some("/h")),
                pair("/h/.cache/anneal/toolchain", "/h/anneal/toolchain")
            );
        }
        assert_eq!(
            bases(None, Some("")),
            pair("/root/.cache/anneal/toolchain", "/root/anneal/toolchain")
        );
    }
    #[cfg(target_os = "macos")]
    {
        assert_eq!(
            bases(Some("/xdg"), Some("/h")),
            pair("/h/Library/Caches/anneal/toolchain", "/h/anneal/toolchain")
        );
        assert_eq!(
            bases(None, None),
            pair("/root/Library/Caches/anneal/toolchain", "/root/anneal/toolchain")
        );
    }

    assert_eq!(default_compile_workers(0), 1);
    assert_eq!(default_compile_workers(1), 1);
    let w = default_compile_workers(64);
    assert!((1..=64).contains(&w), "unexpected worker count {w}");
}

#[test]
fn regular_file_and_staging_validators() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let (src, sub) = (root.join("src.bin"), root.join("subdir"));
    fs::write(&src, b"anneal-bytes").unwrap();
    fs::create_dir(&sub).unwrap();
    let sha = sha256_bytes(b"anneal-bytes");
    let err_reg = |r| assert_fail(r, 1, "fs", "expected a regular file");

    regular(&src, "fs").unwrap();
    assert_eq!(sha256_file(&src, "fs").unwrap(), sha);
    assert_eq!(sha256_file_deref(&src, "fs").unwrap(), sha);
    let canon = fs::canonicalize(&src).unwrap();
    let got = read_regular_file_strict(&src, Some(&canon), "fs").unwrap();
    assert_eq!(got, (b"anneal-bytes".to_vec(), sha.clone()));
    err_reg(read_regular_file_strict(&src, Some(&root.join("other.bin")), "fs").map(|_| ()));

    let dst = root.join("nested/out/copied.bin");
    assert_eq!(stage_regular_file(&src, &dst, "fs").unwrap(), sha);
    assert_eq!(fs::read(&dst).unwrap(), b"anneal-bytes");
    err_reg(regular(&sub, "fs"));
    err_reg(read_regular_file_deref(&sub, "fs").map(|_| ()));

    #[cfg(unix)]
    {
        let link = root.join("link.bin");
        std::os::unix::fs::symlink(&src, &link).unwrap();
        err_reg(regular(&link, "fs"));
        err_reg(sha256_file(&link, "fs").map(|_| ()));
        err_reg(read_regular_file_strict(&link, None, "fs").map(|_| ()));
        let uncreated = root.join("never/dst.bin");
        err_reg(stage_regular_file(&link, &uncreated, "fs").map(|_| ()));
        assert!(!uncreated.exists());
        assert_eq!(sha256_file_deref(&link, "fs").unwrap(), sha);
        assert_eq!(read_regular_file_deref(&link, "fs").unwrap(), (b"anneal-bytes".to_vec(), sha));
    }
}

#[test]
fn sysroot_foundation_and_runtime_lib_validators() {
    let dir = tempfile::tempdir().unwrap();
    let lib_dir = dir.path().join("sysroot/lib/lean");
    for pkg in ["Init", "Std", "Lean"] {
        fs::create_dir_all(lib_dir.join(pkg)).unwrap();
    }
    let (core, extra) = (b"core-olean", b"extra-olean");
    fs::write(lib_dir.join("Init/Core.olean"), core).unwrap();
    fs::write(lib_dir.join("Std/Extra.olean"), extra).unwrap();
    let manifest = format!(
        "Init/Core.olean:{}\nStd/Extra.olean:{}\n",
        sha256_bytes(core),
        sha256_bytes(extra)
    );
    let manifest_sha = sha256_bytes(manifest.as_bytes()).to_ascii_uppercase();
    let fmods = BTreeSet::from(["Init.Core".to_owned()]);
    let mods = verify_sysroot_foundation_dir(&lib_dir, &fmods, &manifest_sha).unwrap();
    assert_eq!(mods, vec!["Std.Extra".to_owned()]);

    let zero_sha = "0".repeat(64);
    let empty = BTreeSet::new();
    assert_fail(
        verify_sysroot_foundation_dir(&lib_dir, &fmods, &zero_sha),
        1,
        "sysroot-foundation",
        "manifest SHA-256 mismatch",
    );

    fs::write(lib_dir.join("Std/Bad-Name.olean"), b"bad").unwrap();
    let fnd = |m| verify_sysroot_foundation_dir(&lib_dir, m, &manifest_sha);
    assert_fail(
        fnd(&empty),
        1,
        "sysroot-foundation",
        "invalid sysroot module identifier: Std.Bad-Name",
    );
    fs::remove_file(lib_dir.join("Std/Bad-Name.olean")).unwrap();

    fs::create_dir(lib_dir.join("Init.olean")).unwrap();
    assert_fail(fnd(&empty), 1, "sysroot-foundation", "unexpected file type in sysroot");
    fs::remove_dir(lib_dir.join("Init.olean")).unwrap();

    // Unknown SHA returns Ok(false); known SHA checks bin/ and lib/.
    let rt = dir.path().join("rt");
    fs::create_dir_all(rt.join("bin")).unwrap();
    fs::create_dir_all(rt.join("lib")).unwrap();
    let rtl = |sha| verify_sysroot_runtime_libs_for_sha(&rt, sha);
    let unknown_sha = "a".repeat(64);
    assert!(!rtl(&unknown_sha).unwrap());

    let linux_sha = LOCKED_LEAN_X86_64_LINUX_SHA256;
    assert_fail(
        rtl(linux_sha),
        2,
        "toolchain",
        "missing required Lean runtime shared library: lib/",
    );

    let first_lib = rt.join("lib").join(LOCKED_LEAN_RUNTIMES[0].libs[0].0);
    fs::create_dir_all(first_lib.parent().unwrap()).unwrap();
    fs::write(&first_lib, b"corrupted").unwrap();
    assert_fail(
        rtl(linux_sha),
        2,
        "toolchain",
        "Lean runtime shared library SHA-256 mismatch for lib/",
    );
    fs::remove_file(&first_lib).unwrap();

    for (rel, needle) in [
        ("lib/librogue.so", "unexpected runtime shared library in Lean sysroot: lib/"),
        ("bin/liblean.so.1", "unexpected runtime shared library in Lean sysroot: bin/"),
    ] {
        let p = rt.join(rel);
        fs::write(&p, b"rogue").unwrap();
        assert_fail(rtl(linux_sha), 2, "toolchain", needle);
        fs::remove_file(&p).unwrap();
    }
}
