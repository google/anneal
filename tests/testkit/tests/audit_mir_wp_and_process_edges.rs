// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, ffi::OsStr, fs, path::Path, process::Command, time::Duration};

use anneal_testkit::{
    CORE_WP_CLAIMS, DEFAULT_VETTED_HEADER, Invocation, LeanAuditFixture, MirWpFixtureSpec,
    OleanCachePolicy, PUBLIC_MIR_ALIASES, ProcessSupervisor, RunDirectory, SYNTHETIC_CANARIES,
    SharedOleanCache, Termination, reject_symlink_components, sha256_hex, write_json,
    write_regular_file,
};
use serde_json::{Value, json};

fn seed_checkout(root: &Path, pre: bool, lib: bool) {
    let base = [
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
    ];
    for rel in base
        .into_iter()
        .chain(pre.then_some("trusted/audit/SpecPreflight.lean"))
        .chain(lib.then_some("trusted/audit/library-lock.json"))
    {
        let p = root.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, rel.as_bytes()).unwrap();
    }
}

fn seed_entry(dir: &Path, files: &[(&str, &[u8])]) {
    fs::create_dir_all(dir).unwrap();
    for (name, body) in files {
        fs::write(dir.join(name), body).unwrap();
    }
}

#[cfg(unix)]
fn unix_mode(p: &Path) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(p).unwrap().permissions().mode() & 0o777
}

fn py_cmd(code: &str, extra: &[&str]) -> Invocation {
    let mut args = vec!["-c", code];
    args.extend_from_slice(extra);
    Invocation::new("/usr/bin/python3", &args)
}

fn run_py(path: &Path) -> std::process::Output {
    Command::new("/usr/bin/python3").arg(path).output().unwrap()
}

fn init_run_root(root: &Path, orig: &Path) {
    fs::create_dir_all(root.join("work/dir")).unwrap();
    fs::create_dir_all(root.join("logs/cmds")).unwrap();
    let cfg = json!({"original_run_root": orig, "process_timeout_seconds": 5.0});
    write_json(&root.join("run.json"), &cfg).unwrap();
}

fn run_shared_child(mode: &str, ov_tmp: Option<(&Path, &Path)>, tgt: &Path) {
    let mut cmd = Command::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", "lean_audit_fixture_and_shared_cache_env_edges", "--nocapture"])
        .env("ANNEAL_TEST_TESTKIT_SHARED_CHILD", mode)
        .env("CARGO_TARGET_DIR", tgt);
    for k in ["ANNEAL_TEST_OLEAN_CACHE_DIR", "TMPDIR", "LANG", "LC_ALL"] {
        cmd.env_remove(k);
    }
    if let Some((d, t)) = ov_tmp {
        cmd.env("ANNEAL_TEST_OLEAN_CACHE_DIR", d).env("TMPDIR", t);
        cmd.env("LANG", "C.UTF-8").env("LC_ALL", "C.UTF-8");
    }
    let out = cmd.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("1 passed"),
        "child {mode} failed ({}): stdout={stdout:?} stderr={stderr:?}",
        out.status
    );
}

#[test]
fn shared_olean_cache_layout_seed_edges_and_invocation_env() {
    let iso = SharedOleanCache::isolated().unwrap();
    assert_eq!(
        (iso.is_persistent(), iso.is_readonly_root(), iso.seeded_entries()),
        (false, false, 0)
    );
    let xdg_sub = if cfg!(target_os = "macos") { "Library/Caches" } else { ".cache" };
    assert_eq!(iso.xdg_cache_home(), iso.home_dir().join(xdg_sub));
    assert_eq!(iso.olean_cache_dir(), iso.xdg_cache_home().join("anneal/olean-cache"));
    assert!(iso.olean_cache_dir().join("v2").is_dir());

    let mut inv = Invocation::new("/usr/bin/env", &[])
        .env("HOME", "/s")
        .env("XDG_CACHE_HOME", "/x")
        .env("KEEP", "y");
    iso.apply_to_invocation(&mut inv);
    assert_eq!(inv.environment[OsStr::new("HOME")], *iso.home_dir().as_os_str());
    assert_eq!(inv.environment[OsStr::new("XDG_CACHE_HOME")], *iso.xdg_cache_home().as_os_str());
    assert_eq!(inv.environment[OsStr::new("KEEP")], "y");

    let outer = tempfile::tempdir().unwrap();
    let from_seed = |p: &Path, ro: bool| SharedOleanCache::from_seed_dir(Some(p), ro).unwrap();
    assert_eq!(from_seed(&outer.path().join("absent"), false).seeded_entries(), 0);
    let file_v2 = outer.path().join("file_v2");
    fs::create_dir_all(&file_v2).unwrap();
    fs::write(file_v2.join("v2"), b"file").unwrap();
    assert_eq!(from_seed(&file_v2, false).seeded_entries(), 0);

    let v2 = outer.path().join("seed/v2");
    let (good, subdir, sym_member) = ("a".repeat(64), "b".repeat(64), "c".repeat(64));
    let (short, nonhex) = ("d".repeat(63), "g".repeat(64));
    seed_entry(&v2.join(&good), &[("metadata.json", b"{}"), ("Mod.olean", b"ol")]);
    seed_entry(&v2.join(&subdir).join("sub"), &[]);
    fs::write(v2.join(&subdir).join("metadata.json"), b"{}").unwrap();
    seed_entry(&v2.join(&short), &[("metadata.json", b"{}")]);
    seed_entry(&v2.join(&nonhex), &[("metadata.json", b"{}")]);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_v2 = outer.path().join("sym_v2");
        fs::create_dir_all(&sym_v2).unwrap();
        symlink(&v2, sym_v2.join("v2")).unwrap();
        assert_eq!(from_seed(&sym_v2, false).seeded_entries(), 0);

        let sym_entry = "e".repeat(64);
        symlink(v2.join(&good), v2.join(&sym_entry)).unwrap();
        seed_entry(&v2.join(&sym_member), &[("metadata.json", b"{}")]);
        symlink(v2.join(&good).join("Mod.olean"), v2.join(&sym_member).join("S.olean")).unwrap();

        let seed_dir = outer.path().join("seed");
        let rw = from_seed(&seed_dir, false);
        assert_eq!((rw.seeded_entries(), rw.is_readonly_root()), (1, false));
        let v2_dst = rw.olean_cache_dir().join("v2");
        assert_eq!(unix_mode(&v2_dst), 0o700);
        assert_eq!(unix_mode(&v2_dst.join(&good)), 0o500);
        assert_eq!(unix_mode(&v2_dst.join(&good).join("Mod.olean")), 0o444);
        for bad in [&subdir, &sym_member, &sym_entry, &short, &nonhex] {
            assert!(!v2_dst.join(bad).exists(), "{bad}");
        }
        let ro = from_seed(&seed_dir, true);
        let ro_home = ro.home_dir().to_path_buf();
        assert_eq!((ro.is_readonly_root(), ro.seeded_entries()), (true, 1));
        assert_eq!(unix_mode(ro.olean_cache_dir()), 0o500);
        drop(ro);
        assert!(!ro_home.exists());
    }
}

#[test]
fn lean_audit_fixture_and_shared_cache_env_edges() {
    let checkout = tempfile::tempdir().unwrap();
    let co = checkout.path();
    seed_checkout(co, true, true);

    if let Some(mode) = std::env::var_os("ANNEAL_TEST_TESTKIT_SHARED_CHILD") {
        let cache = SharedOleanCache::shared().unwrap();
        assert_eq!((cache.is_persistent(), cache.is_readonly_root()), (true, false));
        let env: BTreeMap<_, _> = cache.checker_env().unwrap().into_iter().collect();
        assert_eq!(env.get("HOME").map(Path::new), Some(cache.home_dir()));
        assert_eq!(env.get("XDG_CACHE_HOME").map(Path::new), Some(cache.xdg_cache_home()));
        if mode == "override" {
            let dir = std::env::var_os("ANNEAL_TEST_OLEAN_CACHE_DIR").unwrap();
            assert_eq!(cache.home_dir(), fs::canonicalize(dir).unwrap());
            let wt = std::env::var("TMPDIR").unwrap();
            assert_eq!(env["TMPDIR"], wt);
            assert_eq!((env["LANG"].as_str(), env["LC_ALL"].as_str()), ("C.UTF-8", "C.UTF-8"));
        } else {
            let tgt = fs::canonicalize(std::env::var_os("CARGO_TARGET_DIR").unwrap()).unwrap();
            assert_eq!((mode.to_str(), env.len()), (Some("target"), 2));
            assert_eq!(cache.home_dir(), tgt.join("anneal-test-olean-cache"));
        }
        let pol = OleanCachePolicy::Shared;
        let f = LeanAuditFixture::with_cache_policy(co, "sp-", None, false, pol).unwrap();
        assert_eq!((f.cache_policy(), f.olean_cache().is_persistent()), (pol, true));
        return;
    }
    let scratch = tempfile::tempdir().unwrap();
    let (sp, tgt) = (scratch.path(), scratch.path().join("tgt"));
    fs::create_dir_all(sp.join("tmp")).unwrap();
    run_shared_child("override", Some((&sp.join("exp"), &sp.join("tmp"))), &tgt);
    run_shared_child("target", None, &tgt);
    let bad_co = sp.join("bad_co");
    seed_checkout(&bad_co, false, false);
    assert!(LeanAuditFixture::new(&bad_co, "no-pre-", None, false).is_err());
    let p = SharedOleanCache::in_persistent_dir(sp.join("persist")).unwrap();
    let pol = OleanCachePolicy::Shared;
    let c = LeanAuditFixture::with_cache(co, "wc-", Some("prelude\n"), false, pol, p).unwrap();
    let c_tl = c.root().join("trusted/lean/Trusted.lean");
    assert_eq!((c.cache_policy(), fs::read_to_string(c_tl).unwrap()), (pol, "prelude\n".into()));
    let fix = LeanAuditFixture::new(co, "audit-fix-", None, true).unwrap();
    let tl = fix.root().join("trusted/lean/Trusted.lean");
    assert_eq!(fix.cache_policy(), OleanCachePolicy::Isolated);
    assert_eq!(fs::read_to_string(tl).unwrap(), DEFAULT_VETTED_HEADER);
    let extra = fix
        .checker_env_with([("HOME".into(), "/ov".into()), ("ANL_X".into(), "42".into())])
        .unwrap();
    assert_eq!(extra.last().unwrap(), &("ANL_X".into(), "42".into()));
    assert!(extra.iter().any(|(k, v)| k == "HOME" && v == "/ov"), "{extra:?}");
    let (nested, digest) = fix.write_input_lean("nested/Input", "def n : Nat := 7\n").unwrap();
    assert_eq!(nested, fix.root().join("inputs/nested/Input.lean"));
    assert_eq!(digest, sha256_hex(b"def n : Nat := 7\n"));
    #[cfg(unix)]
    {
        let escape = sp.join("outside");
        fs::create_dir_all(&escape).unwrap();
        std::os::unix::fs::symlink(&escape, fix.root().join("symdir")).unwrap();
        let w_err = fix.write_rel("symdir/sub/bad.lean", b"x").unwrap_err();
        assert!(!escape.join("sub").exists(), "escaped after {w_err}");
    }
}

#[test]
fn mir_wp_fixture_spec_rendering_overrides_and_fail_closed_materialization() {
    let checkout = tempfile::tempdir().unwrap();
    let co = checkout.path();
    seed_checkout(co, true, true);
    let base = MirWpFixtureSpec::valid();
    let ast = base.render_mir_ast();
    assert!(ast.starts_with("-- anneal-trust-tier: candidate:mir_ast\nprelude\n"));
    let syms = "def placeholder : Nat := 0|def BinOp.cmp : Prop := True|BinOp.addWithOverflow|\
                BinOp.subWithOverflow|BinOp.mulWithOverflow|def MirTy.char : Prop := True";
    assert!(syms.split('|').all(|s| ast.contains(s)));
    let (sem, wp, can) =
        (base.render_mir_semantics(), base.render_mir_wp(), base.render_canaries().unwrap());
    for (cl, _p, pr) in CORE_WP_CLAIMS {
        assert!(sem.contains(&format!("def {cl} ")), "missing def {cl}");
        assert!(wp.contains(&format!("theorem {pr} ")), "missing theorem {pr}");
    }
    for (al, tg) in PUBLIC_MIR_ALIASES {
        let k = if *al == "Crate" || *al == "CrateV2" { "abbrev" } else { "noncomputable abbrev" };
        assert!(sem.contains(&format!("\n{k} {al} := Trusted.MirSemantics.{tg}\n")));
    }
    assert_eq!(SYNTHETIC_CANARIES.len(), 26);
    for c in SYNTHETIC_CANARIES {
        assert!(sem.contains(&format!("def {} : Prop := {}", c.claim, c.body)));
        assert!(can.contains(&format!(
            "{} : Trusted.MirSemantics.{} := {}",
            c.proof, c.claim, c.proof_term
        )));
    }
    let mut ms = MirWpFixtureSpec::valid_module_style();
    assert!(ms.module_syntax, "expected module_syntax");
    assert!(ms.render_mir_ast().contains("@[expose] public section\n"));
    assert!(!ms.render_mir_ast().contains("def placeholder"));
    assert!(!ms.render_anneal().contains("public import Trusted.MirAst"));
    ms.theory_umbrella_module = "Anneal".into();
    let ann = ms.render_anneal();
    assert!(ann.contains("public import Trusted.MirAst\npublic import Trusted.MirSemantics"));
    ms.include_canaries_module = false;
    assert!(ms.render_canaries().is_none());
    ms.wp_fault_soundness_claim = None;
    ms.safe_contract_soundness_claim_v2 = Some("def CustomSafe : Prop := True".into());
    ms.wp_fault_soundness_proof = None;
    ms.exec_soundness_proof_v2 = Some("theorem custom_exec : True := True.intro".into());
    let (msem, mwp) = (ms.render_mir_semantics(), ms.render_mir_wp());
    assert!(!msem.contains("def WpFaultSoundnessClaim"));
    assert!(msem.contains("def CustomSafe : Prop := True\n"));
    assert!(!mwp.contains("reaches_fault_and_exclusive_of_wpFault"));
    assert!(mwp.contains("theorem custom_exec : True := True.intro\n"));
    let mut sub = MirWpFixtureSpec::valid();
    sub.theory_umbrella_module = "Anneal.MirWp.Extra".into();
    let rel = Path::new("theory/Anneal/MirWp/Extra.lean");
    assert_eq!(sub.theory_umbrella_rel_path().unwrap(), rel);
    assert_eq!(sub.render_theory_umbrella_import().unwrap(), "import Anneal.MirWp.Extra\n");
    let fix = sub.materialize(co, "mir-wp-", OleanCachePolicy::Isolated).unwrap();
    assert!(!fix.root().join("trusted/audit/library-lock.json").exists());
    assert_eq!(fs::read_to_string(fix.root().join(rel)).unwrap(), sub.render_anneal());
    let cp = fix.root().join("theory/Anneal/MirWp/Canaries.lean");
    assert_eq!(fs::read_to_string(cp).unwrap(), sub.render_canaries().unwrap());
    // Invalid `theory_umbrella_module` must fail before writing any files.
    let fresh = LeanAuditFixture::new(co, "mir-wp-abort-", None, false).unwrap();
    for bad in [".Anneal", "Anneal.Wp.", "Anneal.MirWp", "Anneal.MirWp.Canaries"] {
        let mut invalid = MirWpFixtureSpec::valid();
        invalid.theory_umbrella_module = bad.into();
        assert!(invalid.materialize_into(&fresh).is_err());
        assert!(!fresh.root().join("trusted/lean/Trusted/MirAst.lean").exists());
    }
}

#[test]
fn process_supervisor_validation_utf8_launch_failure_and_reproduce_edges() {
    let (z, r_inv) =
        (ProcessSupervisor::new(Duration::ZERO).unwrap_err(), Invocation::new("bin/sh", &[]));
    assert_eq!(z, "process timeout must be positive");
    let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let work = base.join("work");
    fs::create_dir_all(&work).unwrap();
    let t_inv = Invocation::new("/bin/true", &[]);
    let re = sup.run(&r_inv, &work, &base.join("logs/r"), &base).unwrap_err();
    let pe = sup.run(&t_inv, &work, Path::new("/"), &base).unwrap_err();
    assert!(re.contains("tool path must be absolute:"), "{re}");
    assert_eq!(pe, "log directory has no parent: /");
    let existing = base.join("logs/existing");
    fs::create_dir_all(&existing).unwrap();
    assert!(sup.run(&t_inv, &work, &existing, &base).unwrap_err().contains("create "));
    #[cfg(unix)]
    {
        use std::os::unix::{ffi::OsStrExt, fs::symlink};
        let sym_logs = base.join("sym_logs");
        symlink(&work, &sym_logs).unwrap();
        let sym_err = sup.run(&t_inv, &work, &sym_logs.join("0"), &base).unwrap_err();
        assert!(sym_err.contains("owned fixture destination:"), "{sym_err}");
        assert!(!work.join("0").exists());
        assert!(write_regular_file(&sym_logs.join("x"), b"no").is_err());
        let bad = OsStr::from_bytes(b"/tmp/\xff");
        let (bp, wa, ba) = (Path::new(bad), work.as_path(), base.as_path());
        let mut i = 0usize;
        let mut cu = |inv: Invocation, wd: &Path, rr: &Path, exp: &str| {
            let e = sup.run(&inv, wd, &base.join(format!("logs/u_{i}")), rr).unwrap_err();
            i += 1;
            assert!(e.contains(exp) && e.contains("not valid UTF-8"), "{e}");
        };
        cu(Invocation::new(bad, &[]), wa, ba, "executable path");
        cu(t_inv.clone(), bp, ba, "working_directory");
        cu(t_inv.clone(), wa, bp, "original_run_root");
        cu(Invocation::with_os_args("/bin/true", [bad]), wa, ba, "arg");
        cu(t_inv.clone().env(bad, "v"), wa, ba, "key");
        cu(t_inv.clone().env("K", bad), wa, ba, "K");
    }
    let miss_log = base.join("logs/missing");
    let mi = Invocation::new("/no/such/bin", &[]);
    let miss = sup.run(&mi, &work, &miss_log, &base).unwrap();
    assert!(matches!(miss.termination, Termination::LaunchFailed(_)));
    assert_eq!(miss.termination.metadata()["kind"], "launch_failed");
    assert!(miss.termination.describe().starts_with("child did not start:"));
    let ee = miss.expect_code(0).unwrap_err();
    let md = miss.describe();
    assert!(ee.contains("expected exit code 0:"), "{ee}");
    assert!(md.contains("/no/such/bin"), "{md}");
    let ob = fs::read(miss_log.join("outcome.json")).unwrap();
    assert_eq!(serde_json::from_slice::<Value>(&ob).unwrap()["kind"], "launch_failed");
    let ei = py_cmd("import os;print(','.join(os.environ));exit(7)", &[]).env("ONLY_THIS", "1");
    let env_out = sup.run(&ei, &work, &base.join("logs/env"), &base).unwrap();
    env_out.expect_code(7).unwrap();
    assert!(env_out.expect_code(0).is_err());
    assert_eq!(env_out.termination.metadata()["code"], 7);
    let keys: Vec<&str> = std::str::from_utf8(&env_out.stdout).unwrap().trim().split(',').collect();
    assert!(keys.contains(&"ONLY_THIS"), "{keys:?}");
    assert!(!keys.contains(&"PATH") && !keys.contains(&"HOME"), "{keys:?}");
    // Test `reproduce.py` relocation, trailing slashes, and sibling exclusion
    // after removing `run_a`; signal-termination propagation is tested below.
    let (run_a, run_sib, run_b) = (base.join("run_a"), base.join("run_a_sib"), base.join("run_b"));
    init_run_root(&run_a, &run_a);
    fs::create_dir_all(&run_sib).unwrap();
    let (a, b, s) = (run_a.display(), run_b.display(), run_sib.display());
    let probe = "import os,sys\nprint(os.getcwd())\nfor a in sys.argv[1:]:print(a)\n\
                 print(os.environ['OWNED'])\nprint(os.environ['SIB'])\nsys.exit(42)\n";
    let (a0, a1) = (format!("{a}/work/file.txt"), format!("{a}/work/dir/"));
    let (a2, a3) = (format!("{s}/keep.txt"), format!("--cfg={a}/work"));
    let ri = py_cmd(probe, &[&a0, &a1, &a2, &a3])
        .env("OWNED", format!("{a}/work"))
        .env("SIB", format!("{s}/ext"));
    let logs_a = run_a.join("logs/cmds/0000");
    sup.run(&ri, &run_a.join("work"), &logs_a, &run_a).unwrap().expect_code(42).unwrap();
    init_run_root(&run_b, &run_a);
    let logs_b = run_b.join("logs/cmds/0000");
    fs::create_dir_all(&logs_b).unwrap();
    fs::copy(logs_a.join("invocation.json"), logs_b.join("invocation.json")).unwrap();
    fs::copy(logs_a.join("reproduce.py"), logs_b.join("reproduce.py")).unwrap();
    fs::remove_dir_all(&run_a).unwrap();
    let replay = run_py(&logs_b.join("reproduce.py"));
    assert_eq!(replay.status.code(), Some(42));
    let got: Vec<&str> = std::str::from_utf8(&replay.stdout).unwrap().lines().collect();
    let want = format!("{b}/work|{b}/work/file.txt|{b}/work/dir/|{a2}|{a3}|{b}/work|{s}/ext");
    assert_eq!(got.join("|"), want);
    let run_dir = RunDirectory::new("rev-edge", Duration::from_secs(5)).unwrap();
    let mut case = run_dir.case("case0").unwrap();
    assert!(run_dir.case("../escape").is_err());
    case.run(&py_cmd("import sys; sys.exit(19)", &[])).unwrap().expect_code(19).unwrap();
    let c_rep = run_py(&case.path().join("commands/0000/reproduce.py"));
    assert_eq!(c_rep.status.code(), Some(19));
    let ff = base.join("fresh.txt");
    write_regular_file(&ff, b"v1").unwrap();
    reject_symlink_components(&ff).unwrap();
    assert!(write_json(&base.join("no_parent/a.json"), &json!(1)).is_err());
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        let sig_dir = base.join("sig");
        init_run_root(&sig_dir, &sig_dir);
        let sig_logs = sig_dir.join("logs/cmds/0000");
        let sig_inv = py_cmd("import os, signal; os.kill(os.getpid(), signal.SIGTERM)", &[]);
        let sig_out = sup.run(&sig_inv, &sig_dir.join("work"), &sig_logs, &sig_dir).unwrap();
        let meta = sig_out.termination.metadata();
        assert!(sig_out.expect_code(0).is_err());
        assert!(meta["code"].is_null(), "{meta}");
        let sig_rep = run_py(&sig_logs.join("reproduce.py"));
        assert_eq!(sig_rep.status.signal(), Some(libc::SIGTERM));
        let se = String::from_utf8_lossy(&sig_rep.stderr);
        assert!(se.contains("process terminated by signal 15"));
    }
}
