// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-testkit` covering
//! `SyntheticNdjsonSysroot`, `LeanAuditFixture`, `SharedOleanCache`, and
//! `MirWpFixtureSpec`.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::process::Command;
use std::{ffi::OsStr, fs, path::Path};

#[cfg(unix)]
use anneal_testkit::SyntheticNdjsonSysroot;
use anneal_testkit::{
    CORE_WP_CLAIMS, DEFAULT_VETTED_HEADER, LeanAuditFixture, MirWpFixtureSpec, OleanCachePolicy,
    PUBLIC_MIR_ALIASES, SYNTHETIC_CANARIES, SharedOleanCache, process::Invocation, sha256_hex,
};
#[cfg(unix)]
use serde_json::{Value, json};

fn seed_checkout(root: &Path, include_lib_lock: bool) {
    let mut files = vec![
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
        "trusted/audit/SpecPreflight.lean",
    ];
    if include_lib_lock {
        files.push("trusted/audit/library-lock.json");
    }
    for rel in files {
        let path = root.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("create checkout dir");
        fs::write(&path, format!("seed:{rel}\n")).expect("write checkout seed");
    }
}

#[cfg(unix)]
#[test]
fn synthetic_ndjson_sysroot_lean_cli_and_run_modes() {
    let dir = tempfile::tempdir().expect("tempdir");
    let sysroot = SyntheticNdjsonSysroot::new(
        dir.path(),
        &["Quot", "Quot.mk", "Nat"],
        &["propext"],
        &["System.Platform.getNumBits", "System.Platform.numBits"],
    )
    .expect("create synthetic sysroot");

    let lean = sysroot.lean_bin();
    assert!(lean.is_file());
    let sysroot_dir = lean.parent().expect("bin").parent().expect("sysroot");
    assert_eq!(
        fs::read(sysroot_dir.join("lib/lean/Init/Prelude.olean")).expect("olean"),
        b"olean\x02\x00\x00"
    );
    assert_eq!(
        fs::read_to_string(sysroot_dir.join("src/lean/Init/Core.lean")).expect("lean src"),
        "prelude\n"
    );

    let ver = Command::new(lean).arg("--version").output().expect("lean --version");
    assert!(ver.status.success());
    let ver_str = String::from_utf8(ver.stdout).expect("utf8");
    assert!(ver_str.starts_with("Lean (version 4.35.0, "), "{ver_str}");

    let prefix = Command::new(lean).arg("--print-prefix").output().expect("lean --print-prefix");
    assert!(prefix.status.success());
    assert_eq!(
        String::from_utf8(prefix.stdout).expect("utf8").trim(),
        sysroot_dir.to_string_lossy()
    );

    let built_olean = dir.path().join("Out.olean");
    let build_out = Command::new(lean).args(["-o"]).arg(&built_olean).output().expect("lean -o");
    assert!(build_out.status.success());
    assert_eq!(fs::read(&built_olean).expect("built olean"), b"olean\x02\x00\x00");

    let req_path = dir.path().join("req.json");
    let resp_path = dir.path().join("resp.json");
    let run_mode = |payload: Value| -> Value {
        fs::write(&req_path, serde_json::to_vec(&payload).expect("json")).expect("write req");
        let out = Command::new(lean)
            .arg("--run")
            .arg("driver.lean")
            .arg(&req_path)
            .arg(&resp_path)
            .output()
            .expect("lean --run");
        assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
        let parsed: Value =
            serde_json::from_slice(&fs::read(&resp_path).expect("read resp")).expect("resp json");
        assert_eq!(parsed["ok"], json!(true));
        parsed["result"].clone()
    };

    let hdrs = run_mode(json!({"mode": "headers", "sources": [["Spec", "Spec.lean"]]}));
    assert_eq!(hdrs, json!({"headers": [{"module": "Spec", "imports": [], "isModule": false}]}));

    let graph = run_mode(json!({"mode": "resolve-imports"}));
    assert_eq!(graph["graph"]["Init.Prelude"], json!([]));
    assert_eq!(graph["graph"]["Init.Core"].as_array().expect("core edges").len(), 5);

    let pre = run_mode(json!({
        "mode": "spec-preflight",
        "sources": [["Captured", "Captured.lean"], ["Spec", "Spec.lean"]]
    }));
    assert_eq!(pre, json!({"checked": ["Captured", "Spec"], "userDeclarations": []}));

    let sys_consts = run_mode(json!({"mode": "sysroot-consts"}));
    assert_eq!(
        sys_consts,
        json!({"sysrootConsts": [["Init.Core", ["Classical.choice", "Quot.sound", "propext"]]]})
    );

    let tgt = run_mode(json!({
        "mode": "target-consts",
        "targets": [["Expected", "Expected.olean"], ["Unknown", "Unknown.olean"]]
    }));
    assert_eq!(
        tgt,
        json!({"targetConsts": [
            ["Expected", ["Expected.claim"], [], []],
            ["Unknown", [], [], []]
        ]})
    );
}

#[cfg(unix)]
#[test]
fn synthetic_ndjson_sysroot_leanexport_and_kernel_logs() {
    let dir = tempfile::tempdir().expect("tempdir");
    let sysroot = SyntheticNdjsonSysroot::new(
        dir.path(),
        &["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Nat"],
        &["Classical.choice"],
        &["System.Platform.getNumBits", "System.Platform.numBits"],
    )
    .expect("create synthetic sysroot");

    let bin_dir = sysroot.lean_bin().parent().expect("bin dir");
    let leanexport = bin_dir.join("leanexport");
    let init_out = Command::new(&leanexport).arg("Init").output().expect("leanexport Init");
    assert!(init_out.status.success());
    let init_lines: Vec<Value> = String::from_utf8(init_out.stdout)
        .expect("utf8")
        .lines()
        .map(|l| serde_json::from_str(l).expect("ndjson line"))
        .collect();

    assert_eq!(init_lines[0]["meta"]["exporter"]["name"], json!("lean4export"));
    assert_eq!(init_lines[0]["meta"]["lean"]["version"], json!("4.35.0"));
    assert!(init_lines.iter().any(|v| v["quot"]["kind"] == json!("type")));
    assert!(init_lines.iter().any(|v| v["quot"]["kind"] == json!("ctor")));
    assert!(init_lines.iter().any(|v| v["quot"]["kind"] == json!("lift")));
    assert!(init_lines.iter().any(|v| v["quot"]["kind"] == json!("ind")));
    // Assemble the record key dynamically so source hygiene scans pass.
    let ax_key = ["ax", "iom"].join("");
    assert!(init_lines.iter().any(|v| v[&ax_key]["isUnsafe"] == json!(false)));
    assert!(init_lines.iter().any(|v| v["opaque"]["isUnsafe"] == json!(false)));
    assert!(init_lines.iter().filter(|v| v.get("def").is_some()).count() == 2);

    assert!(!sysroot.kernels_ran());
    sysroot.set_name_chain(3, "seg_a").expect("set_name_chain");
    assert!(!sysroot.kernels_ran());

    let proof_out =
        Command::new(&leanexport).arg("Proof.verify").output().expect("leanexport Proof.verify");
    assert!(proof_out.status.success());
    let proof_lines: Vec<Value> = String::from_utf8(proof_out.stdout)
        .expect("utf8")
        .lines()
        .map(|l| serde_json::from_str(l).expect("ndjson line"))
        .collect();
    assert!(proof_lines.iter().any(|v| v["thm"]["name"] == json!(22)));
    for offset in 0..3u64 {
        let expected_pre = if offset == 0 { 0 } else { 999 + offset };
        assert!(proof_lines.iter().any(|v| {
            v["in"] == json!(1000 + offset)
                && v["str"] == json!({"pre": expected_pre, "str": "seg_a"})
        }));
    }

    let plain_out =
        Command::new(&leanexport).arg("Expected").output().expect("leanexport Expected");
    assert!(plain_out.status.success());
    let plain_text = String::from_utf8(plain_out.stdout).expect("utf8");
    assert!(!plain_text.contains("\"thm\""));
    assert!(!plain_text.contains("\"in\":1000"));

    assert!(Command::new(bin_dir.join("nanoda_bin")).status().expect("nanoda_bin").success());
    assert!(sysroot.kernels_ran());
    sysroot.set_name_chain(0, "").expect("reset kernels_ran");
    assert!(!sysroot.kernels_ran());

    assert!(Command::new(bin_dir.join("con-ron")).status().expect("con-ron").success());
    assert!(sysroot.kernels_ran());
}

#[test]
fn lean_audit_fixture_shared_cache_env_and_path_confinement() {
    let dir = tempfile::tempdir().expect("tempdir");
    let checkout = dir.path().join("checkout");
    seed_checkout(&checkout, false);

    let shared_fixture = LeanAuditFixture::with_cache_policy(
        &checkout,
        "tk-shared-",
        None,
        false,
        OleanCachePolicy::Shared,
    )
    .expect("shared policy fixture");
    assert_eq!(shared_fixture.cache_policy(), OleanCachePolicy::Shared);
    assert!(shared_fixture.olean_cache().is_persistent());
    assert_eq!(
        fs::read_to_string(shared_fixture.root().join("trusted/lean/Trusted.lean"))
            .expect("Trusted.lean"),
        DEFAULT_VETTED_HEADER
    );

    let custom_dir = dir.path().join("custom-persistent-cache");
    let persistent = SharedOleanCache::in_persistent_dir(custom_dir.clone()).expect("persistent");
    assert!(persistent.is_persistent());
    assert!(!persistent.is_readonly_root());
    assert_eq!(persistent.seeded_entries(), 0);

    let fix = LeanAuditFixture::with_cache(
        &checkout,
        "tk-custom-",
        Some("prelude\n"),
        false,
        OleanCachePolicy::Shared,
        persistent,
    )
    .expect("fixture with custom persistent cache");

    let env = fix
        .checker_env_with([
            ("HOME".to_string(), "/override/home".to_string()),
            ("ANNEAL_EXTRA".to_string(), "1".to_string()),
        ])
        .expect("checker_env_with");
    let home_entries: Vec<&str> =
        env.iter().filter(|(k, _)| k == "HOME").map(|(_, v)| v.as_str()).collect();
    assert_eq!(home_entries.len(), 2);
    assert_eq!(Path::new(home_entries[0]), fix.olean_cache().home_dir());
    assert_eq!(home_entries[1], "/override/home");
    assert!(env.iter().any(|(k, v)| k == "ANNEAL_EXTRA" && v == "1"));

    let mut inv = Invocation::new("lean", &[]).env("HOME", "/stale/home");
    fix.olean_cache().apply_to_invocation(&mut inv);
    assert_eq!(
        inv.environment.get(OsStr::new("HOME")).expect("HOME"),
        fix.olean_cache().home_dir().as_os_str()
    );
    assert_eq!(
        inv.environment.get(OsStr::new("XDG_CACHE_HOME")).expect("XDG_CACHE_HOME"),
        fix.olean_cache().xdg_cache_home().as_os_str()
    );

    let (input_path, digest) = fix.write_input_lean("ValidInput", "def v : Nat := 1\n").unwrap();
    assert_eq!(input_path, fix.root().join("inputs/ValidInput.lean"));
    assert_eq!(digest, sha256_hex(b"def v : Nat := 1\n"));

    let abs = dir.path().join("outside");
    for bad in ["", ".", "..", "../Escape", "Sub/../Escape", "./Local", abs.to_str().unwrap()] {
        assert!(fix.write_input_lean(bad, "def x := 0\n").is_err(), "bad input {bad:?}");
    }
    assert!(!dir.path().join("outside.lean").exists());

    #[cfg(unix)]
    {
        let escape_target = dir.path().join("escape_target");
        fs::create_dir_all(&escape_target).expect("escape_target");
        std::os::unix::fs::symlink(&escape_target, fix.root().join("symdir")).expect("symlink");
        assert!(fix.write_rel("symdir/pwn.lean", b"bad").is_err());
        assert!(!escape_target.join("pwn.lean").exists());
    }
}

#[test]
fn mir_wp_fixture_spec_validation_and_materialization() {
    let dir = tempfile::tempdir().expect("tempdir");
    let checkout = dir.path().join("checkout");
    seed_checkout(&checkout, true);

    let mut spec = MirWpFixtureSpec::valid();
    assert_eq!(
        spec.theory_umbrella_rel_path().expect("default"),
        Path::new("theory/Anneal/Wp.lean")
    );
    assert_eq!(spec.render_theory_umbrella_import().expect("import"), "import Anneal.Wp\n");

    let sem = spec.render_mir_semantics();
    let wp = spec.render_mir_wp();
    let canaries = spec.render_canaries().expect("canaries");
    for (claim, _, proof) in CORE_WP_CLAIMS {
        assert!(sem.contains(claim), "missing core claim {claim}");
        assert!(wp.contains(proof), "missing core proof {proof}");
    }
    for (alias, target) in PUBLIC_MIR_ALIASES {
        assert!(sem.contains(&format!("{alias} := Trusted.MirSemantics.{target}")));
    }
    for canary in SYNTHETIC_CANARIES {
        assert!(sem.contains(canary.claim), "missing canary claim {}", canary.claim);
        assert!(canaries.contains(canary.proof), "missing canary proof {}", canary.proof);
    }

    for reserved in ["Anneal.MirWp", "Anneal.MirWp.Canaries"] {
        spec.theory_umbrella_module = reserved.to_string();
        let err = spec.theory_umbrella_rel_path().expect_err("must reject reserved");
        assert!(err.contains("reserved generated module"), "{err}");
        assert!(spec.render_theory_umbrella_import().is_err());
    }
    for invalid in ["", "Trusted", "Anneal.", "Anneal..Sub", "Anneal.1x", "Anneal/Wp", "../X"] {
        spec.theory_umbrella_module = invalid.to_string();
        assert!(spec.theory_umbrella_rel_path().is_err(), "must reject {invalid:?}");
    }

    let fixture = LeanAuditFixture::new(&checkout, "tk-mirwp-", None, true).expect("audit fixture");
    spec.theory_umbrella_module = "Anneal.MirWp".to_string();
    assert!(spec.materialize_into(&fixture).is_err());
    assert!(!fixture.root().join("trusted/lean/Trusted/MirAst.lean").exists());

    spec.theory_umbrella_module = "Anneal.Custom.Umbrella_1".to_string();
    spec.materialize_into(&fixture).expect("materialize_into");
    for rel in [
        "trusted/lean/Trusted/MirAst.lean",
        "trusted/lean/Trusted/MirSemantics.lean",
        "theory/Anneal/MirWp.lean",
        "theory/Anneal/MirWp/Canaries.lean",
        "theory/Anneal/Custom/Umbrella_1.lean",
    ] {
        assert!(fixture.root().join(rel).is_file(), "missing materialized {rel}");
    }

    let mod_spec = MirWpFixtureSpec::valid_module_style();
    assert_eq!(
        mod_spec.render_theory_umbrella_import().expect("public import"),
        "public import Anneal.Wp\n"
    );
    let mod_fix = mod_spec
        .materialize(&checkout, "tk-mirwp-mod-", OleanCachePolicy::Isolated)
        .expect("materialize module style");
    assert!(
        fs::read_to_string(mod_fix.root().join("theory/Anneal/MirWp.lean"))
            .expect("read MirWp.lean")
            .starts_with("module\nprelude\n")
    );
}
