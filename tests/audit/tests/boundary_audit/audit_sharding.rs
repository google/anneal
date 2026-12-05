// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fail-closed CLI and `Checker` tests for `AuditScope::Pass1TheoryShard` and
//! `AuditScope::CorrespondenceOnly`.

use super::*;

#[test]
fn cli_rejects_malformed_and_conflicting_audit_shard_flags() {
    let bin = env!("CARGO_BIN_EXE_anneal-audit-test-bin");

    for bad_spec in ["", "0/4", "5/4", "01/4", "1/0", "bad"] {
        let out = Command::new(bin)
            .args(["--pass1-theory-shard", bad_spec])
            .output()
            .expect("spawn anneal-audit-test-bin");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for --pass1-theory-shard {bad_spec:?}, got {:?}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr),
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("invalid --pass1-theory-shard"),
            "missing diagnostic for {bad_spec:?}: {stderr}",
        );
    }

    for conflicting_args in [
        &["--pass1-theory-shard", "1/4", "--require-correspondence"][..],
        &["--pass1-theory-shard", "1/4", "--correspondence-only"][..],
        &["--pass1-theory-shard", "1/4", "--miri-cache-dir", "/tmp/miri"][..],
        &["--pass1-theory-shard", "1/4", "--cargo-boundary-only"][..],
        &["--correspondence-only", "--cargo-boundary-only"][..],
    ] {
        let out = Command::new(bin)
            .args(conflicting_args)
            .output()
            .expect("spawn anneal-audit-test-bin");
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for conflicting args {conflicting_args:?}, got {:?}",
            out.status,
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("cannot be used with"),
            "expected clap conflict diagnostic for {conflicting_args:?}, got: {stderr}",
        );
    }
}

#[test]
fn cli_full_audit_json_matches_testkit_audit_report() {
    let fix = materialize_mir_wp(&MirWpFixtureSpec::valid());
    let bin = env!("CARGO_BIN_EXE_anneal-audit-test-bin");
    let lean = anneal_testkit::default_lean_path().expect("resolve pinned lean");
    let out = Command::new(bin)
        .arg("--lean")
        .arg(&lean)
        .arg("--anneal-root")
        .arg(&fix.root)
        .arg("--json")
        .output()
        .expect("spawn anneal-audit-test-bin");
    assert_eq!(
        out.status.code(),
        Some(0),
        "expected exit 0 from full anneal-audit --json, got {:?}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr),
    );
    let raw: Json = serde_json::from_slice(&out.stdout).expect("parse raw audit JSON");
    assert!(
        raw.get("auditScope").is_none(),
        "default AuditScope::Full JSON must omit auditScope: {raw}"
    );
    assert!(
        raw.get("compiledTheoryModules").is_none(),
        "default AuditScope::Full JSON must omit compiledTheoryModules: {raw}"
    );
    assert!(
        raw.get("totalTheoryModules").is_none(),
        "default AuditScope::Full JSON must omit totalTheoryModules: {raw}"
    );
    let parsed = anneal_testkit::AuditReport::from_json_slice(&out.stdout)
        .expect("strict AuditReport parse on real AuditScope::Full anneal-audit --json");
    anneal_testkit::assert_audit_passed(&parsed, 1, &["propext", "Classical.choice", "Quot.sound"])
        .expect("full audit report passes testkit assertions");
    assert_eq!(parsed.audit_scope, None);
    assert_eq!(parsed.compiled_theory_modules, None);
    assert_eq!(parsed.total_theory_modules, None);
}

#[test]
fn pass1_theory_shards_cover_all_families_and_fail_closed_on_guards() {
    let fix = TempFixture::new(Some(HEADER));
    fs::create_dir_all(fix.root.join("theory/Anneal/Alpha")).unwrap();
    fs::create_dir_all(fix.root.join("theory/Anneal/Beta")).unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Alpha/Mod.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Alpha\ndef a : Nat := 1\nend Anneal.Alpha\n",
    )
    .unwrap();
    fs::write(
        fix.root.join("theory/Anneal/Beta/Mod.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Beta\ndef b : Nat := 2\nend Anneal.Beta\n",
    )
    .unwrap();

    // 0. Default AuditScope::Full omits sharding-only JSON keys and parses
    // cleanly under `anneal_testkit::AuditReport`
    // (`#[serde(deny_unknown_fields)]`).
    let mut full_checker = fix.checker();
    full_checker.set_require_mir_wp(false);
    let full_report = full_checker.run().expect("full audit should pass");
    assert!(full_report.get("auditScope").is_none());
    assert!(full_report.get("compiledTheoryModules").is_none());
    assert!(full_report.get("totalTheoryModules").is_none());
    let parsed_full = anneal_testkit::AuditReport::from_json_slice(
        &serde_json::to_vec(&full_report).unwrap(),
    )
    .expect("strict AuditReport parse on AuditScope::Full");
    assert_eq!(parsed_full.audit_scope, None);
    assert_eq!(parsed_full.compiled_theory_modules, None);
    assert_eq!(parsed_full.total_theory_modules, None);

    // 1. Disjoint union across shards 1/2 and 2/2 covers 100% of theory/.
    let mut union: BTreeSet<String> = BTreeSet::new();
    for index in [1usize, 2usize] {
        let mut checker = fix.checker();
        checker.set_require_mir_wp(false);
        checker.set_audit_scope(AuditScope::Pass1TheoryShard { index, total: 2 });
        let report = checker.run().expect("pass1 shard should pass");
        let expected_scope = format!("pass1-theory-shard:{index}/2");
        assert_eq!(report["auditScope"].as_str(), Some(expected_scope.as_str()));
        assert_eq!(report["compiledTheoryModules"].as_u64(), Some(1));
        assert_eq!(report["totalTheoryModules"].as_u64(), Some(2));
        let parsed_shard = anneal_testkit::AuditReport::from_json_slice(
            &serde_json::to_vec(&report).unwrap(),
        )
        .expect("strict AuditReport parse on Pass1TheoryShard");
        assert_eq!(parsed_shard.audit_scope.as_deref(), Some(expected_scope.as_str()));
        assert_eq!(parsed_shard.compiled_theory_modules, Some(1));
        assert_eq!(parsed_shard.total_theory_modules, Some(2));
        assert_eq!(checker.compiled_theory_modules().len(), 1);
        union.extend(checker.compiled_theory_modules().iter().cloned());
    }
    assert_eq!(
        union,
        BTreeSet::from([
            "Anneal.Alpha.Mod".to_string(),
            "Anneal.Beta.Mod".to_string(),
        ]),
    );

    // 2. Shard count exceeding family count fails closed (code 1).
    let mut checker_too_many = fix.checker();
    checker_too_many.set_require_mir_wp(false);
    checker_too_many.set_audit_scope(AuditScope::Pass1TheoryShard { index: 3, total: 3 });
    let err_too_many = checker_too_many.run().unwrap_err();
    assert_eq!(err_too_many.code, 1);
    assert!(
        err_too_many.message.contains("exceeds discovered module families"),
        "unexpected error: {err_too_many}",
    );

    // 3. Combining Pass1TheoryShard with require_correspondence fails closed.
    let mut checker_conflict = fix.checker();
    checker_conflict.set_require_mir_wp(false);
    checker_conflict.set_require_correspondence(true);
    checker_conflict.set_audit_scope(AuditScope::Pass1TheoryShard { index: 1, total: 2 });
    let err_conflict = checker_conflict.run().unwrap_err();
    assert_eq!(err_conflict.code, 1);
    assert!(
        err_conflict.message.contains("--pass1-theory-shard"),
        "unexpected error: {err_conflict}",
    );

    // 4. CorrespondenceOnly fails closed when correspondence dirs are absent.
    let mut checker_corr = fix.checker();
    checker_corr.set_require_mir_wp(false);
    checker_corr.set_audit_scope(AuditScope::CorrespondenceOnly);
    let err_corr = checker_corr.run().unwrap_err();
    assert_eq!(err_corr.code, 1);
    assert_eq!(err_corr.phase, "correspondence");
    assert!(
        err_corr
            .message
            .contains("missing required correspondence directories"),
        "unexpected error: {err_corr}",
    );

    // 5. Empty `theory/` tree fails closed uniformly under Pass1TheoryShard.
    let fix_empty = TempFixture::new(Some(HEADER));
    let mut checker_empty = fix_empty.checker();
    checker_empty.set_require_mir_wp(false);
    checker_empty.set_audit_scope(AuditScope::Pass1TheoryShard { index: 1, total: 1 });
    let err_empty = checker_empty.run().unwrap_err();
    assert_eq!(err_empty.code, 1);
    assert!(
        err_empty.message.contains("only 0 families"),
        "unexpected empty-tree error: {err_empty}",
    );

    // 6. CorrespondenceOnly rejects an unimported Pass 1 `theory/` module whose
    // name collides with a `correspondence/` module before compilation.
    let fix_clash = TempFixture::new(Some(HEADER));
    copy_cargo_workspace(&fix_clash.root);
    copy_dir_all(&repo_root().join("vendor/lean-miri"), &fix_clash.root.join("vendor/lean-miri"))
        .unwrap();
    fs::create_dir_all(fix_clash.root.join("theory/Anneal")).unwrap();
    fs::create_dir_all(fix_clash.root.join("trusted/correspondence/Trusted")).unwrap();
    fs::create_dir_all(fix_clash.root.join("correspondence/Anneal")).unwrap();
    fs::write(
        fix_clash.root.join("theory/Anneal/Clash.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Clash\ndef t : Nat := 1\nend Anneal.Clash\n",
    )
    .unwrap();
    fs::write(
        fix_clash.root.join("trusted/correspondence/Trusted/Correspondence.lean"),
        b"-- anneal-trust-tier: vetted\nprelude\nimport Trusted\nnamespace Trusted.Correspondence\ndef c : Nat := 1\nend Trusted.Correspondence\n",
    )
    .unwrap();
    fs::write(
        fix_clash.root.join("correspondence/Anneal/MirCorrespondenceProof.lean"),
        b"prelude\nimport Trusted.Correspondence\nnamespace Anneal.MirCorrespondenceProof\ndef ok : Nat := 1\nend Anneal.MirCorrespondenceProof\n",
    )
    .unwrap();
    fs::write(
        fix_clash.root.join("correspondence/Anneal/Clash.lean"),
        b"prelude\nimport Trusted.Correspondence\nnamespace Anneal.Clash\ndef p : Nat := 1\nend Anneal.Clash\n",
    )
    .unwrap();
    let mut checker_clash = fix_clash.checker();
    checker_clash.set_require_mir_wp(false);
    checker_clash.set_audit_scope(AuditScope::CorrespondenceOnly);
    let err_clash = checker_clash.run().unwrap_err();
    assert_eq!(err_clash.code, 1);
    assert_eq!(err_clash.phase, "snapshot");
    assert!(
        err_clash.message.contains("overlapping module role for Anneal.Clash"),
        "unexpected collision error: {err_clash}",
    );

    // 7. A forbidden `sorry` in the *unassigned* family (`Anneal.Beta`) is
    // still rejected at preflight on shard 1/2 (`Anneal.Alpha`).
    fs::write(
        fix.root.join("theory/Anneal/Beta/Mod.lean"),
        b"prelude\nimport Trusted\nnamespace Anneal.Beta\ntheorem bad : False := sorry\nend Anneal.Beta\n",
    )
    .unwrap();
    let mut checker_sorry = fix.checker();
    checker_sorry.set_require_mir_wp(false);
    checker_sorry.set_audit_scope(AuditScope::Pass1TheoryShard { index: 1, total: 2 });
    let err_sorry = checker_sorry.run().unwrap_err();
    assert_eq!(err_sorry.code, 1);
    assert_eq!(err_sorry.phase, "preflight");
}
