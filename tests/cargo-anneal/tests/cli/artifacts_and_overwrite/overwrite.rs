// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--overwrite-artifacts` replacement and input-protection rules.

#[path = "overwrite/failure_and_shard_plan.rs"]
mod failure_and_shard_plan;
#[path = "overwrite/replace_and_refuse.rs"]
mod replace_and_refuse;

#[test]
fn overwrite_artifacts_replaces_only_earlier_artifacts() {
    replace_and_refuse::overwrite_artifacts_replaces_only_earlier_artifacts();
}

#[test]
fn overwrite_artifacts_refuses_destinations_holding_inputs() {
    replace_and_refuse::overwrite_artifacts_refuses_destinations_holding_inputs();
}

#[test]
fn overwrite_artifacts_drops_earlier_success_evidence_on_failure() {
    failure_and_shard_plan::overwrite_artifacts_drops_earlier_success_evidence_on_failure();
}

#[test]
fn overwrite_artifacts_replaces_retained_shard_plan_snapshot() {
    failure_and_shard_plan::overwrite_artifacts_replaces_retained_shard_plan_snapshot();
}

use std::{fs, path::Path};

use super::*;

const M_TXT: &[u8] = b"cargo-anneal verification artifacts\n";
const TOOLS: &str = "--capture cap --sysroot sys --lean lean";

fn ow_wr(p: &Path, b: &[u8]) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, b).unwrap();
}

fn ow_run(
    route: Route,
    dir: &Path,
    args: &str,
    env: Option<(&str, &Path)>,
    code: i32,
    phase: &str,
    needle: &str,
) {
    let mut cmd = command(route, dir);
    cmd.args(args.split_whitespace());
    if let Some((k, v)) = env {
        cmd.env(k, v);
    }
    let out = cmd.output().unwrap();
    assert_result(&out, code, "", "");
    assert!(out.stderr.is_empty(), "{out:?}");
    let r: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(r["phase"], phase, "{r}");
    if code == 2 {
        assert_eq!(r["status"], "tool_failed", "{r}");
        if phase == "retention" {
            assert!(r.get("artifacts").is_none(), "{r}");
        }
        assert!(r["detail"].as_str().unwrap().contains(needle), "{r}");
    }
}

#[test]
fn overwrite_invalidates_spec_golden_and_protects_rustc_and_tool_inputs() {
    let d = tempfile::tempdir().unwrap();
    let (dp, ev) = (d.path(), d.path().join("ev"));
    for (rel, body) in [
        ("bad.json", b"not JSON\n".as_slice()),
        ("ext.rs", b"pub fn f() {}\n"),
        ("sp.lean", b"def Spec.s : Prop := True\n"),
        ("pf.lean", b"theorem Proof.p : True := trivial\n"),
        ("ev/.cargo-anneal-artifacts", M_TXT),
        ("ev/result.json", b"ok"),
        ("ev/spec-surface.golden.json", b"{}"),
    ] {
        ow_wr(&dp.join(rel), body);
    }

    // Failing `--overwrite-artifacts` run purges `spec-surface.golden.json`.
    let req = format!(
        "verify --format json --request bad.json --artifacts ev --overwrite-artifacts {TOOLS}"
    );
    ow_run(Route::Direct, dp, &req, None, 1, "request", "");
    assert!(!ev.join("spec-surface.golden.json").exists() && !ev.join("result.json").exists());
    assert!(ev.join(".cargo-anneal-artifacts").is_file());

    // Protect `verify rustc` inputs (`crate_root`, `source_file`, `spec_file`,
    // `proof_file`, `spec_closure`) before `invalidate` deletes `result.json`.
    for (rel, body) in [
        ("result.json", b"ok".as_slice()),
        ("rust/cr.rs", b"pub fn f() {}\n"),
        ("rust/sf.rs", b"pub fn g() {}\n"),
        ("authored/sp.lean", b"def Spec.s : Prop := True\n"),
        ("authored/pf.lean", b"theorem Proof.p : True := trivial\n"),
        ("authored/sc.json", b"{}"),
        ("capture/cap", b"tool"),
        ("capture/sys", b"tool"),
        ("capture/lean", b"tool"),
        ("anneal/pre/manifest.json", b"{}"),
    ] {
        ow_wr(&ev.join(rel), body);
    }
    fs::create_dir_all(ev.join("anneal/pre/sub")).unwrap();
    fs::create_dir_all(ev.join("anneal/cache")).unwrap();
    let pre = format!("verify --format json --artifacts ev --overwrite-artifacts {TOOLS}");
    for tail in [
        "rustc ev/rust/cr.rs --crate-name s --spec-file Spec=sp.lean --proof-file Proof=pf.lean",
        "rustc ext.rs --crate-name s --source-file ev/rust/sf.rs --spec-file Spec=sp.lean --proof-file Proof=pf.lean",
        "rustc ext.rs --crate-name s --spec-file Spec=ev/authored/sp.lean --proof-file Proof=pf.lean",
        "rustc ext.rs --crate-name s --spec-file Spec=sp.lean --proof-file Proof=ev/authored/pf.lean",
        "rustc ext.rs --crate-name s --spec-file Spec=sp.lean --proof-file Proof=pf.lean --spec-closure ev/authored/sc.json",
    ] {
        ow_run(
            Route::Direct,
            dp,
            &format!("{pre} {tail}"),
            None,
            2,
            "retention",
            "verification input",
        );
        assert!(ev.join("result.json").is_file(), "{tail}");
    }

    // Explicit `--capture`, `--sysroot`, `--lean`, `--prebuilt-dir`, and cache.
    for flags in [
        "--capture ev/capture/cap --sysroot sys --lean lean",
        "--capture cap --sysroot ev/capture/sys --lean lean",
        "--capture cap --sysroot sys --lean ev/capture/lean",
    ] {
        let cmd = format!(
            "verify --format json --request bad.json --artifacts ev --overwrite-artifacts {flags}"
        );
        ow_run(Route::Direct, dp, &cmd, None, 2, "retention", "verification input");
        assert!(ev.join("result.json").is_file(), "{flags}");
    }
    ow_wr(&dp.join("req/bad.json"), b"not JSON\n");
    let req_dir = dp.join("req");
    let pre_cmd = format!(
        "verify --format json --request bad.json --artifacts ../ev --overwrite-artifacts {TOOLS} --prebuilt-dir ../ev/anneal/pre/sub/.."
    );
    ow_run(Route::Direct, &req_dir, &pre_cmd, None, 2, "retention", "verification input");
    assert!(ev.join("result.json").is_file());
    let cache = ev.join("anneal/cache");
    let env_cmd = format!(
        "verify --format json --request bad.json --artifacts ../ev --overwrite-artifacts {TOOLS}"
    );
    ow_run(
        Route::Direct,
        &req_dir,
        &env_cmd,
        Some(("ANNEAL_OLEAN_CACHE_DIR", &cache)),
        2,
        "retention",
        "verification input",
    );
    assert!(ev.join("result.json").is_file());
}

#[test]
fn overwrite_destination_syntax_trailing_slash_and_cargo_target_guards() {
    let d = tempfile::tempdir().unwrap();
    let dp = d.path();
    ow_wr(&dp.join("bad.json"), b"not JSON\n");
    ow_wr(&dp.join("plain_f"), b"keep");
    for (dest, needle) in [
        ("plain_f/ev", "is not a directory"),
        ("no_parent/ev", "artifact destination parent"),
        ("missing/.", "must end in a new directory name"),
    ] {
        let cmd = format!(
            "verify --format json --request bad.json --artifacts {dest} --overwrite-artifacts {TOOLS}"
        );
        ow_run(Route::Direct, dp, &cmd, None, 2, "retention", needle);
    }

    // Trailing separator on a symlinked destination must not dereference.
    #[cfg(unix)]
    {
        ow_wr(&dp.join("real_ev/.cargo-anneal-artifacts"), M_TXT);
        ow_wr(&dp.join("real_ev/request.json"), b"keep");
        std::os::unix::fs::symlink(dp.join("real_ev"), dp.join("ev_link")).unwrap();
        let cmd = format!(
            "verify --format json --request bad.json --artifacts ev_link/ --overwrite-artifacts {TOOLS}"
        );
        ow_run(Route::Direct, dp, &cmd, None, 2, "retention", "symlink");
        assert_eq!(fs::read(dp.join("real_ev/request.json")).unwrap(), b"keep");
    }

    // Cargo discovery catches `[[bin]]` in `ev`, while `skip_dir` prunes `ev/`.
    let bin_proj = tempfile::tempdir().unwrap();
    let bp = bin_proj.path();
    ow_wr(
        &bp.join("Cargo.toml"),
        b"[package]\nname=\"s\"\nversion=\"0.1.0\"\nedition=\"2024\"\n[[bin]]\nname=\"b\"\npath=\"ev/b.rs\"\n",
    );
    ow_wr(&bp.join("ev/.cargo-anneal-artifacts"), M_TXT);
    ow_wr(&bp.join("ev/result.json"), b"ok");
    ow_wr(&bp.join("ev/b.rs"), b"fn main() {}\n");
    let c1 = format!(
        "verify --format json --manifest-path Cargo.toml --proof-dir . --artifacts ev --overwrite-artifacts {TOOLS}"
    );
    ow_run(Route::Direct, bp, &c1, None, 2, "retention", "verification input");
    assert!(bp.join("ev/result.json").is_file());

    let skip_proj = tempfile::tempdir().unwrap();
    let sp = skip_proj.path();
    ow_wr(&sp.join("Cargo.toml"), b"[package]\nname=\"s\"\nversion=\"0.1.0\"\nedition=\"2024\"\n");
    ow_wr(&sp.join("src/lib.rs"), b"pub fn f() {}\n");
    ow_wr(&sp.join("ev/.cargo-anneal-artifacts"), M_TXT);
    ow_wr(&sp.join("ev/generated/Ignored.lean"), b"theorem t : True := trivial\n");
    let c2 = format!(
        "verify --format json --manifest-path Cargo.toml --proof-dir . --artifacts ev --overwrite-artifacts {TOOLS}"
    );
    ow_run(Route::Direct, sp, &c2, None, 2, "capture-tool", "cannot inspect cap");
}
