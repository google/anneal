// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-external-crate verifier CLI entrypoint (`lock-seal` and
//! `check-unstable-channel`).
//!
//! Note: `check-unstable-channel` evaluates only Receipt v3 envelope status,
//! taint, sandbox, `experimental` / `candidate_features`, and
//! `observed_anneal_unstable_features[]` admission; it must be composed with
//! full Receipt v3 validation (such as `cargo anneal inspect --check`).

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    ffi::OsString,
    path::{Path, PathBuf},
    process::ExitCode,
};

use anneal_core_verified::{JsonValue, parse_json, read_regular_bounded};
use anneal_tcb_verify::{
    ReceiptAuditError, audit_receipt_unstable_channel, is_valid_feature_id,
    parse_and_validate_cartridges_lock,
};

const MAX_INPUT_BYTES: u64 = 64 * 1024 * 1024;

#[derive(Debug, PartialEq, Eq)]
struct CliOutcome {
    exit_code: u8,
    stdout: Option<String>,
    stderr: Option<String>,
}

impl CliOutcome {
    fn ok(stdout: String) -> Self {
        Self { exit_code: 0, stdout: Some(stdout), stderr: None }
    }

    fn err(code: u8, msg: String) -> Self {
        Self { exit_code: code, stdout: None, stderr: Some(format!("anneal-tcb-verify: {msg}")) }
    }
}

fn main() -> ExitCode {
    let raw_args: Vec<OsString> = env::args_os().skip(1).collect();
    let outcome = run_os(&raw_args);
    if let Some(out) = outcome.stdout {
        println!("{out}");
    }
    if let Some(err) = outcome.stderr {
        eprintln!("{err}");
    }
    ExitCode::from(outcome.exit_code)
}

fn run_os(raw_args: &[OsString]) -> CliOutcome {
    let mut args = Vec::with_capacity(raw_args.len());
    for raw in raw_args {
        match raw.clone().into_string() {
            Ok(s) => args.push(s),
            Err(_) => return CliOutcome::err(2, "arguments must be valid UTF-8".to_owned()),
        }
    }
    run(&args)
}

fn run(args: &[String]) -> CliOutcome {
    match args.first().map(String::as_str) {
        Some("lock-seal") => run_lock_seal(&args[1..]),
        Some("check-unstable-channel") => run_check_unstable_channel(&args[1..]),
        _ => CliOutcome::err(
            2,
            "usage: anneal-tcb-verify <lock-seal --cartridges PATH | \
             check-unstable-channel --receipt PATH [--dep-receipt PATH]... \
             [--allow-anneal-unstable=ID[,ID]]...>"
                .to_owned(),
        ),
    }
}

fn read_json_file(path: &Path, label: &str) -> Result<JsonValue, CliOutcome> {
    let bytes = read_regular_bounded(path, MAX_INPUT_BYTES).map_err(|e| CliOutcome::err(2, e))?;
    let text = String::from_utf8(bytes)
        .map_err(|_| CliOutcome::err(2, format!("{label} is not valid UTF-8")))?;
    parse_json(&text).map_err(|e| CliOutcome::err(2, format!("{label}: {e}")))
}

fn run_lock_seal(args: &[String]) -> CliOutcome {
    let mut path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        let value = if args[i] == "--cartridges" {
            if i + 1 >= args.len() {
                return CliOutcome::err(2, "missing value for --cartridges".to_owned());
            }
            let v = &args[i + 1];
            i += 2;
            v.as_str()
        } else if let Some(v) = args[i].strip_prefix("--cartridges=") {
            i += 1;
            v
        } else {
            return CliOutcome::err(2, format!("unexpected argument `{}`", args[i]));
        };
        if value.is_empty() {
            return CliOutcome::err(2, "--cartridges path must not be empty".to_owned());
        }
        if path.replace(PathBuf::from(value)).is_some() {
            return CliOutcome::err(2, "duplicate --cartridges argument".to_owned());
        }
    }
    let Some(path) = path else {
        return CliOutcome::err(2, "missing --cartridges PATH".to_owned());
    };
    let val = match read_json_file(&path, "cartridges lock") {
        Ok(v) => v,
        Err(out) => return out,
    };
    match parse_and_validate_cartridges_lock(&val) {
        Ok(lock) => CliOutcome::ok(format!(
            "lock-seal: OK ({} cartridges, reference_lean_id={:?})",
            lock.cartridges().len(),
            lock.reference_lean_id()
        )),
        Err(e) => CliOutcome::err(1, e),
    }
}

fn parse_allow_list(raw: &str, allowed: &mut BTreeSet<String>) -> Result<(), CliOutcome> {
    if raw.is_empty() {
        return Err(CliOutcome::err(
            2,
            "--allow-anneal-unstable requires at least one feature ID".to_owned(),
        ));
    }
    for item in raw.split(',') {
        if !is_valid_feature_id(item) {
            return Err(CliOutcome::err(2, format!("invalid unstable feature ID `{item}`")));
        }
        allowed.insert(item.to_owned());
    }
    Ok(())
}

fn run_check_unstable_channel(args: &[String]) -> CliOutcome {
    let mut receipt_path: Option<PathBuf> = None;
    let mut dep_paths: Vec<PathBuf> = Vec::new();
    let mut allowed = BTreeSet::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--receipt" {
            if i + 1 >= args.len() {
                return CliOutcome::err(2, "missing value for --receipt".to_owned());
            }
            if args[i + 1].is_empty() {
                return CliOutcome::err(2, "--receipt path must not be empty".to_owned());
            }
            if receipt_path.replace(PathBuf::from(&args[i + 1])).is_some() {
                return CliOutcome::err(2, "duplicate --receipt argument".to_owned());
            }
            i += 2;
        } else if let Some(val) = args[i].strip_prefix("--receipt=") {
            if val.is_empty() {
                return CliOutcome::err(2, "--receipt path must not be empty".to_owned());
            }
            if receipt_path.replace(PathBuf::from(val)).is_some() {
                return CliOutcome::err(2, "duplicate --receipt argument".to_owned());
            }
            i += 1;
        } else if args[i] == "--dep-receipt" {
            if i + 1 >= args.len() {
                return CliOutcome::err(2, "missing value for --dep-receipt".to_owned());
            }
            if args[i + 1].is_empty() {
                return CliOutcome::err(2, "--dep-receipt path must not be empty".to_owned());
            }
            dep_paths.push(PathBuf::from(&args[i + 1]));
            i += 2;
        } else if let Some(val) = args[i].strip_prefix("--dep-receipt=") {
            if val.is_empty() {
                return CliOutcome::err(2, "--dep-receipt path must not be empty".to_owned());
            }
            dep_paths.push(PathBuf::from(val));
            i += 1;
        } else if args[i] == "--allow-anneal-unstable" {
            if i + 1 >= args.len() {
                return CliOutcome::err(2, "missing value for --allow-anneal-unstable".to_owned());
            }
            if let Err(out) = parse_allow_list(&args[i + 1], &mut allowed) {
                return out;
            }
            i += 2;
        } else if let Some(val) = args[i].strip_prefix("--allow-anneal-unstable=") {
            if let Err(out) = parse_allow_list(val, &mut allowed) {
                return out;
            }
            i += 1;
        } else {
            return CliOutcome::err(2, format!("unexpected argument `{}`", args[i]));
        }
    }
    let Some(path) = receipt_path else {
        return CliOutcome::err(2, "missing --receipt PATH".to_owned());
    };
    let subject_json = match read_json_file(&path, "receipt") {
        Ok(v) => v,
        Err(out) => return out,
    };
    let mut dep_jsons = Vec::with_capacity(dep_paths.len());
    for (idx, dep_path) in dep_paths.iter().enumerate() {
        match read_json_file(dep_path, &format!("dep_receipt[{idx}]")) {
            Ok(v) => dep_jsons.push(v),
            Err(out) => return out,
        }
    }
    let verdict = match audit_receipt_unstable_channel(&subject_json, &dep_jsons, &allowed) {
        Ok(v) => v,
        Err(ReceiptAuditError::Malformed(msg)) => return CliOutcome::err(2, msg),
        Err(ReceiptAuditError::Policy(msg)) => return CliOutcome::err(1, msg),
    };
    let mut out = BTreeMap::new();
    out.insert("requires_full_receipt_validation".to_owned(), JsonValue::Bool(true));
    out.insert(
        "unstable_channel_verdict".to_owned(),
        JsonValue::Str(
            if verdict.blocking_taints.is_empty() { "admitted" } else { "rejected" }.to_owned(),
        ),
    );
    out.insert(
        "stability_channel".to_owned(),
        JsonValue::Str(verdict.stability_channel.to_owned()),
    );
    out.insert(
        "allowed_anneal_unstable".to_owned(),
        JsonValue::Array(verdict.allowed_anneal_unstable.into_iter().map(JsonValue::Str).collect()),
    );
    out.insert(
        "blocking_taints".to_owned(),
        JsonValue::Array(verdict.blocking_taints.iter().cloned().map(JsonValue::Str).collect()),
    );
    let json = JsonValue::Object(out).to_canonical_json();
    CliOutcome {
        exit_code: if verdict.blocking_taints.is_empty() { 0 } else { 1 },
        stdout: Some(json),
        stderr: None,
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::*;

    fn test_dir(tag: &str) -> PathBuf {
        let dir =
            env::temp_dir().join(format!("anneal-tcb-verify-cli-{}-{tag}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn cli_lock_seal_validates_rejects_and_fails_closed() {
        let dir = test_dir("lock-seal");
        let valid = dir.join("valid.lock.json");
        let cyclic = dir.join("cyclic.lock.json");
        let dup_key = dir.join("dup.lock.json");

        fs::write(
            &valid,
            r#"{"schema_version":1,"reference_lean_id":"v4.34.1","cartridges":[{"id":"Trusted.Core","namespace_prefix":"Trusted.Framework","stability":"vetted","parents":[],"stage_l_required":false}]}"#,
        )
        .unwrap();
        fs::write(
            &cyclic,
            r#"{"schema_version":1,"reference_lean_id":"v4.34.1","cartridges":[{"id":"C1","namespace_prefix":"Trusted.A","stability":"vetted","parents":["C2"],"stage_l_required":false},{"id":"C2","namespace_prefix":"Trusted.B","stability":"vetted","parents":["C1"],"stage_l_required":false}]}"#,
        )
        .unwrap();
        fs::write(&dup_key, r#"{"schema_version":1,"schema_version":1}"#).unwrap();

        let ok = run(&["lock-seal".into(), "--cartridges".into(), valid.display().to_string()]);
        assert_eq!(ok.exit_code, 0);
        assert!(ok.stdout.unwrap().contains("1 cartridges, reference_lean_id=\"v4.34.1\""));

        let ok_eq = run(&["lock-seal".into(), format!("--cartridges={}", valid.display())]);
        assert_eq!(ok_eq.exit_code, 0);

        let rej = run(&["lock-seal".into(), "--cartridges".into(), cyclic.display().to_string()]);
        assert_eq!(rej.exit_code, 1);
        assert!(rej.stderr.unwrap().contains("cycle detected"));

        let bad = run(&["lock-seal".into(), "--cartridges".into(), dup_key.display().to_string()]);
        assert_eq!(bad.exit_code, 2);

        let missing = run(&["lock-seal".into()]);
        assert_eq!(missing.exit_code, 2);

        let dup_flag = run(&[
            "lock-seal".into(),
            "--cartridges".into(),
            valid.display().to_string(),
            "--cartridges".into(),
            valid.display().to_string(),
        ]);
        assert_eq!(dup_flag.exit_code, 2);

        #[cfg(unix)]
        {
            let link = dir.join("link.lock.json");
            std::os::unix::fs::symlink(&valid, &link).unwrap();
            let sym_res =
                run(&["lock-seal".into(), "--cartridges".into(), link.display().to_string()]);
            assert_eq!(sym_res.exit_code, 2);
        }

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn cli_check_unstable_channel_enforces_envelope_allowlist_and_dep_attribution() {
        let dir = test_dir("audit");
        let subject = dir.join("subject.json");
        let subject_no_dep_src = dir.join("subject_no_dep_src.json");
        let dep_ok = dir.join("dep_ok.json");
        let dep_missing = dir.join("dep_missing.json");
        let failed = dir.join("failed.json");
        let tainted = dir.join("tainted.json");
        let ref_cand = dir.join("ref_cand.json");
        let empty_obj = dir.join("empty.json");
        let malformed = dir.join("malformed.json");

        fs::write(
            &subject,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":[{"id":"dep_feat","source":"dependency"},{"id":"mir_alloc","source":"cartridge"}]}"#,
        )
        .unwrap();
        fs::write(
            &subject_no_dep_src,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":[{"id":"dep_feat","source":"cartridge"}]}"#,
        )
        .unwrap();
        fs::write(
            &dep_ok,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":[{"id":"dep_feat","source":"cartridge"}]}"#,
        )
        .unwrap();
        fs::write(
            &dep_missing,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":[{"id":"uncovered_feat","source":"capture"}]}"#,
        )
        .unwrap();
        fs::write(
            &failed,
            r#"{"schema_version":3,"status":"proof_failed","taint_reasons":[],"phase":"audit","detail":"failed"}"#,
        )
        .unwrap();
        fs::write(
            &tainted,
            r#"{"schema_version":3,"status":"tainted_crate_verified","taint_reasons":["sorry_in_proof"],"elaboration_sandbox":"linux_bwrap","experimental":false}"#,
        )
        .unwrap();
        fs::write(
            &ref_cand,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":true,"candidate_features":["refinement"]}"#,
        )
        .unwrap();
        fs::write(&empty_obj, r#"{}"#).unwrap();
        fs::write(
            &malformed,
            r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","experimental":false,"observed_anneal_unstable_features":null}"#,
        )
        .unwrap();

        // Rejected without allowlist -> exit 1 with canonical JSON on stdout.
        let rej = run(&[
            "check-unstable-channel".into(),
            "--receipt".into(),
            subject.display().to_string(),
            "--dep-receipt".into(),
            dep_ok.display().to_string(),
        ]);
        assert_eq!(rej.exit_code, 1);
        assert!(rej.stderr.is_none());
        let rej_json = parse_json(rej.stdout.as_deref().unwrap()).unwrap();
        assert_eq!(
            rej_json
                .as_object()
                .unwrap()
                .get("unstable_channel_verdict")
                .and_then(JsonValue::as_str),
            Some("rejected")
        );
        assert_eq!(
            rej_json
                .as_object()
                .unwrap()
                .get("requires_full_receipt_validation")
                .and_then(JsonValue::as_bool),
            Some(true)
        );

        // Admitted when both features are explicitly allowed.
        let acc = run(&[
            "check-unstable-channel".into(),
            format!("--receipt={}", subject.display()),
            format!("--dep-receipt={}", dep_ok.display()),
            "--allow-anneal-unstable=dep_feat,mir_alloc".into(),
        ]);
        assert_eq!(acc.exit_code, 0);
        assert!(acc.stderr.is_none());
        let acc_json = parse_json(acc.stdout.as_deref().unwrap()).unwrap();
        assert_eq!(
            acc_json
                .as_object()
                .unwrap()
                .get("unstable_channel_verdict")
                .and_then(JsonValue::as_str),
            Some("admitted")
        );
        assert_eq!(
            acc_json.as_object().unwrap().get("stability_channel").and_then(JsonValue::as_str),
            Some("unstable")
        );

        // Subject lacking `source: "dependency"` for dep feature fails closed.
        let missing_dep_src = run(&[
            "check-unstable-channel".into(),
            "--receipt".into(),
            subject_no_dep_src.display().to_string(),
            "--dep-receipt".into(),
            dep_ok.display().to_string(),
            "--allow-anneal-unstable=dep_feat".into(),
        ]);
        assert_eq!(missing_dep_src.exit_code, 1);
        assert!(missing_dep_src.stderr.unwrap().contains("source `dependency`"));

        // Uncovered dependency feature fails closed with exit 1.
        let uncov = run(&[
            "check-unstable-channel".into(),
            "--receipt".into(),
            subject.display().to_string(),
            "--dep-receipt".into(),
            dep_missing.display().to_string(),
            "--allow-anneal-unstable=dep_feat,mir_alloc,uncovered_feat".into(),
        ]);
        assert_eq!(uncov.exit_code, 1);
        assert!(uncov.stderr.unwrap().contains("not folded into subject receipt"));

        // Failed, tainted, and unallowed `candidate_features` receipts all fail
        // closed without an allowlist.
        for path in [&failed, &tainted, &ref_cand] {
            let res = run(&[
                "check-unstable-channel".into(),
                "--receipt".into(),
                path.display().to_string(),
            ]);
            assert_eq!(res.exit_code, 1, "expected rejection for {}", path.display());
            let parsed = parse_json(res.stdout.as_deref().unwrap()).unwrap();
            assert_eq!(
                parsed
                    .as_object()
                    .unwrap()
                    .get("unstable_channel_verdict")
                    .and_then(JsonValue::as_str),
                Some("rejected")
            );
        }

        // Receipt v3 `candidate_features: ["refinement"]` (including as a
        // dependency receipt) is admitted when explicitly allowlisted.
        let ref_ok = run(&[
            "check-unstable-channel".into(),
            "--receipt".into(),
            ref_cand.display().to_string(),
            "--dep-receipt".into(),
            ref_cand.display().to_string(),
            "--allow-anneal-unstable=refinement".into(),
        ]);
        assert_eq!(ref_ok.exit_code, 0);
        let ref_ok_json = parse_json(ref_ok.stdout.as_deref().unwrap()).unwrap();
        assert_eq!(
            ref_ok_json
                .as_object()
                .unwrap()
                .get("unstable_channel_verdict")
                .and_then(JsonValue::as_str),
            Some("admitted")
        );
        assert_eq!(
            ref_ok_json.as_object().unwrap().get("stability_channel").and_then(JsonValue::as_str),
            Some("unstable")
        );

        // Empty JSON object and malformed observed field fail closed (exit 2).
        for path in [&empty_obj, &malformed] {
            let res = run(&[
                "check-unstable-channel".into(),
                "--receipt".into(),
                path.display().to_string(),
            ]);
            assert_eq!(res.exit_code, 2, "expected exit 2 for {}", path.display());
        }

        // Empty `--allow-anneal-unstable=` fails closed (exit 2).
        let empty_allow = run(&[
            "check-unstable-channel".into(),
            "--receipt".into(),
            subject.display().to_string(),
            "--allow-anneal-unstable=".into(),
        ]);
        assert_eq!(empty_allow.exit_code, 2);

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_argv_returns_usage_exit_code_without_panicking() {
        use std::os::unix::ffi::OsStringExt as _;

        let res = run_os(&[OsString::from_vec(vec![0xff])]);
        assert_eq!(res.exit_code, 2);
        assert!(res.stderr.unwrap().contains("UTF-8"));
    }
}
