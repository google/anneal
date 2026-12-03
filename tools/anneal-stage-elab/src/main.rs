// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-external-crate CLI for `anneal-stage-elab`.

#![forbid(unsafe_code)]

use std::{ffi::OsString, fs, path::PathBuf, process::ExitCode};

use anneal_core_verified::read_regular_bounded;
use anneal_stage_elab::{
    CapturePhase, MAX_NDJSON_BYTES, RebaseTarget, ShardConfig, parse_captured_ndjson,
    stage_elaboration,
};

fn usage() -> &'static str {
    "usage: anneal-stage-elab --input <captured.ndjson> --out-dir <dir> \
     [--tu <tu>] [--phase single|pre|post] [--dep-pkg-key <C_...>] \
     [--import <Module>] [--max-decls-per-shard <N>] [--max-expr-nodes <N>] \
     [--shard-plan-out <path>]"
}

fn next_str(args: &mut impl Iterator<Item = OsString>, flag: &str) -> Result<String, String> {
    let raw = args.next().ok_or_else(|| format!("missing value for {flag}"))?;
    raw.into_string().map_err(|_| format!("non-UTF-8 argument for {flag}"))
}

fn set_once<T>(slot: &mut Option<T>, val: T, flag: &str) -> Result<(), (u8, String)> {
    if slot.is_some() {
        return Err((2, format!("duplicate flag `{flag}`")));
    }
    *slot = Some(val);
    Ok(())
}

fn run_with_args(args: impl IntoIterator<Item = OsString>) -> Result<(), (u8, String)> {
    let mut args = args.into_iter();
    let mut input: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut tu: Option<String> = None;
    let mut phase: Option<CapturePhase> = None;
    let mut dep_pkg_key: Option<String> = None;
    let mut extra_imports: Vec<String> = Vec::new();
    let mut max_decls: Option<usize> = None;
    let mut max_expr_nodes: Option<usize> = None;
    let mut shard_plan_out: Option<PathBuf> = None;

    while let Some(raw_flag) = args.next() {
        let flag = raw_flag.into_string().map_err(|_| (2, "non-UTF-8 CLI flag".to_owned()))?;
        match flag.as_str() {
            "--help" | "-h" => {
                println!("{}", usage());
                return Ok(());
            }
            "--input" => {
                let v = PathBuf::from(next_str(&mut args, "--input").map_err(|e| (2, e))?);
                set_once(&mut input, v, "--input")?;
            }
            "--out-dir" => {
                let v = PathBuf::from(next_str(&mut args, "--out-dir").map_err(|e| (2, e))?);
                set_once(&mut out_dir, v, "--out-dir")?;
            }
            "--tu" => {
                let v = next_str(&mut args, "--tu").map_err(|e| (2, e))?;
                set_once(&mut tu, v, "--tu")?;
            }
            "--phase" => {
                let s = next_str(&mut args, "--phase").map_err(|e| (2, e))?;
                let p = CapturePhase::parse(&s).map_err(|e| (2, e))?;
                set_once(&mut phase, p, "--phase")?;
            }
            "--dep-pkg-key" => {
                let v = next_str(&mut args, "--dep-pkg-key").map_err(|e| (2, e))?;
                set_once(&mut dep_pkg_key, v, "--dep-pkg-key")?;
            }
            "--import" => {
                extra_imports.push(next_str(&mut args, "--import").map_err(|e| (2, e))?);
            }
            "--max-decls-per-shard" => {
                let s = next_str(&mut args, "--max-decls-per-shard").map_err(|e| (2, e))?;
                let n =
                    s.parse().map_err(|_| (2, format!("invalid --max-decls-per-shard `{s}`")))?;
                set_once(&mut max_decls, n, "--max-decls-per-shard")?;
            }
            "--max-expr-nodes" => {
                let s = next_str(&mut args, "--max-expr-nodes").map_err(|e| (2, e))?;
                let n = s.parse().map_err(|_| (2, format!("invalid --max-expr-nodes `{s}`")))?;
                set_once(&mut max_expr_nodes, n, "--max-expr-nodes")?;
            }
            "--shard-plan-out" => {
                let v = PathBuf::from(next_str(&mut args, "--shard-plan-out").map_err(|e| (2, e))?);
                set_once(&mut shard_plan_out, v, "--shard-plan-out")?;
            }
            other => {
                return Err((2, format!("unknown argument `{other}`\n{}", usage())));
            }
        }
    }

    if dep_pkg_key.is_some() && (tu.is_some() || phase.is_some()) {
        return Err((
            2,
            format!("--dep-pkg-key cannot be combined with --tu or --phase\n{}", usage()),
        ));
    }

    let input = input.ok_or_else(|| (2, format!("missing --input\n{}", usage())))?;
    let out_dir = out_dir.ok_or_else(|| (2, format!("missing --out-dir\n{}", usage())))?;
    let default_cfg = ShardConfig::default();
    let config = ShardConfig {
        max_decls_per_shard: max_decls.unwrap_or(default_cfg.max_decls_per_shard),
        max_expr_nodes_per_shard: max_expr_nodes.unwrap_or(default_cfg.max_expr_nodes_per_shard),
    };
    let target = match dep_pkg_key {
        Some(pkg_key) => RebaseTarget::Dependency { pkg_key },
        None => RebaseTarget::Capture {
            tu: tu.unwrap_or_else(|| "main".to_owned()),
            phase: phase.unwrap_or(CapturePhase::Single),
        },
    };

    let bytes = read_regular_bounded(&input, MAX_NDJSON_BYTES).map_err(|e| (2, e))?;
    let text = String::from_utf8(bytes)
        .map_err(|e| (1, format!("{}: invalid UTF-8: {e}", input.display())))?;
    let parsed = parse_captured_ndjson(&text).map_err(|e| (1, e))?;
    let emitted =
        stage_elaboration(&parsed, &target, &extra_imports, config).map_err(|e| (1, e))?;

    for (rel, content) in &emitted.files {
        let dest = out_dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| (2, format!("cannot create {}: {e}", parent.display())))?;
        }
        fs::write(&dest, content)
            .map_err(|e| (2, format!("cannot write {}: {e}", dest.display())))?;
    }
    if let Some(plan_path) = shard_plan_out {
        if let Some(parent) = plan_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| (2, format!("cannot create {}: {e}", parent.display())))?;
        }
        fs::write(&plan_path, format!("{}\n", emitted.shard_plan.to_canonical_json()))
            .map_err(|e| (2, format!("cannot write {}: {e}", plan_path.display())))?;
    }
    Ok(())
}

fn main() -> ExitCode {
    match run_with_args(std::env::args_os().skip(1)) {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, msg)) => {
            eprintln!("anneal-stage-elab: {msg}");
            ExitCode::from(code)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{ffi::OsString, fs};

    use super::run_with_args;

    #[test]
    fn cli_emits_sharded_lean_and_shard_plan_and_rejects_bad_input() {
        let tmp =
            std::env::temp_dir().join(format!("anneal-stage-elab-cli-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();

        let input = tmp.join("captured.ndjson");
        let out_dir = tmp.join("out");
        let plan_path = tmp.join("shard_plan.json");
        let ndjson = [
            r#"{"meta":{"exporter":{"name":"anneal-lower","version":"0.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}"#,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"zero"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Captured"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"v"}}"#,
            r#"{"const":{"name":1,"us":[]},"ie":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n";
        fs::write(&input, ndjson).unwrap();

        run_with_args([
            OsString::from("--input"),
            input.as_os_str().to_owned(),
            OsString::from("--out-dir"),
            out_dir.as_os_str().to_owned(),
            OsString::from("--dep-pkg-key"),
            OsString::from("C_demo_0_1_0"),
            OsString::from("--shard-plan-out"),
            plan_path.as_os_str().to_owned(),
        ])
        .unwrap();
        assert!(out_dir.join("Deps/C_demo_0_1_0/Captured.lean").is_file());
        assert!(plan_path.is_file());

        // Malformed input returns exit code 1.
        let bad = tmp.join("bad.ndjson");
        fs::write(&bad, "{}\n").unwrap();
        let err = run_with_args([
            OsString::from("--input"),
            bad.as_os_str().to_owned(),
            OsString::from("--out-dir"),
            out_dir.as_os_str().to_owned(),
        ])
        .unwrap_err();
        assert_eq!(err.0, 1);

        // Unknown flag returns exit code 2.
        let usage_err = run_with_args([OsString::from("--bogus")]).unwrap_err();
        assert_eq!(usage_err.0, 2);

        // Combining `--dep-pkg-key` with `--tu` or `--phase` returns exit
        // code 2.
        let conflict_tu = run_with_args([
            OsString::from("--input"),
            input.as_os_str().to_owned(),
            OsString::from("--out-dir"),
            out_dir.as_os_str().to_owned(),
            OsString::from("--dep-pkg-key"),
            OsString::from("C_demo_0_1_0"),
            OsString::from("--tu"),
            OsString::from("other"),
        ])
        .unwrap_err();
        assert_eq!(conflict_tu.0, 2);
        assert!(conflict_tu.1.contains("cannot be combined"));

        let conflict_phase = run_with_args([
            OsString::from("--input"),
            input.as_os_str().to_owned(),
            OsString::from("--out-dir"),
            out_dir.as_os_str().to_owned(),
            OsString::from("--dep-pkg-key"),
            OsString::from("C_demo_0_1_0"),
            OsString::from("--phase"),
            OsString::from("post"),
        ])
        .unwrap_err();
        assert_eq!(conflict_phase.0, 2);

        // Duplicate single-valued flags return exit code 2.
        let dup_tu = run_with_args([
            OsString::from("--input"),
            input.as_os_str().to_owned(),
            OsString::from("--out-dir"),
            out_dir.as_os_str().to_owned(),
            OsString::from("--tu"),
            OsString::from("a"),
            OsString::from("--tu"),
            OsString::from("b"),
        ])
        .unwrap_err();
        assert_eq!(dup_tu.0, 2);
        assert!(dup_tu.1.contains("duplicate flag"));

        let _ = fs::remove_dir_all(&tmp);
    }
}
