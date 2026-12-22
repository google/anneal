// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `load_fuzz_programs_from_dir`,
//! `load_fuzz_seeds_from_dir`, and `itree-diff` CLI binary preflight, output
//! collision guards, and `--no-miri --no-lean` telemetry emission.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use anneal_itree_diff::{
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    load_fuzz_programs_from_dir, load_fuzz_seeds_from_dir,
    spec::CaseCategory,
    telemetry::{ALPHA_BANNER_DEFAULT, SEMANTIC_DETAIL_SCHEMA, TRUST_TIER_DEFAULT},
    workspace_anneal_root,
};
use serde_json::Value;

fn itree_diff_bin() -> &'static str {
    env!("CARGO_BIN_EXE_itree-diff")
}

fn sample_prog(seed: u64, index: usize, imm: u32) -> FuzzProgram {
    FuzzProgram {
        seed,
        index,
        input_x: 11,
        input_y: 7,
        steps: vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm }],
        applied_mutators: Vec::new(),
    }
}

fn prog_json(seed: u64, index: usize, imm: u32) -> String {
    serde_json::to_string(&sample_prog(seed, index, imm)).unwrap()
}

fn assert_load_err(path: &Path, needle: &str) {
    let err = load_fuzz_programs_from_dir(path).unwrap_err();
    assert!(err.contains(needle), "{}: expected {needle:?} in {err}", path.display());
}
fn run_cli(anneal_root: &Path, args: &[&str]) -> Output {
    Command::new(itree_diff_bin())
        .env_remove("ANNEAL_CORPUS_DIR")
        .env_remove("ANNEAL_ITREE_REQUIRE_MIRI")
        .env_remove("ANNEAL_ITREE_CACHE_DIR")
        .env_remove("ANNEAL_ROOT")
        .arg("--anneal-root")
        .arg(anneal_root)
        .args(args)
        .output()
        .expect("spawn itree-diff CLI binary")
}

fn create_tmp_root() -> (tempfile::TempDir, PathBuf) {
    let tmp = tempfile::tempdir().expect("create tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    (tmp, base)
}

#[test]
fn load_fuzz_programs_rejects_empty_non_dir_symlinks_and_malformed_json() {
    let (_tmp, base) = create_tmp_root();

    assert_load_err(Path::new(""), "non-empty");
    assert_load_err(&base.join("does_not_exist"), "read corpus dir");

    let regular_file = base.join("not_a_dir.json");
    fs::write(&regular_file, "{}").unwrap();
    assert_load_err(&regular_file, "regular non-symlink directory");

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let real_dir = base.join("real_seeds");
        fs::create_dir_all(real_dir.join("nested")).unwrap();
        let sym_dir = base.join("sym_seeds");
        symlink(&real_dir, &sym_dir).unwrap();
        assert_load_err(&sym_dir, "regular non-symlink directory");
        assert_load_err(&sym_dir.join("nested"), "regular non-symlink directory");

        let entry_dir = base.join("dir_with_sym_seed");
        fs::create_dir_all(&entry_dir).unwrap();
        let outside_seed = base.join("outside.json");
        fs::write(&outside_seed, prog_json(1, 0, 3)).unwrap();
        symlink(&outside_seed, entry_dir.join("linked.json")).unwrap();
        assert_load_err(&entry_dir, "must not be a symlink");
    }

    // Empty corpus dir with ignored non-seed files returns an empty list.
    let ignored_dir = base.join("ignored_only");
    fs::create_dir_all(ignored_dir.join("subdir.json")).unwrap();
    fs::write(ignored_dir.join("notes.txt"), "not json").unwrap();
    assert!(load_fuzz_programs_from_dir(&ignored_dir).unwrap().is_empty());

    // `bad_callee.ndjson`, malformed `.json` / `.jsonl`, and duplicate IDs.
    let bad_loop = serde_json::to_string(&FuzzProgram {
        steps: vec![FuzzStep::BoundedLoop { iters: 0, step_imm: 1 }],
        ..sample_prog(9, 0, 1)
    })
    .unwrap();
    let bad_line = format!("{}\n{{bad\n", prog_json(10, 0, 1));
    let bad_callee = serde_json::to_string(&FuzzProgram {
        steps: vec![FuzzStep::HelperCall { callee_idx: 3, bias: 1 }],
        ..sample_prog(11, 0, 1)
    })
    .unwrap();
    let bad_cases: [(&str, &str, &str); 5] = [
        ("bad.json", "{not_json", "parse seed"),
        ("bad_arr.json", "[{\"seed\":1}]", "parse seed array"),
        ("bad_loop.json", &bad_loop, "BoundedLoop"),
        ("bad_line.jsonl", &bad_line, "parse seed"),
        ("bad_callee.ndjson", &bad_callee, "HelperCall"),
    ];
    for (fname, content, needle) in bad_cases {
        let dir = base.join(format!("bad_{fname}"));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join(fname), content).unwrap();
        assert_load_err(&dir, needle);
    }

    let dup_dir = base.join("dup_case_id");
    fs::create_dir_all(&dup_dir).unwrap();
    fs::write(dup_dir.join("a.json"), prog_json(42, 7, 1)).unwrap();
    fs::write(dup_dir.join("b.jsonl"), prog_json(42, 7, 2)).unwrap();
    assert_load_err(&dup_dir, "duplicate corpus FuzzProgram case_id");
}

#[test]
fn load_fuzz_programs_sorts_deterministically_and_lowers_seeds() {
    let (_tmp, base) = create_tmp_root();
    let dir = base.join("sorted_seeds");
    fs::create_dir_all(&dir).unwrap();

    let p1 = prog_json(100, 0, 11);
    let p2a = prog_json(100, 1, 22);
    let p2b = prog_json(100, 2, 33);
    let p3 =
        serde_json::to_string(&vec![sample_prog(100, 3, 44), sample_prog(100, 4, 55)]).unwrap();

    fs::write(dir.join("01_single.json"), p1).unwrap();
    fs::write(dir.join("02_batch.jsonl"), format!("\n{p2a}\n  \n{p2b}\n")).unwrap();
    fs::write(dir.join("03_array.json"), p3).unwrap();

    let progs = load_fuzz_programs_from_dir(&dir).unwrap();
    assert_eq!(progs.iter().map(|p| p.index).collect::<Vec<_>>(), vec![0, 1, 2, 3, 4]);

    let lowered = load_fuzz_seeds_from_dir(&dir).unwrap();
    let ids: Vec<&str> = lowered.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(
        ids,
        vec![
            "fuzz_s100_i000",
            "fuzz_s100_i001",
            "fuzz_s100_i002",
            "fuzz_s100_i003",
            "fuzz_s100_i004"
        ],
    );
    assert!(lowered.iter().all(|c| c.category == CaseCategory::FuzzGenerated));
}

#[test]
fn cli_binary_preflight_validation_rejects_bad_flags_aliases_and_empty_dir() {
    let (_tmp, base) = create_tmp_root();
    let root = workspace_anneal_root().expect("locate anneal root");
    let seed_dir = base.join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    let seed_file = seed_dir.join("seed.json");
    let seed_text = prog_json(0xCAFE, 0, 5);
    fs::write(&seed_file, &seed_text).unwrap();

    let seed_s = seed_dir.to_str().unwrap();
    let kb_out = base.join("known_bugs.json");
    let detail_out = base.join("detail.jsonl");
    let witness_dir = base.join("witnesses");
    let kb_s = kb_out.to_str().unwrap();
    let detail_s = detail_out.to_str().unwrap();
    let wit_s = witness_dir.to_str().unwrap();

    let cases: &[(&[&str], &str)] = &[
        (&["--fuzz", "0", "--no-miri", "--no-lean"], "--fuzz count must be >= 1"),
        (&["--shrink", "--no-miri", "--no-lean"], "--shrink requires"),
        (&["--fuzz", "1", "--witness-dir", wit_s, "--no-miri"], "--witness-dir requires"),
        (
            &[
                "--corpus-dir",
                seed_s,
                "--repo",
                "work/customer/private.git",
                "--known-bugs-out",
                kb_s,
                "--no-miri",
                "--no-lean",
            ],
            "invalid --repo override",
        ),
        (
            &[
                "--corpus-dir",
                seed_s,
                "--branch",
                "main extra",
                "--semantics-detail-out",
                detail_s,
                "--no-miri",
                "--no-lean",
            ],
            "invalid --branch override",
        ),
    ];
    for (args, needle) in cases {
        let out = run_cli(&root, args);
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "args={args:?}: stderr={stderr}");
    }
    assert!(!kb_out.exists());
    assert!(!detail_out.exists());

    // Colliding report paths fail with exit 2 without touching sentinels.
    let shared = base.join("shared.json");
    let alias = base.join("sub").join("..").join("shared.json");
    fs::write(&shared, "keep-sentinel\n").unwrap();
    let collide_out = run_cli(
        &root,
        &[
            "--corpus-dir",
            seed_s,
            "--json-report",
            shared.to_str().unwrap(),
            "--known-bugs-out",
            alias.to_str().unwrap(),
            "--no-miri",
            "--no-lean",
        ],
    );
    assert_eq!(collide_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&collide_out.stderr).contains("collide"));
    assert_eq!(fs::read_to_string(&shared).unwrap(), "keep-sentinel\n");

    let seed_collide = run_cli(
        &root,
        &[
            "--corpus-dir",
            seed_s,
            "--json-report",
            seed_file.to_str().unwrap(),
            "--no-miri",
            "--no-lean",
        ],
    );
    assert_eq!(seed_collide.status.code(), Some(2));
    assert_eq!(fs::read_to_string(&seed_file).unwrap(), seed_text);

    // Empty `--corpus-dir` without `--corpus` or `--fuzz` fails with exit 2.
    let empty_dir = base.join("empty_seeds");
    fs::create_dir_all(&empty_dir).unwrap();
    let empty_out =
        run_cli(&root, &["--corpus-dir", empty_dir.to_str().unwrap(), "--no-miri", "--no-lean"]);
    assert_eq!(empty_out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&empty_out.stderr).contains("contained no supported seed programs")
    );

    // Invalid `--anneal-root` fails with exit 2.
    let bad_root = Command::new(itree_diff_bin())
        .args(["--anneal-root", base.to_str().unwrap(), "--no-miri", "--no-lean"])
        .output()
        .unwrap();
    assert_eq!(bad_root.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_root.stderr).contains("cannot locate anneal workspace"));
}

#[test]
fn cli_binary_corpus_dir_emits_report_and_telemetry_without_miri_or_lean() {
    let (_tmp, base) = create_tmp_root();
    let root = workspace_anneal_root().expect("locate anneal root");
    let seed_dir = base.join("seeds");
    fs::create_dir_all(&seed_dir).unwrap();
    // Include an unwind probe so no secondary metamorphic twin needs compiling.
    let seed = FuzzProgram {
        seed: 0x1234,
        index: 0,
        input_x: 9,
        input_y: 4,
        steps: vec![
            FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 3 },
            FuzzStep::UnwindProbe { trigger_unwind: true },
        ],
        applied_mutators: Vec::new(),
    };
    fs::write(seed_dir.join("seed.json"), serde_json::to_string(&seed).unwrap()).unwrap();

    let seed_s = seed_dir.to_str().unwrap();
    let cache_dir = base.join("cache");
    let cache_s = cache_dir.to_str().unwrap();
    let json_report = base.join("report.json");
    let detail_out = base.join("detail.jsonl");
    let kb_json_out = base.join("known_bugs.json");

    let out = run_cli(
        &root,
        &[
            "--corpus-dir",
            seed_s,
            "--cache-dir",
            cache_s,
            "--json-report",
            json_report.to_str().unwrap(),
            "--semantics-detail-out",
            detail_out.to_str().unwrap(),
            "--known-bugs-out",
            kb_json_out.to_str().unwrap(),
            "--repo",
            "google/zerocopy",
            "--branch",
            "unstable",
            "--env-profile",
            "ci-pure-rust",
            "--no-miri",
            "--no-lean",
        ],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "stdout={stdout}\nstderr={stderr}");
    assert!(stdout.contains("itree-diff summary: total=1"), "stdout={stdout}");

    let report: Value = serde_json::from_str(&fs::read_to_string(&json_report).unwrap()).unwrap();
    assert_eq!(report["miri_available"], false);
    assert_eq!(report["counts"]["total"], 1);
    assert_eq!(report["counts"]["degraded_no_miri"], 1);
    assert_eq!(report["counts"]["degraded_no_lean"], 0);
    assert_eq!(report["counts"]["expectation_mismatches"], 0);
    assert_eq!(report["counts"]["tool_error"], 0);
    assert_eq!(report["by_category"]["fuzz_generated"], 1);

    let detail_raw = fs::read_to_string(&detail_out).unwrap();
    let detail_lines: Vec<&str> = detail_raw.lines().collect();
    assert_eq!(detail_lines.len(), 1);
    let detail: Value = serde_json::from_str(detail_lines[0]).unwrap();
    assert_eq!(detail["schema"], SEMANTIC_DETAIL_SCHEMA);
    assert_eq!(detail["alpha_notice"], ALPHA_BANNER_DEFAULT);
    assert_eq!(detail["repo"], "google/zerocopy");
    assert_eq!(detail["branch"], "unstable");
    assert_eq!(detail["environment_profile"], "ci-pure-rust");
    assert_eq!(detail["trust_tier"], TRUST_TIER_DEFAULT);
    assert_eq!(detail["build_freshness"], "stale");
    assert_eq!(detail["overall_status"], "UNVERIFIED");
    assert_eq!(detail["differential_runs"][0]["suite"], "itree_diff_fuzz");
    assert_eq!(detail["differential_runs"][0]["compared_count"], 1);

    let kb: Value = serde_json::from_str(&fs::read_to_string(&kb_json_out).unwrap()).unwrap();
    assert_eq!(kb["schema"], "anneal-known-bugs/v1");
    assert_eq!(kb["alpha_notice"], ALPHA_BANNER_DEFAULT);
    assert_eq!(kb["repo"], "google/zerocopy");
    assert_eq!(kb["branch"], "unstable");
    assert_eq!(kb["build_freshness"], "stale");
    assert_eq!(kb["known_bugs"], Value::Array(Vec::new()));

    // Verify `.jsonl` `--known-bugs-out` emits a single empty summary line.
    let kb_jsonl_out = base.join("known_bugs.jsonl");
    let jsonl_run = run_cli(
        &root,
        &[
            "--corpus-dir",
            seed_s,
            "--cache-dir",
            cache_s,
            "--known-bugs-out",
            kb_jsonl_out.to_str().unwrap(),
            "--no-miri",
            "--no-lean",
        ],
    );
    assert_eq!(jsonl_run.status.code(), Some(0));
    let kb_raw = fs::read_to_string(&kb_jsonl_out).unwrap();
    let kb_lines: Vec<&str> = kb_raw.lines().collect();
    assert_eq!(kb_lines.len(), 1);
    let kb_summary: Value = serde_json::from_str(kb_lines[0]).unwrap();
    assert_eq!(kb_summary["schema"], "anneal-known-bugs/v1");
    assert_eq!(kb_summary["known_bugs"], Value::Array(Vec::new()));
}
