// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use anneal_itree_diff::{
    corpus::{curated_corpus, filter_corpus_cases},
    fuzzer::{FuzzStep, generate_fuzz_batch},
    load_fuzz_programs_from_dir, load_fuzz_seeds_from_dir,
    mir_eval_adapter::{parse_mir_eval_output, parse_mir_eval_output_with_expected_args},
    miri_runner::{
        detect_authenticated_miri_ub_line, detect_miri_ub_line, parse_miri_run_output,
        parse_miri_run_output_authenticated, parse_miri_run_output_with_expected_args,
    },
    outcome::{IntKind, TerminalOutcome},
    spec::ReturnShape,
    trace_observer::{PRE_ABORT_JSON_PREFIX, PRE_ENTRY_JSON_PREFIX},
};
use serde_json::json;
use tempfile::TempDir;

fn miri_summary() -> String {
    json!({"$message_type": "diagnostic", "level": "error", "message": "aborting due to 1"})
        .to_string()
}

fn miri_ub_stderr(token_where: &str, token: &str, with_help: bool, with_summary: bool) -> String {
    let span_f =
        if token_where == "span" { format!("{token}/main.rs") } else { "src/main.rs".into() };
    let child_m = if token_where == "child_msg" {
        format!("caused Undefined Behavior at {token}")
    } else {
        "performed an invalid operation, and caused Undefined Behavior".into()
    };
    let child_f =
        if token_where == "child_span" { format!("{token}/dep.rs") } else { "src/dep.rs".into() };
    let rend = if token_where == "rendered" { format!("err at {token}") } else { "err".into() };
    let children = if with_help {
        json!([{"level": "help", "message": child_m, "spans": [{"file_name": child_f}]}])
    } else {
        json!([])
    };
    let diag = json!({
        "$message_type": "diagnostic",
        "level": "error",
        "message": "Undefined Behavior: dangling deref",
        "spans": [{"file_name": span_f}],
        "children": children,
        "rendered": rend,
    });
    let ub = format!("eprint_prefix{diag}");
    if with_summary { format!("{ub}\n{}", miri_summary()) } else { ub }
}

#[test]
fn miri_json_ub_detection_and_token_authentication_edges() {
    let spoof = "error: Undefined Behavior: fake\nerror: aborting due to 1 previous error\n";
    assert_eq!(detect_miri_ub_line(spoof), None);

    let stderr_ok = miri_ub_stderr("span", "tok123", true, true);
    let stderr_space = miri_ub_stderr("rendered", "tok 123", true, true);
    assert_eq!(detect_authenticated_miri_ub_line(&stderr_space, Some(" ")), None);
    assert_eq!(detect_miri_ub_line(&miri_ub_stderr("span", "tok123", true, false)), None);
    assert_eq!(detect_miri_ub_line(&miri_ub_stderr("span", "tok123", false, true)), None);
    assert_eq!(detect_authenticated_miri_ub_line(&stderr_ok, Some("wrong")), None);

    let help_msg = "performed an invalid operation, and caused Undefined Behavior";
    let warn_diag = json!({
        "$message_type": "diagnostic", "level": "warning",
        "message": "Undefined Behavior: warn",
        "children": [{"level": "help", "message": help_msg}],
    });
    assert_eq!(detect_miri_ub_line(&format!("{warn_diag}\n{}", miri_summary())), None);

    for loc in ["span", "child_msg", "child_span", "rendered"] {
        let diag = miri_ub_stderr(loc, "tok123", true, true);
        if loc != "child_msg" {
            let line = detect_authenticated_miri_ub_line(&diag, Some("tok123")).unwrap();
            assert_eq!(line, "error: Undefined Behavior: dangling deref");
        } else {
            // Token-in-child-msg still needs Miri's help phrase.
            assert_eq!(detect_authenticated_miri_ub_line(&diag, Some("tok123")), None);
            let combined_diag = json!({
                "$message_type": "diagnostic", "level": "error",
                "message": "Undefined Behavior: x",
                "children": [{"level": "help", "message": format!("{help_msg} ({loc} tok123)")}],
            });
            let combined = format!("{combined_diag}\n{}", miri_summary());
            assert!(detect_authenticated_miri_ub_line(&combined, Some("tok123")).is_some());
        }
    }
}

#[test]
fn miri_run_output_ub_abort_and_error_classification_edges() {
    let ub_err = miri_ub_stderr("span", "tok_run", true, true);
    let pre_entry = format!("{PRE_ENTRY_JSON_PREFIX}{{\"boundary_slots\":[[1,2]]}}\n");
    let ub_ok = parse_miri_run_output_authenticated(
        "miri",
        Some(1),
        None,
        &pre_entry,
        &ub_err,
        12,
        Some(1),
        Some("tok_run"),
    );
    assert!(ub_ok.tool_error.is_none() && ub_ok.entry_mem_digest.is_some());
    assert!(matches!(ub_ok.outcome, TerminalOutcome::FaultUb { .. }));

    let ub_missing_required_pre_entry = parse_miri_run_output_with_expected_args(
        "miri",
        Some(1),
        None,
        "other\n",
        &ub_err,
        5,
        Some(1),
    );
    assert!(
        ub_missing_required_pre_entry.tool_error.as_deref().unwrap().contains("UB output missing")
    );

    let ub_no_expected = parse_miri_run_output("miri", Some(1), None, "", &ub_err, 5);
    assert!(ub_no_expected.tool_error.is_none() && ub_no_expected.entry_mem_digest.is_none());

    let bad_zero = parse_miri_run_output("miri", Some(0), None, "not_trace\n", "", 3);
    assert!(bad_zero.tool_error.as_deref().unwrap().contains("missing"));

    let pre_abort = format!(
        "{PRE_ABORT_JSON_PREFIX}{{\"outcome_kind\":\"aborted\",\"ret\":null,\
         \"boundary_slots\":[[1],[48]],\"caller_locals_preserved\":true,\
         \"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\
         \"violations\":[],\"events\":[]}}\n"
    );
    let sig_abt =
        parse_miri_run_output_with_expected_args("miri", None, Some(6), &pre_abort, "", 7, Some(1));
    assert!(sig_abt.tool_error.is_none());
    assert!(matches!(sig_abt.outcome, TerminalOutcome::Aborted { .. }));

    let abt_diag = json!({
        "$message_type": "diagnostic", "level": "error",
        "message": "abnormal termination: program aborted execution",
        "spans": [{"file_name": "tok_abt/a.rs"}],
    });
    let diag_abt_stderr = format!("{abt_diag}\n{}", miri_summary());
    let diag_abt = parse_miri_run_output_authenticated(
        "miri",
        Some(101),
        None,
        &pre_abort,
        &diag_abt_stderr,
        9,
        Some(1),
        Some("tok_abt"),
    );
    assert!(diag_abt.tool_error.is_none());
    assert!(matches!(diag_abt.outcome, TerminalOutcome::Aborted { .. }));

    let bad_tok_abt = parse_miri_run_output_authenticated(
        "miri",
        Some(101),
        None,
        &pre_abort,
        &diag_abt_stderr,
        9,
        Some(1),
        Some("wrong_tok"),
    );
    assert!(bad_tok_abt.tool_error.as_deref().unwrap().contains("Miri failed"));
}

#[test]
fn corpus_dir_loading_symlinks_validation_and_filtering_edges() {
    assert!(load_fuzz_programs_from_dir(Path::new("")).unwrap_err().contains("non-empty"));
    let tmp = TempDir::new().unwrap();
    let missing = tmp.path().join("does_not_exist");
    assert!(load_fuzz_programs_from_dir(&missing).unwrap_err().contains("read corpus dir"));
    let reg_file = tmp.path().join("not_a_dir");
    fs::write(&reg_file, "x").unwrap();
    assert!(
        load_fuzz_programs_from_dir(&reg_file)
            .unwrap_err()
            .contains("must be a regular non-symlink directory")
    );

    let seeds = generate_fuzz_batch(7, 3);
    let good_dir = tmp.path().join("good");
    fs::create_dir_all(good_dir.join("ignored_subdir.json")).unwrap();
    fs::write(good_dir.join("a_single.json"), serde_json::to_string(&seeds[0]).unwrap()).unwrap();
    fs::write(good_dir.join("b_arr.json"), serde_json::to_string(&[&seeds[1]]).unwrap()).unwrap();
    let ndj = format!("\n   \n{}\n", serde_json::to_string(&seeds[2]).unwrap());
    fs::write(good_dir.join("c_lines.ndjson"), ndj).unwrap();
    fs::write(good_dir.join("d_note.txt"), "ignored").unwrap();
    let loaded = load_fuzz_programs_from_dir(&good_dir).unwrap();
    assert_eq!(loaded, seeds);
    let lowered = load_fuzz_seeds_from_dir(&good_dir).unwrap();
    assert_eq!(
        lowered.iter().map(|c| c.id.as_str()).collect::<Vec<_>>(),
        ["fuzz_s7_i000", "fuzz_s7_i001", "fuzz_s7_i002"]
    );

    #[cfg(unix)]
    {
        let link_dir = tmp.path().join("link_dir");
        std::os::unix::fs::symlink(&good_dir, &link_dir).unwrap();
        assert!(
            load_fuzz_programs_from_dir(&link_dir)
                .unwrap_err()
                .contains("must be a regular non-symlink directory")
        );
        let sym_entry_dir = tmp.path().join("sym_entry");
        fs::create_dir(&sym_entry_dir).unwrap();
        std::os::unix::fs::symlink(good_dir.join("a_single.json"), sym_entry_dir.join("s.json"))
            .unwrap();
        assert!(
            load_fuzz_programs_from_dir(&sym_entry_dir)
                .unwrap_err()
                .contains("must not be a symlink")
        );
    }

    let bad_jsonl_dir = tmp.path().join("bad_jsonl");
    fs::create_dir(&bad_jsonl_dir).unwrap();
    fs::write(bad_jsonl_dir.join("s.jsonl"), "\n{bad_json}\n").unwrap();
    let line_err = load_fuzz_programs_from_dir(&bad_jsonl_dir).unwrap_err();
    assert!(line_err.contains("s.jsonl:2 as FuzzProgram"));

    let mut invalid = seeds[1].clone();
    invalid.steps.push(FuzzStep::BoundedLoop { iters: 99, step_imm: 1 });
    let bad_arr_dir = tmp.path().join("bad_arr");
    fs::create_dir(&bad_arr_dir).unwrap();
    fs::write(bad_arr_dir.join("arr.json"), serde_json::to_string(&[&seeds[0], &invalid]).unwrap())
        .unwrap();
    assert!(load_fuzz_programs_from_dir(&bad_arr_dir).unwrap_err().contains("invalid seed array"));

    let dup_dir = tmp.path().join("dup");
    fs::create_dir(&dup_dir).unwrap();
    fs::write(dup_dir.join("one.json"), serde_json::to_string(&seeds[0]).unwrap()).unwrap();
    fs::write(dup_dir.join("two.jsonl"), serde_json::to_string(&seeds[0]).unwrap()).unwrap();
    assert!(
        load_fuzz_programs_from_dir(&dup_dir)
            .unwrap_err()
            .contains("duplicate corpus FuzzProgram case_id `fuzz_s7_i000`")
    );

    let full = curated_corpus();
    assert_eq!(filter_corpus_cases(full.clone(), None).unwrap().len(), full.len());
    let zero_err = filter_corpus_cases(full.clone(), Some("definitely_absent_case")).unwrap_err();
    assert!(zero_err.contains("matched 0 cases"));
    let sub = filter_corpus_cases(full, Some("cat1_")).unwrap();
    assert!(sub.len() >= 2 && sub.iter().all(|c| c.id.contains("cat1_")));
}

#[test]
fn mir_eval_protocol_exit_codes_json_and_slot_edges() {
    let sc = json!({"kind": "scalar", "value": {"width": "i16", "signed": false, "bits": "4660"}});
    let ret_val = json!({"kind": "returned", "value": {"kind": "returned", "ret": sc}});
    let (ret_s, slots_s) = (
        json!({"outcome": ret_val}).to_string(),
        json!({"outcome": ret_val, "boundary_slots": [[1], [16, 52, 18]]}).to_string(),
    );
    let (ret_json, ret_slots_json) = (ret_s.as_str(), slots_s.as_str());
    let unw_json = r#"{"outcome":{"kind":"returned","value":{"kind":"unwound"}}}"#;
    let abt_json = r#"{"outcome":{"kind":"aborted","value":null}}"#;
    let ub_json = r#"{"outcome":{"kind":"fault","value":{"kind":"undefined","reason":"oob"}}}"#;
    let unsup_json =
        r#"{"outcome":{"kind":"fault","value":{"kind":"unsupported","reason":"asm"}}}"#;
    let fuel_json = r#"{"outcome":{"kind":"out_of_fuel"}}"#;
    let bad_fault = r#"{"outcome":{"kind":"fault","value":{"kind":"panic","reason":"x"}}}"#;

    let shape = ReturnShape::Scalar { kind: IntKind::U16 };
    let post_only = parse_mir_eval_output(Some(0), ret_json, "", 10);
    assert!(
        post_only.tool_error.is_none()
            && post_only.post_only_mem_digest
            && post_only.entry_mem_digest.is_none()
    );
    assert!(matches!(post_only.outcome, TerminalOutcome::Returned { .. }));

    let with_slots = parse_mir_eval_output_with_expected_args(
        Some(0),
        ret_slots_json,
        "",
        100,
        10,
        Some(&shape),
        Some(1),
    );
    assert!(
        with_slots.tool_error.is_none()
            && !with_slots.post_only_mem_digest
            && with_slots.entry_mem_digest.is_some()
    );

    let slot_err = parse_mir_eval_output_with_expected_args(
        Some(0),
        ret_slots_json,
        "",
        100,
        10,
        Some(&shape),
        Some(2),
    );
    assert!(slot_err.tool_error.as_deref().unwrap().contains("boundary_slots count mismatch"));

    assert!(
        parse_mir_eval_output(Some(1), ret_json, "fail", 1)
            .tool_error
            .as_deref()
            .unwrap()
            .contains("unexpected exit code")
    );
    assert!(
        parse_mir_eval_output(None, ret_json, "sig", 1)
            .tool_error
            .as_deref()
            .unwrap()
            .contains("unexpected exit code")
    );
    assert!(
        parse_mir_eval_output(Some(0), "{bad", "", 1)
            .tool_error
            .as_deref()
            .unwrap()
            .contains("malformed JSON")
    );
    assert!(
        parse_mir_eval_output(Some(2), bad_fault, "", 1)
            .tool_error
            .as_deref()
            .unwrap()
            .contains("unknown fault kind")
    );

    for (code, json, needle) in [
        (2, ret_json, "protocol mismatch: Returned JSON with exit code Some(2)"),
        (2, unw_json, "protocol mismatch: Unwound JSON with exit code Some(2)"),
        (0, abt_json, "protocol mismatch: Aborted JSON with exit code Some(0)"),
        (0, ub_json, "protocol mismatch: undefined JSON with exit code Some(0)"),
        (2, unsup_json, "protocol mismatch: unsupported JSON with exit code Some(2)"),
        (0, fuel_json, "protocol mismatch: OutOfFuel JSON with exit code Some(0)"),
    ] {
        let res = parse_mir_eval_output(Some(code), json, "", 4);
        assert!(
            res.tool_error.as_deref().unwrap().contains(needle),
            "missing `{needle}` in {:?}",
            res.tool_error
        );
    }

    assert!(matches!(
        parse_mir_eval_output(Some(4), abt_json, "", 1).outcome,
        TerminalOutcome::Aborted { .. }
    ));
    assert!(matches!(
        parse_mir_eval_output(Some(2), ub_json, "", 1).outcome,
        TerminalOutcome::FaultUb { .. }
    ));
    assert!(matches!(
        parse_mir_eval_output(Some(3), unsup_json, "", 1).outcome,
        TerminalOutcome::CaptureRefused { .. }
    ));
    let div = parse_mir_eval_output_with_expected_args(Some(3), fuel_json, "", 777, 1, None, None);
    assert_eq!(div.outcome, TerminalOutcome::Diverged { fuel: 777 });
}
