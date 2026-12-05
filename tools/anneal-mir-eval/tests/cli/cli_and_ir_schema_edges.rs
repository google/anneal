// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    BinOp, Body, CaptureInput, FaultDetail, IntWidth, Mutability, Operand, PanicStrategy, Place,
    ProbeConfig, ProbeReport, ProjectionElem, Rvalue, Statement, StepEvent, TargetEndian,
    Terminator, TraceLocation, UnwindAction, Val, WitnessClass, eval_body_with_caller_mem,
    probe_body, probe_body_with_policy,
};
use serde::de::DeserializeOwned;
use serde_json::{Value, from_str};

use super::*;

static SEQ: AtomicU64 = AtomicU64::new(0);
struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("anneal-mir-{tag}-{}-{n}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        Self(d)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn de<T: DeserializeOwned>(s: &str) -> T {
    from_str(s).unwrap()
}

fn run_cli(args: &[&str]) -> (Option<i32>, String, String) {
    let o = Command::new(bin_path()).args(args).output().unwrap();
    (
        o.status.code(),
        String::from_utf8_lossy(&o.stdout).into(),
        String::from_utf8_lossy(&o.stderr).into(),
    )
}

fn assert_err(args: &[&str], code: i32, needle: &str) {
    let (c, _, err) = run_cli(args);
    assert!(c == Some(code) && err.contains(needle), "args={args:?} c={c:?} err={err}");
}

fn eval_rows(pp: &str, code: i32, check_err: bool, rows: &str) {
    for row in rows.lines().flat_map(|s| s.split(';')) {
        let p: Vec<&str> = row.split('|').collect();
        let (c, out, err) = run_cli(&["eval", pp, "--body", p[0], "--arg", p[1]]);
        assert!(c == Some(code) && if check_err { &err } else { &out }.contains(p[2]), "row={row}");
    }
}

fn manifest_str(endian: &str, extra: &str, bodies: &str) -> String {
    let (h, c) = ("c".repeat(64), if extra.is_empty() { "" } else { "," });
    format!(
        r#"{{"schema_version":5,"compiler":{{"commit":"01234567","version":"1.100.0",
"sysroot":"/sys","rustc_sha256":"{h}",
"driver":{{"linkage":"dynamic_dso","driver_sha256":"{h}","dso_digests":{{}}}}}},
"configuration":{{"crate_root":"src/lib.rs","crate_name":"demo","crate_type":"lib","panic":"unwind",
"edition":"2024","target":"x86_64-unknown-linux-gnu","cfg":[],"env":{{}},"opt_level":0,
"debug_assertions":false,"overflow_checks":true,"mir_preserve_ub":true,"pointer_bits":64,
"endian":"{endian}","declared_source_files":["src/lib.rs"]}},"source_files":[],"census":[],
"selected":[],"unsupported":[],"program":{{"scope":{{"kind":"crate"}},
"mir_profile_version":1{c}{extra},"bodies":[{bodies}]}}}}"#
    )
}

#[test]
fn cli_help_list_and_flag_validation_edges() {
    let dir = TempDir::new("flags");
    for args in [&[][..], &["-h"][..], &["--help"][..], &["help"][..]] {
        let (code, out, _) = run_cli(args);
        assert!(code == Some(0) && out.contains("anneal-mir-eval list") && out.contains("probe"));
    }
    assert_err(&["bogus"], 1, "Usage:");

    // Exercise `list` type formatting (plus bad `arg_count` / empty locals)
    // and `--json`.
    let lp_buf = dir.0.join("list.json");
    let rich = r#"{"scope":{"kind":"crate"},"pointer_width_bits":64,"mir_profile_version":2,
"entry_def_id":99,"bodies":[{"arg_count":13,"is_unsafe":false,"identity":"rust-path-v1::demo::dup",
"local_tys":[{"kind":"ordering"},{"kind":"bool"},{"kind":"char"},{"kind":"unit"},{"kind":"never"},
{"kind":"enum","id":7,"discr_width":"i8","discr_signed":false,"tag_repr":{"kind":"zero_sized"},
"discriminants":["0"]},{"kind":"overflow_pair","width":"i8","signed":false},{"kind":"tuple",
"fields":[{"kind":"bool"},{"kind":"char"}]},{"kind":"ref","mutability":"shared","pointee":{
"kind":"slice","elem":{"kind":"int","width":"i8","signed":false}}},{"kind":"ref","mutability":"mut",
"pointee":{"kind":"str"}},{"kind":"raw_ptr","mutability":"shared","pointee":{"kind":"range_to",
"elem":{"kind":"int","width":"isize","signed":false}}},{"kind":"raw_ptr","mutability":"mut",
"pointee":{"kind":"range_from","elem":{"kind":"int","width":"isize","signed":false}}},
{"kind":"range","elem":{"kind":"int","width":"i32","signed":true}},{"kind":"option",
"elem":{"kind":"array","elem":{"kind":"unsupported"},"len":4}}],
"blocks":[{"statements":[],"terminator":{"kind":"ret"}}]},{"arg_count":1,"is_unsafe":true,
"identity":"rust-path-v1::demo::dup","local_tys":[],"blocks":[{"statements":[],
"terminator":{"kind":"ret"}}]}]}"#;
    fs::write(&lp_buf, rich).unwrap();
    let lp = lp_buf.to_str().unwrap();

    let (lc, lout, _) = run_cli(&["list", lp]);
    assert_eq!(lc, Some(0));
    for s in [
        "bool, char, (), !, enum#7, (u8, bool), (bool, char)",
        "&[u8], &mut str, *const RangeTo<usize>, *mut RangeFrom<usize>",
        "Range<i32>, Option<[<unsupported>; 4]>) -> Ordering",
        "rust-path-v1::demo::dup() -> ? [unsafe=true",
    ] {
        assert!(lout.contains(s), "missing {s:?} in {lout}");
    }
    let (ljc, ljout, _) = run_cli(&["list", lp, "--json"]);
    assert!(ljc == Some(0) && de::<Value>(&ljout).as_array().unwrap().len() == 2);

    let (bu_p, bj_p, q_p) = (dir.0.join("b.bin"), dir.0.join("b.json"), dir.0.join("q.json"));
    fs::write(&bu_p, [0xff, 0xfe]).unwrap();
    fs::write(&bj_p, "{").unwrap();
    fs::write(&q_p, "{}").unwrap();
    let bu = bu_p.to_str().unwrap();
    let (dp, bj, qp) = (dir.0.to_str().unwrap(), bj_p.to_str().unwrap(), q_p.to_str().unwrap());
    let map = [("$P", lp), ("$B", bu), ("$D", dp), ("$J", bj), ("$Q", qp)];

    for row in "\
list==missing <capture.json>;list --json==missing <capture.json>;list $P --bogus==unexpected flag
list $P $P==unexpected flag;list $B==failed to read;list $D==failed to read;list $J==invalid JSON
eval==missing <capture.json>;eval $P --bogus==unknown flag;eval $P $P==unexpected positional
eval $P --fuel abc==invalid --fuel;eval $P --endian pdp==expected 'big' or 'little'
eval $P --strict-v1 --profile-v2==cannot combine --strict-v1
eval $P --profile-v2 --strict-v1==cannot combine --strict-v1
eval $P --body==missing value;eval $P --arg==missing value;eval $P --query==missing value
eval $P --fuel==missing value;eval $P --endian==missing value;probe $P --cases==missing value
probe $P --fuel==missing value;probe $P --seed==missing value;probe $P --endian==missing value
probe==missing <capture.json>;probe $P --bogus==unknown flag;probe $P $P==unexpected positional
probe $P --fuel abc==invalid --fuel;probe $P --endian pdp==expected 'big' or 'little'
probe $P --strict-v1 --profile-v2==cannot combine --strict-v1
probe $P --profile-v2 --strict-v1==cannot combine --strict-v1
eval $P --query $Q --arg 1==cannot combine --query
eval $P --arg 1 --query $Q==cannot combine --query
eval $P --body 0 --query $D==failed to read query;eval $P --body 0 --query $J==invalid query JSON
eval $P==default entry_def_id 99 out of bounds;eval $P --body 99==body index 99 out of bounds
eval $P --body missing==no body matching;eval $P --body demo::dup==ambiguous body selector
probe $P --cases abc==invalid --cases;probe $P --seed abc==invalid --seed"
        .lines()
        .flat_map(|s| s.split(';'))
    {
        let (a, m) = row.split_once("==").unwrap();
        let sub = |t| map.iter().find(|p| p.0 == t).map_or(t, |p| p.1);
        let v: Vec<&str> = a.split(' ').map(sub).collect();
        assert_err(&v, 1, m);
    }

    let v1_m = dir.0.join("v1_big.json");
    let ok_b = r#"{"arg_count":0,"is_unsafe":false,"identity":"ok","local_tys":[{"kind":"unit"}],
"blocks":[{"statements":[],"terminator":{"kind":"ret"}}]}"#;
    fs::write(&v1_m, manifest_str("big", "", ok_b)).unwrap();
    let v1p = v1_m.to_str().unwrap();
    assert_err(&["eval", v1p, "--profile-v2"], 3, "little-endian");
    assert_err(&["probe", v1p, "--profile-v2"], 3, "little-endian");
    assert_eq!(run_cli(&["eval", v1p, "--strict-v1", "--endian", "little"]).0, Some(0));
}

#[test]
fn cli_arg_prefixes_compound_types_and_exit_codes() {
    let dir = TempDir::new("args");
    let prog_p = dir.0.join("prog.json");
    let id_bodies: String = r#"id_bool|{"kind":"bool"};id_char|{"kind":"char"};
id_ord|{"kind":"ordering"};id_enum|{"kind":"enum","id":5,"discr_width":"i8","discr_signed":false,
"tag_repr":{"kind":"scalar","width":"i8","signed":false},"discriminants":["10","20"]};
id_rt|{"kind":"range_to","elem":{"kind":"int","width":"isize","signed":false}};
id_rf|{"kind":"range_from","elem":{"kind":"int","width":"isize","signed":false}};
id_bs|{"kind":"ref","mutability":"mut","pointee":{"kind":"slice",
"elem":{"kind":"int","width":"i8","signed":false}}};id_tup|{"kind":"tuple","fields":[]}"#
        .split(';')
        .map(|l| {
            let (n, t) = l.trim().split_once('|').unwrap();
            format!(
                r#"{{"arg_count":1,"is_unsafe":false,"identity":"{n}","local_tys":[{t},{t}],
"blocks":[{{"statements":[{{"kind":"assign","local":0,"value":{{"kind":"use",
"operand":{{"kind":"copy","local":1}}}}}}],"terminator":{{"kind":"ret"}}}}]}}"#
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let prog = format!(
        r#"{{"scope":{{"kind":"crate"}},"pointer_width_bits":64,"mir_profile_version":2,
"panic":"abort","has_local_panic_handler":false,"bodies":[{id_bodies},
{{"arg_count":1,"is_unsafe":false,"identity":"do_abort","local_tys":[{{"kind":"never"}},
{{"kind":"ref","mutability":"shared","pointee":{{"kind":"str"}}}}],"blocks":[{{"statements":[],
"terminator":{{"kind":"core_call","op":{{"kind":"panic_abort"}},"args":[{{"kind":"copy",
"local":1}}],"dst":{{"local":0,"projection":[]}},"unwind":"terminate"}}}}]}},
{{"arg_count":1,"is_unsafe":false,"identity":"raw_deref","local_tys":[{{"kind":"int",
"width":"i32","signed":false}},{{"kind":"raw_ptr","mutability":"mut","pointee":{{"kind":"int",
"width":"i32","signed":false}}}}],"blocks":[{{"statements":[{{"kind":"assign","local":0,
"value":{{"kind":"use","operand":{{"kind":"copy","local":1,"projection":[{{"kind":"deref"}}]}}}}}}],
"terminator":{{"kind":"ret"}}}}]}}]}}"#
    );
    fs::write(&prog_p, prog).unwrap();
    let pp = prog_p.to_str().unwrap();

    let ok_r = "\
id_bool|true|RETURNED true;id_bool|0|RETURNED false;id_char|0x41|RETURNED 'A'
id_char|U+1F600|RETURNED '\u{1f600}';id_ord|-1|RETURNED Ordering::Less
id_ord|Equal|RETURNED Ordering::Equal;id_ord|greater|RETURNED Ordering::Greater
id_enum|variant:0|RETURNED enum#5::v0(discr=10);id_enum|v1|RETURNED enum#5::v1(discr=20)
id_enum|0x14|RETURNED enum#5::v1(discr=20);id_rt|..7|RETURNED ..7;id_rf|9..|RETURNED 9..
id_bs|bytes:1,0xff|RETURNED slice(alloc#2+0, len=2);id_bs|bytes:|RETURNED slice(alloc#2+0, len=0)";
    eval_rows(pp, 0, false, ok_r);

    let extra = ["eval", pp, "--body", "id_bool", "--arg", "bool:1", "--arg", "u8:0xFF"];
    assert_eq!(run_cli(&extra).0, Some(3));
    let err_r = "\
id_bool|maybe|expected bool;id_char|U+D800|Unicode scalar;id_char|ab|expected single char
id_ord|eq|expected Ordering;id_enum|v99|out of bounds;id_enum|vbad|invalid enum variant
id_enum|7|not declared;id_bs|bytes:256|out of range;id_bs|1,2|expected byte slice
id_tup|()|pass --query;id_bool|u16:65536|out of range;id_bool|i8:128|out of range
id_bool|i8:-129|out of range;id_bool|u32:-1|invalid unsigned;id_bool|u32:0xzz|invalid unsigned hex
id_bool|i32:0xgg|invalid signed hex;id_bool|char:U+D800|Unicode scalar";
    eval_rows(pp, 1, true, err_r);
    assert_err(&["eval", pp, "--body", "id_bool", "--arg", "1", "--arg", "5"], 1, "cannot infer");

    // Exit `4` for `Aborted` via `--query`, plus `probe` reporting `ABORTED`,
    // `caller_allocs=`, `COUNTEREXAMPLE`, and deterministic `--seed`.
    let qp = dir.0.join("abort_q.json");
    let q_json = r#"{"args":[{"kind":"slice_ptr","value":{"ptr":{"alloc_id":2,"offset_bytes":0,
"width":"isize"},"len":2}}],"caller_mem":{"allocations":[{"alloc_id":2,"align_log2":0,
"mutability":"shared","bytes":[{"kind":"init","byte":104,"prov":null},
{"kind":"init","byte":105,"prov":null}],"live":true}]}}"#;
    fs::write(&qp, q_json).unwrap();
    let qps = qp.to_str().unwrap();
    let (ca, aout, _) = run_cli(&["eval", pp, "--body", "do_abort", "--query", qps, "--trace"]);
    assert!(ca == Some(4) && aout.contains("ABORTED (panic abort) @ bb0:term"));
    assert!(aout.contains("step   0:"), "{aout}");

    let (pa, pa_out, _) = run_cli(&["probe", pp, "--body", "do_abort", "--cases", "4"]);
    assert!(pa == Some(3) && pa_out.contains("ABORTED args=(slice(addr=0x1, len=0)) @ bb0:term"));
    assert!(pa_out.contains("caller_allocs=1"), "{pa_out}");
    let (pr, pr_out, _) =
        run_cli(&["probe", pp, "--body", "raw_deref", "--seed", "77", "--cases", "12"]);
    assert!(pr == Some(2) && pr_out.contains("COUNTEREXAMPLE"));
    let (_, pj1, _) =
        run_cli(&["probe", pp, "--body", "raw_deref", "--seed", "77", "--cases", "12", "--json"]);
    let (_, pj2, _) =
        run_cli(&["probe", pp, "--body", "raw_deref", "--seed", "77", "--cases", "12", "--json"]);
    assert_eq!(pj1, pj2);
}

#[test]
fn ir_schema_v5_manifest_and_program_validation_edges() {
    for row in "\
[1]::top-level JSON object;{::invalid JSON;{\"schema_version\":\"5\"}::unsigned integer
{\"schema_version\":4}::unsupported capture schema_version 4
{\"pointer_width_bits\":64,\"bodies\":[]}::pointer_width_bits and mir_profile_version
{\"mir_profile_version\":1,\"bodies\":[]}::pointer_width_bits and mir_profile_version
{\"pointer_width_bits\":64,\"mir_profile_version\":1}::invalid MIR program JSON"
        .lines()
        .flat_map(|s| s.split(';'))
    {
        let (bad, needle) = row.split_once("::").unwrap();
        assert!(CaptureInput::from_json_str(bad).unwrap_err().contains(needle), "bad={bad}");
    }
    let unit_b = r#"{"arg_count":0,"is_unsafe":false,"identity":"f","local_tys":[{"kind":"unit"}],
"blocks":[{"statements":[],"terminator":{"kind":"ret"}}]}"#;
    for row in "\
\"pointer_width_bits\":32::pointer width mismatch
\"overflow_checks\":false::overflow_checks mismatch
\"panic\":\"abort\"::panic strategy mismatch;\"panic\":\"bogus\"::invalid capture manifest"
        .lines()
        .flat_map(|s| s.split(';'))
    {
        let (extra, needle) = row.split_once("::").unwrap();
        let r = CaptureInput::from_json_str(&manifest_str("little", extra, unit_b));
        assert!(r.unwrap_err().contains(needle));
    }
    let m_ok = manifest_str("little", "", unit_b);
    let CaptureInput::Manifest(pm) = CaptureInput::from_json_str(&m_ok).unwrap() else {
        panic!("expected manifest");
    };
    let pc = pm.to_program();
    assert!(pc.pointer_width_bits == 64 && pc.overflow_checks && pc.panic == PanicStrategy::Unwind);
    assert_eq!(pm.into_program().pointer_width_bits, 64);

    for ok_ua in r#""continue";"unreachable";"terminate";{"kind":"continue"}
{"kind":"unreachable"};{"kind":"terminate"};{"kind":"cleanup","block":3}"#
        .lines()
        .flat_map(|s| s.split(';'))
    {
        let ua: UnwindAction = de(ok_ua);
        assert_eq!(ua, de(&serde_json::to_string(&ua).unwrap()));
    }
    for bad_ua in r#""cleanup";{};{"kind":"continue","block":1};{"kind":"unreachable","block":1}
{"kind":"terminate","block":1};{"kind":"cleanup"};{"kind":"unknown"}
{"kind":"continue","kind":"terminate"};{"kind":"cleanup","block":1,"block":2}
{"kind":"continue","extra":1}"#
        .lines()
        .flat_map(|s| s.split(';'))
    {
        assert!(from_str::<UnwindAction>(bad_ua).is_err(), "bad_ua={bad_ua}");
    }

    let term_ok: Terminator =
        de(r#"{"kind":"switch_int","operand":{"kind":"constant","ty":{"kind":"int","width":"i128",
"signed":false},"lit":{"kind":"scalar","bits":"340282366920938463463374607431768211455"}},
"targets":[[42,0],["340282366920938463463374607431768211455",1]],"otherwise":0}"#);
    let term_bad = r#"{"kind":"switch_int","operand":{"kind":"constant","ty":{"kind":"bool"},
"lit":{"kind":"scalar","bits":"340282366920938463463374607431768211456"}},
"targets":[],"otherwise":0}"#;
    assert!(matches!(term_ok, Terminator::SwitchInt { .. }));
    assert!(from_str::<Terminator>(term_bad).is_err());

    let b: Body =
        de(r#"{"arg_count":9,"is_unsafe":false,"local_tys":[{"kind":"unit"}],"blocks":[]}"#);
    assert!(b.param_tys().is_none() && Body { arg_count: usize::MAX, ..b }.param_tys().is_none());
    assert_eq!(IntWidth::I128.mask(), u128::MAX);
    assert!(BinOp::ShlUnchecked.is_shift() && BinOp::ShlUnchecked.is_unchecked());
    assert!(BinOp::AddWithOverflow.is_overflowing());
    assert_eq!(Operand::CopyPlace { place: Place::local(1) }.as_place(), Some((1, &[][..], false)));
    let ap = Statement::AssignPlace { place: Place::local(0), value: Rvalue::Unsupported };
    assert!(ap.as_assign().is_some());
    let f: ProjectionElem = de(r#"{"kind":"field","field_idx":2,"ty":{"kind":"unit"}}"#);
    assert!(matches!(f, ProjectionElem::Field { field_idx: 2, .. }));
    assert_eq!(de::<Mutability>(r#""not""#), Mutability::Shared);
}

#[test]
fn counterexample_probe_trace_location_and_candidate_edges() {
    let prog: Program =
        de(r#"{"scope":{"kind":"crate"},"pointer_width_bits":64,"mir_profile_version":2,
"panic":"abort","has_local_panic_handler":false,"bodies":[
{"arg_count":1,"is_unsafe":false,"identity":"never_opt_ref","local_tys":[{"kind":"unit"},
{"kind":"option","elem":{"kind":"ref","mutability":"shared","pointee":{"kind":"never"}}}],
"blocks":[{"statements":[],"terminator":{"kind":"ret"}}]},
{"arg_count":1,"is_unsafe":false,"identity":"tuple_refs","local_tys":[{"kind":"unit"},
{"kind":"tuple","fields":[{"kind":"ref","mutability":"shared","pointee":{"kind":"slice",
"elem":{"kind":"int","width":"i32","signed":false}}},{"kind":"option","elem":{"kind":"ref",
"mutability":"shared","pointee":{"kind":"str"}}}]}],"blocks":[{"statements":[],
"terminator":{"kind":"ret"}}]},{"arg_count":1,"is_unsafe":false,"identity":"raw_deref",
"local_tys":[{"kind":"int","width":"i32","signed":false},{"kind":"raw_ptr","mutability":"mut",
"pointee":{"kind":"int","width":"i32","signed":false}}],"blocks":[{"statements":[{
"kind":"assign","local":0,"value":{"kind":"use","operand":{"kind":"copy","local":1,
"projection":[{"kind":"deref"}]}}}],"terminator":{"kind":"ret"}}]},
{"arg_count":2,"is_unsafe":true,"identity":"bad_arity","local_tys":[{"kind":"unit"}],
"blocks":[{"statements":[],"terminator":{"kind":"ret"}}]}]}"#);

    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let r_oob = probe_body(&prog, 99, &ProbeConfig::default(), &cfg);
    assert!(r_oob.unsupported_param_shape && r_oob.unsupported_count == 1);

    let pcfg_a = ProbeConfig { max_cases: 24, fuel: 1000, seed: 1234 };
    assert_eq!(probe_body(&prog, 0, &pcfg_a, &cfg).returned_count, 1);
    let r1_a = probe_body(&prog, 1, &pcfg_a, &cfg);
    assert!(r1_a == probe_body(&prog, 1, &pcfg_a, &cfg) && r1_a.returned_count == 24);
    let r2_ub = probe_body(&prog, 2, &pcfg_a, &cfg);
    assert!(r2_ub.replayable_ub_count > 0 && r2_ub.cases_run <= 24);
    let wc = r2_ub.first_replayable_undefined.as_ref().and_then(|c| c.witness_class);
    assert_eq!(wc, Some(WitnessClass::ReplayableMiriUb));
    let z = ProbeConfig { max_cases: 0, ..pcfg_a };
    assert_eq!(probe_body(&prog, 1, &z, &cfg).cases_run, 0);

    let r3 = probe_body_with_policy(&prog, 3, &pcfg_a, &cfg, true);
    assert!(r3.unsupported_count == 1 && !r3.skipped_unsafe);
    assert!(ProbeReport::skipped_unsafe_body(9, "u".into()).skipped_unsafe);

    let ok_ret =
        eval_body_with_caller_mem(&prog, 0, &[Val::OptionVal(None)], Default::default(), 10, &cfg);
    assert!(trace_location(&prog, &ok_ret).is_none());
    let empty_loc: TraceLocation =
        de(r#"{"step":0,"def_id":1,"is_sysroot":true,"body_identity":null,
"block_idx":0,"stmt_idx":0,"is_terminator":false,"kind":"entry"}"#);
    assert_eq!(format!("{empty_loc}"), "sysroot entry");
    let ev: StepEvent = de(r#"{"step":0,"def_id":99,"block_idx":0,"stmt_idx":0,"kind":"eval"}"#);
    let mut oob = ok_ret;
    (oob.body_id, oob.outcome, oob.events) =
        (99, Outcome::Fault(FaultDetail::unsupported("x")), vec![ev]);
    assert!(trace_location(&prog, &oob).is_none());
}
