// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `miri_runner` return/stderr parsing, sysroot validation and
//! offline cache promotion, litmus harness checks, and Stage-2 fuzz batch
//! compilation/runtime bisection.

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use anneal_differential_tests::{
    corpus::LitmusCase,
    r#gen::{GenCategory, GenExpr, GenProgram, GenType},
    miri_runner::{MiriSession, parse_miri_ret_line},
    rustc_runner::FuzzExecCase,
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

#[cfg(unix)]
const RUSTC_STUB_SH: &str = r#"#!/bin/sh
set -eu
for arg in "$@"; do
    [ "$arg" = "-vV" ] && {
        echo "rustc 1.98.0-nightly (abcdef123456 2026-05-31)"
        echo "commit-hash: abcdef1234567890"
        echo "host: x86_64-unknown-linux-gnu"; exit 0
    }
done
crate_name=""; src_path=""; out_path=""; prev=""
for arg in "$@"; do
    case "$prev" in
        --crate-name) crate_name="$arg"; prev=""; continue ;;
        -o) out_path="$arg"; prev=""; continue ;;
    esac
    case "$arg" in --crate-name|-o) prev="$arg" ;; *.rs) src_path="$arg" ;; esac
done
fail_err() { echo "$1" >&2; exit 1; }
chk_err() { if grep -q "$1" "$src_path"; then fail_err "$2"; fi; }
if [ -n "$src_path" ] && [ -f "$src_path" ]; then
    if [ "$crate_name" = "bridge" ]; then
        expected_fn="pub fn call_case_0"
        case "$src_path" in
            */fuzz/b/bridge.rs|*/slice/b/bridge.rs) expected_fn="pub fn call_fuzz_case_0" ;;
        esac
        grep -q "extern crate corpus;" "$src_path" && grep -q "$expected_fn" "$src_path" \
            || fail_err "error: bridge missing extern crate corpus or $expected_fn"
    elif [ "$crate_name" = "corpus" ]; then
        chk_err "TRIGGER_CORPUS_COMPILE_ERR" "error[E0308]: simulated corpus compile failure"
        case "$src_path" in
            */fuzz/c/corpus.rs)
                chk_err "fn fn_cmp_s(" "error[E0308]: single batch compile diagnostic"
                chk_err "fn fn_pair_bad(" "error[E0308]: pair batch compile diagnostic"
                grep -q "fn fn_glob_0(" "$src_path" && grep -q "fn fn_glob_1(" "$src_path" \
                    && fail_err "error: internal compiler error: simulated batch ICE" ;;
            */slice/c/corpus.rs)
                chk_err "fn fn_cmp_s(" "error[E0308]: unexpected slice compile call"
                grep -q "fn fn_pair_bad(" "$src_path" && grep -q "fn fn_pair_ok(" "$src_path" \
                    && fail_err "error: internal compiler error: unsplit slice ICE"
                chk_err "fn fn_pair_bad(" "error[E0308]: standalone fn_pair_bad diagnostic" ;;
        esac
    fi
fi
[ -n "$out_path" ] && : > "$out_path"
exit 0
"#;

#[cfg(unix)]
const CARGO_STUB_SH: &str = r#"#!/bin/sh
set -eu
mkdir -p "$MIRI_SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/lib"
: > "$MIRI_SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/lib/libstd.rlib"
exit 0
"#;

#[cfg(unix)]
const MIRI_STUB_SH: &str = r#"#!/bin/sh
set -eu
harness=""; prev=""; args_after=""; seen_sep=0; sel=""
for arg in "$@"; do
    if [ "$seen_sep" -eq 1 ]; then args_after="$args_after $arg"; sel="$arg"; continue
    elif [ "$arg" = "--" ]; then seen_sep=1; continue; fi
    case "$prev" in -L|--extern|--sysroot|-C|-Z|--target|--edition) prev=""; continue ;; esac
    case "$arg" in
        -L|--extern|--sysroot|-C|-Z|--target|--edition) prev="$arg" ;;
        *.rs) harness="$arg" ;;
    esac
done
tok=$(sed -n 's/.*ANNEAL_MIRI_RUN:\([0-9a-f]*\):.*/\1/p' "$harness" | head -n1 || true)
[ -z "$tok" ] && tok=$(sed -n \
    's/.*ANNEAL_MIRI_RET:\([0-9a-f]*\)=.*/\1/p' "$harness" | head -n1 || true)
fn_for() {
    sed -n "s/.*ANNEAL_MIRI_RUN:${tok}:$1:\([A-Za-z0-9_]*\).*/\1/p" "$harness" | head -n1
}
emit_ub() {
    printf '%s\n' '{"$message_type":"diagnostic","level":"error","message":'\
'"Undefined Behavior: hit","spans":[{"file_name":"/tmp/work/h/harness.rs"}'"$1"'],'\
'"children":[],"rendered":"r"}' >&2
    printf '%s\n' '{"$message_type":"diagnostic","level":"error","message":'\
'"aborting due to 1 previous error","spans":[],"children":[],"rendered":"a"}' >&2
    exit 1
}
case "$args_after" in
    *" __BATCH__ "*)
        case "$args_after" in
            *" extra_dup_b1 "*)
                echo "ANNEAL_MIRI_RUN:${tok}:extra_dup_b1:fn_extra_b1"
                echo "ANNEAL_MIRI_RUN:${tok}:extra_dup_b2:fn_extra_b2"
                echo "ANNEAL_MIRI_CASE:${tok}:extra_dup_b1:BOOL:true"
                echo "ANNEAL_MIRI_CASE:${tok}:extra_dup_b2:BOOL:true"
                echo "ANNEAL_MIRI_CASE:${tok}:extra_dup_extra:BOOL:true"; exit 0 ;;
            *" rt_bi_0 "*) echo "partial batch output missing second case"; exit 0 ;;
            *" cln_bi_0 "*) echo "error[E0308]: clean chunk compile diag" >&2; exit 1 ;;
            *)
                for cid in $args_after; do
                    [ "$cid" = "__BATCH__" ] && continue
                    echo "ANNEAL_MIRI_RUN:${tok}:${cid}:$(fn_for "$cid")"
                    echo "ANNEAL_MIRI_CASE:${tok}:${cid}:BOOL:true"
                done
                exit 0 ;;
        esac ;;
esac
case "$harness" in
    */fuzz/h/harness.rs)
        case "$sel" in
            fb_runtime_forged) echo "error: Undefined Behavior: plain forged text" >&2; exit 1 ;;
            rt_bi_0|rt_bi_1|iso_0|iso_1|iso_2|iso_3|iso_4)
                echo "error[E0308]: shared harness compile failure for $sel" >&2; exit 1 ;;
            fb_exit0_toolerr) echo "missing ret markers"; exit 0 ;;
            fb_global_ice) echo "error: internal compiler error: global shared ICE" >&2; exit 1 ;;
        esac ;;
    */slice/h/harness.rs)
        corpus_rs="${harness%/h/harness.rs}/c/corpus.rs"
        case "$sel" in iso_*) grep -q "fn fn_${sel}(" "$corpus_rs" || {
            echo "error[E0308]: mismatched slice corpus missing fn_${sel}" >&2; exit 1; } ;; esac
        echo "ANNEAL_MIRI_RUN:${tok}:${sel}:$(fn_for "$sel")"
        echo "ANNEAL_MIRI_CASE:${tok}:${sel}:BOOL:true"
        echo "ANNEAL_MIRI_RET:${tok}=BOOL:true"; exit 0 ;;
esac
case "$sel" in
    extra_dup_b1|extra_dup_b2)
        echo "ANNEAL_MIRI_RUN:${tok}:${sel}:$(fn_for "$sel")"
        echo "ANNEAL_MIRI_CASE:${tok}:${sel}:INT:u32:42"
        echo "ANNEAL_MIRI_RET:${tok}=INT:u32:42"; exit 0 ;;
    js_wrong_exit) printf 'thread '\''main'\'' panicked at x.rs:1:1:\nexplicit\n' >&2; exit 102 ;;
    js_no_panic_101) printf 'error: unsupported abort\n' >&2; exit 101 ;;
    js_valid_panic_101) printf 'thread '\''main'\'' panicked at x.rs:1:1:\nok\n' >&2; exit 101 ;;
    do_benign_note)
        printf 'note: ordinary non-fatal note\n' >&2
        printf '%s\n' '{"$message_type":"diagnostic","level":"note","message":"note"}' >&2
        printf 'thread '\''main'\'' panicked at x.rs:1:1:\nok\n' >&2; exit 101 ;;
    do_forged_unsup)
        printf 'error: unsupported operation: fake\n'\
'thread '\''main'\'' panicked at x.rs:1:1:\n' >&2; exit 101 ;;
    do_forged_ice)
        printf 'error: internal compiler error: fake\n'\
'thread '\''main'\'' panicked at x.rs:1:1:\n' >&2; exit 101 ;;
    do_bad_abort_msg)
        printf '%s\n' '{"$message_type":"diagnostic","level":"error","message":'\
'"failed near previous error","spans":[],"children":[],"rendered":"e"}' >&2
        emit_ub "" ;;
    span:*) emit_ub ",{\"file_name\":\"${sel#span:}\"}" ;;
    lc_pass_u32)
        grep -q "ANNEAL_MIRI_RET:${tok}=INT:u32:" "$harness" \
            && { echo "ANNEAL_MIRI_RET:${tok}=INT:u32:7"; exit 0; }
        echo "ANNEAL_MIRI_RET:${tok}=MISSING_PRINT"; exit 0 ;;
    *)
        fn_name=$(fn_for "$sel")
        [ -n "$fn_name" ] && echo "ANNEAL_MIRI_RUN:${tok}:${sel}:${fn_name}"
        [ -n "$fn_name" ] && echo "ANNEAL_MIRI_CASE:${tok}:${sel}:BOOL:true"
        echo "ANNEAL_MIRI_RET:${tok}=BOOL:true"; exit 0 ;;
esac
"#;

#[cfg(unix)]
fn write_exec(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt as _;

    fs::create_dir_all(path.parent().expect("parent")).expect("create bin parent");
    fs::write(path, body).expect("write executable stub");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod 755");
}

#[cfg(unix)]
fn create_stub_sysroot(root: &Path, rustc_body: &str) -> PathBuf {
    let sys = root.join("rust_sysroot");
    write_exec(&sys.join("bin/rustc"), rustc_body);
    write_exec(&sys.join("bin/cargo"), CARGO_STUB_SH);
    write_exec(&sys.join("bin/miri"), MIRI_STUB_SH);
    write_exec(&sys.join("bin/cargo-miri"), "#!/bin/sh\nexit 0\n");
    fs::create_dir_all(sys.join("lib/rustlib/src/rust/library/vendor")).expect("vendor dir");
    sys
}

fn mk_litmus(id: &str, src: &Path, expected_return: Option<MirValue>) -> LitmusCase {
    LitmusCase {
        id: id.to_owned(),
        source_rel: PathBuf::from("corpus.rs"),
        source_abs: src.to_path_buf(),
        function: "entry".to_owned(),
        category: "edge".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: Vec::new(),
        expected_return,
        fuel: 16,
    }
}

fn mk_gen_program(case_id: &str, fn_name: &str) -> GenProgram {
    GenProgram {
        case_id: case_id.to_owned(),
        fn_name: fn_name.to_owned(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: Vec::new(),
        locals: Vec::new(),
        body: Vec::new(),
        ret_ty: GenType::Bool,
        ret_expr: GenExpr::Lit(MirValue::Bool { value: true }),
        fuel: 16,
    }
}

fn mk_fuzz_case(case_id: &str, fn_name: &str, expected_clean_batch: bool) -> FuzzExecCase {
    FuzzExecCase {
        case_id: case_id.to_owned(),
        fn_name: fn_name.to_owned(),
        args: Vec::new(),
        ret_shape: MirValue::Bool { value: true },
        fuel: 16,
        expected_clean_batch,
    }
}

#[test]
fn parse_miri_ret_line_false_bool_and_overflow_arms() {
    assert_eq!(parse_miri_ret_line("BOOL:false"), Ok(MirValue::Bool { value: false }));
    assert_eq!(
        parse_miri_ret_line("OVF:u8:7:false"),
        Ok(MirValue::OverflowPair { int_kind: IntKind::U8, bits: 7, overflow: false }),
    );
}

#[cfg(unix)]
#[test]
fn miri_sysroot_validation_version_probe_and_file_cache_replacement() {
    let tmp = tempfile::tempdir().expect("tempdir");

    // 1. ANNEAL_MIRI_SYSROOT with lib/ but missing lib/rustlib/ fails cleanly.
    let good_sys = create_stub_sysroot(tmp.path(), RUSTC_STUB_SH);
    let bad_miri_sys = tmp.path().join("bad_miri_sys");
    fs::create_dir_all(bad_miri_sys.join("lib")).expect("create lib/");
    let cache = tmp.path().join("cache");
    let err_missing_rustlib = MiriSession::prepare_with_env(&good_sys, &cache, |k| {
        (k == "ANNEAL_MIRI_SYSROOT").then(|| bad_miri_sys.as_os_str().to_owned())
    })
    .unwrap_err();
    assert!(
        err_missing_rustlib.contains("does not contain `lib/rustlib`"),
        "expected lib/rustlib error, got: {err_missing_rustlib}",
    );

    // 2. Failing `rustc -vV` must report `-vV failed`, not missing commit-hash.
    let bad_vv_root = tmp.path().join("bad_vv");
    let bad_vv_sys = create_stub_sysroot(&bad_vv_root, "#!/bin/sh\nexit 1\n");
    let err_vv = MiriSession::prepare_with_env(&bad_vv_sys, &cache, |_| None).unwrap_err();
    assert!(err_vv.contains("-vV` failed"), "expected rustc -vV error, got: {err_vv}");

    // 3. Replace cached miri-sysroot dir with a regular file -> clean rebuild.
    let _first = MiriSession::prepare_with_env(&good_sys, &cache, |_| None).expect("initial prep");
    let cached_entry = fs::read_dir(&cache)
        .expect("read cache")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| {
            p.is_dir()
                && p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("miri-sysroot-"))
        })
        .expect("expected cached miri-sysroot-* directory");
    fs::remove_dir_all(&cached_entry).expect("remove cached dir");
    fs::write(&cached_entry, b"stale non-dir").expect("plant regular file at cache target");

    let rebuilt = MiriSession::prepare_with_env(&good_sys, &cache, |_| None)
        .expect("prepare_with_env must replace non-dir file cleanly");
    assert!(rebuilt.miri_sysroot.is_dir(), "rebuilt miri_sysroot must be a directory");
}

#[cfg(unix)]
#[test]
fn miri_litmus_json_stderr_origins_and_harness_return_edges() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let sys = create_stub_sysroot(tmp.path(), RUSTC_STUB_SH);
    let session =
        MiriSession::prepare_with_env(&sys, &tmp.path().join("cache"), |_| None).expect("prep");

    let good_corpus = tmp.path().join("corpus.rs");
    fs::write(&good_corpus, "pub fn entry() -> u32 { 7 }\n").expect("write corpus");

    let u32_ret = Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 });
    let mut cases: Vec<LitmusCase> = [
        "js_wrong_exit",
        "js_no_panic_101",
        "js_valid_panic_101",
        "do_benign_note",
        "do_forged_unsup",
        "do_forged_ice",
        "do_bad_abort_msg",
        "span:src/harness_alt.rs",
        "span:fuzz_miri_harness_0.rs",
        "span:sec_0/helper.rs",
        "span:tmp/sec_1/helper.rs",
        "span:src/lib.rs",
    ]
    .into_iter()
    .map(|id| mk_litmus(id, &good_corpus, None))
    .collect();
    cases.push(mk_litmus("lc_pass_u32", &good_corpus, u32_ret));
    let res = session.run_cases(&cases).expect("run_cases");

    for tool_err_id in ["js_wrong_exit", "js_no_panic_101"] {
        assert!(matches!(res[tool_err_id], ObservedOutcome::ToolError { .. }), "{tool_err_id}");
    }
    for panic_id in ["js_valid_panic_101", "do_benign_note"] {
        assert!(matches!(res[panic_id], ObservedOutcome::Panic { .. }), "{panic_id}");
    }
    let assert_tool_err = |map: &BTreeMap<String, ObservedOutcome>, id: &str, needle: &str| {
        assert!(
            matches!(&map[id], ObservedOutcome::ToolError { detail } if detail.contains(needle)),
            "expected ToolError containing {needle:?} for {id}, got {:?}",
            map[id],
        );
    };
    for forged in ["do_forged_unsup", "do_forged_ice"] {
        assert_tool_err(&res, forged, "unauthenticated plain-text diagnostic");
    }
    assert_tool_err(&res, "do_bad_abort_msg", "schema/origin check");
    for bad_span in [
        "span:src/harness_alt.rs",
        "span:fuzz_miri_harness_0.rs",
        "span:sec_0/helper.rs",
        "span:tmp/sec_1/helper.rs",
    ] {
        assert_tool_err(&res, bad_span, "does not match isolated harness path");
    }
    assert!(matches!(res["span:src/lib.rs"], ObservedOutcome::UndefinedBehavior { .. }));
    assert_eq!(
        res["lc_pass_u32"],
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 7 } }
    );

    // Trigger compile failure inside compile_isolated_miri_group.
    let bad_corpus = tmp.path().join("bad_corpus.rs");
    fs::write(&bad_corpus, "// TRIGGER_CORPUS_COMPILE_ERR\n").expect("write bad corpus");
    let bad_res = session.run_cases(&[mk_litmus("bad_c", &bad_corpus, None)]).expect("bad group");
    assert_tool_err(&bad_res, "bad_c", "simulated corpus compile failure");
}

#[cfg(unix)]
fn run_fuzz_specs(
    session: &MiriSession,
    specs: &[(&str, bool)],
) -> BTreeMap<String, (ObservedOutcome, Option<String>)> {
    let progs: Vec<GenProgram> =
        specs.iter().map(|(id, _)| mk_gen_program(id, &format!("fn_{id}"))).collect();
    let prog_refs: Vec<&GenProgram> = progs.iter().collect();
    let cases: Vec<FuzzExecCase> =
        specs.iter().map(|(id, clean)| mk_fuzz_case(id, &format!("fn_{id}"), *clean)).collect();
    let mut source = progs[0].render_standalone();
    for prog in &progs[1..] {
        source.push_str(&prog.render_fn_item());
    }
    session.run_fuzz_crate_with_evidence_until(&source, &prog_refs, &cases, None).expect("fuzz")
}

#[cfg(unix)]
#[test]
fn miri_fuzz_batch_compilation_isolation_runtime_bisect_and_fallback_edges() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let sys = create_stub_sysroot(tmp.path(), RUSTC_STUB_SH);
    let session =
        MiriSession::prepare_with_env(&sys, &tmp.path().join("cache"), |_| None).expect("prep");
    let bool_true = ObservedOutcome::Returned { value: MirValue::Bool { value: true } };

    // 1. run_fuzz_batch and run_fuzz_batch_until return non-empty results.
    let single_case = vec![mk_fuzz_case("b1", "fn_b1", true)];
    let single_src = "pub fn fn_b1() -> bool { true }\n";
    assert_eq!(session.run_fuzz_batch(single_src, &single_case).expect("batch")["b1"], bool_true);
    assert_eq!(
        session.run_fuzz_batch_until(single_src, &single_case, None).expect("until")["b1"],
        bool_true
    );

    // 2. Single-program compile diagnostic must NOT enter slice bisection.
    let single_res = run_fuzz_specs(&session, &[("cmp_s", true)]);
    assert!(matches!(
        single_res["cmp_s"].0,
        ObservedOutcome::ToolError { ref detail }
            if detail.contains("single batch compile diagnostic")
    ));

    // 3. Pair compile split (`mid = len / 2`) isolates good case without ICE.
    let pair_res = run_fuzz_specs(&session, &[("pair_bad", true), ("pair_ok", true)]);
    assert!(matches!(pair_res["pair_bad"].0, ObservedOutcome::ToolError { .. }));
    assert_eq!(pair_res["pair_ok"].0, bool_true);

    // 4. Global compile ICE stops bisection immediately (both fail).
    let global_res = run_fuzz_specs(&session, &[("glob_0", true), ("glob_1", true)]);
    assert!(matches!(
        global_res["glob_0"].0,
        ObservedOutcome::ToolError { ref detail } if detail.contains("simulated batch ICE")
    ));
    assert!(matches!(global_res["glob_1"].0, ObservedOutcome::ToolError { .. }));

    // 5. 5 isolated cases (>4 workers) + 1 clean case test chunk indexing.
    let mixed_specs = [
        ("cln_mix", true),
        ("iso_0", false),
        ("iso_1", false),
        ("iso_2", false),
        ("iso_3", false),
        ("iso_4", false),
    ];
    let mixed_res = run_fuzz_specs(&session, &mixed_specs);
    for idx in 0..5 {
        assert_eq!(mixed_res[&format!("iso_{idx}")].0, bool_true, "iso_{idx} fallback failed");
    }

    // 6. Clean chunk bisection (len=3) & runtime bisection fallback.
    let clean_bisect =
        run_fuzz_specs(&session, &[("cln_bi_0", true), ("cln_bi_1", true), ("cln_bi_2", true)]);
    for idx in 0..3 {
        assert_eq!(clean_bisect[&format!("cln_bi_{idx}")].0, bool_true, "cln_bi_{idx} failed");
    }
    let runtime_bisect = run_fuzz_specs(&session, &[("rt_bi_0", true), ("rt_bi_1", true)]);
    assert_eq!(runtime_bisect["rt_bi_0"].0, bool_true);
    assert_eq!(runtime_bisect["rt_bi_1"].0, bool_true);

    // 7. Extra bogus ANNEAL_MIRI_CASE line rejects batch to single-case run.
    let dup_cases = [
        mk_fuzz_case("extra_dup_b1", "fn_extra_b1", true),
        mk_fuzz_case("extra_dup_b2", "fn_extra_b2", true),
    ];
    let dup_src = "pub fn fn_extra_b1() -> bool { true }\npub fn fn_extra_b2() -> bool { true }\n";
    let dup_res = session.run_fuzz_batch(dup_src, &dup_cases).expect("dup batch reject");
    assert_eq!(
        dup_res["extra_dup_b1"],
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U32, bits: 42 } }
    );

    // 8. Standalone fallback guards: exit=0, global ICE, forged runtime UB.
    for case_id in ["fb_exit0_toolerr", "fb_global_ice", "fb_runtime_forged"] {
        let res = run_fuzz_specs(&session, &[(case_id, false)]);
        assert!(
            matches!(res[case_id].0, ObservedOutcome::ToolError { .. }),
            "{case_id}: {:?}",
            res[case_id].0
        );
    }
}
