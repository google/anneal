// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, fs, io::BufReader};

use cargo_anneal::ndjson_comparator::{
    CanonicalArena, ClosureEntry, NdjsonAuditVerdict, NdjsonTimingMs, PINNED_INIT_PRIMITIVES,
    SUPPORTED_EXPORT_FORMAT_VERSION, TargetOriginRole, build_nanoda_config_json, parse_ndjson_file,
    parse_ndjson_reader, render_leanexport_name, validate_ndjson_verdict,
};
use serde_json::json;
use sha2::{Digest as _, Sha256};

const META_OK: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"githash":"0000000000000000000000000000000000000000","version":"4.35.0"}}}"#,
);

fn base_verdict() -> NdjsonAuditVerdict {
    let h = "0".repeat(64);
    NdjsonAuditVerdict {
        audit_mode: "ndjson_comparator".to_owned(),
        theorem: "Proof.verify".to_owned(),
        canonical_root: "Trusted.MirSemantics.UnitTheorem".to_owned(),
        subject: "Captured.program".to_owned(),
        specification: "Spec.specs".to_owned(),
        graph: BTreeMap::from([
            ("Captured".to_owned(), vec![]),
            ("Spec".to_owned(), vec![]),
            ("Trusted.MirSemantics".to_owned(), vec![]),
        ]),
        expected: "Expected.claim".to_owned(),
        axioms: vec![],
        sorry_declarations: vec![],
        replay: true,
        exact_type: true,
        replayed_declarations: 6,
        expected_cone_declarations: 5,
        pinned_primitives_count: PINNED_INIT_PRIMITIVES.len(),
        sysroot_pinned_declarations: 0,
        expected_cone_sha256: h.clone(),
        proof_ndjson_sha256: h.clone(),
        init_primitives_sha256: h.clone(),
        sysroot_pins_sha256: h.clone(),
        leanexport_sha256: h.clone(),
        nanoda_bin_sha256: h.clone(),
        con_ron_sha256: h,
        con_leche_sha256: None,
        lean4lean_sha256: None,
        kernels_passed: vec!["nanoda_bin".to_owned(), "con-ron".to_owned()],
        kernels_skipped: vec![],
        paranoid_quorum: false,
        timing_ms: NdjsonTimingMs {
            init_primitives: 0,
            target_consts: 5,
            sysroot_pins: 5,
            export_expected: 10,
            export_proof: 10,
            rust_compare: 5,
            nanoda: 10,
            con_ron: 10,
            paranoid_quorum: 0,
            total: 45,
        },
        subject_closure: vec![ClosureEntry {
            name: "Captured.program".to_owned(),
            module: "Captured".to_owned(),
        }],
        model_closure: vec![ClosureEntry {
            name: "Trusted.MirSemantics.UnitTheorem".to_owned(),
            module: "Trusted.MirSemantics".to_owned(),
        }],
        specification_closure: vec![ClosureEntry {
            name: "Spec.specs".to_owned(),
            module: "Spec".to_owned(),
        }],
    }
}

fn check_verdict(
    v: &NdjsonAuditVerdict,
    permit_incomplete: bool,
    require_nanoda: bool,
) -> Result<(), String> {
    validate_ndjson_verdict(
        v,
        "Proof.verify",
        "Trusted.MirSemantics.UnitTheorem",
        "Captured.program",
        "Spec.specs",
        "Expected.claim",
        permit_incomplete,
        require_nanoda,
    )
    .map_err(|e| format!("{}:{}:{}", e.code, e.phase, e.message))
}

#[test]
fn canonical_arena_encoding_and_leanexport_name_edges() {
    let mut arena = CanonicalArena::new();

    // Empty dotted/encoded inputs intern to anonymous root (`None` literal).
    let anon_dot = arena.intern_dotted_name("");
    let anon_enc = arena.intern_encoded_name("");
    assert_eq!(anon_dot, anon_enc);
    assert_eq!(arena.name_str(anon_dot), "");
    assert_eq!(arena.encode_canon_name(anon_dot), "");
    assert_eq!(render_leanexport_name(&arena, anon_dot), None);

    // Non-numeric `#bad` stays a string component, while escaped `\#42` stays a
    // string and round-trips through `encode_canon_name` and guillemets.
    let hash_str = arena.intern_encoded_name("#not_digits");
    assert_eq!(arena.name_str(hash_str), "not_digits");
    assert_eq!(render_leanexport_name(&arena, hash_str).as_deref(), Some("not_digits"));

    let esc_hash = arena.intern_encoded_name("Foo.\\#42");
    assert_eq!(arena.name_str(esc_hash), "Foo.#42");
    assert_eq!(arena.encode_canon_name(esc_hash), "Foo.\\#42");
    assert_eq!(render_leanexport_name(&arena, esc_hash).as_deref(), Some("Foo.\u{ab}#42\u{bb}"));

    let esc_slash = arena.intern_encoded_name("Foo.a\\\\b");
    assert_eq!(arena.name_str(esc_slash), "Foo.a\\b");
    assert_eq!(arena.encode_canon_name(esc_slash), "Foo.a\\\\b");
    assert_eq!(render_leanexport_name(&arena, esc_slash).as_deref(), Some("Foo.\u{ab}a\\b\u{bb}"));

    // Single underscore requires guillemets; `'?'` and `'\''` stay plain.
    let under = arena.intern_dotted_name("_");
    assert_eq!(render_leanexport_name(&arena, under).as_deref(), Some("\u{ab}_\u{bb}"));
    let prime_q = arena.intern_dotted_name("Foo.bar'?");
    assert_eq!(render_leanexport_name(&arena, prime_q).as_deref(), Some("Foo.bar'?"));

    // Control newlines and opening guillemet return `None`.
    for bad in ["Spec.a\u{ab}b", "Spec.a\nb", "Spec.a\rb"] {
        let id = arena.intern_dotted_name(bad);
        assert_eq!(render_leanexport_name(&arena, id), None, "{bad:?}");
    }
}

#[test]
fn parse_ndjson_reader_and_file_edges() {
    let dir = tempfile::tempdir().expect("tempdir");
    let mut arena = CanonicalArena::new();

    // Empty stream, malformed meta headers, and unsupported format version.
    let err_empty = parse_ndjson_reader(BufReader::new(&b""[..]), &mut arena, "p").unwrap_err();
    assert_eq!((err_empty.code, err_empty.phase.as_str()), (1, "p"));
    assert!(err_empty.message.contains("empty NDJSON export"), "{err_empty}");

    let bad_meta_cases = [
        ("[]\n", "metadata line must be a JSON object"),
        ("{\"meta\":{},\"extra\":1}\n", "metadata line must contain only the `meta` key"),
        ("{\"other\":{}}\n", "missing `meta` header"),
        ("{\"meta\":{\"format\":{},\"lean\":{}}}\n", "missing `meta.exporter` object"),
        ("{\"meta\":{\"exporter\":{},\"lean\":{}}}\n", "missing `meta.format` object"),
        ("{\"meta\":{\"exporter\":{},\"format\":{}}}\n", "missing `meta.lean` object"),
        (
            concat!(
                r#"{"meta":{"exporter":{"name":"e","version":"1"},"#,
                r#""format":{"version":"3.0.0"},"lean":{"version":"4","githash":"0"}}}"#,
                "\n"
            ),
            "unsupported NDJSON format version `3.0.0`",
        ),
    ];
    for (input, needle) in bad_meta_cases {
        let mut a = CanonicalArena::new();
        let err = parse_ndjson_reader(BufReader::new(input.as_bytes()), &mut a, "m").unwrap_err();
        assert_eq!(err.code, 1, "{input}: {err}");
        assert!(err.message.contains(needle), "expected {needle:?} in {err}");
    }

    // Record-level key counts, duplicate bindings, arity, and variants.
    let bad_rec_cases = [
        (r#"{"in":1,"str":{"pre":0,"str":"A"},"x":1}"#, "name record must have exactly 2 keys"),
        (
            concat!(
                r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
                "\n",
                r#"{"in":1,"str":{"pre":0,"str":"B"}}"#
            ),
            "name index 1 bound twice",
        ),
        (r#"{"in":1,"bogus":{}}"#, "unknown name record variant"),
        (r#"{"il":1,"succ":0,"x":1}"#, "level record must have exactly 2 keys"),
        ("{\"il\":1,\"succ\":0}\n{\"il\":1,\"succ\":0}", "level index 1 bound twice"),
        (r#"{"il":1,"max":[0]}"#, "Level.max expects 2 elements"),
        (r#"{"il":1,"imax":[0]}"#, "Level.imax expects 2 elements"),
        (r#"{"il":1,"bogus":0}"#, "unknown level record variant"),
        (r#"{"ie":0,"bvar":0,"x":1}"#, "expr record must have exactly 2 keys"),
        ("{\"ie\":0,\"bvar\":0}\n{\"ie\":0,\"bvar\":1}", "expr index 0 bound twice"),
        (
            r#"{"in":1,"str":{"pre":0,"str":"T"}}
{"ie":0,"sort":0}
{"ie":1,"forallE":{"name":1,"type":0,"body":0,"binderInfo":"bogus"}}"#,
            "invalid binderInfo",
        ),
    ];
    for (body, needle) in bad_rec_cases {
        let full = format!("{META_OK}\n{body}\n");
        let mut a = CanonicalArena::new();
        let err = parse_ndjson_reader(BufReader::new(full.as_bytes()), &mut a, "r").unwrap_err();
        assert_eq!(err.code, 1, "{body}: {err}");
        assert!(err.message.contains(needle), "expected {needle:?} in {err}");
    }

    // `parse_ndjson_file` verifies sha256 on regular files and fails closed on
    // directories and missing files.
    let ndjson_path = dir.path().join("ok.ndjson");
    let valid_text = format!("{META_OK}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"x\"}}}}\n");
    fs::write(&ndjson_path, valid_text.as_bytes()).expect("write ndjson");
    let (env, sha) = parse_ndjson_file(&ndjson_path, &mut arena, "file").expect("parse file");
    assert_eq!(env.meta.format_version, SUPPORTED_EXPORT_FORMAT_VERSION);
    assert_eq!(sha, format!("{:x}", Sha256::digest(valid_text.as_bytes())));

    let sub_dir = dir.path().join("subdir");
    fs::create_dir(&sub_dir).expect("mkdir");
    let err_dir = parse_ndjson_file(&sub_dir, &mut arena, "file").unwrap_err();
    assert_eq!((err_dir.code, err_dir.phase.as_str()), (1, "file"));
    assert!(err_dir.message.contains("is not a regular file"), "{err_dir}");

    let err_miss =
        parse_ndjson_file(&dir.path().join("missing.ndjson"), &mut arena, "file").unwrap_err();
    assert_eq!((err_miss.code, err_miss.phase.as_str()), (2, "file"));
    assert!(err_miss.message.contains("cannot stat"), "{err_miss}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_dir = dir.path().join("sym-dir");
        symlink(&sub_dir, &sym_dir).expect("symlink dir");
        let err_sdir = parse_ndjson_file(&sym_dir, &mut arena, "file").unwrap_err();
        assert_eq!(err_sdir.code, 1);
        assert!(err_sdir.message.contains("is not a regular file"), "{err_sdir}");
    }
}

#[test]
fn validate_ndjson_verdict_uncovered_invariants() {
    let base = base_verdict();
    check_verdict(&base, false, false).expect("base valid");

    // `replay` / `exact_type`, claim fields, and uppercase hex digests.
    let mut no_exact = base.clone();
    no_exact.exact_type = false;
    assert!(check_verdict(&no_exact, false, false).unwrap_err().contains("replay and exactType"));

    let mut no_replay = base.clone();
    no_replay.replay = false;
    assert!(check_verdict(&no_replay, false, false).unwrap_err().contains("replay and exactType"));

    for patch in [
        (|v: &mut NdjsonAuditVerdict| v.theorem = "Other".to_owned())
            as fn(&mut NdjsonAuditVerdict),
        |v| v.canonical_root = "Other".to_owned(),
        |v| v.subject = "Other".to_owned(),
        |v| v.specification = "Other".to_owned(),
        |v| v.expected = "Other".to_owned(),
    ] {
        let mut v = base.clone();
        patch(&mut v);
        let e = check_verdict(&v, false, false).unwrap_err();
        assert!(e.contains("verdict claim identities differ from request"), "{e}");
    }

    let mut upper_sha = base.clone();
    upper_sha.expected_cone_sha256 = "A".repeat(64);
    assert!(check_verdict(&upper_sha, false, false).unwrap_err().contains("expectedConeSha256"));

    // Closure emptiness/malformed entries, primitives count, and custom axioms.
    let mut empty_subj = base.clone();
    empty_subj.subject_closure.clear();
    assert!(check_verdict(&empty_subj, false, false).unwrap_err().contains("subjectClosure"));

    let mut blank_spec = base.clone();
    blank_spec.specification_closure[0].name.clear();
    assert!(check_verdict(&blank_spec, false, false).unwrap_err().contains("specificationClosure"));

    let mut bad_prims = base.clone();
    bad_prims.pinned_primitives_count = PINNED_INIT_PRIMITIVES.len() - 1;
    assert!(check_verdict(&bad_prims, false, false).unwrap_err().contains("pinned primitives"));

    let mut bad_ax = base.clone();
    bad_ax.axioms = vec!["Lean.trustCompiler".to_owned()];
    let bad_ax_err = check_verdict(&bad_ax, true, false).unwrap_err();
    assert!(
        bad_ax_err.contains("unpermitted") && bad_ax_err.contains("Lean.trustCompiler"),
        "{bad_ax_err}"
    );

    // `sorryDeclarations` formatting, mismatch with `sorryAx`, and optional
    // non-quorum kernel SHA-256 validation.
    let mut empty_sorry_entry = base.clone();
    empty_sorry_entry.sorry_declarations = vec![String::new()];
    assert!(
        check_verdict(&empty_sorry_entry, false, false)
            .unwrap_err()
            .contains("malformed entry in sorryDeclarations")
    );

    let mut unexpected_sorry_decl = base.clone();
    unexpected_sorry_decl.sorry_declarations = vec!["Proof.helper".to_owned()];
    assert!(
        check_verdict(&unexpected_sorry_decl, false, false)
            .unwrap_err()
            .contains("unexpected sorryDeclarations")
    );
    let err_mismatch_a = check_verdict(&unexpected_sorry_decl, true, false).unwrap_err();
    assert!(
        err_mismatch_a.contains("mismatch between sorryAx")
            && err_mismatch_a.contains("sorryDeclarations"),
        "{err_mismatch_a}"
    );

    let mut sorry_ax_only = base.clone();
    sorry_ax_only.axioms = vec!["sorryAx".to_owned()];
    let err_mismatch_b = check_verdict(&sorry_ax_only, true, false).unwrap_err();
    assert!(
        err_mismatch_b.contains("mismatch between sorryAx")
            && err_mismatch_b.contains("sorryDeclarations"),
        "{err_mismatch_b}"
    );

    let mut bad_cl_sha = base.clone();
    bad_cl_sha.con_leche_sha256 = Some("bad".to_owned());
    assert!(
        check_verdict(&bad_cl_sha, false, false).unwrap_err().contains("malformed conLecheSha256")
    );

    let mut bad_l4l_sha = base.clone();
    bad_l4l_sha.lean4lean_sha256 = Some("BAD".repeat(21) + "A");
    assert!(
        check_verdict(&bad_l4l_sha, false, false)
            .unwrap_err()
            .contains("malformed lean4leanSha256")
    );
}

#[test]
fn target_origin_role_matrix_and_nanoda_config_edges() {
    use TargetOriginRole::*;
    let expected = [
        (Model, [true, false, false, false]),
        (Capture, [true, true, false, false]),
        (Specification, [true, false, true, false]),
        (Expected, [true, true, true, true]),
    ];
    let deps = [Model, Capture, Specification, Expected];
    for (role, row) in expected {
        for (dep, allowed) in deps.iter().zip(row) {
            assert_eq!(role.allows(*dep), allowed, "{role:?} -> {dep:?}");
        }
    }

    // Thread clamp (`0 -> 1`) and `sorryAx` inclusion in `nanoda_bin` config.
    let cfg_no_sorry = build_nanoda_config_json("/tmp/exp.ndjson", false, 0);
    assert_eq!(cfg_no_sorry["use_stdin"], json!(false));
    assert_eq!(cfg_no_sorry["export_file_path"], json!("/tmp/exp.ndjson"));
    assert_eq!(cfg_no_sorry["num_threads"], json!(1));
    assert_eq!(cfg_no_sorry["unpermitted_axiom_hard_error"], json!(true));
    assert_eq!(cfg_no_sorry["nat_extension"], json!(true));
    assert_eq!(cfg_no_sorry["string_extension"], json!(true));
    assert_eq!(
        cfg_no_sorry["permitted_axioms"],
        json!(["Classical.choice", "Quot.sound", "propext"])
    );

    let cfg_sorry = build_nanoda_config_json("/tmp/s.ndjson", true, 3);
    assert_eq!(cfg_sorry["num_threads"], json!(3));
    assert_eq!(
        cfg_sorry["permitted_axioms"],
        json!(["Classical.choice", "Quot.sound", "propext", "sorryAx"])
    );
}
