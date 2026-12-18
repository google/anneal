// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, env, ffi::OsString, fs, path::Path, process::Command};

use anneal_differential_tests::{
    corpus::{load_manifest, parse_char_spec, parse_manifest_str},
    mir_eval_runner::{
        parse_mir_eval_output, parse_mir_eval_output_with_body, stage_mir_eval_bin_no_links,
        validate_mir_eval_bin_no_links,
    },
    miri_runner::MiriSession,
    resolve_cache_root,
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome, OrderingKind},
};

fn write_stub_exe(path: &Path, body: &str) {
    // Stage executable via a child shell so no open write FD causes ETXTBSY.
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$2\" > \"$1\" && chmod 0755 \"$1\"", "sh"])
        .arg(path)
        .arg(body)
        .status()
        .unwrap();
    assert!(st.success(), "write stub {}", path.display());
}

#[test]
fn corpus_char_spec_and_manifest_validation_edges() {
    assert_eq!(parse_char_spec("A").unwrap(), 'A');
    assert_eq!(parse_char_spec("U+1F980").unwrap(), '\u{1f980}');
    assert_eq!(parse_char_spec("0x61").unwrap(), 'a');
    assert!(parse_char_spec("ab").unwrap_err().contains("expected single char"));
    assert!(parse_char_spec("U+D800").unwrap_err().contains("not a Unicode scalar"));
    assert!(parse_char_spec("U+ZZZZ").unwrap_err().contains("invalid Unicode scalar"));

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/a.rs"), b"pub fn f() {}\n").unwrap();
    let man_path = root.join("manifest.toml");

    let valid_toml = r#"
schema_version = 1
mir_dialect = "profile_v1"

[[case]]
id = "ok_pass"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
args = [
  { kind = "bool", value = "true" },
  { kind = "char", value = "U+0041" },
  { kind = "ordering", value = "less" },
  { kind = "unit" },
  { kind = "overflow_pair", int_kind = "u8", int_value = "5", overflow = false },
  { kind = "enum", enum_type = "E", variant = "A", variant_index = 0 },
]
expected_return = { kind = "u32", value = "7" }

[[case]]
id = "ok_ub"
source = "src/a.rs"
function = "f"
category = "ub"
expected = "ub"
miri_ub_contains = "dangling"

[[case]]
id = "ok_ctl"
source = "src/a.rs"
function = "f"
category = "ctl"
expected = "unsupported_control"
expected_miri = "returned"
"#;
    fs::write(&man_path, valid_toml).unwrap();
    let loaded = load_manifest(&man_path).unwrap();
    assert_eq!((loaded.mir_dialect.as_str(), loaded.cases.len()), ("profile_v1", 3));
    assert_eq!(loaded.cases[0].fuel, 500);
    assert_eq!(loaded.cases[0].expected, Expectation::Pass);
    assert_eq!(loaded.cases[0].args[2], MirValue::Ordering { value: OrderingKind::Less });
    assert_eq!(
        loaded.cases[0].expected_return,
        Some(MirValue::Int { int_kind: IntKind::U32, bits: 7 })
    );
    assert_eq!(loaded.cases[2].expected_miri, Some(ExpectedMiriOutcome::Returned));

    let hdr = "schema_version = 1\nmir_dialect = \"profile_v1\"\n";
    let ch = "[[case]]\nid = \"c1\"\nsource = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"c\"\n";
    let ub_t = "expected = \"ub\"\nmiri_ub_contains = \"x\"\n";

    #[cfg(unix)]
    {
        let sym_man = root.join("sym_manifest.toml");
        std::os::unix::fs::symlink(&man_path, &sym_man).unwrap();
        assert!(load_manifest(&sym_man).unwrap_err().contains("must not be a symlink"));
        let sym_src = root.join("src/sym.rs");
        std::os::unix::fs::symlink(root.join("src/a.rs"), &sym_src).unwrap();
        let sym_case = format!("{hdr}{ch}{ub_t}").replace("src/a.rs", "src/sym.rs");
        let e = parse_manifest_str(&sym_case, &man_path, &root).unwrap_err();
        assert!(e.contains("symlink forbidden"), "{e}");
    }

    let ok_ub = format!("{hdr}{ch}{ub_t}");
    let bad_arg = "args = [{ kind = \"unit\", value = \"x\" }]\n";
    let ok_ret = "expected_return = { kind = \"unit\" }\n";
    for (toml_str, needle) in [
        ("schema_version = 2\nmir_dialect = \"profile_v1\"\n", "schema_version 2"),
        ("schema_version = 1\nmir_dialect = \"v2\"\n", "unsupported mir_dialect"),
        (hdr, "at least one [[case]]"),
        (&format!("{hdr}extra_top = 1\n{ch}{ub_t}"), "unknown field"),
        (&ok_ub.replace("id = \"c1\"", "id = \"Bad\""), "corpus case id"),
        (&ok_ub.replace("src/a.rs", "../a.rs"), "disallowed path component"),
        (&format!("{ok_ub}fuel = 0\n"), "fuel must be > 0"),
        (&format!("{hdr}{ch}expected = \"pass\"\n"), "requires `expected_return`"),
        (&format!("{hdr}{ch}expected = \"pass\"\n{ok_ret}{bad_arg}"), "not valid for value kind"),
        (&format!("{hdr}{ch}expected = \"unsupported_control\"\n"), "requires expected_miri"),
    ] {
        let err = parse_manifest_str(toml_str, &man_path, &root).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?} in {err}");
    }
}

#[test]
fn mir_eval_path_validation_staging_and_output_parse_edges() {
    if let Ok(mode) = env::var("ANNEAL_CORPUS_ME_CHILD") {
        let tmp = tempfile::tempdir().unwrap();
        let root = fs::canonicalize(tmp.path()).unwrap();
        let err = resolve_cache_root(&root, None).unwrap_err();
        assert!(err.contains("TMPDIR invalid:"), "{mode}: {err}");
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let exe_file = root.join("mir-eval-stub");
    write_stub_exe(&exe_file, "#!/bin/sh\nexit 0\n");

    let canon = validate_mir_eval_bin_no_links(&exe_file).unwrap();
    assert_eq!(canon, exe_file);
    let staged = stage_mir_eval_bin_no_links(&exe_file).unwrap();
    assert!(staged.path.is_file() && staged.path != exe_file);

    assert!(
        validate_mir_eval_bin_no_links(&root.join("missing"))
            .unwrap_err()
            .contains("stat --mir-eval-bin")
    );
    assert!(validate_mir_eval_bin_no_links(&root).unwrap_err().contains("is not a regular file"));
    assert!(
        validate_mir_eval_bin_no_links(&root.join("../x"))
            .unwrap_err()
            .contains("parent-directory traversal")
    );

    #[cfg(unix)]
    {
        let sym_leaf = root.join("sym-bin");
        std::os::unix::fs::symlink(&exe_file, &sym_leaf).unwrap();
        assert!(validate_mir_eval_bin_no_links(&sym_leaf).unwrap_err().contains("symlink"));

        let sym_dir = root.join("sym-dir");
        let real_dir = root.join("real-dir");
        fs::create_dir_all(&real_dir).unwrap();
        let nested = real_dir.join("bin");
        write_stub_exe(&nested, "#!/bin/sh\nexit 0\n");
        std::os::unix::fs::symlink(&real_dir, &sym_dir).unwrap();
        assert!(
            validate_mir_eval_bin_no_links(&sym_dir.join("bin")).unwrap_err().contains("symlink")
        );

        let hard = root.join("hard-bin");
        fs::hard_link(&exe_file, &hard).unwrap();
        assert!(validate_mir_eval_bin_no_links(&hard).unwrap_err().contains("hardlink"));

        let exe = env::current_exe().unwrap();
        let sub_tmp = real_dir.join("sub");
        fs::create_dir_all(&sub_tmp).unwrap();
        let bad_tmp = root.join("sym-tmp");
        std::os::unix::fs::symlink(&real_dir, &bad_tmp).unwrap();
        let out = Command::new(&exe)
            .args([
                "--exact",
                "mir_eval_path_validation_staging_and_output_parse_edges",
                "--nocapture",
            ])
            .env("ANNEAL_CORPUS_ME_CHILD", "sym_tmpdir")
            .env("TMPDIR", bad_tmp.join("sub"))
            .output()
            .unwrap();
        assert!(out.status.success(), "{:?}", out);
        assert!(String::from_utf8_lossy(&out.stdout).contains("1 passed"));
    }

    // Protocol matrix for parse_mir_eval_output and _with_body.
    let ok_val = r#"{"kind":"scalar","value":{"width":"i8","signed":false,"bits":"42"}}"#;
    let ret_wrap = r#"{"kind":"returned","value":{"kind":"returned","ret":VAL}}"#;
    let ok_json = format!(
        r#"{{"body_id":2,"identity":"demo::f","outcome":{}}}"#,
        ret_wrap.replace("VAL", ok_val)
    );
    let (out, id) = parse_mir_eval_output_with_body(Some(0), &ok_json, "", Some((2, "demo::f")));
    assert_eq!(
        out,
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U8, bits: 42 } }
    );
    assert_eq!(id, Some(2));
    let (bad_id, none_id) =
        parse_mir_eval_output_with_body(Some(0), &ok_json, "", Some((9, "demo::f")));
    assert!(matches!(
        bad_id,
        ObservedOutcome::ToolError { ref detail } if detail.contains("body identity mismatch")
    ));
    assert_eq!(none_id, None);
    for (code, s, err_msg, needle) in [
        (Some(1), ok_json.as_str(), "boom", "exit Some(1)"),
        (Some(0), "{bad", "", "parse anneal-mir-eval JSON"),
        (Some(2), ok_json.as_str(), "", "Returned JSON with exit code Some(2)"),
    ] {
        let g = parse_mir_eval_output(code, s, err_msg);
        assert!(matches!(g, ObservedOutcome::ToolError { ref detail } if detail.contains(needle)));
    }

    let bad_bits = format!(
        r#"{{"outcome":{{"kind":"returned","value":{{"kind":"returned","ret":{}}}}}}}"#,
        ok_val.replace("42", "256")
    );
    let g_bits = parse_mir_eval_output(Some(0), &bad_bits, "");
    assert!(matches!(
        g_bits,
        ObservedOutcome::ToolError { ref detail } if detail.contains("non-canonical bits")
    ));

    let unw = r#"{"outcome":{"kind":"returned","value":{"kind":"unwound"}}}"#;
    let abt = r#"{"outcome":{"kind":"aborted","value":{}}}"#;
    let ud = r#"{"outcome":{"kind":"fault","value":{"kind":"undefined","reason":"oob"}}}"#;
    let us = r#"{"outcome":{"kind":"fault","value":{"kind":"unsupported","reason":"asm"}}}"#;
    let wd = r#"{"outcome":{"kind":"fault","value":{"kind":"weird","reason":"x"}}}"#;
    let oof = r#"{"outcome":{"kind":"out_of_fuel"}}"#;
    for (code, json, is_ok, tag) in [
        (0, unw, true, ""),
        (3, unw, false, "Unwound JSON"),
        (4, abt, true, ""),
        (0, abt, false, "Aborted JSON"),
        (2, ud, true, ""),
        (0, ud, false, "undefined JSON"),
        (3, us, true, ""),
        (0, us, false, "unsupported JSON"),
        (2, wd, false, "unknown anneal-mir-eval fault"),
        (3, oof, true, ""),
        (0, oof, false, "out_of_fuel JSON"),
    ] {
        let got = parse_mir_eval_output(Some(code), json, "");
        if is_ok {
            assert!(!matches!(got, ObservedOutcome::ToolError { .. }), "{code} {json}: {got:?}");
        } else {
            assert!(
                matches!(got, ObservedOutcome::ToolError { ref detail } if detail.contains(tag)),
                "{got:?}"
            );
        }
    }
}

#[test]
fn miri_sysroot_offline_build_cache_hit_and_stamp_tamper_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let sysroot = root.join("rust_sysroot");
    let cache = root.join("cache");
    let clean_tmp = root.join("tmp");
    fs::create_dir_all(sysroot.join("bin")).unwrap();
    fs::create_dir_all(sysroot.join("lib/rustlib/src/rust/library/vendor/crate_a")).unwrap();
    fs::create_dir_all(&cache).unwrap();
    fs::create_dir_all(&clean_tmp).unwrap();
    fs::write(
        sysroot.join("lib/rustlib/src/rust/library/vendor/crate_a/lib.rs"),
        b"pub fn k() {}\n",
    )
    .unwrap();

    // Missing bin/miri fails closed.
    let env_clean = BTreeMap::from([
        ("TMPDIR", clean_tmp.as_os_str().to_os_string()),
        ("PATH", OsString::from("/usr/bin:/bin")),
    ]);
    let err_miri =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_miri.contains("pinned sysroot lacks `bin/miri`"), "{err_miri}");

    write_stub_exe(&sysroot.join("bin/miri"), "#!/bin/sh\nexit 0\n");
    write_stub_exe(&sysroot.join("bin/cargo-miri"), "#!/bin/sh\nexit 0\n");
    write_stub_exe(
        &sysroot.join("bin/rustc"),
        "#!/bin/sh\nprintf 'host: x86_64-unknown-linux-gnu\\n'\n",
    );
    write_stub_exe(&sysroot.join("bin/cargo"), "#!/bin/sh\nexit 0\n");
    let err_v =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_v.contains("missing `commit-hash:`"), "{err_v}");

    write_stub_exe(
        &sysroot.join("bin/rustc"),
        "#!/bin/sh\nprintf 'commit-hash: abcdef1234567890\\nhost: x86_64-unknown-linux-gnu\\n'\n",
    );
    let guard = root.join("cargo_guard");
    let cargo_script = format!(
        "#!/bin/sh\nset -e\nif [ -e '{}' ]; then exit 99; fi\n\
         grep -q 'replace-with = \"vendored-sources\"' \"$CARGO_HOME/config.toml\"\n\
         mkdir -p \"$MIRI_SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/lib\"\n\
         printf 'rlib' > \"$MIRI_SYSROOT/lib/rustlib/x86_64-unknown-linux-gnu/lib/libstd.rlib\"\n",
        guard.display()
    );
    write_stub_exe(&sysroot.join("bin/cargo"), &cargo_script);

    let session =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap();
    assert!(session.miri_sysroot.join(".anneal-miri-ready").is_file());

    // Cache hit reuses existing sysroot without re-invoking cargo miri setup.
    fs::write(&guard, b"1").unwrap();
    let cached_hit =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap();
    assert!(cached_hit.miri_sysroot.join("lib/rustlib").is_dir());

    // Explicit ANNEAL_MIRI_SYSROOT detects artifact & stamp tampering.
    let explicit = fs::read_dir(&cache)
        .unwrap()
        .filter_map(|e| e.ok().map(|x| x.path()))
        .find(|p| {
            p.is_dir()
                && p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("miri-sysroot-"))
        })
        .unwrap();
    let mut env_exp = env_clean.clone();
    env_exp.insert("ANNEAL_MIRI_SYSROOT", explicit.as_os_str().to_os_string());
    assert!(MiriSession::prepare_with_env(&sysroot, &cache, |k| env_exp.get(k).cloned()).is_ok());

    let rlib = explicit.join("lib/rustlib/x86_64-unknown-linux-gnu/lib/libstd.rlib");
    let orig_rlib = fs::read(&rlib).unwrap();
    fs::write(&rlib, b"tampered").unwrap();
    let err_sha =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_exp.get(k).cloned()).unwrap_err();
    assert!(err_sha.contains("failed SHA-256 verification"), "{err_sha}");
    fs::write(&rlib, orig_rlib).unwrap();

    let stamp_file = explicit.join(".anneal-miri-ready");
    let orig_stamp = fs::read_to_string(&stamp_file).unwrap();
    let bad_ver = orig_stamp
        .replace("\"version\":3", "\"version\":2")
        .replace("\"version\": 3", "\"version\": 2");
    assert_ne!(bad_ver, orig_stamp);
    fs::write(&stamp_file, &bad_ver).unwrap();
    let err_ver =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_exp.get(k).cloned()).unwrap_err();
    assert!(err_ver.contains("setup stamp does not match"), "{err_ver}");
    fs::write(&stamp_file, b"not-json").unwrap();
    assert!(
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_exp.get(k).cloned())
            .unwrap_err()
            .contains("setup stamp does not match")
    );
    fs::write(&stamp_file, orig_stamp).unwrap();

    // Mutating vendor or bin/cargo invalidates setup_sha; missing fails.
    fs::write(sysroot.join("lib/rustlib/src/rust/library/vendor/crate_a/lib.rs"), b"v2\n").unwrap();
    let err_lib =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_lib.contains("exit status: 99"), "{err_lib}");
    fs::write(
        sysroot.join("lib/rustlib/src/rust/library/vendor/crate_a/lib.rs"),
        b"pub fn k() {}\n",
    )
    .unwrap();
    write_stub_exe(&sysroot.join("bin/cargo"), "#!/bin/sh\nexit 98\n");
    let err_bin =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_bin.contains("exit status: 98"), "{err_bin}");
    fs::remove_file(sysroot.join("bin/cargo")).unwrap();
    let err_cargo =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_cargo.contains("bin/cargo"), "{err_cargo}");
    write_stub_exe(&sysroot.join("bin/cargo"), "#!/bin/sh\nexit 0\n");
    fs::remove_dir_all(sysroot.join("lib/rustlib/src/rust/library/vendor")).unwrap();
    let err_ven =
        MiriSession::prepare_with_env(&sysroot, &cache, |k| env_clean.get(k).cloned()).unwrap_err();
    assert!(err_ven.contains("lacks vendored"), "{err_ven}");
}
