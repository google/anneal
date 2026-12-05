// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for Miri JSON abort/UB diagnostics, `MiriProbeError` and
//! explicit sysroot checks, `MiriSysrootIdentity` manifests, `rust-src` tree
//! walking, coordinate override skew, and `MiriRunner::probe_with_env`.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, ffi::OsString, fs, path::Path};

use anneal_itree_diff::{
    miri_runner::{
        MiriAvailability, MiriProbeError, MiriRunner, detect_miri_ub_line,
        parse_miri_run_output_authenticated, validate_explicit_miri_sysroot,
    },
    outcome::TerminalOutcome,
};

fn write_file(path: &Path, content: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

#[test]
fn miri_json_diagnostics_and_probe_error_formatting_edges() {
    let d = |lvl: &str, msg: &str, tok: &str, ch: &str| {
        format!(
            "{{\"$message_type\":\"diagnostic\",\"level\":\"{lvl}\",\"message\":\"{msg}\",\
             \"rendered\":\"{tok}\",\"children\":[{ch}],\"spans\":[]}}\n"
        )
    };
    let ub_ch = "{\"level\":\"help\",\
                 \"message\":\"performed an invalid operation, and caused Undefined Behavior\",\
                 \"spans\":[]}";
    let sum_err = d("error", "aborting due to 1 previous error", "tok", "");
    let ub_sd = format!("{}{sum_err}", d("error", "Undefined Behavior: dead ref", "", ub_ch));
    assert_eq!(detect_miri_ub_line(&ub_sd).as_deref(), Some("error: Undefined Behavior: dead ref"));
    let pre = "ANNEAL_ITREE_PRE_ABORT:{\"outcome_kind\":\"aborted\",\"ret\":null,\
               \"boundary_slots\":[[48]],\"caller_locals_preserved\":true,\
               \"untouched_alloc_bytes_preserved\":true,\"padding_mask_respected\":true,\
               \"violations\":[],\"events\":[]}\n";
    let sum_warn = d("warning", "aborting due to 1 previous error", "tok", "");
    let abt_err = d("error", "the program aborted execution", "tok1", "");
    let abt_warn = d("warning", "the program aborted execution", "tok1", "");
    let auth = |sd: &str, tok: Option<&str>| {
        parse_miri_run_output_authenticated("miri", Some(1), None, pre, sd, 0, None, tok)
    };
    assert!(auth(&format!("{abt_err}{sum_warn}"), None).tool_error.is_some());
    assert!(auth(&format!("{abt_warn}{sum_err}"), None).tool_error.is_some());
    let abt_blank = d("error", "the program aborted execution", "   ", "");
    assert!(auth(&format!("{abt_blank}{sum_err}"), Some("   ")).tool_error.is_some());
    let r_tok = auth(&format!("{abt_err}{sum_err}"), Some("tok1"));
    assert!(r_tok.tool_error.is_none() && matches!(r_tok.outcome, TerminalOutcome::Aborted { .. }));

    assert_eq!(format!("{}", MiriProbeError::InvalidConfig("bad".into())), "bad");
    assert_eq!(MiriProbeError::Unavailable("no".into()).into_reason(), "no");
    assert!(MiriProbeError::InvalidConfig("x".into()).is_invalid_config());
    assert!(!MiriProbeError::Unavailable("x".into()).is_invalid_config());

    let dir = tempfile::tempdir().unwrap();
    let file_sr = dir.path().join("file_sr");
    write_file(&file_sr, b"not-dir");
    assert!(validate_explicit_miri_sysroot(&file_sr).unwrap_err().contains("not a directory"));
    let no_rustlib = dir.path().join("no_rustlib");
    fs::create_dir_all(&no_rustlib).unwrap();
    assert!(
        validate_explicit_miri_sysroot(&no_rustlib).unwrap_err().contains("missing `lib/rustlib`")
    );

    assert!(matches!(
        MiriRunner::probe_with_env(dir.path(), None, |_| None),
        MiriAvailability::Unavailable { .. }
    ));
    let mut vars: BTreeMap<&str, OsString> = BTreeMap::new();
    vars.insert("ANNEAL_ITREE_MIRI_SYSROOT", OsString::new());
    assert!(matches!(
        MiriRunner::probe_with_env(dir.path(), None, |k| vars.get(k).cloned()),
        MiriAvailability::Unavailable { .. }
    ));
    let valid_explicit = dir.path().join("explicit_sr");
    fs::create_dir_all(valid_explicit.join("lib/rustlib")).unwrap();
    vars.insert("ANNEAL_ITREE_MIRI_SYSROOT", valid_explicit.as_os_str().to_os_string());
    assert!(matches!(
        MiriRunner::probe_with_env(dir.path(), None, |k| vars.get(k).cloned()),
        MiriAvailability::InvalidConfig { .. }
    ));
}

#[cfg(unix)]
mod unix_tests {
    use std::{
        collections::BTreeMap,
        ffi::OsString,
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        path::Path,
        process::Command,
    };

    use anneal_itree_diff::miri_runner::{
        MiriAvailability, MiriProbeError, MiriRunner, MiriSysrootIdentity,
        resolve_miri_coordinates_with_env, resolve_miri_coordinates_with_env_and_suffix,
    };

    use super::write_file;

    fn write_exec(path: &Path, body: &str) {
        write_file(path, body.as_bytes());
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn mk_fake_toolchain(sr: &Path, printed_sr: Option<&Path>, miri_sr: Option<&Path>) {
        let mk_bin = |name: &str, tgt: Option<&Path>, tail: &str| {
            let p = fs::canonicalize(tgt.unwrap_or(sr)).unwrap_or_else(|_| sr.to_path_buf());
            let body = format!(
                "#!/bin/sh\nif [ \"$1\" = \"--print\" ]; then echo '{}'; exit 0; fi\n{tail}",
                p.display()
            );
            write_exec(&sr.join("bin").join(name), &body);
        };
        fs::create_dir_all(sr.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
        mk_bin("rustc", printed_sr, "echo 'rustc 1.90.0'\necho 'host: x86_64-unknown-linux-gnu'\n");
        mk_bin("miri", miri_sr, "echo 'miri 0.1.0'\n");
        write_exec(&sr.join("bin/cargo"), "#!/bin/sh\necho 'cargo 1.90.0'\n");
        write_file(&sr.join("lib/rustlib/src/rust/Cargo.lock"), b"lock");
        write_file(&sr.join("lib/rustlib/src/rust/library/core/Cargo.toml"), b"[package]\n");
        write_file(&sr.join("lib/rustlib/src/rust/library/alloc/Cargo.toml"), b"[package]\n");
    }

    fn mk_built_rlibs(sr: &Path) {
        write_file(&sr.join("lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib"), b"core");
    }

    #[test]
    fn identity_ready_stamp_and_rust_src_tree_symlink_edges() {
        let dir = tempfile::tempdir().unwrap();
        let backing = dir.path().join("backing");
        mk_fake_toolchain(&backing, None, None);
        let outside = dir.path().join("outside.txt");
        write_file(&outside, b"esc");
        let git_tgt = backing.join("lib/rustlib/src/rust/git_target");
        fs::create_dir_all(&git_tgt).unwrap();
        symlink(&outside, git_tgt.join("esc.txt")).unwrap();

        let wrapper = dir.path().join("wrapper");
        let src_dir = wrapper.join("lib/rustlib/src/rust");
        fs::create_dir_all(wrapper.join("bin")).unwrap();
        fs::create_dir_all(src_dir.join("library/core")).unwrap();
        symlink(backing.join("bin/rustc"), wrapper.join("bin/rustc")).unwrap();
        symlink(backing.join("bin/miri"), wrapper.join("bin/miri")).unwrap();
        write_file(&src_dir.join("Cargo.lock"), b"lock");
        write_file(&src_dir.join("library/alloc/Cargo.toml"), b"[package]\n");
        let core_rel = "lib/rustlib/src/rust/library/core/Cargo.toml";
        symlink(backing.join(core_rel), wrapper.join(core_rel)).unwrap();
        symlink(&git_tgt, src_dir.join(".git")).unwrap();
        fs::create_dir_all(src_dir.join("extra")).unwrap();
        write_file(&src_dir.join("real_sub/data.txt"), b"v1");
        symlink(src_dir.join("extra"), src_dir.join("extra_sym")).unwrap();

        let compute_id = || MiriSysrootIdentity::compute(&wrapper, &wrapper.join("bin/miri"), None);
        let id = compute_id().unwrap();
        write_file(&src_dir.join("real_sub/data.txt"), b"v2");
        let id2 = compute_id().unwrap();
        assert_ne!(id2.rust_src_sha256, id.rust_src_sha256);

        let stamp = dir.path().join("ready.json");
        id2.write_ready_stamp(&stamp).unwrap();
        assert!(id2.validate_ready_stamp(&stamp));
        let mut bad_sha = id2.clone();
        bad_sha.composite_sha256 = "corrupt".to_string();
        bad_sha.write_ready_stamp(&stamp).unwrap();
        assert!(!id2.validate_ready_stamp(&stamp));

        let built_bad = dir.path().join("built_bad");
        write_file(&built_bad.join("lib/rustlib/other/libfoo.rlib"), b"foo");
        assert!(id2.write_built_artifacts_manifest(&built_bad).is_err());

        let built_ok = dir.path().join("built_ok");
        mk_built_rlibs(&built_ok);
        write_file(&built_ok.join("lib/rustlib/other/libfoo.rlib"), b"foo");
        id2.write_built_artifacts_manifest(&built_ok).unwrap();
        assert!(id2.validate_built_artifacts_manifest(&built_ok));
        let art_path = built_ok.join(".anneal-itree-miri-artifacts.json");
        let art_orig = fs::read_to_string(&art_path).unwrap();
        for mut_art in [
            art_orig.replace("\"schema_version\": 1", "\"schema_version\": 2"),
            art_orig.replace(&id2.composite_sha256, "bad_sha"),
            art_orig.replace("\"x86_64-unknown-linux-gnu\"", "\"aarch64-unknown-linux-gnu\""),
            art_orig.replace("\"file_count\": 2", "\"file_count\": 0"),
        ] {
            write_file(&art_path, mut_art.as_bytes());
            assert!(!id2.validate_built_artifacts_manifest(&built_ok));
            write_file(&art_path, art_orig.as_bytes());
        }

        // Escaping `rust-src` symlink outside canonical & backing roots fails.
        symlink(&outside, src_dir.join("escape.txt")).unwrap();
        assert!(compute_id().is_err());
        fs::remove_file(src_dir.join("escape.txt")).unwrap();

        // Symlink cycle inside `rust-src` fails cleanly.
        symlink(&src_dir, src_dir.join("extra/loop")).unwrap();
        assert!(compute_id().unwrap_err().contains("cycle"));
    }

    #[test]
    fn cargo_lookup_and_explicit_overrides_skew_edges() {
        let dir = tempfile::tempdir().unwrap();
        let sr_a = dir.path().join("sr_a");
        let sr_b = dir.path().join("sr_b");
        mk_fake_toolchain(&sr_a, None, None);
        mk_fake_toolchain(&sr_b, None, None);

        let env_map = |pairs: &[(&str, &str)]| -> BTreeMap<String, OsString> {
            pairs.iter().map(|(k, v)| ((*k).to_string(), OsString::from(v))).collect()
        };
        let (ma, ca, cb) = (
            sr_a.join("bin/miri").to_str().unwrap().to_string(),
            sr_a.join("bin/cargo").to_str().unwrap().to_string(),
            sr_b.join("bin/cargo").to_str().unwrap().to_string(),
        );
        let (ma, ca, cb) = (ma.as_str(), ca.as_str(), cb.as_str());
        let coord_err = |sr: Option<&Path>, pairs: &[(&str, &str)], needle: &str| {
            let m = env_map(pairs);
            let err = resolve_miri_coordinates_with_env(sr, |k| m.get(k).cloned()).unwrap_err();
            assert!(err.reason().contains(needle), "unexpected `{}`", err.reason());
        };
        let m1 = env_map(&[("ANNEAL_ITREE_MIRI_BIN", ma), ("ANNEAL_ITREE_MIRI_CARGO", "")]);
        assert!(
            resolve_miri_coordinates_with_env(None, |k| m1.get(k).cloned()).unwrap().3.is_some()
        );
        let m_dir = env_map(&[
            ("ANNEAL_ITREE_MIRI_BIN", ma),
            ("ANNEAL_ITREE_MIRI_CARGO", sr_a.to_str().unwrap()),
        ]);
        assert!(resolve_miri_coordinates_with_env(None, |k| m_dir.get(k).cloned()).is_err());

        coord_err(
            None,
            &[("ANNEAL_ITREE_MIRI_BIN", ma), ("ANNEAL_ITREE_MIRI_CARGO", cb)],
            "version skew",
        );
        let m_same = env_map(&[("ANNEAL_ITREE_MIRI_BIN", ma), ("ANNEAL_ITREE_MIRI_CARGO", ca)]);
        assert!(resolve_miri_coordinates_with_env(None, |k| m_same.get(k).cloned()).is_ok());

        // `rustup` proxy symlink pinning for `ANNEAL_ITREE_MIRI_BIN`.
        let proxy_dir = dir.path().join("proxy");
        write_exec(
            &proxy_dir.join("rustup"),
            &format!(
                "#!/bin/sh\nif [ \"$1\" = \"--print\" ]; then echo '{}'; exit 0; fi\n",
                fs::canonicalize(&sr_a).unwrap().display()
            ),
        );
        symlink(proxy_dir.join("rustup"), proxy_dir.join("miri")).unwrap();
        let m_proxy =
            env_map(&[("ANNEAL_ITREE_MIRI_BIN", proxy_dir.join("miri").to_str().unwrap())]);
        let (_, _, pinned_m, _) =
            resolve_miri_coordinates_with_env(None, |k| m_proxy.get(k).cloned()).unwrap();
        assert_eq!(pinned_m, fs::canonicalize(sr_a.join("bin/miri")).unwrap());

        // Bare `CARGO="mycargo"` resolved via `PATH` for `exe_suffix = ".exe"`.
        let exe_sr = dir.path().join("exe_sr");
        fs::create_dir_all(exe_sr.join("bin")).unwrap();
        write_exec(
            &exe_sr.join("bin/miri.exe"),
            &format!(
                "#!/bin/sh\nif [ \"$1\" = \"--print\" ]; then echo '{}'; exit 0; fi\n",
                fs::canonicalize(&exe_sr).unwrap().display()
            ),
        );
        let path_dir = dir.path().join("path_bins");
        write_exec(&path_dir.join("mycargo.exe"), "#!/bin/sh\necho 'cargo'\n");
        for cargo_name in ["mycargo", "mycargo.exe"] {
            let m_exe = env_map(&[
                ("ANNEAL_ITREE_MIRI_BIN", exe_sr.join("bin/miri.exe").to_str().unwrap()),
                ("CARGO", cargo_name),
                ("PATH", path_dir.to_str().unwrap()),
            ]);
            let fc = resolve_miri_coordinates_with_env_and_suffix(
                None,
                |k| m_exe.get(k).cloned(),
                ".exe",
            )
            .unwrap()
            .3;
            assert_eq!(fc, Some(fs::canonicalize(path_dir.join("mycargo.exe")).unwrap()));
        }

        // `ANNEAL_ITREE_MIRI_CARGO` missing sibling, skewed miri, active skew.
        let solo = dir.path().join("solo");
        write_exec(&solo.join("bin/cargo"), "#!/bin/sh\necho ok\n");
        coord_err(
            Some(&sr_a),
            &[("ANNEAL_ITREE_MIRI_CARGO", solo.join("bin/cargo").to_str().unwrap())],
            "no sibling",
        );
        let skew_sib = dir.path().join("skew_sib");
        mk_fake_toolchain(&skew_sib, None, Some(&sr_b));
        coord_err(
            None,
            &[("ANNEAL_ITREE_MIRI_CARGO", skew_sib.join("bin/cargo").to_str().unwrap())],
            "differs from cargo sysroot",
        );
        coord_err(Some(&sr_b), &[("ANNEAL_ITREE_MIRI_CARGO", ca)], "differs from active sysroot");

        // `ANNEAL_ITREE_MIRI_TOOLCHAIN` error and host rustup probes.
        let m_tc_bad = env_map(&[("ANNEAL_ITREE_MIRI_TOOLCHAIN", "nonexistent-edge-tc")]);
        let tc_err =
            resolve_miri_coordinates_with_env(None, |k| m_tc_bad.get(k).cloned()).unwrap_err();
        assert!(matches!(tc_err, MiriProbeError::InvalidConfig(_)));
        assert!(tc_err.reason().contains("rustup"), "{}", tc_err.reason());

        if let Ok(out) = Command::new("rustup").args(["toolchain", "list"]).output()
            && out.status.success()
        {
            let list = String::from_utf8_lossy(&out.stdout);
            if list.contains("stable-") {
                coord_err(None, &[("ANNEAL_ITREE_MIRI_TOOLCHAIN", "stable")], "lacks `bin/miri`");
            }
            if let Ok(sr_out) = Command::new("rustup")
                .args(["run", "nightly-2026-05-31", "rustc", "--print", "sysroot"])
                .output()
                && sr_out.status.success()
            {
                let sr_txt = String::from_utf8_lossy(&sr_out.stdout);
                if Path::new(sr_txt.trim()).join("bin/miri").is_file() {
                    coord_err(
                        Some(&sr_b),
                        &[("ANNEAL_ITREE_MIRI_TOOLCHAIN", "nightly-2026-05-31")],
                        "differs from active sysroot",
                    );
                }
            }
        }
    }

    #[test]
    fn probe_with_env_validates_explicit_and_cached_sysroot_manifests() {
        let dir = tempfile::tempdir().unwrap();
        let sr = dir.path().join("sr");
        mk_fake_toolchain(&sr, None, None);
        let sr_c = fs::canonicalize(&sr).unwrap();
        let id = MiriSysrootIdentity::compute(
            &sr_c,
            &sr_c.join("bin/miri"),
            Some(&sr_c.join("bin/cargo")),
        )
        .unwrap();
        let probe_ok = |cache: &Path, m: &BTreeMap<&str, OsString>| {
            matches!(
                MiriRunner::probe_with_env(cache, Some(&sr), |k| m.get(k).cloned()),
                MiriAvailability::Available(_)
            )
        };
        let exp = dir.path().join("exp_sr");
        mk_built_rlibs(&exp);
        id.write_built_artifacts_manifest(&exp).unwrap();
        id.write_ready_stamp(&exp.join(".anneal-itree-miri-ready")).unwrap();
        let cache = dir.path().join("cache");
        let mut env_exp: BTreeMap<&str, OsString> = BTreeMap::from([
            ("ANNEAL_ITREE_MIRI_BIN", sr.join("bin/miri").into_os_string()),
            ("ANNEAL_ITREE_MIRI_SYSROOT", exp.clone().into_os_string()),
        ]);
        assert!(probe_ok(&cache, &env_exp));
        // Corrupting either artifacts or ready stamp fails explicit sysroot.
        let rlib = "lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib";
        write_file(&exp.join(rlib), b"bad");
        assert!(!probe_ok(&cache, &env_exp));
        mk_built_rlibs(&exp);
        write_file(&exp.join(".anneal-itree-miri-ready"), b"{}");
        assert!(!probe_ok(&cache, &env_exp));
        // Corrupted cached sysroot triggers rebuild, failing closed as
        // `InvalidConfig`.
        let cached = cache.join(format!("miri-sysroot-{}", id.cache_dir_tag()));
        mk_built_rlibs(&cached);
        id.write_built_artifacts_manifest(&cached).unwrap();
        id.write_ready_stamp(&cached.join(".anneal-itree-miri-ready")).unwrap();
        env_exp.remove("ANNEAL_ITREE_MIRI_SYSROOT");
        assert!(probe_ok(&cache, &env_exp));
        let probe_invalid = || {
            matches!(
                MiriRunner::probe_with_env(&cache, Some(&sr), |k| env_exp.get(k).cloned()),
                MiriAvailability::InvalidConfig { .. }
            )
        };
        write_file(&cached.join(rlib), b"bad");
        assert!(probe_invalid());
        mk_built_rlibs(&cached);
        write_file(&cached.join(".anneal-itree-miri-ready"), b"{}");
        assert!(probe_invalid());
    }
}
