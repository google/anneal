// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge-case tests for `anneal_itree_diff`'s Miri and `rustc`
//! discovery, digest/identity validation, invocation builders, and root lookup.

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_itree_diff::{
    miri_runner::{
        MiriAvailability, MiriProbeError, MiriRunner, MiriSysrootIdentity,
        build_miri_run_invocation_with_env, build_miri_setup_invocation_with_env,
        resolve_miri_coordinates_with_env_and_suffix,
    },
    outcome::TerminalOutcome,
    resolve_anneal_root_with_env,
    rustc_runner::{
        DYLIB_PATH_ENV_VAR, RustcRunner, build_rustc_compile_invocation_with_env,
        build_rustc_run_invocation_with_env, parse_rustc_run_output_for_platform,
        parse_rustc_run_output_with_expected_args,
    },
    spec::TRACE_JSON_PREFIX,
    trace_observer::PRE_ABORT_JSON_PREFIX,
};

fn host_triple() -> String {
    let os = if cfg!(target_os = "macos") { "apple-darwin" } else { "unknown-linux-gnu" };
    format!("{}-{os}", std::env::consts::ARCH)
}

fn write_stub(path: &Path, body: &str) {
    if let Some(p) = path.parent() {
        fs::create_dir_all(p).unwrap();
    }
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$2\" > \"$1\" && chmod 0755 \"$1\"", "stub"])
        .arg(path)
        .arg(body)
        .status()
        .unwrap();
    assert!(st.success(), "stub write failed for {}", path.display());
}

fn stage_fake_toolchain(root: &Path, host: &str, with_vendor: bool) -> (PathBuf, PathBuf, PathBuf) {
    fs::create_dir_all(root).unwrap();
    let sr = root.canonicalize().unwrap();
    let src = sr.join("lib/rustlib/src/rust");
    for d in ["library/core", "library/alloc"] {
        fs::create_dir_all(src.join(d)).unwrap();
    }
    if with_vendor {
        fs::create_dir_all(src.join("library/vendor")).unwrap();
    }
    for (p, data) in [
        (sr.join("lib/libhost.so"), "elf-host-lib"),
        (src.join("Cargo.lock"), "# lock\n"),
        (src.join("library/core/Cargo.toml"), "[package]\nname=\"core\"\n"),
        (src.join("library/alloc/Cargo.toml"), "[package]\nname=\"alloc\"\n"),
    ] {
        fs::write(p, data).unwrap();
    }
    let sr_str = sr.to_string_lossy();
    let (miri, cargo) = (sr.join("bin/miri"), sr.join("bin/cargo"));
    for (name, ver) in [("rustc", "rustc 1.90.0-nightly"), ("miri", "miri 0.1.0")] {
        let body = format!(
            "#!/bin/sh\nif [ \"$1\" = \"--print\" ]; then printf '%s\\n' \"{sr_str}\"; \
             else printf '{ver}\\nhost: {host}\\n'; fi\n"
        );
        write_stub(&sr.join("bin").join(name), &body);
    }
    write_stub(&cargo, "#!/bin/sh\nexit 0\n");
    write_stub(
        &sr.join("bin/cargo-miri"),
        "#!/bin/sh\nset -eu\n[ \"$CARGO_NET_OFFLINE\" = \"true\" ]\n\
         tgt=\"$4\"\ndir=\"$MIRI_SYSROOT/lib/rustlib/$tgt/lib\"\n\
         mkdir -p \"$dir\"\nprintf 'core-rlib' > \"$dir/libcore.rlib\"\n",
    );
    (sr, miri, cargo)
}

#[test]
fn miri_sysroot_identity_and_built_artifacts_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let triple = host_triple();
    let (sr, miri, cargo) = stage_fake_toolchain(&tmp.path().join("tc"), &triple, false);

    // Negative compute edges: missing rustc, bad target arch, missing lib/src.
    assert!(
        MiriSysrootIdentity::compute_with_suffix(&tmp.path().join("nope"), &miri, None, "")
            .is_err()
    );
    let (bad_sr, bad_miri, _) =
        stage_fake_toolchain(&tmp.path().join("bad_arch"), "sparc64-unknown-linux-gnu", false);
    assert!(
        MiriSysrootIdentity::compute_with_suffix(&bad_sr, &bad_miri, None, "")
            .unwrap_err()
            .contains("unsupported host target")
    );

    let id = MiriSysrootIdentity::compute_with_suffix(&sr, &miri, Some(&cargo), "").unwrap();
    let id_no_cargo = MiriSysrootIdentity::compute_with_suffix(&sr, &miri, None, "").unwrap();
    assert_eq!(id.target, triple);
    assert_eq!(id.cache_dir_tag(), &id.composite_sha256[..32]);
    assert!(id.cargo_bin_sha256.is_some() && id.cargo_miri_bin_sha256.is_some());
    assert!(id_no_cargo.cargo_bin_sha256.is_none() && id_no_cargo.cargo_miri_bin_sha256.is_some());
    assert_ne!(id.composite_sha256, id_no_cargo.composite_sha256);

    // Ready-stamp round-trip and tamper rejections.
    let stamp = tmp.path().join("ready.json");
    assert!(!id.validate_ready_stamp(&stamp));
    id.write_ready_stamp(&stamp).unwrap();
    assert!(id.validate_ready_stamp(&stamp));
    let mut wrong_id = id.clone();
    wrong_id.composite_sha256 = "0".repeat(64);
    wrong_id.write_ready_stamp(&stamp).unwrap();
    assert!(!wrong_id.validate_ready_stamp(&stamp));
    fs::write(&stamp, "{bad-json").unwrap();
    assert!(!id.validate_ready_stamp(&stamp));

    // Built-artifacts manifest validation and tamper detection.
    let built = tmp.path().join("built_sysroot");
    let rlib_dir = built.join(format!("lib/rustlib/{triple}/lib"));
    fs::create_dir_all(&rlib_dir).unwrap();
    assert!(id.write_built_artifacts_manifest(&built).is_err());
    let rlib = rlib_dir.join("libcore.rlib");
    fs::write(&rlib, b"").unwrap();
    assert!(id.write_built_artifacts_manifest(&built).unwrap_err().contains("empty compiled"));
    let foreign = if triple.starts_with("aarch64") {
        "riscv64gc-unknown-linux-gnu"
    } else {
        "aarch64-unknown-linux-gnu"
    };
    let other_rlib = built.join(format!("lib/rustlib/{foreign}/lib/libcore.rlib"));
    fs::create_dir_all(other_rlib.parent().unwrap()).unwrap();
    fs::write(&other_rlib, b"other").unwrap();
    fs::write(&rlib, b"compiled-core").unwrap();
    id.write_built_artifacts_manifest(&built).unwrap();
    let mut wrong_tgt = id.clone();
    wrong_tgt.target = foreign.into();
    assert!(id.validate_built_artifacts_manifest(&built));
    assert!(!wrong_tgt.validate_built_artifacts_manifest(&built));
    assert!(!id_no_cargo.validate_built_artifacts_manifest(&built));
    fs::write(&rlib, b"tampered-core").unwrap();
    assert!(!id.validate_built_artifacts_manifest(&built));

    // Digest shifts when host library bytes change.
    fs::write(sr.join("lib/libhost.so"), b"mutated-host-lib").unwrap();
    let shifted = MiriSysrootIdentity::compute_with_suffix(&sr, &miri, Some(&cargo), "").unwrap();
    assert_ne!(shifted.rustc_host_libs_sha256, id.rustc_host_libs_sha256);
    assert_ne!(shifted.composite_sha256, id.composite_sha256);
    assert_ne!(shifted.cache_dir_tag(), id.cache_dir_tag());
    fs::remove_dir_all(sr.join("lib/rustlib/src")).unwrap();
    assert!(
        MiriSysrootIdentity::compute_with_suffix(&sr, &miri, None, "")
            .unwrap_err()
            .contains("missing `rust-src` directory")
    );
}

#[test]
fn miri_coordinates_setup_and_run_invocation_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let triple = host_triple();
    let (sr, miri, cargo) = stage_fake_toolchain(&tmp.path().join("sr"), &triple, true);
    let (_, other_miri, _) = stage_fake_toolchain(&tmp.path().join("other"), &triple, false);

    let res = |s: Option<&Path>, pairs: &[(&str, &OsStr)]| {
        let m: BTreeMap<&str, &OsStr> = pairs.iter().copied().collect();
        resolve_miri_coordinates_with_env_and_suffix(s, |k| m.get(k).map(|v| v.to_os_string()), "")
    };

    // Conflicting ANNEAL_ITREE_MIRI_BIN + ANNEAL_ITREE_MIRI_TOOLCHAIN rejected.
    let err = res(
        Some(&sr),
        &[
            ("ANNEAL_ITREE_MIRI_BIN", miri.as_os_str()),
            ("ANNEAL_ITREE_MIRI_TOOLCHAIN", OsStr::new("nightly")),
        ],
    )
    .unwrap_err();
    assert!(
        matches!(err, MiriProbeError::InvalidConfig(_))
            && err.reason().contains("conflicting Miri")
    );

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        let bad_utf = OsString::from_vec(vec![0xff, b'm']);
        let utf_err = res(Some(&sr), &[("ANNEAL_ITREE_MIRI_TOOLCHAIN", &bad_utf)]).unwrap_err();
        assert!(utf_err.reason().contains("invalid UTF-8"), "{utf_err}");
    }

    // Skewed explicit ANNEAL_ITREE_MIRI_BIN and missing-miri active sysroot.
    let skew_err =
        res(Some(&sr), &[("ANNEAL_ITREE_MIRI_BIN", other_miri.as_os_str())]).unwrap_err();
    assert!(skew_err.reason().contains("Miri toolchain version skew"), "{skew_err}");

    let empty_sr = tmp.path().join("no_miri");
    fs::create_dir_all(&empty_sr).unwrap();
    let unavail = res(Some(&empty_sr), &[]).unwrap_err();
    assert!(
        matches!(unavail, MiriProbeError::Unavailable(_))
            && unavail.reason().contains("does not bundle")
    );
    assert!(res(None, &[]).is_err());

    // Active-sysroot discovery and Miri run/setup invocation builders.
    let (lbl, got_sr, got_miri, got_cargo) = res(Some(&sr), &[]).unwrap();
    assert_eq!(
        (lbl.as_str(), got_sr, got_miri, got_cargo),
        ("active-sysroot", sr.clone(), miri.clone(), Some(cargo.clone()))
    );

    let run_inv = build_miri_run_invocation_with_env(
        &miri,
        &triple,
        "/a=/b",
        &sr,
        Path::new("/w/h.rs"),
        OsStr::new("/lib"),
        OsStr::new("/bin"),
        Some(Path::new("/fb")),
        |_| None,
    );
    assert_eq!(run_inv.executable, miri);
    assert!(run_inv.arguments.iter().any(|a| a == OsStr::new("-Zmiri-tree-borrows")));
    assert_eq!(
        run_inv.environment.get(OsStr::new(DYLIB_PATH_ENV_VAR)),
        Some(&OsString::from("/lib"))
    );
    assert_eq!(run_inv.environment.get(OsStr::new("TMPDIR")), Some(&OsString::from("/fb")));

    let t = tmp.path();
    let mk_setup = |cm: &Path| {
        build_miri_setup_invocation_with_env(
            &sr,
            &sr.join("bin/rustc"),
            &cargo,
            &miri,
            cm,
            &triple,
            t,
            t,
            t,
            t,
            OsStr::new("/bin"),
            |_| None,
        )
    };
    let setup_inv = mk_setup(&sr.join("bin/cargo-miri")).unwrap();
    assert_eq!(
        setup_inv.environment.get(OsStr::new("CARGO_NET_OFFLINE")),
        Some(&OsString::from("true"))
    );

    // Rustup proxy without RUSTUP_TOOLCHAIN and outside `toolchains/` fails.
    #[cfg(unix)]
    {
        let rustup = t.join("rustup");
        write_stub(&rustup, "#!/bin/sh\nexit 0\n");
        let proxy_dir = t.join("proxy_bin");
        fs::create_dir_all(&proxy_dir).unwrap();
        std::os::unix::fs::symlink(&rustup, proxy_dir.join("cargo-miri")).unwrap();
        assert!(
            mk_setup(&proxy_dir.join("cargo-miri"))
                .unwrap_err()
                .contains("cannot pin rustup-backed")
        );
    }

    // Probe offline Miri sysroot build and explicit disable flag.
    let cache = t.join("miri_cache");
    let MiriAvailability::Available(runner) =
        MiriRunner::probe_with_env(&cache, Some(&sr), |_| None)
    else {
        panic!("expected MiriAvailability::Available");
    };
    assert!(runner.miri_sysroot.join(".anneal-itree-miri-ready").is_file());
    let MiriAvailability::Unavailable { reason } =
        MiriRunner::probe_with_env(&cache, Some(&sr), |k| {
            (k == "ANNEAL_ITREE_DISABLE_MIRI").then(|| OsString::from("1"))
        })
    else {
        panic!("expected disable flag to yield Unavailable");
    };
    assert!(reason.contains("ANNEAL_ITREE_DISABLE_MIRI=1"));
}

#[test]
fn rustc_parse_discover_invocations_and_workspace_root_edges() {
    let mk_line = |pfx: &str, kind: &str, ret: &str, tag: u8| {
        format!(
            "{pfx}{{\"outcome_kind\":\"{kind}\",\"ret\":{ret},\"boundary_slots\":[[{tag}]],\
             \"caller_locals_preserved\":true,\"untouched_alloc_bytes_preserved\":true,\
             \"padding_mask_respected\":true,\"violations\":[],\"events\":[]}}\n"
        )
    };
    let ok_json = mk_line(TRACE_JSON_PREFIX, "returned", "{\"kind\":\"unit\"}", 16);
    let ok_res =
        parse_rustc_run_output_with_expected_args("r0", Some(0), None, &ok_json, "", 3, Some(0));
    assert!(ok_res.tool_error.is_none(), "{:?}", ok_res.tool_error);
    assert!(matches!(ok_res.outcome, TerminalOutcome::Returned { .. }));
    assert!(
        parse_rustc_run_output_with_expected_args("r0", Some(0), None, &ok_json, "", 3, Some(2))
            .tool_error
            .is_some()
    );

    let abort_json = mk_line(PRE_ABORT_JSON_PREFIX, "aborted", "null", 48);
    for (code, sig, unix, expect_abort) in
        [(None, Some(6), true, true), (None, Some(11), true, false), (Some(3), None, false, true)]
    {
        let r = parse_rustc_run_output_for_platform("r", code, sig, &abort_json, "", 1, unix);
        assert_eq!(r.tool_error.is_none(), expect_abort);
        assert_eq!(matches!(r.outcome, TerminalOutcome::Aborted { .. }), expect_abort);
    }
    let no_marker = parse_rustc_run_output_for_platform("r", Some(101), None, "", "boom", 1, true);
    assert!(
        no_marker.tool_error.as_deref().unwrap().contains("unexpected host binary termination")
    );

    let tmp = tempfile::tempdir().unwrap();
    let triple = host_triple();
    let (sr, _, _) = stage_fake_toolchain(&tmp.path().join("sr"), &triple, false);
    let (other_sr, _, _) = stage_fake_toolchain(&tmp.path().join("other"), &triple, false);

    let disc = |exp: Option<&Path>, ek: Option<(&str, &OsStr)>| {
        RustcRunner::discover_with_env_and_suffix(
            exp,
            |k| ek.filter(|(n, _)| *n == k).map(|(_, v)| v.to_os_string()),
            "",
        )
    };
    let skew =
        disc(Some(&sr), Some(("ANNEAL_ITREE_RUSTC", other_sr.join("bin/rustc").as_os_str())))
            .unwrap_err();
    assert!(skew.contains("toolchain version skew"), "{skew}");

    let bare_sr = tmp.path().join("bare_sr");
    fs::create_dir_all(bare_sr.join("bin")).unwrap();
    let sr_bin = sr.join("bin");
    let no_fb = disc(Some(&bare_sr), Some(("PATH", sr_bin.as_os_str()))).unwrap_err();
    assert!(no_fb.contains("refusing to fall back to ambient PATH"), "{no_fb}");
    let discovered = disc(Some(&sr), None).unwrap();
    assert_eq!(discovered.host_target, triple);
    assert_eq!(
        disc(None, Some(("PATH", sr_bin.as_os_str()))).unwrap().sysroot.as_deref(),
        Some(sr.as_path())
    );

    let cmp = build_rustc_compile_invocation_with_env(
        &discovered.rustc_bin,
        &discovered.host_target,
        2,
        Path::new("/s.rs"),
        Path::new("/out"),
        Some(&sr),
        Some(OsStr::new("/cbin")),
        Some(Path::new("/tmp_fb")),
        |_| None,
    );
    assert!(cmp.arguments.iter().any(|a| a == OsStr::new("opt-level=2")));
    let run = build_rustc_run_invocation_with_env(Path::new("/out"), None, None, None, |_| None);
    assert!(run.arguments.is_empty() && !run.environment.contains_key(OsStr::new("PATH")));

    let root_a = tmp.path().join("root_a");
    fs::create_dir_all(root_a.join("trusted/lean")).unwrap();
    fs::write(root_a.join("Cargo.toml"), "[workspace]\n").unwrap();
    fs::write(root_a.join("trusted/lean/lean-toolchain"), "lean4\n").unwrap();
    assert_eq!(
        resolve_anneal_root_with_env(Some(&root_a), None, None).unwrap(),
        root_a.canonicalize().unwrap()
    );
    assert!(
        resolve_anneal_root_with_env(Some(&bare_sr), None, None)
            .unwrap_err()
            .starts_with("--anneal-root ")
    );
}
