// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit tests for `compute_rustc_sysroot_digest`, `compute_lean_cache_key`,
//! artifact manifests, `.captured-refused` stamps, and
//! `ensure_lean_and_driver_oleans`.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_itree_diff::lean_trace_runner::{
    compute_rustc_sysroot_digest, validate_cached_artifact_manifest, write_cached_artifact_manifest,
};

fn write_file(path: &Path, content: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

#[test]
fn rustc_sysroot_digest_handles_missing_lib_regular_dirs_and_extensions() {
    let dir = tempfile::tempdir().unwrap();
    let sr = dir.path().join("sysroot");
    fs::create_dir_all(&sr).unwrap();
    assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("missing sysroot `lib`"));

    let lib = sr.join("lib");
    fs::create_dir_all(&lib).unwrap();
    if cfg!(unix) {
        write_file(&sr.join("bin"), b"not-a-dir");
        assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("inspect "));
        fs::remove_file(sr.join("bin")).unwrap();
    }

    let empty_digest = compute_rustc_sysroot_digest(&sr).unwrap();
    assert_eq!(empty_digest.len(), 64);

    write_file(&lib.join("rustlib"), b"not-a-dir");
    assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("read_dir "));
    fs::remove_file(lib.join("rustlib")).unwrap();

    write_file(&lib.join("ignored.txt"), b"one");
    let before_txt = compute_rustc_sysroot_digest(&sr).unwrap();
    write_file(&lib.join("ignored.txt"), b"two");
    assert_eq!(compute_rustc_sysroot_digest(&sr).unwrap(), before_txt);

    write_file(&lib.join("libhost.so"), b"so-v1");
    let d_so1 = compute_rustc_sysroot_digest(&sr).unwrap();
    assert_ne!(d_so1, before_txt);
    write_file(&lib.join("libhost.so"), b"so-v2");
    assert_ne!(compute_rustc_sysroot_digest(&sr).unwrap(), d_so1);

    write_file(&lib.join("rustlib/src/lib/ignored.rlib"), b"src");
    write_file(&lib.join("rustlib/etc/lib/ignored.rlib"), b"etc");
    write_file(&lib.join("rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib"), b"core1");
    let d_core1 = compute_rustc_sysroot_digest(&sr).unwrap();
    write_file(&lib.join("rustlib/src/lib/ignored.rlib"), b"src-v2");
    assert_eq!(compute_rustc_sysroot_digest(&sr).unwrap(), d_core1);
    write_file(&lib.join("rustlib/etc/lib/ignored.rlib"), b"etc-v2");
    assert_eq!(compute_rustc_sysroot_digest(&sr).unwrap(), d_core1);
    write_file(&lib.join("rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib"), b"core2");
    assert_ne!(compute_rustc_sysroot_digest(&sr).unwrap(), d_core1);
}

#[test]
fn artifact_manifest_rejects_bad_paths_empty_files_and_stale_digests() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let ready = cache.join(".ready");
    write_file(&cache.join("a/b"), b"payload");
    write_file(&cache.join("a.olean"), b"aa");
    write_file(&cache.join("b.olean"), b"bb");
    write_file(&cache.join("empty.olean"), b"");
    let abs_str = cache.join("a.olean").to_string_lossy().into_owned();

    for bad in ["", abs_str.as_str(), "a//b", "a/./b", "a/../a/b", "empty.olean"] {
        assert!(
            write_cached_artifact_manifest(&cache, &ready, "k1", &[bad]).is_err(),
            "expected err for `{bad}`"
        );
    }

    write_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]).unwrap();
    assert!(validate_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]));
    assert!(!validate_cached_artifact_manifest(&cache, &cache.join("missing"), "k1", &["a.olean"]));
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k2", &["a.olean"]));
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["b.olean"]));
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean", "b.olean"]));

    let orig = fs::read_to_string(&ready).unwrap();
    write_file(&ready, orig.replace("\"schema_version\": 1", "\"schema_version\": 2").as_bytes());
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]));

    // `sha256_hex(&sha)` hashes the 32-byte empty SHA-256 digest a second time.
    let empty_json = "{\"schema_version\":1,\"cache_key\":\"k1\",\"artifacts\":{\
        \"empty.olean\":{\"byte_len\":0,\
        \"sha256\":\"5df6e0e2761359d30a8275058e299fcc0381534545f55cf43e41983f5d4c9456\"}}}";
    write_file(&ready, empty_json.as_bytes());
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["empty.olean"]));

    write_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]).unwrap();
    write_file(&cache.join("a.olean"), b"cc");
    assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]));
}

#[cfg(unix)]
mod unix_tests {
    use std::{
        collections::BTreeMap,
        ffi::OsString,
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        path::Path,
    };

    use anneal_itree_diff::lean_trace_runner::{
        CaptureAttempt, LeanTraceSession, compute_lean_cache_key, compute_rustc_sysroot_digest,
        ensure_lean_and_driver_oleans, expected_base_olean_rel_paths,
        validate_cached_artifact_manifest, write_cached_artifact_manifest,
    };

    use super::write_file;

    fn write_exec(path: &Path, body: &str) {
        write_file(path, body.as_bytes());
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn mk_anneal_root(root: &Path, overrides: &[(&str, &str)]) {
        let ov: BTreeMap<&str, &str> = overrides.iter().copied().collect();
        for rel in expected_base_olean_rel_paths() {
            let mod_dot = rel.trim_end_matches(".olean").replace('/', ".");
            let tree = if mod_dot.starts_with("Trusted") { "trusted/lean" } else { "theory" };
            let src = root.join(tree).join(rel.replace(".olean", ".lean"));
            let body = ov.get(mod_dot.as_str()).copied().unwrap_or("");
            write_file(&src, body.as_bytes());
        }
    }

    fn mk_fake_lean(bin: &Path, ver: &str, fail_base: &str, log: Option<&Path>) {
        write_file(&bin.with_file_name("ver"), format!("{ver}\n").as_bytes());
        let log_line =
            log.map_or(String::new(), |p| format!("printf 'x\\n' >> '{}'\n", p.display()));
        let fail_line = if fail_base.is_empty() {
            String::new()
        } else {
            format!("case \"$src\" in */{fail_base}) exit 1 ;; esac\n")
        };
        let script = format!(
            "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then\n  cat \"$(dirname \"$0\")/ver\"; \
             exit 0\nfi\nout=''; src=''\nwhile [ \"$#\" -gt 0 ]; do case \"$1\" in\n\
             -o) out=\"$2\"; shift 2 ;; -R) shift 2 ;; *) src=\"$1\"; shift ;; esac; done\n\
             {log_line}{fail_line}mkdir -p \"$(dirname \"$out\")\" && printf 'ok' > \"$out\"\n"
        );
        write_exec(bin, &script);
    }

    #[test]
    fn rustc_sysroot_digest_exercises_fake_rustc_target_lib_branches() {
        let dir = tempfile::tempdir().unwrap();
        let sr = dir.path().join("sr");
        let rustc = sr.join("bin/rustc");
        fs::create_dir_all(sr.join("lib")).unwrap();

        write_exec(&rustc, "#!/bin/sh\nexit 1\n");
        assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("-vV` failed"));

        write_exec(&rustc, "#!/bin/sh\necho 'rustc 1.0'\necho 'host: x86_64-unknown-linux-gnu'\n");
        assert!(compute_rustc_sysroot_digest(&sr).is_ok());

        write_file(&sr.join("lib/rustlib"), b"file");
        assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("inspect "));
        fs::remove_file(sr.join("lib/rustlib")).unwrap();

        write_file(&sr.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"), b"file");
        assert!(compute_rustc_sysroot_digest(&sr).unwrap_err().contains("expected directory"));
    }

    #[test]
    fn lean_cache_key_tracks_version_layout_libs_and_symlinks() {
        let dir = tempfile::tempdir().unwrap();
        let anneal = dir.path().join("anneal");
        mk_anneal_root(&anneal, &[]);
        let prefix = dir.path().join("prefix");
        let stdlib = prefix.join("lib/lean");
        fs::create_dir_all(&stdlib).unwrap();
        let lean_bin = prefix.join("bin/lean");
        assert!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).is_err());

        write_exec(&lean_bin, "#!/bin/sh\nexit 1\n");
        assert!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).is_err());

        mk_fake_lean(&lean_bin, "Lean 4.0", "", None);
        let k_v0 = compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap();
        write_file(&lean_bin.with_file_name("ver"), b"Lean 4.1\n");
        assert_ne!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap(), k_v0);

        // Separate wrapper binary checks `prefix/bin/lean` byte hashing.
        let wrapper = dir.path().join("wrapper_lean");
        mk_fake_lean(&wrapper, "Lean 4.1", "", None);
        let k_wrap1 = compute_lean_cache_key(&anneal, &wrapper, &stdlib).unwrap();
        mk_fake_lean(&lean_bin, "Lean 4.1", "alt", None);
        assert_ne!(compute_lean_cache_key(&anneal, &wrapper, &stdlib).unwrap(), k_wrap1);

        // Prefix lib filtering & escaping symlink rejection.
        write_file(&prefix.join("lib/ignored.txt"), b"a");
        let k_ign = compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap();
        write_file(&prefix.join("lib/ignored.txt"), b"b");
        assert_eq!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap(), k_ign);
        write_file(&prefix.join("lib/libfoo.so"), b"so1");
        assert_ne!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap(), k_ign);

        let outside = dir.path().join("outside");
        write_file(&outside.join("ext.so"), b"x");
        write_file(&outside.join("ext.lean"), b"x");
        symlink(outside.join("ext.so"), prefix.join("lib/bad.so")).unwrap();
        assert!(
            compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap_err().contains("escapes")
        );
        fs::remove_file(prefix.join("lib/bad.so")).unwrap();

        // Intra-prefix dir symlink and subdir succeed; escaping link fails.
        write_file(&prefix.join("extra/A.lean"), b"-- a");
        write_file(&stdlib.join("RealSub/B.lean"), b"-- b");
        symlink(prefix.join("extra"), stdlib.join("SymSub")).unwrap();
        assert!(compute_lean_cache_key(&anneal, &lean_bin, &stdlib).is_ok());

        symlink(outside.join("ext.lean"), stdlib.join("bad.lean")).unwrap();
        assert!(
            compute_lean_cache_key(&anneal, &lean_bin, &stdlib).unwrap_err().contains("escapes")
        );
        fs::remove_file(stdlib.join("bad.lean")).unwrap();

        // Custom stdlib layout derives prefix from `custom`, not `prefix`.
        let custom_stdlib = prefix.join("custom/stdlib");
        fs::create_dir_all(&custom_stdlib).unwrap();
        symlink(prefix.join("extra/A.lean"), custom_stdlib.join("esc_parent.lean")).unwrap();
        assert!(
            compute_lean_cache_key(&anneal, &lean_bin, &custom_stdlib)
                .unwrap_err()
                .contains("escapes")
        );
    }

    #[test]
    fn manifest_rejects_symlink_and_capture_validates_refused_stamps() {
        let dir = tempfile::tempdir().unwrap();
        let cache = dir.path().join("cache");
        let outside_olean = dir.path().join("outside.olean");
        write_file(&outside_olean, b"aa");
        write_file(&cache.join("a.olean"), b"aa");
        let ready = cache.join(".ready");
        write_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]).unwrap();

        fs::remove_file(cache.join("a.olean")).unwrap();
        symlink(&outside_olean, cache.join("a.olean")).unwrap();
        assert!(!validate_cached_artifact_manifest(&cache, &ready, "k1", &["a.olean"]));

        fs::remove_file(cache.join("a.olean")).unwrap();
        write_file(&cache.join("a.olean"), b"aa");
        let ready_sym = cache.join(".ready_sym");
        symlink(&ready, &ready_sym).unwrap();
        assert!(!validate_cached_artifact_manifest(&cache, &ready_sym, "k1", &["a.olean"]));

        let cap_bin = dir.path().join("capture");
        let lean_bin = dir.path().join("lean");
        mk_fake_lean(&lean_bin, "Lean 4.0", "", None);
        write_exec(
            &cap_bin,
            "#!/bin/sh\necho '{\"status\":\"unsupported\",\"reason\":\"once\"}'\nexit 1\n",
        );
        let sess = LeanTraceSession {
            anneal_root: dir.path().to_path_buf(),
            cache_root: dir.path().join("cap_cache"),
            capture_bin: cap_bin.clone(),
            capture_bin_sha256: "capsha".to_string(),
            rust_sysroot: dir.path().to_path_buf(),
            host_target: "x86_64-unknown-linux-gnu".to_string(),
            rustc_version_digest: "rver".to_string(),
            lean_bin,
            lean_driver_digest: "ldrv".to_string(),
            olean_paths: Vec::new(),
            dylib_search_path: OsString::new(),
            child_path: OsString::new(),
        };

        let check_refused = |expected: &str| match sess.capture_rust_source(
            dir.path(),
            "cr",
            "fn f() {}",
            &["f".to_string()],
        ) {
            CaptureAttempt::Refused { reason } => assert_eq!(reason, expected),
            other => panic!("expected CaptureAttempt::Refused({expected}), got {other:?}"),
        };
        check_refused("once");

        write_exec(
            &cap_bin,
            "#!/bin/sh\necho '{\"status\":\"unsupported\",\"reason\":\"rerun\"}'\nexit 1\n",
        );
        check_refused("once");

        let cap_dir = fs::read_dir(&sess.cache_root)
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .find(|p| p.is_dir())
            .unwrap();
        let stamp = cap_dir.join(".captured-refused");
        let orig = fs::read_to_string(&stamp).unwrap();

        for mut_json in [
            orig.replace("\"schema_version\": 1", "\"schema_version\": 2"),
            orig.replace("\"once\"", "\"   \""),
            orig.replacen("\"cache_key\": \"", "\"cache_key\": \"bad_", 1),
        ] {
            write_file(&stamp, mut_json.as_bytes());
            check_refused("rerun");
            write_file(&stamp, orig.as_bytes());
        }

        let outside_stamp = dir.path().join("outside_stamp");
        write_file(&outside_stamp, orig.as_bytes());
        fs::remove_file(&stamp).unwrap();
        symlink(&outside_stamp, &stamp).unwrap();
        check_refused("rerun");
    }

    #[test]
    fn ensure_lean_and_driver_oleans_builds_caches_and_checks_dag_cycles() {
        let dir = tempfile::tempdir().unwrap();
        let prefix = dir.path().join("prefix");
        let stdlib = prefix.join("lib/lean");
        fs::create_dir_all(&stdlib).unwrap();
        let lean_bin = prefix.join("bin/lean");
        let count_log = dir.path().join("compile_count");
        mk_fake_lean(&lean_bin, "Lean 4.0", "", Some(&count_log));

        let anneal_ok = dir.path().join("anneal_ok");
        mk_anneal_root(
            &anneal_ok,
            &[("Trusted", "-- comment\nimport Trusted\nfoo import Anneal.MirTotal.ExecTotal\n")],
        );
        let cache = dir.path().join("cache");
        let (paths, drv_key) =
            ensure_lean_and_driver_oleans(&anneal_ok, &lean_bin, &stdlib, &cache).unwrap();
        assert_eq!(drv_key.len(), 32);
        assert!(drv_key.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert!(paths[0].ends_with(format!("lean-itree-driver-{drv_key}")));
        let first_runs = fs::read_to_string(&count_log).unwrap().lines().count();
        assert!(first_runs > 1);

        let (paths2, drv_key2) =
            ensure_lean_and_driver_oleans(&anneal_ok, &lean_bin, &stdlib, &cache).unwrap();
        assert_eq!((paths2, drv_key2), (paths, drv_key));
        assert_eq!(fs::read_to_string(&count_log).unwrap().lines().count(), first_runs);

        let cache_bad = dir.path().join("cache_bad");
        mk_fake_lean(&lean_bin, "Lean 4.0", "Trusted.lean", None);
        assert!(
            ensure_lean_and_driver_oleans(&anneal_ok, &lean_bin, &stdlib, &cache_bad)
                .unwrap_err()
                .contains("compile Trusted failed")
        );

        let cache_drv_bad = dir.path().join("cache_drv_bad");
        mk_fake_lean(&lean_bin, "Lean 4.0", "ITreeDriver.lean", None);
        assert!(
            ensure_lean_and_driver_oleans(&anneal_ok, &lean_bin, &stdlib, &cache_drv_bad)
                .unwrap_err()
                .contains("compile ITreeDriver.lean failed")
        );

        let anneal_cyc = dir.path().join("anneal_cyc");
        mk_anneal_root(
            &anneal_cyc,
            &[("Trusted", "public import all Anneal.MirTotal.ExecTotal\n")],
        );
        mk_fake_lean(&lean_bin, "Lean 4.0", "", None);
        assert!(
            ensure_lean_and_driver_oleans(
                &anneal_cyc,
                &lean_bin,
                &stdlib,
                &dir.path().join("c_cyc")
            )
            .unwrap_err()
            .contains("cycle in Lean build DAG")
        );
    }
}
