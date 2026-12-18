// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal-ndjson-merge` covering:
//! - `build_import_artifacts_map` surfacing non-`NotFound` metadata errors,
//! - `NdjsonWriter::flush` propagating `EFBIG` under `RLIMIT_FSIZE`,
//! - `SuppProcessHandle::drop` reaping a live `leanexport` child on error,
//! - clean-sysroot `leanexport` stderr tail (last 600 chars under 1 MiB cap),
//! - `walk_reachable` excluding unreachable prefix decls while
//!   `split_closed_batch1` defers open-cone decls (`batch2_cache_emitted`),
//! - `StreamRole` error-code separation on corrupt `.ndjson.zst` streams.

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::{Duration, Instant},
};

use anneal_ndjson_merge::{
    MergeConfig, MergeError, PrefixInput, SysrootSupplementConfig, build_import_artifacts_map,
    exit_code, merge_ndjson, sha256_regular_file,
};
use tempfile::TempDir;

const META_LINE: &str = "\
    {\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
    \"format\":{\"version\":\"3.1.0\"},\
    \"lean\":{\"githash\":\"0123456789abcdef\",\"version\":\"4.35.0\"}}}";

fn bin_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_anneal-ndjson-merge"))
}

fn write_exec_script(path: &Path, body: &str) {
    fs::write(path, body).unwrap();
    let mut perms = fs::metadata(path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).unwrap();
}

/// RAII guard that kills a recorded PID on drop so failed runs never leak.
struct PidCleanupGuard {
    marker_path: PathBuf,
    armed: bool,
}

impl PidCleanupGuard {
    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for PidCleanupGuard {
    fn drop(&mut self) {
        if !self.armed {
            return;
        }
        if let Ok(raw) = fs::read_to_string(&self.marker_path) {
            let pid = raw.trim();
            if !pid.is_empty() {
                let _ = Command::new("kill").args(["-9", pid]).status();
            }
        }
    }
}

#[test]
fn artifacts_map_rejects_enametoolong_sidecar_probe() {
    let tmp = TempDir::new().unwrap();
    // 246 + ".olean" (6) = 252 <= 255 NAME_MAX, while ".olean.server" (13)
    // reaches 259 bytes and fails `symlink_metadata` with `ENAMETOOLONG`.
    let long_mod = "M".repeat(246);
    let olean_path = tmp.path().join(format!("{long_mod}.olean"));
    fs::write(&olean_path, b"olean").unwrap();

    let err = build_import_artifacts_map(&[tmp.path().to_path_buf()]).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::SUPPLEMENT_OR_IO);
    assert!(matches!(err, MergeError::Io(_)), "expected Io error, got {err:?}");
    assert!(err.to_string().contains("cannot stat"), "unexpected error: {err}");
}

#[test]
fn writer_flush_surfaces_efbig_under_rlimit_fsize_zero() {
    let tmp = TempDir::new().unwrap();
    let cache_path = tmp.path().join("cache.ndjson");
    let suffix_path = tmp.path().join("suffix.ndjson");
    let out_path = tmp.path().join("out.ndjson");

    let cache_data = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
    ]
    .join("\n")
        + "\n";
    let suffix_data = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"Goal"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"const":{"name":1,"us":[]},"ie":1}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    fs::write(&cache_path, cache_data).unwrap();
    fs::write(&suffix_path, suffix_data).unwrap();

    // Ignore SIGXFSZ so `BufWriter::flush` observes `EFBIG` instead of signal
    // termination, while `TempOutputGuard` creates a 0-byte file cleanly.
    let output = Command::new("/bin/sh")
        .arg("-c")
        .arg(
            "trap '' XFSZ && ulimit -f 0 && exec \"$1\" merge \
             --cache \"$2\" --suffix \"$3\" --out \"$4\"",
        )
        .arg("sh")
        .arg(bin_path())
        .arg(&cache_path)
        .arg(&suffix_path)
        .arg(&out_path)
        .output()
        .unwrap();

    assert_eq!(
        output.status.code(),
        Some(i32::from(exit_code::SUPPLEMENT_OR_IO)),
        "expected exit 5 on EFBIG flush failure, got status={:?}, stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("flush failed"), "missing flush diagnostic: {stderr}");
}

#[test]
fn supp_process_handle_drop_kills_child_and_retains_stderr_tail() {
    let tmp = TempDir::new().unwrap();
    let cache_path = tmp.path().join("cache.ndjson");
    let suffix_path = tmp.path().join("suffix.ndjson");
    let inv_path = tmp.path().join("inv.json");
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    let cache_data = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"UnusedPrefix"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"CacheNeedsSys"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"SysLeaf"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"const":{"name":3,"us":[]},"ie":1}"#,
        r#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
        "{\"def\":{\"all\":[2],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\
         \"safety\":\"safe\",\"type\":0,\"value\":1}}",
    ]
    .join("\n")
        + "\n";
    let suffix_data = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"CacheNeedsSys"}}"#,
        r#"{"in":2,"str":{"pre":0,"str":"RootThm"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"const":{"name":1,"us":[]},"ie":1}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    fs::write(&cache_path, cache_data).unwrap();
    fs::write(&suffix_path, suffix_data).unwrap();
    fs::write(&inv_path, r#"{"SysLeaf":"Init.Prelude"}"#).unwrap();
    let (inv_sha, _) = sha256_regular_file(&inv_path).unwrap();

    // Part A: early Step-6 failure drops `SuppProcessHandle` and kills child.
    // A regular-file parent forces `create_dir_all` to fail (`EEXIST`).
    let out_blocker = tmp.path().join("out_blocker");
    fs::write(&out_blocker, b"not-a-dir").unwrap();
    let marker = tmp.path().join("child.pid");
    let marker_tmp = tmp.path().join("child.pid.tmp");
    let mut pid_guard = PidCleanupGuard { marker_path: marker.clone(), armed: true };
    let sleep_leanexport = bin_dir.join("leanexport_sleep");
    let script_sleep = format!(
        "#!/bin/sh\nprintf '%s\\n' \"$$\" > '{}'\n/bin/mv '{}' '{}'\nexec /bin/sleep 30\n",
        marker_tmp.display(),
        marker_tmp.display(),
        marker.display(),
    );
    write_exec_script(&sleep_leanexport, &script_sleep);

    let started = Instant::now();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_path.clone(),
            expect_zstd_sha256: None,
        },
        suffix_path: suffix_path.clone(),
        out_path: out_blocker.join("out.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: sleep_leanexport,
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    let elapsed = started.elapsed();
    assert!(
        elapsed < Duration::from_secs(5),
        "SuppProcessHandle::drop took too long ({elapsed:?}), likely did not kill child"
    );
    assert_eq!(err.exit_code(), exit_code::SUPPLEMENT_OR_IO);
    assert!(matches!(err, MergeError::Io(_)), "expected Io error, got {err:?}");
    assert!(
        err.to_string().contains("cannot create output directory"),
        "expected Step-6 create_dir_all failure, got: {err}"
    );

    // Wait briefly for a leaked child to finish writing its PID marker.
    let deadline = Instant::now() + Duration::from_millis(250);
    while !marker.exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    if let Ok(raw) = fs::read_to_string(&marker) {
        let pid = raw.trim();
        let alive = Command::new("kill").args(["-0", pid]).status().unwrap().success();
        assert!(!alive, "SuppProcessHandle::drop leaked live child pid {pid}");
    }
    pid_guard.disarm();

    // Part B: 3 KiB stderr fits under the 1 MiB cap, preserving last 600 chars.
    let err_leanexport = bin_dir.join("leanexport_long_err");
    let pad = "P".repeat(3000);
    let script_err =
        format!("#!/bin/sh\nprintf '%sSTDERR_TAIL_SENTINEL\\n' '{pad}' >&2\nexit 1\n",);
    write_exec_script(&err_leanexport, &script_err);

    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_path.clone(),
            expect_zstd_sha256: None,
        },
        suffix_path: suffix_path.clone(),
        out_path: tmp.path().join("out_err.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: err_leanexport,
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::SUPPLEMENT_OR_IO);
    assert!(
        matches!(err, MergeError::SupplementFailed(_)),
        "expected SupplementFailed, got {err:?}"
    );
    let msg = err.to_string();
    assert!(
        msg.contains("STDERR_TAIL_SENTINEL"),
        "expected untruncated stderr tail sentinel, got: {msg}"
    );
    assert!(
        msg.contains(&"P".repeat(579)) && !msg.contains(&"P".repeat(580)),
        "expected exact 600-char tail truncation bound (579 P + 21-char sentinel), got: {msg}"
    );

    // Part C: `walk_reachable` excludes unreachable decl 0 while
    // `split_closed_batch1` defers the open-cone decl without miscounting
    // pre-selected deferred cache decls in `batch2_cache_emitted`.
    let supp_payload = tmp.path().join("supp_payload.ndjson");
    let supp_data = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"SysLeaf"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
    ]
    .join("\n")
        + "\n";
    fs::write(&supp_payload, supp_data).unwrap();
    let ok_leanexport = bin_dir.join("leanexport_ok");
    let script_ok = format!("#!/bin/sh\n/bin/cat '{}'\nexit 0\n", supp_payload.display());
    write_exec_script(&ok_leanexport, &script_ok);

    let out_ok = tmp.path().join("out_ok.ndjson");
    let stats = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None },
        suffix_path,
        out_path: out_ok.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: Some(inv_sha),
            leanexport_bin: ok_leanexport,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap();

    assert_eq!(stats.selected_prefix_decls, 1);
    assert_eq!(stats.sysroot_supplement.supp_emitted, 1);
    assert_eq!(stats.sysroot_supplement.batch2_cache_emitted, 0);
    assert_eq!(stats.out_decls, 3);
    let merged = fs::read_to_string(&out_ok).unwrap();
    assert!(!merged.contains("UnusedPrefix"), "unexpected unreachable decl: {merged}");
    let opaque_pos = merged.find("\"opaque\":").expect("missing SysLeaf opaque decl");
    let def_pos = merged.find("\"def\":").expect("missing CacheNeedsSys def decl");
    let thm_pos = merged.find("\"thm\":").expect("missing RootThm thm decl");
    assert!(
        opaque_pos < def_pos && def_pos < thm_pos,
        "expected SysLeaf -> CacheNeedsSys -> RootThm declaration order: {merged}"
    );
}

#[test]
fn stream_role_zstd_decode_failure_edges() {
    let tmp = TempDir::new().unwrap();

    // Corrupt `.ndjson.zst` suffix -> `MalformedNdjson` (rc=2), while
    // corrupt `.ndjson.zst` single-file cache -> `IntegrityMismatch` (rc=4).
    let valid_ndjson = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"opaque":{"all":[1],"levelParams":[],"name":1,"type":0,"value":0}}"#,
    ]
    .join("\n")
        + "\n";
    let valid_cache = tmp.path().join("valid_cache.ndjson");
    fs::write(&valid_cache, &valid_ndjson).unwrap();
    let corrupt_zst = tmp.path().join("corrupt.ndjson.zst");
    fs::write(&corrupt_zst, b"not-a-zstd-frame").unwrap();

    let err_suffix = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: valid_cache, expect_zstd_sha256: None },
        suffix_path: corrupt_zst.clone(),
        out_path: tmp.path().join("out_s.ndjson"),
        supplement: None,
        no_supp: true,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err_suffix.exit_code(), exit_code::POLICY_OR_USAGE);
    assert!(matches!(err_suffix, MergeError::MalformedNdjson(_)), "got {err_suffix:?}");

    let err_cache = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: corrupt_zst, expect_zstd_sha256: None },
        suffix_path: tmp.path().join("unused_suffix.ndjson"),
        out_path: tmp.path().join("out_c.ndjson"),
        supplement: None,
        no_supp: true,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err_cache.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(matches!(err_cache, MergeError::IntegrityMismatch(_)), "got {err_cache:?}");
}
