// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stub-backed integration tests for Lean prebuilt overlay validation and
//! sysroot digest scanning in `anneal_differential_tests::lean_runner`.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    env,
    fmt::Write as _,
    fs::{self, Permissions},
    io::ErrorKind,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::lean_runner::LeanSession;
use anneal_testkit::ToolchainEnv;
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};

const CHILD_PATHS_ENV: &str = "ANNEAL_PREBUILT_EDGE_CHILD_PATHS";
const OK_PREFIX: &str = "ANNEAL_EDGE_OK:";
const ERR_PREFIX: &str = "ANNEAL_EDGE_ERR:";
const CANONICAL_FLAGS: &[&str] =
    &["-j1", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false"];

struct ModeRestoreGuard(PathBuf, u32);

impl ModeRestoreGuard {
    fn lock_000(path: &Path) -> Self {
        let mode = fs::metadata(path).unwrap().permissions().mode();
        fs::set_permissions(path, Permissions::from_mode(0o000)).unwrap();
        Self(path.to_path_buf(), mode)
    }
}

impl Drop for ModeRestoreGuard {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.0, Permissions::from_mode(self.1));
    }
}

fn hex_digest(h: Sha256) -> String {
    h.finalize().iter().fold(String::with_capacity(64), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

fn sha256_bytes_hex(bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    hex_digest(h)
}

fn sha256_file_hex(path: &Path) -> String {
    sha256_bytes_hex(&fs::read(path).unwrap())
}

fn feed_len_str(h: &mut Sha256, value: &str) {
    h.update((value.len() as u64).to_le_bytes());
    h.update(value.as_bytes());
}

fn compute_transitive_sha(
    part_shas: &[String],
    edges: &[(&str, bool, bool, bool, &str)],
) -> String {
    let mut sorted = edges.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));
    let mut h = Sha256::new();
    h.update(b"anneal-olean-transitive-v1\0");
    h.update((part_shas.len() as u64).to_le_bytes());
    for sha in part_shas {
        feed_len_str(&mut h, &sha.to_ascii_lowercase());
    }
    h.update((sorted.len() as u64).to_le_bytes());
    for (m, exp, all, meta, trans) in sorted {
        feed_len_str(&mut h, m);
        h.update([u8::from(exp), u8::from(all), u8::from(meta)]);
        feed_len_str(&mut h, &trans.to_ascii_lowercase());
    }
    hex_digest(h)
}

fn write_exec_stub(path: &Path, body: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, body).unwrap();
    fs::set_permissions(path, Permissions::from_mode(0o755)).unwrap();
}

fn mirror_lean_tree(src_root: &Path, dst_root: &Path) {
    for entry in fs::read_dir(src_root).unwrap() {
        let entry = entry.unwrap();
        let (src, dst) = (entry.path(), dst_root.join(entry.file_name()));
        if entry.file_type().unwrap().is_dir() {
            mirror_lean_tree(&src, &dst);
        } else if src.extension().and_then(|e| e.to_str()) == Some("lean") {
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            fs::write(&dst, b"module\n").unwrap();
        }
    }
}

fn handled_as_prepare_child() -> bool {
    let Some(raw) = env::var_os(CHILD_PATHS_ENV) else {
        return false;
    };
    let text = raw.to_string_lossy();
    let p: Vec<&str> = text.lines().collect();
    assert_eq!(p.len(), 6, "malformed child path payload: {text:?}");
    let tools = ToolchainEnv {
        cli: None,
        capture: Some(PathBuf::from(p[4])),
        auditor: None,
        lean: PathBuf::from(p[1]),
        lean_bin_dir: PathBuf::from(p[2]),
        sysroot: PathBuf::from(p[3]),
        prebuilt_dir: None,
        has_ndjson_quorum_tools: false,
    };
    match LeanSession::prepare(Path::new(p[0]), &tools, Path::new(p[5])) {
        Ok(session) => println!("\n{OK_PREFIX}{}", session.prebuilt_overlay),
        Err(err) => println!("\n{ERR_PREFIX}{}", err.replace('\n', "\\n")),
    }
    true
}

struct Fixture {
    _tmp: tempfile::TempDir,
    anneal_root: PathBuf,
    lean_root: PathBuf,
    rust_sysroot: PathBuf,
    capture_bin: PathBuf,
    install_root: PathBuf,
    cache_root: PathBuf,
    sysroot_sha: String,
    lean_bin_sha: String,
}

impl Fixture {
    fn new(fail_on_trusted: bool) -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(tmp.path()).unwrap();
        let anneal_root = base.join("anneal_root");
        let root_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for rel in ["trusted/lean", "theory"] {
            mirror_lean_tree(&root_dir.join(rel), &anneal_root.join(rel));
        }

        let lean_root = base.join("lean_root");
        let lean_bin = lean_root.join("bin/lean");
        let reject = if fail_on_trusted {
            r#"for a in "$@"; do case "$a" in *Trusted.lean) exit 1;; esac; done"#
        } else {
            ""
        };
        let stub = format!(
            "#!/bin/sh\nset -eu\nfor a in \"$@\"; do case \"$a\" in \
             --version) echo \"Lean (version 4.34.1)\"; exit 0;; \
             --print-prefix) cd \"$(dirname \"$0\")/..\" && pwd -P; exit 0;; \
             esac; done\n{reject}\nout=\"\"; prev=\"\"\n\
             for a in \"$@\"; do if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi; \
             prev=\"$a\"; done\n[ -n \"$out\" ]\n\
             mkdir -p \"$(dirname \"$out\")\"\nprintf 'fake-olean' > \"$out\"\n"
        );
        write_exec_stub(&lean_bin, &stub);
        let lean_bin_sha = sha256_file_hex(&lean_bin);

        let sys_lib = lean_root.join("lib/lean");
        let mut sys_manifest = String::new();
        for (rel, data) in [
            ("Init/Prelude.olean", b"init-prelude".as_slice()),
            ("Lean/Core.olean", b"lean-core".as_slice()),
            ("Std/Data.olean", b"std-data".as_slice()),
        ] {
            let p = sys_lib.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(&p, data).unwrap();
            let _ = writeln!(sys_manifest, "{rel}:{}", sha256_bytes_hex(data));
        }
        let sysroot_sha = sha256_bytes_hex(sys_manifest.as_bytes());

        let rust_sysroot = base.join("rust_sysroot");
        write_exec_stub(&rust_sysroot.join("bin/rustc"), "#!/bin/sh\nexit 0\n");
        fs::create_dir_all(rust_sysroot.join("lib")).unwrap();
        let capture_bin = base.join("bin/anneal-rustc-capture");
        write_exec_stub(&capture_bin, "#!/bin/sh\nexit 0\n");
        let (install_root, cache_root) = (base.join("install_root"), base.join("cache_root"));
        fs::create_dir_all(&install_root).unwrap();
        fs::create_dir_all(&cache_root).unwrap();

        Self {
            _tmp: tmp,
            anneal_root,
            lean_root,
            rust_sysroot,
            capture_bin,
            install_root,
            cache_root,
            sysroot_sha,
            lean_bin_sha,
        }
    }

    fn prebuilt_dir(&self) -> PathBuf {
        self.install_root.join("share/anneal/prebuilt")
    }

    fn prepare_in_child(&self, test_name: &str) -> Result<String, String> {
        if self.cache_root.exists() {
            fs::remove_dir_all(&self.cache_root).unwrap();
        }
        fs::create_dir_all(&self.cache_root).unwrap();
        let payload = format!(
            "{}\n{}\n{}\n{}\n{}\n{}",
            self.anneal_root.display(),
            self.lean_root.join("bin/lean").display(),
            self.lean_root.join("bin").display(),
            self.rust_sysroot.display(),
            self.capture_bin.display(),
            self.cache_root.display(),
        );
        let out = Command::new(env::current_exe().unwrap())
            .args(["--exact", test_name, "--nocapture"])
            .env("ANNEAL_TEST_INSTALL_ROOT", &self.install_root)
            .env(CHILD_PATHS_ENV, payload)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "child crashed:\nstdout:\n{stdout}\nstderr:\n{stderr}");
        for line in stdout.lines() {
            if let Some((_, label)) = line.split_once(OK_PREFIX) {
                return Ok(label.to_owned());
            }
            if let Some((_, err)) = line.split_once(ERR_PREFIX) {
                return Err(err.to_owned());
            }
        }
        panic!("missing child marker in {test_name}:\nstdout:\n{stdout}\nstderr:\n{stderr}");
    }

    fn entry(&self, module: &str, src: &Path, imports: Vec<Value>, parts: Vec<Value>) -> Value {
        json!({
            "kind": "module",
            "module": module,
            "lean_sha256": self.lean_bin_sha,
            "sysroot_manifest_sha256": self.sysroot_sha,
            "source_sha256": sha256_file_hex(src),
            "is_module": true,
            "flags": CANONICAL_FLAGS,
            "imports": imports,
            "parts": parts,
        })
    }
}

fn write_part(pb_dir: &Path, stem: &str, suffix: &str, data: &[u8]) -> (Value, String) {
    let rel = format!("lib/{stem}.{suffix}");
    let full = pb_dir.join(&rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(&full, data).unwrap();
    let sha = sha256_bytes_hex(data);
    (json!({ "suffix": suffix, "path": rel, "sha256": sha }), sha)
}

fn write_standard_parts(pb_dir: &Path, stem: &str) -> (Vec<Value>, Vec<String>) {
    let mut vals = Vec::new();
    let mut shas = Vec::new();
    for suffix in ["olean", "ir", "ir.sig"] {
        let (v, s) = write_part(pb_dir, stem, suffix, format!("{stem}-{suffix}").as_bytes());
        vals.push(v);
        shas.push(s);
    }
    (vals, shas)
}

fn write_manifest(pb_dir: &Path, entries: Vec<Value>) {
    fs::create_dir_all(pb_dir).unwrap();
    let doc = json!({ "schema_version": 2, "entries": entries });
    fs::write(pb_dir.join("manifest.json"), serde_json::to_vec_pretty(&doc).unwrap()).unwrap();
}

#[test]
fn prebuilt_dir_and_manifest_filesystem_fallbacks() {
    if handled_as_prepare_child() {
        return;
    }
    let name = "prebuilt_dir_and_manifest_filesystem_fallbacks";
    let fx = Fixture::new(false);
    let pb_dir = fx.prebuilt_dir();
    let share_anneal = pb_dir.parent().unwrap().to_path_buf();

    assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:missing_prebuilt_dir");

    fs::create_dir_all(&pb_dir).unwrap();
    {
        let _guard = ModeRestoreGuard::lock_000(&share_anneal);
        if fs::symlink_metadata(&pb_dir).is_err_and(|e| e.kind() == ErrorKind::PermissionDenied) {
            assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:unreadable_prebuilt_dir");
        }
    }

    fs::remove_dir_all(&pb_dir).unwrap();
    fs::write(&pb_dir, b"not-a-dir").unwrap();
    assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:invalid_prebuilt_dir");

    fs::remove_file(&pb_dir).unwrap();
    fs::create_dir_all(&pb_dir).unwrap();
    assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:missing_manifest");

    let manifest_path = pb_dir.join("manifest.json");
    fs::write(&manifest_path, b"{}").unwrap();
    {
        let _guard = ModeRestoreGuard::lock_000(&pb_dir);
        if fs::symlink_metadata(&manifest_path)
            .is_err_and(|e| e.kind() == ErrorKind::PermissionDenied)
        {
            assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:unreadable_manifest");
        }
    }
}

#[test]
fn sysroot_artifact_filtering_and_symlink_rejection() {
    if handled_as_prepare_child() {
        return;
    }
    let name = "sysroot_artifact_filtering_and_symlink_rejection";
    let fx = Fixture::new(false);
    let trusted_src = fx.anneal_root.join("trusted/lean/Trusted.lean");
    // Three leading spaces place `/-` at byte 3 so advancing by 2 lands on
    // `-/` at byte 5 instead of skipping past the block comment.
    fs::write(&trusted_src, b"   /--/\nmodule\n").unwrap();

    let sys_lib = fx.lean_root.join("lib/lean");
    fs::write(sys_lib.join("Extra.olean"), b"extra").unwrap();
    fs::write(sys_lib.join("README.txt"), b"readme").unwrap();

    let pb_dir = fx.prebuilt_dir();
    let (parts, _) = write_standard_parts(&pb_dir, "Trusted");
    write_manifest(&pb_dir, vec![fx.entry("Trusted", &trusted_src, vec![], parts)]);
    assert!(fx.prepare_in_child(name).unwrap().starts_with("staged:1/"));

    let std_dir = sys_lib.join("Std");
    fs::remove_dir_all(&std_dir).unwrap();
    symlink(sys_lib.join("Init"), &std_dir).unwrap();
    // Lean toolchain `lib` staging rejects symlinked package subdirectories.
    let err = fx.prepare_in_child(name).unwrap_err();
    assert!(
        err.contains("must not contain symlink in subdirectory"),
        "unexpected staging error: {err}"
    );
}

#[test]
fn prebuilt_transitive_import_sha_and_validation_edges() {
    if handled_as_prepare_child() {
        return;
    }
    let name = "prebuilt_transitive_import_sha_and_validation_edges";
    let fx = Fixture::new(false);
    let pb_dir = fx.prebuilt_dir();
    let types_src = fx.anneal_root.join("trusted/lean/Trusted/MirAst/Types.lean");
    let places_src = fx.anneal_root.join("trusted/lean/Trusted/MirAst/Places.lean");

    let (types_parts, types_shas) = write_standard_parts(&pb_dir, "Trusted/MirAst/Types");
    let (places_parts, _) = write_standard_parts(&pb_dir, "Trusted/MirAst/Places");
    let types_trans = compute_transitive_sha(&types_shas, &[]);
    let types_entry = fx.entry("Trusted.MirAst.Types", &types_src, vec![], types_parts);

    let valid_imp = json!({
        "module": "Trusted.MirAst.Types",
        "is_exported": false,
        "import_all": false,
        "is_meta": false,
        "part_sha256s": types_shas,
        "transitive_sha256": types_trans,
    });
    write_manifest(
        &pb_dir,
        vec![
            types_entry.clone(),
            fx.entry(
                "Trusted.MirAst.Places",
                &places_src,
                vec![valid_imp.clone()],
                places_parts.clone(),
            ),
        ],
    );
    assert!(fx.prepare_in_child(name).unwrap().starts_with("staged:2/"));

    let mut bad_len = valid_imp.clone();
    bad_len["part_sha256s"] = json!([types_shas[0]]);
    let mut wrong_part = valid_imp.clone();
    wrong_part["part_sha256s"] = json!(["a".repeat(64), types_shas[1], types_shas[2]]);
    let mut wrong_trans = valid_imp;
    wrong_trans["transitive_sha256"] = json!("b".repeat(64));

    for bad_imp in [bad_len, wrong_part, wrong_trans] {
        write_manifest(
            &pb_dir,
            vec![
                types_entry.clone(),
                fx.entry("Trusted.MirAst.Places", &places_src, vec![bad_imp], places_parts.clone()),
            ],
        );
        assert!(fx.prepare_in_child(name).unwrap().starts_with("staged:1/"));
    }
}

#[test]
fn prebuilt_external_import_field_and_hex_validation() {
    if handled_as_prepare_child() {
        return;
    }
    let name = "prebuilt_external_import_field_and_hex_validation";
    let fx = Fixture::new(false);
    let pb_dir = fx.prebuilt_dir();
    let trusted_src = fx.anneal_root.join("trusted/lean/Trusted.lean");
    let (parts, _) = write_standard_parts(&pb_dir, "Trusted");

    let valid_ext = json!({
        "module": "Init.Prelude",
        "is_exported": false,
        "import_all": false,
        "is_meta": false,
        "part_sha256s": ["0".repeat(64)],
        "transitive_sha256": "1".repeat(64),
    });
    write_manifest(
        &pb_dir,
        vec![fx.entry("Trusted", &trusted_src, vec![valid_ext.clone()], parts.clone())],
    );
    assert!(fx.prepare_in_child(name).unwrap().starts_with("staged:1/"));

    for key in ["is_exported", "import_all", "is_meta"] {
        let mut imp = valid_ext.clone();
        imp.as_object_mut().unwrap().remove(key);
        write_manifest(&pb_dir, vec![fx.entry("Trusted", &trusted_src, vec![imp], parts.clone())]);
        assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:digest_mismatch");
    }
    for (field, val) in [
        ("part_sha256s", json!([])),
        ("part_sha256s", json!(["not_hex"])),
        ("transitive_sha256", json!("not_hex")),
    ] {
        let mut imp = valid_ext.clone();
        imp[field] = val;
        write_manifest(&pb_dir, vec![fx.entry("Trusted", &trusted_src, vec![imp], parts.clone())]);
        assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:digest_mismatch");
    }
}

#[test]
fn prebuilt_part_suffix_order_and_staging_required() {
    if handled_as_prepare_child() {
        return;
    }
    let name = "prebuilt_part_suffix_order_and_staging_required";
    let fx = Fixture::new(false);
    let pb_dir = fx.prebuilt_dir();
    let trusted_src = fx.anneal_root.join("trusted/lean/Trusted.lean");

    let (p_olean, _) = write_part(&pb_dir, "Trusted", "olean", b"trusted-olean");
    let (p_ir, _) = write_part(&pb_dir, "Trusted", "ir", b"trusted-ir");

    write_manifest(
        &pb_dir,
        vec![fx.entry("Trusted", &trusted_src, vec![], vec![p_olean.clone(), p_olean.clone()])],
    );
    assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:digest_mismatch");

    write_manifest(&pb_dir, vec![fx.entry("Trusted", &trusted_src, vec![], vec![p_ir, p_olean])]);
    assert_eq!(fx.prepare_in_child(name).unwrap(), "skipped:digest_mismatch");

    // Prebuilt staging must satisfy `Trusted` without invoking `lean` compile.
    let fx_fail = Fixture::new(true);
    let pb_fail = fx_fail.prebuilt_dir();
    let (parts, _) = write_standard_parts(&pb_fail, "Trusted");
    let trusted_fail_src = fx_fail.anneal_root.join("trusted/lean/Trusted.lean");
    write_manifest(&pb_fail, vec![fx_fail.entry("Trusted", &trusted_fail_src, vec![], parts)]);
    assert!(fx_fail.prepare_in_child(name).unwrap().starts_with("staged:1/"));
}
