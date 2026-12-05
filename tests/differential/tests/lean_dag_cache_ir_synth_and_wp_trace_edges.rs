// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stub-backed integration tests for `LeanSession` DAG caching, prebuilt
//! eval-IR synthesis, `select_captured_body`, `u128` WHNF exclusion, WP
//! step-trace bisection, and `parse_lean_payload` `OVF` signedness edges.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    env, fs,
    os::unix::fs::PermissionsExt as _,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    corpus::LitmusCase,
    lean_runner::{LeanSession, parse_lean_payload},
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use anneal_testkit::ToolchainEnv;
use sha2::{Digest as _, Sha256};
use tempfile::TempDir;

const PREBUILT_FLAGS: [&str; 4] =
    ["-j1", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false"];

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn write_executable(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create stub parent dir");
    }
    fs::write(path, body).expect("write stub script");
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod stub executable");
}

fn mirror_lean_stubs(src_dir: &Path, dst_dir: &Path) {
    for entry in fs::read_dir(src_dir).expect("read lean source tree") {
        let entry = entry.expect("read dir entry");
        let file_type = entry.file_type().expect("stat dir entry");
        let src_path = entry.path();
        let dst_path = dst_dir.join(entry.file_name());
        if file_type.is_dir() {
            if entry.file_name() != ".lake" {
                mirror_lean_stubs(&src_path, &dst_path);
            }
        } else if src_path.extension().and_then(|ext| ext.to_str()) == Some("lean") {
            fs::create_dir_all(dst_dir).expect("create stub tree dir");
            fs::write(&dst_path, "-- stub\n").expect("write lean stub");
        }
    }
}

struct LeanStubHarness {
    _root: TempDir,
    base: PathBuf,
    anneal_root: PathBuf,
    lean_bin: PathBuf,
    tools: ToolchainEnv,
    cache_root: PathBuf,
}

impl LeanStubHarness {
    fn new(version_mode: &str) -> Self {
        let root = TempDir::new().expect("create tempdir");
        let base = fs::canonicalize(root.path()).expect("canonicalize tempdir");
        let anneal_root = base.join("anneal_root");
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for tree in ["trusted/lean", "theory"] {
            mirror_lean_stubs(&repo_root.join(tree), &anneal_root.join(tree));
        }

        let sysroot = base.join("rust_sysroot");
        fs::create_dir_all(sysroot.join("lib")).expect("mkdir sysroot lib");
        write_executable(
            &sysroot.join("bin/rustc"),
            r#"#!/bin/sh
echo "rustc 1.98.0-nightly (stub)"
exit 0
"#,
        );

        let lean_home = base.join("lean_home");
        fs::create_dir_all(lean_home.join("lib/lean")).expect("mkdir lean stdlib");
        let lean_bin = lean_home.join("bin/lean");
        let lean_script = r#"#!/bin/sh
if [ "${1:-}" = "--print-prefix" ]; then echo "__LEAN_HOME__"; exit 0; fi
if [ "${1:-}" = "--version" ]; then
  case "__VER_MODE__" in
    fail) echo "Lean (version 4.34.1, fail)"; echo "ver err" >&2; exit 1 ;;
    empty) exit 0 ;;
    *) echo "Lean (version 4.34.1, stub)"; exit 0 ;;
  esac
fi
out_path="" last_arg="" prev=""
for a in "$@"; do [ "$prev" = "-o" ] && out_path="$a"; prev="$a"; last_arg="$a"; done
if [ -n "$out_path" ]; then
  echo "$last_arg" >> "__BASE__/compile.log"
  [ -f "__BASE__/fail_compile" ] && echo "compile boom" >&2 && exit 1
  [ -f "__BASE__/forbid_trusted_synth" ] && case "$last_arg" in */Trusted.lean) exit 1 ;; esac
  [ -f "__BASE__/fail_types_synth" ] && case "$last_arg" in */Types.lean) exit 1 ;; esac
  mkdir -p "$(dirname "$out_path")" && printf 'olean\n' > "$out_path"
  if [ ! -f "__BASE__/omit_ir" ]; then
    s="${out_path%.olean}"; printf 'ir\n' > "${s}.ir"; printf 'irsig\n' > "${s}.ir.sig"
  fi
  exit 0
fi
base="$(basename "$last_arg")"
case "$base" in
  Probe.lean)
    if grep -q '"c_arg128"' "$last_arg"; then
      echo "ANNEAL_LEAN_CASE:c_arg128:RETURNED:INT:i32:u:1"
      echo "ANNEAL_LEAN_CASE:c_ret128:RETURNED:INT:i128:u:1"
    fi
    if grep -q '"case_trace_over"' "$last_arg"; then
      echo "ANNEAL_LEAN_CASE:case_trace_over:RETURNED:BOOL:true"
      echo "ANNEAL_LEAN_TRACE:case_trace_over:17|0@s0"
    fi
    if grep -q '"case_trace_3cp"' "$last_arg"; then
      echo "ANNEAL_LEAN_CASE:case_trace_3cp:RETURNED:BOOL:true"
      echo "ANNEAL_LEAN_TRACE:case_trace_3cp:10|0@s0|3@s3|8@s8"
    fi
    exit 0 ;;
  WpProbe_*.lean)
    cp "$last_arg" "__BASE__/last_wp.lean"
    exit 0 ;;
esac
exit 0
"#
        .replace("__LEAN_HOME__", &lean_home.to_string_lossy())
        .replace("__BASE__", &base.to_string_lossy())
        .replace("__VER_MODE__", version_mode);
        write_executable(&lean_bin, &lean_script);

        let capture_bin = base.join("bin/anneal-rustc-capture");
        write_executable(
            &capture_bin,
            r#"#!/bin/sh
out_dir="" prev=""
for a in "$@"; do [ "$prev" = "--out-dir" ] && out_dir="$a"; prev="$a"; done
mkdir -p "$out_dir"
echo "def program : Nat := 0" > "$out_dir/Captured.lean"
s3="[{},{},{}]"
ret='{"kind":"ret"}'
b() { printf '{"identity":"%s","arg_count":0,"local_tys":[],"blocks":[%s]}' "$1" "$2"; }
{
  printf '{"program":{"bodies":['
  b "fn_ok" "{\"statements\":$s3,\"terminator\":$ret}"
  for n in fn_dup2 fn_dup2 fn_dup3 fn_dup3 fn_dup3; do
    printf ','; b "$n" "{\"statements\":[],\"terminator\":$ret}"
  done
  printf ']}}\n'
} > "$out_dir/capture.json"
printf '{"status":"captured","capture":"%s/capture.json",' "$out_dir"
printf '"lean":"%s/Captured.lean"}\n' "$out_dir"
"#,
        );

        let tools = ToolchainEnv {
            cli: None,
            capture: Some(capture_bin),
            auditor: None,
            lean: lean_bin.clone(),
            lean_bin_dir: lean_home.join("bin"),
            sysroot,
            prebuilt_dir: None,
            has_ndjson_quorum_tools: false,
        };
        let cache_root = base.join("lean_cache");
        Self { _root: root, base, anneal_root, lean_bin, tools, cache_root }
    }

    fn prepare(&self) -> Result<LeanSession, String> {
        LeanSession::prepare(&self.anneal_root, &self.tools, &self.cache_root)
    }

    fn group_dir(&self, name: &str) -> PathBuf {
        let dir = self.base.join(name);
        fs::create_dir_all(&dir).expect("mkdir group_dir");
        dir
    }
}

fn empty_prebuilt_sysroot_sha() -> String {
    sha256_hex(b"")
}

fn build_prebuilt_entry(
    prebuilt_dir: &Path,
    lean_sha: &str,
    sysroot_sha: &str,
    src_path: &Path,
    module: &str,
    exts: &[&str],
    deps: &[(&str, Vec<String>, String)],
) -> (serde_json::Value, Vec<String>, String) {
    let rel_stem = module.replace('.', "/");
    let mut parts = Vec::new();
    let mut part_shas = Vec::new();
    for ext in exts {
        let rel_file = format!("{rel_stem}.{ext}");
        let abs = prebuilt_dir.join(&rel_file);
        fs::create_dir_all(abs.parent().expect("parent")).expect("mkdir prebuilt");
        let bytes = format!("prebuilt:{module}:{ext}\n");
        fs::write(&abs, bytes.as_bytes()).expect("write prebuilt part");
        let sha = sha256_hex(bytes.as_bytes());
        part_shas.push(sha.clone());
        parts.push(serde_json::json!({ "suffix": ext, "path": rel_file, "sha256": sha }));
    }

    let mut sorted = deps.to_vec();
    sorted.sort_by(|a, b| a.0.cmp(b.0));
    let mut tr = Sha256::new();
    tr.update(b"anneal-olean-transitive-v1\0");
    tr.update((part_shas.len() as u64).to_le_bytes());
    for sha in &part_shas {
        tr.update((sha.len() as u64).to_le_bytes());
        tr.update(sha.as_bytes());
    }
    tr.update((sorted.len() as u64).to_le_bytes());
    let mut imports = Vec::new();
    for (dep_mod, dep_parts, dep_trans) in sorted {
        tr.update((dep_mod.len() as u64).to_le_bytes());
        tr.update(dep_mod.as_bytes());
        tr.update([1u8, 0u8, 0u8]);
        tr.update((dep_trans.len() as u64).to_le_bytes());
        tr.update(dep_trans.as_bytes());
        imports.push(serde_json::json!({
            "module": dep_mod, "is_exported": true, "import_all": false, "is_meta": false,
            "part_sha256s": dep_parts, "transitive_sha256": dep_trans,
        }));
    }
    let trans_sha = format!("{:x}", tr.finalize());
    let src_bytes = fs::read(src_path).expect("read lean stub source");
    let entry = serde_json::json!({
        "kind": "module", "module": module, "lean_sha256": lean_sha,
        "sysroot_manifest_sha256": sysroot_sha, "source_sha256": sha256_hex(&src_bytes),
        "is_module": false, "flags": PREBUILT_FLAGS, "imports": imports, "parts": parts,
    });
    (entry, part_shas, trans_sha)
}

fn litmus_case(
    id: &str,
    function: &str,
    src: &Path,
    args: Vec<MirValue>,
    expected_return: Option<MirValue>,
) -> LitmusCase {
    LitmusCase {
        id: id.to_owned(),
        source_rel: PathBuf::from("fixture.rs"),
        source_abs: src.to_path_buf(),
        function: function.to_owned(),
        category: "stub".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args,
        expected_return,
        fuel: 16,
    }
}

fn spawn_clean_child(test_name: &str, envs: &[(&str, &str)]) {
    let mut cmd = Command::new(env::current_exe().expect("current_exe"));
    cmd.args(["--exact", test_name, "--nocapture"]).env_remove("ANNEAL_TEST_INSTALL_ROOT");
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn child test");
    assert!(
        out.status.success(),
        "child `{test_name}` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn dag_cache_invalidation_stamp_tamper_and_file_collision_edges() {
    if env::var_os("ANNEAL_DIFF_DAG_CHILD").is_none() {
        spawn_clean_child(
            "dag_cache_invalidation_stamp_tamper_and_file_collision_edges",
            &[("ANNEAL_DIFF_DAG_CHILD", "1")],
        );
        return;
    }
    for (mode, msg) in [("fail", "exit 1"), ("empty", "empty stdout")] {
        let err = LeanStubHarness::new(mode).prepare().expect_err(msg);
        assert!(err.contains("--version` failed"), "{mode}: {err}");
    }

    let h = LeanStubHarness::new("ok");
    let s1 = h.prepare().expect("initial LeanSession::prepare");
    assert_eq!(s1.prebuilt_overlay, "none");
    let compile_count =
        || fs::read_to_string(h.base.join("compile.log")).map(|s| s.lines().count()).unwrap_or(0);
    let c1 = compile_count();
    assert!(c1 > 0, "expected initial DAG compilation");

    // Warm cache hit skips recompilation even when compile stub errors.
    fs::write(h.base.join("fail_compile"), "").expect("arm fail_compile");
    let s2 = h.prepare().expect("warm cache hit must not compile");
    assert_eq!(s2.prebuilt_overlay, "none");
    assert_eq!(s2.olean_paths.len(), s1.olean_paths.len());
    assert_eq!(compile_count(), c1);
    fs::remove_file(h.base.join("fail_compile")).expect("disarm fail_compile");

    // Tampering stamp version or label forces cache miss and rebuild.
    let dag_dir = fs::read_dir(&h.cache_root)
        .expect("read lean_cache")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| p.is_dir())
        .expect("cached dag dir");
    let orig_ready = fs::read_to_string(dag_dir.join(".anneal-oleans-ready")).expect("read stamp");
    for (from, to) in
        [("\"version\": 2", "\"version\": 99"), ("\"label\": \"none\"", "\"label\": \"x\"")]
    {
        fs::write(dag_dir.join(".anneal-oleans-ready"), orig_ready.replacen(from, to, 1)).unwrap();
        let before = compile_count();
        h.prepare().expect("tampered stamp rebuilds cleanly");
        assert!(compile_count() > before, "tampered stamp must trigger rebuild");
    }

    // Replacing the cached directory with a regular file recovers cleanly.
    fs::remove_dir_all(&dag_dir).expect("remove cached dag dir");
    fs::write(&dag_dir, b"poison-file").expect("plant regular file at cache dir");
    let before_file = compile_count();
    h.prepare().expect("file collision at dag cache dir recovers");
    assert!(compile_count() > before_file, "file collision must recompile");

    // Modifying `Trusted.lean` invalidates cache key to a distinct directory.
    let before_mod = compile_count();
    fs::write(h.anneal_root.join("trusted/lean/Trusted.lean"), "-- modified\n").expect("modify");
    h.prepare().expect("modified Trusted.lean prepares new key");
    assert!(compile_count() > before_mod, "source change must recompile");
    let dag_dirs: Vec<_> = fs::read_dir(&h.cache_root)
        .expect("read cache_root")
        .filter_map(Result::ok)
        .filter(|e| {
            e.path().is_dir()
                && e.file_name().to_str().is_some_and(|n| n.starts_with("lean-mirtotal-full-"))
        })
        .collect();
    assert_eq!(dag_dirs.len(), 2, "expected 2 distinct cache dirs, got {}", dag_dirs.len());
}

#[test]
fn body_selection_128bit_wp_trace_and_ovf_parse_edges() {
    let h = LeanStubHarness::new("ok");
    let session = h.prepare().expect("prepare LeanSession");
    let src = h.base.join("fixture.rs");
    fs::write(&src, "pub fn placeholder() {}\n").expect("write source");

    for (group_name, fn_name, needle) in [
        ("g_dup2", "fn_dup2", "ambiguous exact captured body match"),
        ("g_dup3", "fn_dup3", "ambiguous exact captured body match"),
        ("g_miss", "fn_missing", "missing body for function"),
    ] {
        let g = h.group_dir(group_name);
        let c = litmus_case("c_sel", fn_name, &src, Vec::new(), None);
        let err = session
            .capture_and_evaluate_group(&g, "cap_sel", &src, &[&c])
            .expect_err("ambiguous or missing body must fail");
        assert!(err.contains(needle), "{group_name}: expected `{needle}`, got {err}");
    }

    // `case_uses_128bit` excludes both u128 args and u128 expected_return.
    let g_128 = h.group_dir("g_128");
    let u32_1 = MirValue::Int { int_kind: IntKind::U32, bits: 1 };
    let u128_1 = MirValue::Int { int_kind: IntKind::U128, bits: 1 };
    let c_arg128 =
        litmus_case("c_arg128", "fn_ok", &src, vec![u128_1.clone()], Some(u32_1.clone()));
    let c_ret128 = litmus_case("c_ret128", "fn_ok", &src, vec![u32_1], Some(u128_1));
    let (_, res_128) = session
        .capture_and_evaluate_group(&g_128, "cap_128", &src, &[&c_arg128, &c_ret128])
        .expect("128-bit cases evaluate without WP");
    assert!(!res_128["c_arg128"].kernel_checked, "u128 arg skips kernel WP");
    assert!(!res_128["c_ret128"].kernel_checked, "u128 ret skips kernel WP");

    // Trace exceeding `wp_fuel` (17 > 16) drops checkpoints; 3-cp splits steps.
    let eval_wp = |group: &str, id: &str| {
        let c = litmus_case(id, "fn_ok", &src, Vec::new(), Some(MirValue::Bool { value: true }));
        let (_, res) = session
            .capture_and_evaluate_group(&h.group_dir(group), group, &src, &[&c])
            .expect("WP trace case");
        assert!(res[id].kernel_checked, "{id} must be kernel_checked");
        fs::read_to_string(h.base.join("last_wp.lean")).expect("read WpProbe")
    };
    let wp_over = eval_wp("g_trace_over", "case_trace_over");
    assert!(!wp_over.contains("wp_st_0_0"), "17 > 16 steps must not split: {wp_over}");
    let wp_3cp = eval_wp("g_trace_3cp", "case_trace_3cp");
    for needle in [
        "wp_seg_0_0 :\n",
        ") 3 wp_st_0_0 = .step wp_st_0_1",
        "wp_seg_0_1 :\n",
        ") 5 wp_st_0_1 = .step wp_st_0_2",
        ") 2 wp_st_0_2 =",
        "evalFuel_split (n1 := 5) (n2 := 2) rfl wp_seg_0_1 wp_tail_0",
    ] {
        assert!(wp_3cp.contains(needle), "missing `{needle}` in {wp_3cp}");
    }

    let ovf = ObservedOutcome::Returned {
        value: MirValue::OverflowPair { int_kind: IntKind::I32, bits: 1, overflow: true },
    };
    assert_eq!(parse_lean_payload("RETURNED:OVF:i32:s:1:true"), Ok(ovf));
}

#[test]
fn prebuilt_ir_synth_and_partial_overlay_edges() {
    let child_role = env::var("ANNEAL_DIFF_CHILD_ROLE").ok();
    let Some(role) = child_role.as_deref() else {
        for subcase in ["synth_ok", "synth_fail", "synth_missing_ir", "partial_overlay"] {
            let root = TempDir::new().expect("create child install root");
            let base = fs::canonicalize(root.path()).expect("canonicalize install root");
            let base_str = base.to_str().expect("UTF-8 install root");
            spawn_clean_child(
                "prebuilt_ir_synth_and_partial_overlay_edges",
                &[("ANNEAL_TEST_INSTALL_ROOT", base_str), ("ANNEAL_DIFF_CHILD_ROLE", subcase)],
            );
        }
        return;
    };

    let install_root =
        PathBuf::from(env::var_os("ANNEAL_TEST_INSTALL_ROOT").expect("install root"));
    let pb_dir = install_root.join("share/anneal/prebuilt");
    fs::create_dir_all(&pb_dir).expect("mkdir prebuilt dir");

    let h = LeanStubHarness::new("ok");
    let lean_sha = sha256_hex(&fs::read(&h.lean_bin).expect("read lean stub"));
    let sysroot_sha = empty_prebuilt_sysroot_sha();
    let src_of = |rel: &str| h.anneal_root.join("trusted/lean").join(rel);
    let mk_entry =
        |rel: &str, module: &str, exts: &[&str], deps: &[(&str, Vec<String>, String)]| {
            build_prebuilt_entry(&pb_dir, &lean_sha, &sysroot_sha, &src_of(rel), module, exts, deps)
        };
    let (e_trusted, _, _) = mk_entry("Trusted.lean", "Trusted", &["olean"], &[]);
    let (e_types, t_parts, t_trans) =
        mk_entry("Trusted/MirAst/Types.lean", "Trusted.MirAst.Types", &["olean", "ir"], &[]);
    let (e_places, _, _) = mk_entry(
        "Trusted/MirAst/Places.lean",
        "Trusted.MirAst.Places",
        &["olean", "ir.sig"],
        &[("Trusted.MirAst.Types", t_parts, t_trans)],
    );

    let entries = if role == "partial_overlay" {
        // Only `Trusted.MirAst.Types` (`deps = []`) is valid; omit `Places`.
        vec![e_types]
    } else {
        vec![e_trusted, e_types, e_places]
    };
    let manifest = serde_json::json!({ "schema_version": 2, "entries": entries });
    fs::write(pb_dir.join("manifest.json"), serde_json::to_vec_pretty(&manifest).unwrap())
        .expect("write manifest.json");

    match role {
        "synth_ok" => {
            fs::write(h.base.join("forbid_trusted_synth"), "").expect("arm forbid_trusted_synth");
            let s = h.prepare().expect("synth_ok prepare");
            assert!(s.prebuilt_overlay.starts_with("staged:3/"), "{}", s.prebuilt_overlay);
            assert!(s.olean_paths[0].join("Trusted/MirAst/Types.ir.sig").is_file());
            assert!(s.olean_paths[0].join("Trusted/MirAst/Places.ir").is_file());
        }
        "synth_fail" => {
            fs::write(h.base.join("fail_types_synth"), "").expect("arm fail_types_synth");
            let err = h.prepare().expect_err("synth failure must error");
            assert!(err.contains("synthesize IR for Trusted.MirAst.Types failed"), "{err}");
        }
        "synth_missing_ir" => {
            fs::write(h.base.join("omit_ir"), "").expect("arm omit_ir");
            let err = h.prepare().expect_err("missing synthesized IR must error");
            assert!(
                err.contains("synthesized IR artifact missing for Trusted.MirAst.Types"),
                "{err}"
            );
        }
        "partial_overlay" => {
            let s = h.prepare().expect("partial_overlay prepare");
            assert!(s.prebuilt_overlay.starts_with("staged:1/"), "{}", s.prebuilt_overlay);
        }
        other => panic!("unexpected child role `{other}`"),
    }
}
