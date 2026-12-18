// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stub-backed integration tests for Leg-3 `build_mir_eval_from_manifest`
//! Cargo hardlink-partner verification and `rustc` toolchain probing, plus
//! `RustcSession` / `MiriSession` staging permission and `lib/` hardlink
//! guards.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    env, fs,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    mir_eval_runner::build_mir_eval_from_manifest, miri_runner::MiriSession,
    rustc_runner::RustcSession,
};
use tempfile::TempDir;

const CHILD_ENV: &str = "ANNEAL_DIFF_MIR_EVAL_HL_CHILD";

fn write_stub_exec(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    // Stage executable via a child shell so no open write FD causes ETXTBSY.
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$2\" > \"$1\" && chmod 0755 \"$1\"", "sh"])
        .arg(path)
        .arg(body)
        .status()
        .unwrap();
    assert!(st.success(), "stage stub {}: {st}", path.display());
}

fn write_minimal_crate(ws: &Path) -> PathBuf {
    fs::create_dir_all(ws.join("src")).unwrap();
    let manifest = ws.join("Cargo.toml");
    fs::write(
        &manifest,
        "[package]\nname = \"anneal-mir-eval\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .unwrap();
    fs::write(ws.join("src/main.rs"), "fn main() {}\n").unwrap();
    manifest
}

fn setup_leg3_stubs(base: &Path, rustc_body: &str, cargo_body: &str) -> (PathBuf, PathBuf) {
    let sysroot = base.join("rust_sysroot");
    let bin_dir = sysroot.join("bin");
    fs::create_dir_all(sysroot.join("lib")).unwrap();
    fs::write(sysroot.join("lib/libprobe.so"), b"stub").unwrap();
    write_stub_exec(&bin_dir.join("rustc"), rustc_body);
    write_stub_exec(&bin_dir.join("cargo"), cargo_body);
    (sysroot, bin_dir)
}

fn run_child_scenario(
    test_fn: &str,
    mode: &str,
    base: &Path,
    bin_dir: &Path,
    rustup_home: Option<&Path>,
) {
    let exe = env::current_exe().expect("resolve test executable");
    let empty_home = base.join("empty_home");
    let empty_tmp = base.join("tmp");
    fs::create_dir_all(&empty_home).unwrap();
    fs::create_dir_all(&empty_tmp).unwrap();
    let mut path_entries =
        vec![bin_dir.to_path_buf(), PathBuf::from("/usr/bin"), PathBuf::from("/bin")];
    if let Some(sys_path) = env::var_os("PATH") {
        path_entries.extend(env::split_paths(&sys_path).filter(|p| p.starts_with("/nix/store")));
    }
    let path_env = env::join_paths(&path_entries).expect("join child PATH");
    let mut cmd = Command::new(exe);
    cmd.args(["--exact", test_fn, "--nocapture"])
        .env(CHILD_ENV, mode)
        .env("ANNEAL_CHILD_BASE", base)
        .env("PATH", &path_env)
        .env("HOME", &empty_home)
        .env("TMPDIR", &empty_tmp)
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("CARGO_HOME")
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("CARGO_NET_OFFLINE");
    if let Some(rh) = rustup_home {
        cmd.env("RUSTUP_HOME", rh);
    } else {
        cmd.env_remove("RUSTUP_HOME");
    }
    let out = cmd.output().expect("spawn isolated child test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "child scenario {mode:?} failed ({}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status,
    );
    let sentinel = format!("ANNEAL_MIR_EVAL_HL_CHILD_OK:{mode}");
    assert!(
        stdout.contains("test result: ok. 1 passed") && stdout.contains(&sentinel),
        "child scenario {mode:?} missed expected output:\nstdout:\n{stdout}\nstderr:\n{stderr}",
    );
}

fn cargo_stub_script(mode: &str) -> String {
    // Stub emits compiler-artifact JSON pointing at a real executable and
    // constructs specific hardlink layouts to probe deps/ and build/*/out/.
    format!(
        r#"#!/bin/sh
set -eu
manifest=""
target_dir=""
saw_linker_cfg=0
prev=""
for a in "$@"; do
  case "$prev" in
    --manifest-path) manifest="$a"; prev="" ;;
    --target-dir) target_dir="$a"; prev="" ;;
    --config)
      case "$a" in
        "target.probe-test-triple.linker="*) saw_linker_cfg=1 ;;
      esac
      prev="" ;;
    *) prev="$a" ;;
  esac
done
[ "$saw_linker_cfg" = "1" ] || {{ echo "missing target.probe-test-triple.linker" >&2; exit 2; }}
dbg="$target_dir/debug"
mkdir -p "$dbg/deps" "$dbg/build"
bin="$dbg/anneal-mir-eval"
printf '#!/bin/sh\nexit 0\n' > "$bin"
chmod 0755 "$bin"
case "{mode}" in
  valid_deps)
    ln "$bin" "$dbg/deps/anneal_mir_eval-abc123" ;;
  wrong_deps_prefix)
    ln "$bin" "$dbg/deps/unrelated-abc123" ;;
  dummy_deps_nlink1)
    ln "$bin" "$dbg/evil_outside"
    printf 'dummy\n' > "$dbg/deps/anneal_mir_eval-dummy" ;;
  other_deps_pair)
    ln "$bin" "$dbg/evil_outside"
    printf 'pair\n' > "$dbg/deps/anneal_mir_eval-other1"
    ln "$dbg/deps/anneal_mir_eval-other1" "$dbg/deps/anneal_mir_eval-other2" ;;
  valid_build_out)
    printf 'stray\n' > "$dbg/build/stray_file"
    mkdir -p "$dbg/build/pkg/0123abcd/out"
    ln "$bin" "$dbg/build/pkg/0123abcd/out/anneal_mir_eval" ;;
  bad_build_hash)
    mkdir -p "$dbg/build/pkg/bad_hash!/out"
    ln "$bin" "$dbg/build/pkg/bad_hash!/out/anneal_mir_eval" ;;
  *) echo "unknown mode" >&2; exit 3 ;;
esac
printf '%s%s%s\n' \
  '{{"reason":"compiler-artifact","manifest_path":"'"$manifest"'",' \
  '"target":{{"name":"anneal-mir-eval","kind":["bin"]}},' \
  '"profile":{{"test":false}},"executable":"'"$bin"'"}}'
exit 0
"#,
    )
}

fn rustc_probe_stub(sysroot: &Path, fail_vv: bool, require_ld: bool) -> String {
    let sys_str = sysroot.display().to_string();
    let vv_block = if fail_vv {
        "echo 'rustc -vV boom' >&2; exit 1 ;;"
    } else if require_ld {
        r#"[ -n "${LD_LIBRARY_PATH:-}" ] || { echo 'missing LD_LIBRARY_PATH' >&2; exit 4; }
    printf 'rustc 1.98.0-nightly\nhost: probe-test-triple\n' ;;"#
    } else {
        "printf 'rustc 1.98.0-nightly\nhost: probe-test-triple\n' ;;"
    };
    format!(
        r#"#!/bin/sh
set -eu
case "$*" in
  *"-vV"*) {vv_block}
  *"--print sysroot"*) printf '%s\n' '{sys_str}' ;;
  *"--print cfg"*) printf 'target_pointer_width="64"\n' ;;
  *) exit 0 ;;
esac
exit 0
"#
    )
}

#[test]
fn build_mir_eval_hardlink_partners_and_rustc_probe_edges() {
    if let Ok(mode) = env::var(CHILD_ENV) {
        let base = PathBuf::from(env::var_os("ANNEAL_CHILD_BASE").unwrap());
        let manifest = base.join("ws/Cargo.toml");
        let res = build_mir_eval_from_manifest(&manifest);
        match mode.as_str() {
            "valid_deps" | "valid_build_out" => {
                let prepared = res.unwrap_or_else(|e| panic!("{mode} failed: {e}"));
                assert!(prepared.path.is_file(), "staged bin missing for {mode}");
            }
            "wrong_deps_prefix" | "dummy_deps_nlink1" | "other_deps_pair" | "bad_build_hash" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("must not be hardlinked outside Cargo deps"),
                    "unexpected error for {mode}: {err}"
                );
            }
            "lib_sub_reg_hl" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("file must not be a hardlink"),
                    "expected subdir reg hardlink error, got: {err}"
                );
            }
            "lib_sub_sym_hl" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("symlink must not be a hardlink"),
                    "expected subdir sym hardlink error, got: {err}"
                );
            }
            "rustup_sym" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("RUSTUP_HOME") && err.contains("symlink"),
                    "expected RUSTUP_HOME symlink error, got: {err}"
                );
            }
            "rustup_file" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("RUSTUP_HOME") && err.contains("not a directory"),
                    "expected RUSTUP_HOME non-dir error, got: {err}"
                );
            }
            "fail_vv" => {
                let err = res.unwrap_err();
                assert!(
                    err.contains("-vV") && err.contains("failed"),
                    "expected -vV failure, got: {err}"
                );
            }
            other => panic!("unexpected child mode: {other}"),
        }
        println!("ANNEAL_MIR_EVAL_HL_CHILD_OK:{mode}");
        return;
    }

    let fn_name = "build_mir_eval_hardlink_partners_and_rustc_probe_edges";
    for (mode, fail_vv, require_ld) in [
        ("valid_deps", false, true),
        ("wrong_deps_prefix", false, false),
        ("dummy_deps_nlink1", false, false),
        ("other_deps_pair", false, false),
        ("valid_build_out", false, true),
        ("bad_build_hash", false, false),
        ("fail_vv", true, false),
    ] {
        let root = TempDir::new().unwrap();
        let base = fs::canonicalize(root.path()).unwrap();
        let ws = base.join("ws");
        write_minimal_crate(&ws);
        let sysroot = base.join("rust_sysroot");
        let rustc_script = rustc_probe_stub(&sysroot, fail_vv, require_ld);
        let cargo_script = cargo_stub_script(mode);
        let (_, bin_dir) = setup_leg3_stubs(&base, &rustc_script, &cargo_script);
        run_child_scenario(fn_name, mode, &base, &bin_dir, None);
    }

    // Subdirectory hardlinks in tool_prefix/lib/sub/ must fail
    // inspect_sysroot_lib_dir_tree even when --print sysroot points cleanly
    // elsewhere and top-level staging does not walk subdirectories.
    for (mode, is_sym) in [("lib_sub_reg_hl", false), ("lib_sub_sym_hl", true)] {
        let root = TempDir::new().unwrap();
        let base = fs::canonicalize(root.path()).unwrap();
        let ws = base.join("ws");
        write_minimal_crate(&ws);
        let clean_sysroot = base.join("clean_sysroot");
        fs::create_dir_all(clean_sysroot.join("lib")).unwrap();
        let rustc_script = rustc_probe_stub(&clean_sysroot, false, false);
        let cargo_script = cargo_stub_script("valid_deps");
        let (tool_prefix, bin_dir) = setup_leg3_stubs(&base, &rustc_script, &cargo_script);
        let sub = tool_prefix.join("lib/sub");
        fs::create_dir_all(&sub).unwrap();
        if is_sym {
            symlink("../libprobe.so", sub.join("sym_a.so")).unwrap();
            fs::hard_link(sub.join("sym_a.so"), sub.join("sym_b.so")).unwrap();
        } else {
            fs::write(sub.join("reg_a.so"), b"a").unwrap();
            fs::hard_link(sub.join("reg_a.so"), sub.join("reg_b.so")).unwrap();
        }
        run_child_scenario(fn_name, mode, &base, &bin_dir, None);
    }

    // RUSTUP_HOME pointing to a symlink or file must fail ancestor scan.
    for (mode, is_sym) in [("rustup_sym", true), ("rustup_file", false)] {
        let root = TempDir::new().unwrap();
        let base = fs::canonicalize(root.path()).unwrap();
        let ws = base.join("ws");
        write_minimal_crate(&ws);
        let sysroot = base.join("rust_sysroot");
        let rustc_script = rustc_probe_stub(&sysroot, false, false);
        let cargo_script = cargo_stub_script("valid_deps");
        let (_, bin_dir) = setup_leg3_stubs(&base, &rustc_script, &cargo_script);
        let target_file = base.join("rustup_target");
        fs::write(&target_file, b"not_a_dir").unwrap();
        let rustup_home = if is_sym {
            let sym = base.join("rustup_sym");
            symlink(&target_file, &sym).unwrap();
            sym
        } else {
            target_file
        };
        run_child_scenario(fn_name, mode, &base, &bin_dir, Some(&rustup_home));
    }
}

#[test]
fn rustc_sysroot_lib_hardlinks_and_staging_mode_bits_edges() {
    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let lib_dir = base.join("sysroot/lib");
    let bin_dir = base.join("sysroot/bin");
    fs::create_dir_all(&lib_dir).unwrap();
    fs::create_dir_all(bin_dir.clone()).unwrap();

    // Stub rustc handles --print cfg/sysroot and dummy compile probes.
    let sys_str = base.join("sysroot").display().to_string();
    let rustc_body = format!(
        "#!/bin/sh\ncase \"$*\" in\n\
         *\"--print cfg\"*) printf 'target_pointer_width=\"64\"\\n' ;;\n\
         *\"--print sysroot\"*) printf '%s\\n' '{sys_str}' ;;\n\
         *) exit 0 ;;\nesac\n"
    );
    write_stub_exec(&bin_dir.join("rustc"), &rustc_body);

    // Regular 0o644 file, symlink to 0o644 file, and symlink to 0o755 file.
    let data_file = lib_dir.join("data.rlib");
    fs::write(&data_file, b"rlib").unwrap();
    fs::set_permissions(&data_file, fs::Permissions::from_mode(0o644)).unwrap();
    let exec_file = lib_dir.join("exec.so");
    fs::write(&exec_file, b"so").unwrap();
    fs::set_permissions(&exec_file, fs::Permissions::from_mode(0o755)).unwrap();
    symlink("data.rlib", lib_dir.join("sym_data.rlib")).unwrap();
    symlink("exec.so", lib_dir.join("sym_exec.so")).unwrap();

    let session = RustcSession::prepare(&base.join("sysroot")).expect("prepare clean sysroot");
    let staged_lib = Path::new(&session.ld_library_path);
    for non_exec in ["data.rlib", "sym_data.rlib"] {
        let mode = fs::metadata(staged_lib.join(non_exec)).unwrap().permissions().mode();
        assert_eq!(mode & 0o111, 0, "{non_exec} must stay non-executable (0o{mode:o})");
    }
    let exec_mode = fs::metadata(staged_lib.join("sym_exec.so")).unwrap().permissions().mode();
    assert_ne!(exec_mode & 0o111, 0, "sym_exec.so must stay executable (0o{exec_mode:o})");

    // Hardlinked regular file in sysroot/lib must fail directory scan.
    let hl_reg_a = lib_dir.join("reg_a.so");
    let hl_reg_b = lib_dir.join("reg_b.so");
    fs::write(&hl_reg_a, b"reg").unwrap();
    fs::hard_link(&hl_reg_a, &hl_reg_b).unwrap();
    let err_reg = RustcSession::prepare(&base.join("sysroot")).unwrap_err();
    assert!(
        err_reg.contains("file must not be a hardlink"),
        "expected lib regular-file hardlink error, got: {err_reg}"
    );
    fs::remove_file(&hl_reg_b).unwrap();
    fs::remove_file(&hl_reg_a).unwrap();

    // Hardlinked symlink in sysroot/lib must fail inspect_sysroot_lib_dir_tree.
    let hl_sym_a = lib_dir.join("sym_hl_a.so");
    let hl_sym_b = lib_dir.join("sym_hl_b.so");
    symlink("data.rlib", &hl_sym_a).unwrap();
    fs::hard_link(&hl_sym_a, &hl_sym_b).unwrap();
    let err_sym = RustcSession::prepare(&base.join("sysroot")).unwrap_err();
    assert!(
        err_sym.contains("symlink must not be a hardlink"),
        "expected lib symlink hardlink error, got: {err_sym}"
    );
}

#[test]
fn miri_session_stamp_copy_preserves_non_exec_mode() {
    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let rust_sys = base.join("rust_sysroot");
    let cache = base.join("cache");
    fs::create_dir_all(rust_sys.join("lib/rustlib/src/rust/library/vendor")).unwrap();

    let rustc_body = "#!/bin/sh\n\
        case \"$*\" in\n\
          *\"-vV\"*)\n\
            printf 'rustc 1.98.0-nightly\\nrelease: 1.98.0-nightly\\n'\n\
            printf 'host: probe-test-triple\\ncommit-hash: deadbeef\\n' ;;\n\
          *) exit 0 ;;\n\
        esac\n";
    write_stub_exec(&rust_sys.join("bin/rustc"), rustc_body);
    let cargo_body = "#!/bin/sh\nset -eu\n\
        mkdir -p \"$MIRI_SYSROOT/lib/rustlib/probe-test-triple/lib\"\n\
        : > \"$MIRI_SYSROOT/lib/rustlib/probe-test-triple/lib/libstd.rlib\"\nexit 0\n";
    write_stub_exec(&rust_sys.join("bin/cargo"), cargo_body);
    write_stub_exec(&rust_sys.join("bin/miri"), "#!/bin/sh\nexit 0\n");
    write_stub_exec(&rust_sys.join("bin/cargo-miri"), "#!/bin/sh\nexit 0\n");

    let session = MiriSession::prepare_with_env(&rust_sys, &cache, |_| None)
        .expect("prepare miri sysroot offline");
    let stamp = session.miri_sysroot.join(".anneal-miri-ready");
    let mode = fs::metadata(&stamp).expect("stat staged .anneal-miri-ready").permissions().mode();
    assert_eq!(mode & 0o111, 0, ".anneal-miri-ready must stay 0o444 (got 0o{mode:o})");
}
