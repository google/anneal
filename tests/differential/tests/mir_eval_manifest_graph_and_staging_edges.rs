// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `mir_eval_runner` manifest path/glob filtering,
//! dependency normalization, workspace root staging, registry lockfile checks,
//! cache-root validation, and `RUSTUP_HOME`/`CARGO_NET_OFFLINE` forwarding.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    env, fs, io,
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    mir_eval_runner::build_mir_eval_from_manifest, resolve_cache_root,
};
use tempfile::TempDir;

struct ChmodGuard {
    path: PathBuf,
    orig_mode: u32,
}

impl ChmodGuard {
    fn new(path: PathBuf, temp_mode: u32, orig_mode: u32) -> Self {
        fs::set_permissions(&path, fs::Permissions::from_mode(temp_mode))
            .expect("apply temp permissions");
        Self { path, orig_mode }
    }
}

impl Drop for ChmodGuard {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(self.orig_mode));
    }
}

fn write_file(path: &Path, contents: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, contents).expect("write file");
}

fn write_exec(path: &Path, contents: &str) {
    write_file(path, contents);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod exec");
}

fn minimal_pkg_toml(name: &str, extra: &str) -> String {
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{extra}")
}

fn assert_err_contains(res: Result<impl std::fmt::Debug, String>, needle: &str, label: &str) {
    match res {
        Err(err) => assert!(err.contains(needle), "{label}: expected {needle:?} in {err:?}"),
        Ok(val) => panic!("{label}: expected Err containing {needle:?}, got Ok({val:?})"),
    }
}

#[test]
fn manifest_graph_direct_rejections_and_cache_root_edges() {
    let tmp = TempDir::new().expect("create tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");

    // Uncreated child under `0o000` dir must fail stat (non-root only).
    let denied_cache = base.join("denied_cache");
    fs::create_dir_all(&denied_cache).expect("create denied_cache");
    {
        let _guard = ChmodGuard::new(denied_cache.clone(), 0o000, 0o755);
        if matches!(
            fs::symlink_metadata(denied_cache.join("child")),
            Err(ref e) if e.kind() == io::ErrorKind::PermissionDenied
        ) {
            assert_err_contains(
                resolve_cache_root(&base, Some(&denied_cache.join("child"))),
                "stat --cache-root",
                "denied cache root",
            );
        }
    }

    // Empty dependency path and parent traversal past filesystem root.
    let empty_dep = base.join("empty_dep");
    write_file(
        &empty_dep.join("Cargo.toml"),
        &minimal_pkg_toml("empty_dep", "[dependencies]\nd = { path = \"\" }\n"),
    );
    assert_err_contains(
        build_mir_eval_from_manifest(&empty_dep.join("Cargo.toml")),
        "empty or NUL",
        "empty dep path",
    );

    let esc_dep = base.join("esc_dep");
    let too_many_ups = "../".repeat(base.components().count() + 5);
    write_file(
        &esc_dep.join("Cargo.toml"),
        &minimal_pkg_toml(
            "esc_dep",
            &format!("[dependencies]\nd = {{ path = \"{too_many_ups}escape\" }}\n"),
        ),
    );
    assert_err_contains(
        build_mir_eval_from_manifest(&esc_dep.join("Cargo.toml")),
        "escaped filesystem root",
        "escaped root dep path",
    );

    // Unreadable dependency ancestor must fail `stat Cargo path dependency`.
    let denied_dep = base.join("denied_dep");
    let locked_parent = denied_dep.join("locked_dir");
    fs::create_dir_all(locked_parent.join("sub")).expect("create locked_dir/sub");
    write_file(
        &denied_dep.join("Cargo.toml"),
        &minimal_pkg_toml("denied_dep", "[dependencies]\nd = { path = \"locked_dir/sub\" }\n"),
    );
    {
        let _guard = ChmodGuard::new(locked_parent.clone(), 0o000, 0o755);
        if matches!(
            fs::symlink_metadata(locked_parent.join("sub")),
            Err(ref e) if e.kind() == io::ErrorKind::PermissionDenied
        ) {
            assert_err_contains(
                build_mir_eval_from_manifest(&denied_dep.join("Cargo.toml")),
                "stat Cargo path dependency",
                "denied dep path",
            );
        }
    }

    // Ambient `.cargo` inside staged workspace member must be rejected.
    let ws_amb = base.join("ws_amb");
    write_file(&ws_amb.join("Cargo.toml"), "[workspace]\nmembers = [\"pkg\", \"poisoned\"]\n");
    write_file(&ws_amb.join("pkg/Cargo.toml"), &minimal_pkg_toml("pkg", ""));
    write_file(&ws_amb.join("poisoned/Cargo.toml"), &minimal_pkg_toml("poisoned", ""));
    write_file(&ws_amb.join("poisoned/.cargo/config.toml"), "[build]\n");
    assert_err_contains(
        build_mir_eval_from_manifest(&ws_amb.join("Cargo.toml")),
        "ambient `.cargo` entry rejected inside staged",
        "ambient .cargo inside staged tree",
    );

    // Dependency sharing only `/` with `base` must fail common-root check.
    if let Some(root_child) =
        [Path::new("/tmp"), Path::new("/opt"), Path::new("/var")].into_iter().find(|p| {
            !base.starts_with(p)
                && fs::symlink_metadata(p).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir())
        })
    {
        let root_esc = base.join("root_esc");
        fs::create_dir_all(&root_esc).expect("create root_esc");
        let ups = "../".repeat(root_esc.components().count().saturating_sub(1));
        let child_name = root_child.file_name().expect("root child name").to_string_lossy();
        write_file(
            &root_esc.join("Cargo.toml"),
            &minimal_pkg_toml(
                "root_esc",
                &format!("[dependencies]\next = {{ path = \"{ups}{child_name}\" }}\n"),
            ),
        );
        assert_err_contains(
            build_mir_eval_from_manifest(&root_esc.join("Cargo.toml")),
            "must share a non-root staging ancestor",
            "common root is slash",
        );
    }
}

fn child_path_with_nix_store(first_dir: &Path) -> String {
    let mut entries = vec![first_dir.to_path_buf()];
    if let Some(sys_path) = env::var_os("PATH") {
        entries.extend(env::split_paths(&sys_path).filter(|p| p.starts_with("/nix/store")));
    }
    env::join_paths(&entries).expect("join child PATH").to_string_lossy().into_owned()
}

fn spawn_child_case(case_name: &str, envs: &[(&str, &str)], remove_envs: &[&str]) {
    let exe = env::current_exe().expect("current_exe");
    let mut cmd = Command::new(exe);
    cmd.arg("--exact")
        .arg("staged_workspace_build_and_cargo_env_edges")
        .arg("--nocapture")
        .env("ANNEAL_MIR_EVAL_CHILD_CASE", case_name);
    for key in remove_envs {
        cmd.env_remove(key);
    }
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn child test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "child {case_name} failed ({}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status,
    );
    let sentinel = format!("ANNEAL_MIR_EVAL_CHILD_DONE:{case_name}");
    assert!(stdout.contains(&sentinel), "child {case_name} missing {sentinel}:\n{stdout}");
    assert!(stdout.contains("1 passed"), "child {case_name} missing '1 passed':\n{stdout}");
}

fn write_stub_rustc(path: &Path, sysroot_dir: &Path) {
    let script = format!(
        r#"#!/bin/sh
set -eu
case "$*" in
  *"--print sysroot"*) printf '%s\n' '{}' ;;
  *"-vV"*) printf 'rustc 1.98.0-nightly\nhost: x86_64-unknown-linux-gnu\n' ;;
esac
"#,
        sysroot_dir.display(),
    );
    write_exec(path, &script);
}

fn write_stub_cargo(path: &Path) {
    let script = r#"#!/bin/sh
set -eu
manifest="" target_dir=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --manifest-path) manifest="$2"; shift 2 ;;
    --target-dir) target_dir="$2"; shift 2 ;;
    *) shift ;;
  esac
done
[ "${CARGO_NET_OFFLINE:-}" = "true" ] || { echo "missing CARGO_NET_OFFLINE=true" >&2; exit 2; }
pkg_dir="$(dirname "$manifest")"
ws_dir="$(dirname "$pkg_dir")"
if grep -q 'name = "fail-pkg"' "$manifest"; then
  echo "intentional cargo failure" >&2
  exit 1
fi
if grep -q 'path = "does_not_exist"' "$manifest"; then
  [ ! -x "$ws_dir/Cargo.toml" ] || { echo "Cargo.toml unexpectedly executable" >&2; exit 3; }
  [ -f "$ws_dir/helper.sh" ] && [ -x "$ws_dir/helper.sh" ] || {
    echo "helper.sh missing or non-exec" >&2
    exit 4
  }
fi
if grep -q 'path = "../shared.rs"' "$manifest"; then
  [ -f "$ws_dir/extra_dir/data.txt" ] || { echo "missing extra_dir/data.txt" >&2; exit 5; }
fi
mkdir -p "$target_dir/debug/deps"
printf '#!/bin/sh\nexit 0\n' > "$target_dir/debug/anneal-mir-eval"
chmod 755 "$target_dir/debug/anneal-mir-eval"
ln "$target_dir/debug/anneal-mir-eval" "$target_dir/debug/deps/anneal_mir_eval-stub"
printf '#!/bin/sh\nexit 1\n' > "$target_dir/debug/evil_ex"
printf '#!/bin/sh\nexit 1\n' > "$target_dir/debug/evil_out"
emit_art() {
  printf '{"reason":"compiler-artifact","manifest_path":"%s",' "$1"
  printf '"target":{"name":"anneal-mir-eval","kind":["bin"]},'
  printf '"profile":{"test":false},"executable":"%s"}\n' "$2"
}
if grep -q '"../ex_out"' "$manifest"; then
  [ -f "$pkg_dir/ex/Cargo.toml" ] || { echo "missing ex/Cargo.toml" >&2; exit 6; }
  [ -f "$ws_dir/ex_out/Cargo.toml" ] || { echo "missing ex_out/Cargo.toml" >&2; exit 7; }
  emit_art "$pkg_dir/ex/Cargo.toml" "$target_dir/debug/evil_ex"
  emit_art "$ws_dir/ex_out/Cargo.toml" "$target_dir/debug/evil_out"
fi
if [ -f "$pkg_dir/pkg/Cargo.toml" ]; then
  emit_art "$pkg_dir/pkg/Cargo.toml" "$target_dir/debug/anneal-mir-eval"
else
  emit_art "$manifest" "$target_dir/debug/anneal-mir-eval"
fi
"#;
    write_exec(path, script);
}

fn run_child_case_a() {
    let base = PathBuf::from(env::var("ANNEAL_TEST_BASE").expect("ANNEAL_TEST_BASE"));

    // 1. Virtual workspace (`copy_full=false`), git lock, missing/bare deps.
    let ws1 = base.join("ws_root_only");
    write_file(&ws1.join("Cargo.toml"), "[workspace]\nmembers = [\"pkg\"]\n");
    fs::set_permissions(ws1.join("Cargo.toml"), fs::Permissions::from_mode(0o644))
        .expect("chmod ws Cargo.toml");
    write_exec(&ws1.join("helper.sh"), "#!/bin/sh\nexit 0\n");
    write_file(
        &ws1.join("Cargo.lock"),
        "version = 3\n[[package]]\nname = \"bad/git\"\nversion = \"1.0.0\"\n\
         source = \"git+https://example.com/r\"\n",
    );
    fs::create_dir_all(ws1.join("pkg/bare_dir")).expect("create bare_dir");
    write_file(
        &ws1.join("pkg/Cargo.toml"),
        &minimal_pkg_toml(
            "anneal-mir-eval",
            "[dependencies]\nmissing = { path = \"does_not_exist\" }\n\
             bare = { path = \"bare_dir\" }\n",
        ),
    );
    write_file(&ws1.join("pkg/src/main.rs"), "fn main() {}\n");
    build_mir_eval_from_manifest(&ws1.join("pkg/Cargo.toml"))
        .expect("ws_root_only build must succeed");

    // 1b. Workspace-root artifact exclusion (`ex*` and `../ex_out`).
    let ws_ex = base.join("ws_excl_root/ws");
    write_file(
        &ws_ex.join("Cargo.toml"),
        "[workspace]\nmembers = [\"pkg\", \"ex\", \"../ex_out\"]\n\
         exclude = [\"ex*\", \"../ex_out\"]\n",
    );
    write_file(&ws_ex.join("ex/Cargo.toml"), &minimal_pkg_toml("ex", ""));
    write_file(&ws_ex.join("ex/src/lib.rs"), "");
    write_file(&base.join("ws_excl_root/ex_out/Cargo.toml"), &minimal_pkg_toml("ex_out", ""));
    write_file(&base.join("ws_excl_root/ex_out/src/lib.rs"), "");
    write_file(
        &ws_ex.join("pkg/Cargo.toml"),
        &minimal_pkg_toml(
            "anneal-mir-eval",
            "[dependencies]\nex = { path = \"../ex\" }\nex_out = { path = \"../../ex_out\" }\n",
        ),
    );
    write_file(&ws_ex.join("pkg/src/main.rs"), "fn main() {}\n");
    build_mir_eval_from_manifest(&ws_ex.join("Cargo.toml"))
        .expect("ws_excl must ignore excluded artifacts");

    // 1c. Excluded glob `./crates/bad*` must skip `bad_dir` symlink.
    let ws_glob = base.join("ws_glob");
    write_file(
        &ws_glob.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\nexclude = [\"./crates/bad*\"]\n",
    );
    write_file(&ws_glob.join("crates/bad_dir/Cargo.toml"), &minimal_pkg_toml("bad", ""));
    write_file(&ws_glob.join("target_file"), "x");
    symlink(ws_glob.join("target_file"), ws_glob.join("crates/bad_dir/sym")).expect("symlink bad");
    write_file(
        &ws_glob.join("crates/good_dir/Cargo.toml"),
        &minimal_pkg_toml("anneal-mir-eval", ""),
    );
    write_file(&ws_glob.join("crates/good_dir/src/main.rs"), "fn main() {}\n");
    build_mir_eval_from_manifest(&ws_glob.join("crates/good_dir/Cargo.toml"))
        .expect("ws_glob must exclude bad_dir symlink");

    // 2. Virtual workspace upgraded to `copy_full=true` via `[lib] path`.
    let ws2 = base.join("ws_upgrade");
    write_file(&ws2.join("Cargo.toml"), "[workspace]\nmembers = [\"pkg\"]\n");
    write_file(&ws2.join("shared.rs"), "");
    write_file(&ws2.join("extra_dir/data.txt"), "ok");
    write_file(
        &ws2.join("pkg/Cargo.toml"),
        &minimal_pkg_toml(
            "anneal-mir-eval",
            "[lib]\npath = \"../shared.rs\"\n[[bin]]\nname = \"anneal-mir-eval\"\n\
             path = \"src/main.rs\"\n",
        ),
    );
    write_file(&ws2.join("pkg/src/main.rs"), "fn main() {}\n");
    build_mir_eval_from_manifest(&ws2.join("pkg/Cargo.toml"))
        .expect("ws_upgrade build must succeed");

    // 3. Failing `cargo build` must fail with `building --mir-eval-manifest`.
    let ws_fail = base.join("ws_fail");
    write_file(&ws_fail.join("Cargo.toml"), &minimal_pkg_toml("fail-pkg", ""));
    write_file(&ws_fail.join("src/main.rs"), "fn main() {}\n");
    assert_err_contains(
        build_mir_eval_from_manifest(&ws_fail.join("Cargo.toml")),
        "building --mir-eval-manifest",
        "cargo exit 1",
    );

    // 4. Workspace-level `Cargo.lock` registry checksum mismatch must fail.
    let ws_lock = base.join("ws_lock_ws");
    write_file(&ws_lock.join("Cargo.toml"), "[workspace]\nmembers = [\"pkg\"]\n");
    write_file(
        &ws_lock.join("Cargo.lock"),
        "version = 3\n[[package]]\nname = \"badcrate\"\nversion = \"1.0.0\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
         checksum = \"0000000000000000000000000000000000000000000000000000000000000000\"\n",
    );
    write_file(&ws_lock.join("pkg/Cargo.toml"), &minimal_pkg_toml("anneal-mir-eval", ""));
    write_file(&ws_lock.join("pkg/src/main.rs"), "fn main() {}\n");
    assert_err_contains(
        build_mir_eval_from_manifest(&ws_lock.join("pkg/Cargo.toml")),
        "CARGO_HOME registry cache checksum mismatch",
        "workspace lockfile registry checksum mismatch",
    );
}

fn run_child_case_b() {
    let base = PathBuf::from(env::var("ANNEAL_TEST_BASE").expect("ANNEAL_TEST_BASE"));
    let ws = base.join("ws_rustup");
    write_file(&ws.join("Cargo.toml"), &minimal_pkg_toml("anneal-mir-eval", ""));
    write_file(&ws.join("src/main.rs"), "fn main() {}\n");
    build_mir_eval_from_manifest(&ws.join("Cargo.toml"))
        .expect("rustup proxy with RUSTUP_HOME must succeed");
}

#[test]
fn staged_workspace_build_and_cargo_env_edges() {
    if let Ok(case) = env::var("ANNEAL_MIR_EVAL_CHILD_CASE") {
        match case.as_str() {
            "case_a" => run_child_case_a(),
            "case_b" => run_child_case_b(),
            other => panic!("unknown child case: {other}"),
        }
        println!("ANNEAL_MIR_EVAL_CHILD_DONE:{case}");
        return;
    }

    let tmp = TempDir::new().expect("create tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let sysroot = base.join("sysroot");
    let tools_dir = base.join("tools");
    fs::create_dir_all(sysroot.join("lib")).expect("create sysroot/lib");
    fs::create_dir_all(&tools_dir).expect("create tools dir");
    let cargo_bin = tools_dir.join("cargo");
    let rustc_bin = tools_dir.join("rustc");
    write_stub_cargo(&cargo_bin);
    write_stub_rustc(&rustc_bin, &sysroot);

    let cargo_home = base.join("cargo_home");
    write_file(&cargo_home.join("registry/cache/idx/badcrate-1.0.0.crate"), "tampered-bytes");
    let clean_home = base.join("clean_home");
    fs::create_dir_all(&clean_home).expect("create clean_home");
    let tmp_dir = base.join("tmp");
    fs::create_dir_all(&tmp_dir).expect("create tmp");

    let base_str = base.to_string_lossy().into_owned();
    let cargo_str = cargo_bin.to_string_lossy().into_owned();
    let rustc_str = rustc_bin.to_string_lossy().into_owned();
    let cargo_home_str = cargo_home.to_string_lossy().into_owned();
    let home_str = clean_home.to_string_lossy().into_owned();
    let tmp_str = tmp_dir.to_string_lossy().into_owned();
    let tools_str = child_path_with_nix_store(&tools_dir);

    spawn_child_case(
        "case_a",
        &[
            ("ANNEAL_TEST_BASE", &base_str),
            ("CARGO", &cargo_str),
            ("RUSTC", &rustc_str),
            ("PATH", &tools_str),
            ("CARGO_HOME", &cargo_home_str),
            ("HOME", &home_str),
            ("RUSTUP_HOME", ""),
            ("CARGO_NET_OFFLINE", "true"),
            ("TMPDIR", &tmp_str),
        ],
        &["RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR"],
    );

    // Child Case B: `RUSTUP_HOME` with `settings.toml` driving `rustup which`.
    let proxy_dir = base.join("proxy_bin");
    fs::create_dir_all(&proxy_dir).expect("create proxy_bin");
    let rustup_home = base.join("rustup_home");
    write_file(
        &rustup_home.join("settings.toml"),
        "version = \"12\"\ndefault_toolchain = \"nightly-test\"\n",
    );
    let rustup_home_str = rustup_home.to_string_lossy().into_owned();
    let rustup_script = format!(
        r#"#!/bin/sh
set -eu
[ "${{RUSTUP_TOOLCHAIN:-}}" = "nightly-test" ] || {{ echo "missing RUSTUP_TOOLCHAIN" >&2; exit 2; }}
[ "${{RUSTUP_HOME:-}}" = "{}" ] || {{ echo "bad RUSTUP_HOME" >&2; exit 3; }}
case "$1:$2" in
  which:cargo) printf '%s\n' '{}' ;;
  which:rustc) printf '%s\n' '{}' ;;
  *) exit 4 ;;
esac
"#,
        rustup_home.display(),
        cargo_bin.display(),
        rustc_bin.display(),
    );
    write_exec(&proxy_dir.join("rustup"), &rustup_script);
    symlink("rustup", proxy_dir.join("cargo")).expect("symlink cargo->rustup");
    symlink("rustup", proxy_dir.join("rustc")).expect("symlink rustc->rustup");

    let empty_cargo_home = base.join("empty_cargo_home");
    fs::create_dir_all(&empty_cargo_home).expect("create empty_cargo_home");
    let empty_ch_str = empty_cargo_home.to_string_lossy().into_owned();
    let proxy_str = child_path_with_nix_store(&proxy_dir);

    spawn_child_case(
        "case_b",
        &[
            ("ANNEAL_TEST_BASE", &base_str),
            ("PATH", &proxy_str),
            ("CARGO_HOME", &empty_ch_str),
            ("HOME", &home_str),
            ("RUSTUP_HOME", &rustup_home_str),
            ("CARGO_NET_OFFLINE", "true"),
            ("TMPDIR", &tmp_str),
        ],
        &["CARGO", "RUSTC", "RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR"],
    );
}
