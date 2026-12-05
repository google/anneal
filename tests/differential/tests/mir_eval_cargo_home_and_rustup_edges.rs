// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stub-backed integration tests for `mir_eval_runner` `CARGO_HOME`, `rustup`
//! proxy, `PATH`, and `registry/` staging edge paths. Kept separate from
//! `differential_oracle.rs`, which `.config/nextest.toml` throttles
//! (`threads-required = 2`, `90s` slow-timeout) for heavy live-tool runs.

#![cfg(unix)]
#![forbid(unsafe_code)]

use std::{
    env,
    ffi::OsStr,
    fs, io,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::mir_eval_runner::build_mir_eval_from_manifest;
use sha2::{Digest as _, Sha256};
use tempfile::TempDir;

const RUSTUP_TEST: &str = "rustup_proxy_path_resolution_and_override_edges";
const CARGO_HOME_TEST: &str = "cargo_home_registry_config_and_ambient_path_edges";

struct PermGuard {
    dir: PathBuf,
    restore_mode: u32,
}

impl PermGuard {
    fn lock_dir(dir: &Path) -> Self {
        fs::create_dir_all(dir).expect("create locked dir");
        let guard = Self { dir: dir.to_path_buf(), restore_mode: 0o755 };
        fs::set_permissions(dir, fs::Permissions::from_mode(0o000)).expect("chmod 0o000");
        guard
    }
}

impl Drop for PermGuard {
    fn drop(&mut self) {
        let _ = fs::set_permissions(&self.dir, fs::Permissions::from_mode(self.restore_mode));
    }
}

fn can_enforce_eacces(base: &Path) -> bool {
    let probe_dir = base.join("eacces_probe");
    let _guard = PermGuard::lock_dir(&probe_dir);
    matches!(
        fs::symlink_metadata(probe_dir.join("child")),
        Err(ref err) if err.kind() == io::ErrorKind::PermissionDenied
    )
}

fn write_text(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dir");
    }
    fs::write(path, body).expect("write file");
}

fn write_executable(path: &Path, body: &str) {
    write_text(path, body);
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod 0o755 exe");
}

fn rustc_stub_body(sysroot: &Path) -> String {
    format!(
        "#!/bin/sh\n\
         if [ \"$1\" = \"--print\" ] && [ \"$2\" = \"sysroot\" ]; then\n\
           printf '%s\\n' '{}'; exit 0\n\
         fi\n\
         if [ \"$1\" = \"-vV\" ]; then\n\
           printf 'rustc 1.98.0-nightly\\nhost: stub-target-triple\\n'; exit 0\n\
         fi\n\
         exit 1\n",
        sysroot.display()
    )
}

fn cargo_stub_body(extra_check: &str) -> String {
    format!(
        "#!/bin/sh\n\
         manifest=\"\"; tdir=\"${{CARGO_TARGET_DIR:-}}\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           case \"$1\" in\n\
             --manifest-path) manifest=\"$2\"; shift 2 ;;\n\
             --target-dir) tdir=\"$2\"; shift 2 ;;\n\
             *) shift ;;\n\
           esac\n\
         done\n\
         {extra_check}\n\
         mkdir -p \"$tdir/debug/deps\"\n\
         printf '#!/bin/sh\\nexit 0\\n' > \"$tdir/debug/anneal-mir-eval\"\n\
         chmod 755 \"$tdir/debug/anneal-mir-eval\"\n\
         ln \"$tdir/debug/anneal-mir-eval\" \"$tdir/debug/deps/anneal_mir_eval-deadbeef\"\n\
         printf '{{\"reason\":\"compiler-artifact\",\"manifest_path\":\"%s\",\
         \"target\":{{\"name\":\"anneal-mir-eval\",\"kind\":[\"bin\"]}},\
         \"profile\":{{\"test\":false}},\"executable\":\"%s\"}}\\n' \
         \"$manifest\" \"$tdir/debug/anneal-mir-eval\"\n"
    )
}

fn rustup_stub_body(
    which_cargo: Option<&str>,
    which_rustc: Option<&str>,
    expected_toolchain: Option<&str>,
) -> String {
    let tc_guard = expected_toolchain
        .map(|tc| format!("[ \"${{RUSTUP_TOOLCHAIN:-}}\" = \"{tc}\" ] || exit 51\n"))
        .unwrap_or_default();
    let arm = |tool: &str, out: Option<&str>| {
        let act =
            out.map_or_else(|| "exit 1".to_owned(), |p| format!("printf '%s\\n' '{p}'; exit 0"));
        format!("if [ \"$1\" = \"which\" ] && [ \"$2\" = \"{tool}\" ]; then {act}; fi\n")
    };
    format!(
        "#!/bin/sh\n{tc_guard}{}{}exit 1\n",
        arm("cargo", which_cargo),
        arm("rustc", which_rustc)
    )
}

struct CaseFixture {
    _root: TempDir,
    test_name: &'static str,
    base: PathBuf,
    manifest: PathBuf,
    bin_dir: PathBuf,
    real_bin_dir: PathBuf,
    tmp_dir: PathBuf,
}

impl CaseFixture {
    fn new(test_name: &'static str, pkg_rel: &str, cargo_check: &str) -> Self {
        let root = tempfile::tempdir().expect("create tempdir");
        let base = fs::canonicalize(root.path()).expect("canonicalize tempdir");
        let pkg_dir = base.join(pkg_rel);
        let manifest = pkg_dir.join("Cargo.toml");
        let sysroot = base.join("sysroot");
        let bin_dir = base.join("bin");
        let real_bin_dir = base.join("real_bin");
        let tmp_dir = base.join("tmp");
        for dir in [&sysroot, &bin_dir, &real_bin_dir, &tmp_dir] {
            fs::create_dir_all(dir).expect("create fixture dir");
        }
        write_text(
            &manifest,
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
             [[bin]]\nname = \"anneal-mir-eval\"\npath = \"src/main.rs\"\n",
        );
        write_text(&pkg_dir.join("src/main.rs"), "fn main() {}\n");
        write_executable(&bin_dir.join("rustc"), &rustc_stub_body(&sysroot));
        write_executable(&bin_dir.join("cargo"), &cargo_stub_body(cargo_check));
        write_executable(&real_bin_dir.join("real_rustc"), &rustc_stub_body(&sysroot));
        write_executable(&real_bin_dir.join("real_cargo"), &cargo_stub_body(cargo_check));
        Self { _root: root, test_name, base, manifest, bin_dir, real_bin_dir, tmp_dir }
    }

    fn install_rustup_proxy(
        &self,
        tools: &[&str],
        which_cargo: Option<&str>,
        which_rustc: Option<&str>,
        expected_toolchain: Option<&str>,
    ) {
        for tool in tools {
            fs::remove_file(self.bin_dir.join(tool)).expect("rm stub tool");
            symlink("rustup", self.bin_dir.join(tool)).expect("symlink tool -> rustup");
        }
        write_executable(
            &self.bin_dir.join("rustup"),
            &rustup_stub_body(which_cargo, which_rustc, expected_toolchain),
        );
    }

    fn run_probe(
        &self,
        label: &str,
        envs: &[(&str, &OsStr)],
        expect_err: Option<&str>,
        forbid_err: Option<&str>,
    ) {
        let exe = env::current_exe().expect("current_exe");
        let mut cmd = Command::new(exe);
        cmd.args(["--exact", self.test_name, "--nocapture"]);
        for var in [
            "CARGO",
            "RUSTC",
            "CARGO_HOME",
            "RUSTUP_HOME",
            "RUSTUP_TOOLCHAIN",
            "HOME",
            "CARGO_TARGET_DIR",
            "CARGO_NET_OFFLINE",
            "PATH",
            "ANNEAL_MIR_EVAL_PROBE_EXPECT_ERR",
            "ANNEAL_MIR_EVAL_PROBE_FORBID_ERR",
        ] {
            cmd.env_remove(var);
        }
        let mut path_entries =
            vec![self.bin_dir.clone(), PathBuf::from("/usr/bin"), PathBuf::from("/bin")];
        if let Some(sys_path) = env::var_os("PATH") {
            path_entries
                .extend(env::split_paths(&sys_path).filter(|p| p.starts_with("/nix/store")));
        }
        let default_path = env::join_paths(&path_entries).expect("join PATH");
        cmd.env("TMPDIR", &self.tmp_dir)
            .env("PATH", default_path)
            .env("ANNEAL_MIR_EVAL_PROBE_MANIFEST", &self.manifest)
            .env("ANNEAL_MIR_EVAL_PROBE_LABEL", label);
        if let Some(req) = expect_err {
            cmd.env("ANNEAL_MIR_EVAL_PROBE_EXPECT_ERR", req);
        }
        if let Some(forbid) = forbid_err {
            cmd.env("ANNEAL_MIR_EVAL_PROBE_FORBID_ERR", forbid);
        }
        for (key, val) in envs {
            cmd.env(key, val);
        }
        let out = cmd.output().expect("spawn child test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let sentinel = format!("ANNEAL_MIR_EVAL_CHILD_OK:{label}");
        assert!(
            out.status.success()
                && stdout.contains(&sentinel)
                && stdout.contains("test result: ok. 1 passed"),
            "{label}: child failed ({}): stdout={stdout}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn ok_var(&self, label: &str, key: &str, val: impl AsRef<OsStr>) {
        self.run_probe(label, &[(key, val.as_ref())], None, None);
    }

    fn err_var(&self, label: &str, key: &str, val: impl AsRef<OsStr>, want: &str) {
        self.run_probe(label, &[(key, val.as_ref())], Some(want), None);
    }

    fn err(&self, label: &str, want: &str) {
        self.run_probe(label, &[], Some(want), None);
    }
}

fn maybe_run_child_dispatch() -> bool {
    let Ok(manifest_raw) = env::var("ANNEAL_MIR_EVAL_PROBE_MANIFEST") else {
        return false;
    };
    let res = build_mir_eval_from_manifest(Path::new(&manifest_raw));
    if let Ok(req) = env::var("ANNEAL_MIR_EVAL_PROBE_EXPECT_ERR") {
        let err = res.expect_err("expected failure");
        assert!(err.contains(&req), "expected {req:?} in error: {err:?}");
        if let Ok(forbid) = env::var("ANNEAL_MIR_EVAL_PROBE_FORBID_ERR") {
            assert!(!err.contains(&forbid), "unexpected {forbid:?} in error: {err:?}");
        }
    } else {
        res.expect("expected Ok(PreparedMirEval)");
    }
    let label = env::var("ANNEAL_MIR_EVAL_PROBE_LABEL").expect("missing probe label");
    println!("ANNEAL_MIR_EVAL_CHILD_OK:{label}");
    true
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    format!("{:x}", hasher.finalize())
}

fn write_locked_registry(pkg_dir: &Path, name: &str, version: &str, checksum: Option<&str>) {
    let csum_line = checksum.map(|c| format!("checksum = \"{c}\"\n")).unwrap_or_default();
    let lock = format!(
        "version = 3\n\n[[package]]\nname = \"{name}\"\nversion = \"{version}\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n{csum_line}"
    );
    write_text(&pkg_dir.join("Cargo.lock"), &lock);
}

#[test]
fn rustup_proxy_path_resolution_and_override_edges() {
    if maybe_run_child_dispatch() {
        return;
    }

    let fx = CaseFixture::new(RUSTUP_TEST, "pkg", "");
    // 1. Unreadable 0o000 PATH entry, PATH entry without cargo, and CARGO="".
    if can_enforce_eacces(&fx.base) {
        let denied = fx.base.join("denied_path");
        let _guard = PermGuard::lock_dir(&denied);
        let path_val = env::join_paths([&denied, &fx.bin_dir]).expect("join PATH");
        fx.err_var("path_eacces", "PATH", path_val, "stat CARGO PATH candidate");
    }
    let no_cargo_bin = fx.base.join("no_cargo_bin");
    fs::create_dir_all(&no_cargo_bin).expect("create no_cargo_bin");
    fx.err_var("path_without_cargo", "PATH", &no_cargo_bin, "in PATH for --mir-eval-manifest");
    fx.ok_var("empty_cargo_falls_back_to_path", "CARGO", "");

    // 2. Non-`rustup` symlink vs proxy symlink chaining back vs other symlink.
    let fx_sym = CaseFixture::new(RUSTUP_TEST, "pkg", "");
    fs::remove_file(fx_sym.bin_dir.join("cargo")).expect("rm stub cargo");
    symlink(fx_sym.real_bin_dir.join("real_cargo"), fx_sym.bin_dir.join("cargo")).expect("symlink");
    fx_sym.err("cargo_non_rustup_symlink", "CARGO must not be a symlink");

    for (case_label, chain_back, want_err, forbid_err) in [
        ("rustup_chain_back", true, "must not chain back to proxy", None),
        ("rustup_other_symlink", false, "must not be a symlink", Some("chain back to proxy")),
    ] {
        let fxc = CaseFixture::new(RUSTUP_TEST, "pkg", "");
        let link_dir = fxc.base.join("proxy_out");
        fs::create_dir_all(&link_dir).expect("create link_dir");
        let target_path = link_dir.join("out_rustc");
        if chain_back {
            symlink("rustup", &target_path).expect("symlink chain -> rustup");
        } else {
            symlink(fxc.real_bin_dir.join("real_rustc"), &target_path).expect("symlink -> real");
        }
        fxc.install_rustup_proxy(&["rustc"], None, Some(&target_path.to_string_lossy()), None);
        fxc.run_probe(case_label, &[], Some(want_err), forbid_err);
    }

    // 3. `rustup which` failure and ParentDir traversal rejection.
    let fx_fail = CaseFixture::new(RUSTUP_TEST, "pkg", "");
    fx_fail.install_rustup_proxy(&["cargo"], None, None, None);
    fx_fail.err("rustup_which_fail", "rustup proxy resolution failed");

    let fx_parent = CaseFixture::new(RUSTUP_TEST, "pkg", "");
    let trav = format!("{}/a/../real_rustc", fx_parent.base.display());
    fx_parent.install_rustup_proxy(&["rustc"], None, Some(&trav), None);
    fx_parent.err("rustup_parent_dir", "unsafe `rustc` path");

    // 4. Missing RUSTUP_HOME, existing empty RUSTUP_HOME, and `.` override.
    fx.ok_var("rustup_missing_home", "RUSTUP_HOME", fx.base.join("no_such_rustup_home"));
    let rh_empty = fx.base.join("rustup_empty");
    fs::create_dir_all(&rh_empty).expect("create rustup_empty");
    fx.ok_var("rustup_no_settings", "RUSTUP_HOME", &rh_empty);

    let fx_ov = CaseFixture::new(RUSTUP_TEST, "pkg", "");
    let real_cargo = fx_ov.real_bin_dir.join("real_cargo").to_string_lossy().into_owned();
    let real_rustc = fx_ov.real_bin_dir.join("real_rustc").to_string_lossy().into_owned();
    fx_ov.install_rustup_proxy(
        &["cargo", "rustc"],
        Some(&real_cargo),
        Some(&real_rustc),
        Some("nightly-dot"),
    );
    let rh_ov = fx_ov.base.join("rustup_ov");
    write_text(
        &rh_ov.join("settings.toml"),
        "[overrides]\n\"-wrong\" = \"wrong-tc\"\n\".\" = \"nightly-dot\"\n",
    );
    fx_ov.ok_var("rustup_override_dot", "RUSTUP_HOME", &rh_ov);

    // 5. RUSTUP_HOME symlink, non-dir file, and 0o000 ancestor rejections.
    let real_rh = fx.base.join("real_rh");
    fs::create_dir_all(&real_rh).expect("create real_rh");
    let sym_rh = fx.base.join("sym_rh");
    symlink(&real_rh, &sym_rh).expect("symlink sym_rh");
    fx.err_var("rustup_home_symlink", "RUSTUP_HOME", &sym_rh, "must not be or traverse a symlink");
    let file_rh = fx.base.join("file_rh");
    write_text(&file_rh, "not a dir\n");
    fx.err_var("rustup_home_file", "RUSTUP_HOME", &file_rh, "is not a directory");
    if can_enforce_eacces(&fx.base) {
        let locked_parent = fx.base.join("locked_rh_parent");
        let _guard = PermGuard::lock_dir(&locked_parent);
        fx.err_var("rh_eacces", "RUSTUP_HOME", locked_parent.join("sub"), "stat RUSTUP_HOME");
    }
}

#[test]
fn cargo_home_registry_config_and_ambient_path_edges() {
    if maybe_run_child_dispatch() {
        return;
    }

    // 1. Control-character & empty checks in `[source.s].replace-with`.
    let fx = CaseFixture::new(CARGO_HOME_TEST, "pkg", "");
    for (idx, raw_val) in ["\"\"", "\"\\n\"", "\"\\r\"", "\"\\u0000\""].iter().enumerate() {
        let ch = fx.base.join(format!("ch_ctrl_{idx}"));
        write_text(&ch.join("config.toml"), &format!("[source.s]\nreplace-with = {raw_val}\n"));
        fx.err_var(&format!("ctrl_{idx}"), "CARGO_HOME", &ch, "empty or unsafe control characters");
    }

    // 2. Relative `directory` resolves via CARGO_HOME parent, increments src
    // slot across 2 sources, and `staged_cfg_count > 0` skips registry/.
    let fx_src = CaseFixture::new(
        CARGO_HOME_TEST,
        "pkg",
        "grep -q 'src-0' \"$CARGO_HOME/config.toml\" || exit 44\n\
         grep -q 'src-1' \"$CARGO_HOME/config.toml\" || exit 45\n",
    );
    write_text(&fx_src.base.join("vendor_a/a.txt"), "a\n");
    write_text(&fx_src.base.join("vendor_b/b.txt"), "b\n");
    let ch_src = fx_src.base.join("ch_src");
    write_text(
        &ch_src.join("config.toml"),
        "[source.a]\ndirectory = \"vendor_a\"\n\n[source.b]\ndirectory = \"vendor_b\"\n",
    );
    fs::create_dir_all(ch_src.join("registry/index")).expect("create registry/index");
    symlink("/nonexistent_skip", ch_src.join("registry/index/skip_sym")).expect("symlink");
    write_locked_registry(&fx_src.base.join("pkg"), "ok", "1.0.0", None);
    fx_src.ok_var("cargo_home_rel_source_multi", "CARGO_HOME", &ch_src);

    // 3. Existing CARGO_HOME without `registry/` succeeds with locked crates.
    let fx_noreg = CaseFixture::new(CARGO_HOME_TEST, "pkg", "");
    write_locked_registry(&fx_noreg.base.join("pkg"), "ok", "1.0.0", None);
    let ch_noreg = fx_noreg.base.join("ch_noreg");
    fs::create_dir_all(&ch_noreg).expect("create ch_noreg");
    fx_noreg.ok_var("cargo_home_no_registry", "CARGO_HOME", &ch_noreg);

    // 4. `.git` index symlink is skipped, normal index files are copied, and
    // staged `.crate` keeps non-executable 0o444 permissions.
    let fx_reg = CaseFixture::new(
        CARGO_HOME_TEST,
        "pkg",
        "[ -f \"$CARGO_HOME/registry/index/sub/real.txt\" ] || exit 46\n\
         [ -f \"$CARGO_HOME/registry/cache/idx/ok-1.0.0.crate\" ] || exit 41\n\
         [ ! -x \"$CARGO_HOME/registry/cache/idx/ok-1.0.0.crate\" ] || exit 42\n\
         [ -d \"$CARGO_HOME/registry/src\" ] || exit 43\n",
    );
    let crate_bytes = b"dummy crate archive";
    let crate_sha = sha256_hex(crate_bytes);
    write_locked_registry(&fx_reg.base.join("pkg"), "ok", "1.0.0", Some(&crate_sha));
    let ch_reg = fx_reg.base.join("ch_reg");
    fs::create_dir_all(ch_reg.join("registry/index/.git")).expect("create .git");
    symlink("/nonexistent_git_sym", ch_reg.join("registry/index/.git/sym")).expect("git symlink");
    write_text(&ch_reg.join("registry/index/sub/real.txt"), "idx\n");
    let cached_crate = ch_reg.join("registry/cache/idx/ok-1.0.0.crate");
    fs::create_dir_all(cached_crate.parent().expect("parent")).expect("create cache dir");
    fs::write(&cached_crate, crate_bytes).expect("write .crate");
    fs::set_permissions(&cached_crate, fs::Permissions::from_mode(0o644)).expect("chmod .crate");
    fx_reg.ok_var("cargo_home_registry_git_and_mode", "CARGO_HOME", &ch_reg);

    // 5. Reject slash, backslash, and NUL in Cargo.lock crate name/version.
    let ch_unsafe = fx.base.join("ch_unsafe");
    fs::create_dir_all(ch_unsafe.join("registry/cache/idx")).expect("create idx");
    for (idx, (kname, kver)) in [
        ("a/b", "1.0.0"),
        ("a\\\\b", "1.0.0"),
        ("a\\u0000b", "1.0.0"),
        ("ok", "1/0"),
        ("ok", "1\\\\0"),
        ("ok", "1\\u00000"),
    ]
    .iter()
    .enumerate()
    {
        write_locked_registry(&fx.base.join("pkg"), kname, kver, None);
        fx.err_var(
            &format!("unsafe_lock_{idx}"),
            "CARGO_HOME",
            &ch_unsafe,
            "unsafe crate name/version in Cargo.lock",
        );
    }

    // 6. Missing/EACCES CARGO_HOME and repo-root `.cargo` vs ancestor.
    let fx_amb = CaseFixture::new(CARGO_HOME_TEST, "ws/pkg", "");
    fx_amb.ok_var("cargo_home_missing", "CARGO_HOME", fx_amb.base.join("no_such_ch"));
    if can_enforce_eacces(&fx_amb.base) {
        let locked_ch = fx_amb.base.join("locked_ch_parent");
        let _guard = PermGuard::lock_dir(&locked_ch);
        fx_amb.err_var(
            "cargo_home_eacces",
            "CARGO_HOME",
            locked_ch.join("sub"),
            "CARGO_HOME invalid before Cargo build",
        );
    }

    let anc_ch = fx_amb.base.join("ws/.cargo");
    fs::create_dir_all(&anc_ch).expect("create ws/.cargo");
    fx_amb.ok_var("ambient_ancestor_cargo_home", "CARGO_HOME", &anc_ch);

    // Ancestor Cargo.toml puts `ws_bad` in default_target_roots without
    // staging it, so `ws_bad/.cargo` triggers validate_ambient_cargo_paths.
    let fx_repo_dc = CaseFixture::new(CARGO_HOME_TEST, "ws_bad/pkg", "");
    write_text(
        &fx_repo_dc.base.join("ws_bad/Cargo.toml"),
        "[package]\nname = \"outer\"\nversion = \"0.1.0\"\n",
    );
    let repo_ch = fx_repo_dc.base.join("ws_bad/.cargo");
    fs::create_dir_all(&repo_ch).expect("create ws_bad/.cargo");
    fx_repo_dc.err_var(
        "ambient_repo_dot_cargo",
        "CARGO_HOME",
        &repo_ch,
        "ambient `.cargo` directory rejected",
    );
}
