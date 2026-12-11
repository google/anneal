// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-testkit` covering `ToolchainEnv`
//! precedence, sibling discovery, and fail-closed errors,
//! `rust_src_required_with_env`, `cargo_subcommand_invocation`, `lean_prefix`,
//! `run_in_simulated_nix_store`, and `inspect_elf64`.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::ffi::OsStr;
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

#[cfg(unix)]
use anneal_testkit::lean_prefix;
use anneal_testkit::{
    ElfStoreBuilder, SimulatedStoreConfig, ToolchainEnv, ToolchainMode, WorkspaceBuilder,
    cargo_subcommand_invocation, inspect_elf64, run_in_simulated_nix_store,
    rust_src_required_with_env,
    store_sim::{Elf64Spec, build_elf64_image, resolve_elf64_dependency_closure},
    toolchain::path_as_utf8_str,
};
use tempfile::TempDir;

fn touch(path: &Path) -> PathBuf {
    fs::create_dir_all(path.parent().unwrap()).expect("create parent dirs");
    fs::write(path, b"stub").expect("write stub file");
    fs::canonicalize(path).expect("canonicalize stub file")
}

#[cfg(unix)]
fn write_sh(path: &Path, body: &str) -> PathBuf {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    fs::create_dir_all(path.parent().unwrap()).expect("parent");
    let sh = "cat > \"$1.tmp\" && chmod 0755 \"$1.tmp\" && mv -f \"$1.tmp\" \"$1\"";
    let mut c = Command::new("/bin/sh")
        .args(["-ceu", sh, "sh"])
        .arg(path)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    c.stdin.take().unwrap().write_all(body.as_bytes()).unwrap();
    assert!(c.wait().unwrap().success());
    fs::canonicalize(path).unwrap()
}

fn assert_err<T: std::fmt::Debug>(r: Result<T, String>, needle: &str) {
    let e = r.unwrap_err();
    assert!(e.contains(needle), "expected {needle:?} in {e}");
}

fn mk_env<'a>(pairs: &[(&'a str, &Path)]) -> BTreeMap<&'a str, OsString> {
    pairs.iter().map(|&(k, p)| (k, p.as_os_str().to_os_string())).collect()
}

fn resolve_m(mode: ToolchainMode, env: &BTreeMap<&str, OsString>) -> Result<ToolchainEnv, String> {
    ToolchainEnv::resolve_with_env(mode, |k| env.get(k).cloned())
}

fn patch_bytes(base: &[u8], edits: &[(usize, &[u8])]) -> Vec<u8> {
    let mut out = base.to_vec();
    for &(off, patch) in edits {
        out[off..off + patch.len()].copy_from_slice(patch);
    }
    out
}

#[test]
fn toolchain_env_precedence_sibling_discovery_and_fail_closed_edges() {
    let dir = TempDir::new().expect("tempdir");
    let root = fs::canonicalize(dir.path()).expect("canon tempdir");
    let inst_m = |p: PathBuf, cli| ToolchainMode::InstalledBundle {
        install_root: p,
        cli_bin: cli,
        auditor_bin: None,
    };
    let empty = BTreeMap::new();
    assert_err(
        resolve_m(inst_m(root.join("missing"), None), &empty),
        "cannot resolve install_root",
    );
    let not_dir = touch(&root.join("not-a-dir"));
    assert_err(resolve_m(inst_m(not_dir, None), &empty), "expected install_root to be a directory");

    let (ws_cli, ws_cap) =
        (touch(&root.join("ws/cargo-anneal")), touch(&root.join("ws/anneal-rustc-capture")));
    let (mvp_cli, mvp_cap) =
        (touch(&root.join("mvp/cargo-anneal")), touch(&root.join("mvp/anneal-rustc-capture")));
    let (ws_aud, test_aud) =
        (touch(&root.join("ws/anneal-audit")), touch(&root.join("inst/anneal-audit")));
    let (lean, mvp_lean) = (touch(&root.join("inst/lean/bin/lean")), touch(&root.join("mvp/lean")));
    let (sysroot, mvp_sysroot) = (root.join("inst/rust"), root.join("mvp/rust"));
    fs::create_dir_all(sysroot.join("lib")).expect("sysroot lib");
    fs::create_dir_all(mvp_sysroot.join("lib")).expect("mvp sysroot lib");

    // Sibling capture resolves when capture_bin and capture envs are unset.
    let ws_m = |cli: Option<&Path>, aud: Option<&Path>| ToolchainMode::WorkspaceBuild {
        cli_bin: cli.map(Path::to_path_buf),
        capture_bin: None,
        auditor_bin: aud.map(Path::to_path_buf),
    };
    let base_env = mk_env(&[
        ("ANNEAL_MVP_LEAN", &mvp_lean),
        ("ANNEAL_MVP_SYSROOT", &mvp_sysroot),
        ("ANNEAL_TEST_AUDITOR", &test_aud),
    ]);
    let sib = resolve_m(ws_m(Some(&ws_cli), Some(&ws_aud)), &base_env).expect("sibling capture");
    assert_eq!(
        (sib.cli, sib.capture, sib.auditor, sib.lean, sib.sysroot),
        (Some(ws_cli.clone()), Some(ws_cap), Some(ws_aud.clone()), mvp_lean, mvp_sysroot)
    );

    // ANNEAL_MVP_* / ANNEAL_AUDITOR override args; ANNEAL_CLI wins.
    let mvp_env = mk_env(&[
        ("ANNEAL_MVP_CLI", &mvp_cli),
        ("ANNEAL_MVP_CAPTURE", &mvp_cap),
        ("ANNEAL_AUDITOR", &ws_aud),
        ("ANNEAL_LEAN", &lean),
        ("ANNEAL_SYSROOT", &sysroot),
    ]);
    let over = resolve_m(ws_m(Some(&ws_cli), Some(&test_aud)), &mvp_env).expect("mvp env");
    assert_eq!(
        (over.cli, over.capture, over.auditor, over.lean),
        (Some(mvp_cli), Some(mvp_cap), Some(ws_aud), lean)
    );
    let mut cli_env = mvp_env.clone();
    cli_env.insert("ANNEAL_CLI", ws_cli.as_os_str().to_os_string());
    assert_eq!(
        resolve_m(ws_m(None, None), &cli_env).expect("cli beats mvp").cli,
        Some(ws_cli.clone())
    );

    // InstalledBundle uses ANNEAL_TEST_AUDITOR and ignores ANNEAL_MVP_*.
    let inst_root = root.join("inst");
    let inst_env = mk_env(&[
        ("ANNEAL_MVP_CLI", &root.join("no-cli")),
        ("ANNEAL_MVP_CAPTURE", &root.join("no-cap")),
        ("ANNEAL_AUDITOR", &root.join("no-aud")),
        ("ANNEAL_TEST_AUDITOR", &test_aud),
    ]);
    let inst =
        resolve_m(inst_m(inst_root.clone(), Some(ws_cli.clone())), &inst_env).expect("bundle");
    assert_eq!((inst.cli, inst.capture, inst.auditor), (Some(ws_cli), None, Some(test_aud)));

    // Overridden nonexistent binary paths fail closed.
    let missing = root.join("missing-bin");
    for key in
        ["ANNEAL_CLI", "ANNEAL_MVP_CLI", "ANNEAL_MVP_CAPTURE", "ANNEAL_AUDITOR", "ANNEAL_LEAN"]
    {
        let mut bad = mvp_env.clone();
        bad.insert(key, missing.as_os_str().to_os_string());
        assert_err(resolve_m(ws_m(None, None), &bad), "cannot resolve");
    }
    let bad_aud = mk_env(&[("ANNEAL_TEST_AUDITOR", &missing)]);
    assert_err(resolve_m(inst_m(inst_root, None), &bad_aud), "installed anneal-audit");

    // repo_root_from_manifest: positive + shallow + missing toolchain file.
    let rr =
        ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR"))).expect("root");
    assert!(rr.join("Cargo.toml").is_file());
    assert_err(ToolchainEnv::repo_root_from_manifest(Path::new("/")), "expected manifest");
    let fake_pkg = root.join("fake_repo/tests/pkg");
    fs::create_dir_all(&fake_pkg).expect("fake pkg");
    fs::write(root.join("fake_repo/Cargo.toml"), b"[workspace]\n").expect("fake Cargo.toml");
    assert_err(ToolchainEnv::repo_root_from_manifest(&fake_pkg), "is not an Anneal");
}

#[test]
fn rust_src_required_cargo_subcommand_lean_prefix_and_utf8_edges() {
    assert!(!rust_src_required_with_env(|_| None));
    let is_req = |key: &str, raw: &str| {
        rust_src_required_with_env(|k| (k == key).then(|| OsString::from(raw)))
    };
    for raw in ["", "0"] {
        assert!(!is_req("ANNEAL_TEST_REQUIRE_RUST_SRC", raw) && !is_req("ANNEAL_CI_STRICT", raw));
    }
    for raw in ["1", "true", "TRUE", "yes", "Yes", "on", "ON"] {
        assert!(is_req("ANNEAL_TEST_REQUIRE_RUST_SRC", raw) && is_req("ANNEAL_CI_STRICT", raw));
    }

    let dir = TempDir::new().expect("tempdir");
    let root = fs::canonicalize(dir.path()).expect("canon tempdir");
    let bin_file = touch(&root.join("bin"));
    let sub_inv = |b: &Path, wd: &Path| cargo_subcommand_invocation(Path::new("cargo"), "a", b, wd);
    assert_err(sub_inv(&root.join("no"), &root), "cannot resolve");
    assert_err(sub_inv(&bin_file, &bin_file), "to be a directory");
    assert_eq!(path_as_utf8_str(&bin_file, "bin").expect("utf8"), bin_file.to_str().unwrap());

    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        assert_err(
            path_as_utf8_str(Path::new(OsStr::from_bytes(b"bad\xffpath")), "lbl"),
            "not valid UTF-8",
        );

        let workdir = root.join("subcmd-work");
        fs::create_dir_all(&workdir).expect("workdir");
        let sub_bin = write_sh(&root.join("sub-tool"), "#!/bin/sh\nprintf 'sub:%s' \"$1\"\n");
        let cargo_exe = write_sh(
            &root.join("fake-cargo"),
            "#!/bin/sh\nsub=\"$1\"; shift\nprintf '%s|' \"$sub\"\nexec \"cargo-$sub\" \"$@\"\n",
        );
        let mut cmd =
            cargo_subcommand_invocation(&cargo_exe, "probe", &sub_bin, &workdir).expect("subcmd");
        let out = cmd.arg("--flag").output().expect("run fake cargo");
        assert!(out.status.success() && String::from_utf8_lossy(&out.stdout) == "probe|sub:--flag");

        assert_err(lean_prefix(&root.join("no-lean")), "invoke ");
        let esc = |p: &Path| p.to_str().unwrap().replace('\'', "'\\''");
        let file_body = format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", esc(&bin_file));
        let missing_pfx = root.join("no-such-prefix");
        let missing_body = format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", esc(&missing_pfx));
        for (name, body, needle) in [
            ("lean-fail", "#!/bin/sh\necho bad >&2\nexit 7\n", "--print-prefix failed"),
            ("lean-raw", "#!/bin/sh\nprintf '\\377\\n'\n", "not UTF-8"),
            ("lean-nodir", missing_body.as_str(), "cannot resolve Lean prefix"),
            ("lean-file", file_body.as_str(), "expected Lean prefix to be a dir"),
        ] {
            assert_err(lean_prefix(&write_sh(&root.join(name), body)), needle);
        }
        let ok_prefix = root.join("lean-pfx");
        fs::create_dir_all(&ok_prefix).expect("lean prefix dir");
        let ok_sh = format!("#!/bin/sh\nprintf '  %s  \\n' '{}'\n", esc(&ok_prefix));
        assert_eq!(lean_prefix(&write_sh(&root.join("lean-ok"), &ok_sh)).expect("ok"), ok_prefix);
    }
}

#[test]
fn simulated_nix_store_path_and_symlink_escape_edges() {
    let outside = TempDir::new().expect("outside tempdir");
    let outside_script = touch(&outside.path().join("outside-tool"));
    let ro_file = outside.path().join("extra.txt");
    fs::write(&ro_file, b"extra-ro-content").expect("write extra ro");

    let mut ws = WorkspaceBuilder::new("nix-edges-", Duration::from_secs(5)).expect("ws");
    ws.add_store_package("pkg", true, |pkg| {
        let bin = pkg.join("bin");
        fs::create_dir_all(&bin).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        std::os::unix::fs::symlink(&outside_script, bin.join("escape"))
            .map_err(|e| e.to_string())?;
        fs::write(bin.join("ok"), b"#!/bin/sh\nexit 0\n").map_err(|e| e.to_string())
    })
    .expect("add pkg");
    let staged = ws.stage().expect("stage");
    let cfg = SimulatedStoreConfig::default();

    #[cfg(not(target_os = "linux"))]
    assert_err(
        run_in_simulated_nix_store(&staged, Path::new("/nix/store/pkg/bin/ok"), &[], &cfg),
        "requires Linux bubblewrap",
    );

    #[cfg(target_os = "linux")]
    if !Path::new("/usr/bin/bwrap").is_file() {
        assert_err(
            run_in_simulated_nix_store(&staged, Path::new("/nix/store/pkg/bin/ok"), &[], &cfg),
            "bubblewrap (/usr/bin/bwrap)",
        );
    } else {
        for (exe, needle) in [
            ("/nix/store", "executable path must be clean"),
            ("/nix/store/..", "executable path must be clean"),
            ("/nix/store/pkg/../pkg/bin/ok", "executable path must be clean"),
            ("/nix/store/pkg/bin/escape", "escapes store_dir"),
            ("/nix/store/pkg/bin/no-such", "canonicalize staged store executable"),
        ] {
            assert_err(run_in_simulated_nix_store(&staged, Path::new(exe), &[], &cfg), needle);
        }
        let custom_cfg = SimulatedStoreConfig {
            extra_ro_binds: vec![(ro_file, PathBuf::from("/etc/anneal-probe.txt"))],
            environment: vec![
                ("PATH".into(), "/usr/bin:/bin".into()),
                ("ANNEAL_SIM_PROBE".into(), "probe-ok".into()),
            ],
        };
        let cmd_str = OsStr::new("printf '%s:' \"$ANNEAL_SIM_PROBE\"; cat /etc/anneal-probe.txt");
        let out = run_in_simulated_nix_store(
            &staged,
            Path::new("/bin/sh"),
            &[OsStr::new("-c"), cmd_str],
            &custom_cfg,
        )
        .expect("run bwrap");
        out.expect_code(0).expect("bwrap exit 0");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "probe-ok:extra-ro-content");
    }
    staged.finish_with_options(Ok(()), false, None).expect("cleanup");
}

#[test]
fn inspect_elf64_validation_multi_load_and_unmapped_strtab_edges() {
    let dir = TempDir::new().expect("elf tempdir");
    assert_err(inspect_elf64(&dir.path().join("missing.elf")), "read ELF");

    let base = build_elf64_image(&Elf64Spec::default());
    let max_ph = &(u64::MAX - 8).to_le_bytes();
    for (label, bytes, needle) in [
        ("short", vec![0u8; 63], "not a valid ELF64-LE binary"),
        ("magic", patch_bytes(&base, &[(3, b"X")]), "not a valid ELF64-LE"),
        ("elf32", patch_bytes(&base, &[(4, &[1])]), "not a valid ELF64-LE"),
        ("big_endian", patch_bytes(&base, &[(5, &[2])]), "not a valid ELF64-LE"),
        ("small_phent", patch_bytes(&base, &[(54, &52u16.to_le_bytes())]), "truncated ELF program"),
        ("oob_ph_end", patch_bytes(&base, &[(56, &100u16.to_le_bytes())]), "truncated ELF program"),
        ("phoff_ovf", patch_bytes(&base, &[(32, max_ph)]), "header overflow"),
    ] {
        let p = dir.path().join(format!("{label}.elf"));
        fs::write(&p, bytes).expect("write bad elf");
        assert_err(inspect_elf64(&p), needle);
    }

    let rel_path = dir.path().join("rel.elf");
    fs::write(&rel_path, patch_bytes(&base, &[(16, &1u16.to_le_bytes())])).expect("write rel");
    assert!(!inspect_elf64(&rel_path).expect("inspect rel").is_executable_or_dyn);

    // Two-PT_LOAD ELF64: PT_LOAD[0] stops before strtab; PT_LOAD[1] maps it.
    let spec = Elf64Spec {
        dt_needed: vec!["libfoo.so".into()],
        dt_runpath: Some("$ORIGIN/lib".into()),
        dt_rpath: Some("/legacy/rpath".into()),
        ..Default::default()
    };
    let mut multi = build_elf64_image(&spec);
    let dyn_off = u64::from_le_bytes(multi[128..136].try_into().unwrap()) as usize;
    let dyn_sz = u64::from_le_bytes(multi[152..160].try_into().unwrap()) as usize;
    let strtab_off = dyn_off + dyn_sz;
    let strtab_len = multi.len() - strtab_off;
    let dt_strtab_val_off = dyn_off + 3 * 16 + 8;
    multi[dt_strtab_val_off..dt_strtab_val_off + 8].copy_from_slice(&0x0060_0000u64.to_le_bytes());
    let new_phoff = multi.len();
    multi[32..40].copy_from_slice(&(new_phoff as u64).to_le_bytes());
    multi[56..58].copy_from_slice(&3u16.to_le_bytes());
    for (ty, off, va, sz) in [
        (1u32, 0usize, 0x0040_0000u64, strtab_off),
        (1, strtab_off, 0x0060_0000, strtab_len),
        (2, dyn_off, 0x0040_0000 + dyn_off as u64, dyn_sz),
    ] {
        let mut ph = [0u8; 56];
        ph[0..4].copy_from_slice(&ty.to_le_bytes());
        ph[8..16].copy_from_slice(&(off as u64).to_le_bytes());
        ph[16..24].copy_from_slice(&va.to_le_bytes());
        ph[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
        multi.extend_from_slice(&ph);
    }
    let multi_path = dir.path().join("multi_load.elf");
    fs::write(&multi_path, &multi).expect("write multi_load");
    let info = inspect_elf64(&multi_path).expect("inspect multi_load");
    assert!(info.is_executable_or_dyn && info.dt_needed == ["libfoo.so"]);
    assert_eq!(
        (info.dt_runpath.as_deref(), info.dt_rpath.as_deref()),
        (Some("$ORIGIN/lib"), Some("/legacy/rpath"))
    );

    let unmapped_path = dir.path().join("unmapped_strtab.elf");
    let bad_va = &0x0090_0000u64.to_le_bytes();
    fs::write(&unmapped_path, patch_bytes(&multi, &[(dt_strtab_val_off, bad_va)])).unwrap();
    let unmapped = inspect_elf64(&unmapped_path).expect("inspect unmapped");
    assert_eq!((unmapped.dt_needed.len(), unmapped.dt_runpath, unmapped.dt_rpath), (0, None, None));

    let mut ws = WorkspaceBuilder::new("elf-unfrozen-", Duration::from_secs(5)).expect("ws");
    let layout = ElfStoreBuilder::new(&mut ws, false).build_five_cell_layout().expect("layout");
    let dso_dir = dir.path().join("lib");
    fs::create_dir_all(&dso_dir).expect("dso_dir");
    let libfoo = build_elf64_image(&Elf64Spec { is_shared_object: true, ..Default::default() });
    fs::write(dso_dir.join("libfoo.so"), libfoo).expect("libfoo");
    let closure = resolve_elf64_dependency_closure(&multi_path).expect("closure");
    assert_eq!(closure, vec![dso_dir.join("libfoo.so")]);
    assert!(layout.sysroot_dir.join("bin/rustc").is_file());
    ws.stage().expect("stage").finish_with_options(Ok(()), false, None).expect("cleanup");
}
