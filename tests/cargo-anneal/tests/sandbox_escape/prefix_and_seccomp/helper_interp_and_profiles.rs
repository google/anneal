// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Regression tests for per-invocation helper `PT_INTERP` resolution (including
//! multi-hop symlinks, `stage_root` non-overlap, hop-cap enforcement, and ELF
//! header validation) and `rw_out` omission under read-only seccomp profiles.

use std::os::unix::fs::symlink;

use cargo_anneal::{
    sandbox::{SeccompProfile, parse_elf64_pt_interp},
    sys_util::MAX_PT_INTERP_SYMLINK_HOPS,
};

use super::*;

/// Clone an existing dynamically linked ELF64 binary (`src`) to `dst` and patch
/// its `PT_INTERP` entry to point at `new_interp` appended to the end of the
/// file.
fn clone_elf64_with_pt_interp(src: &Path, dst: &Path, new_interp: &Path) {
    let mut bytes = fs::read(src).expect("read source ELF64 binary");
    assert!(bytes.len() >= 64 && &bytes[0..4] == b"\x7fELF", "source must be ELF");
    assert_eq!((bytes[4], bytes[5]), (2, 1), "source must be little-endian ELF64");

    let e_phoff = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
    let e_phentsize = u16::from_le_bytes(bytes[54..56].try_into().unwrap()) as usize;
    let e_phnum = u16::from_le_bytes(bytes[56..58].try_into().unwrap()) as usize;

    let mut interp_phdr_base = None;
    for i in 0..e_phnum {
        let base = e_phoff + i * e_phentsize;
        let p_type = u32::from_le_bytes(bytes[base..base + 4].try_into().unwrap());
        if p_type == 3 {
            interp_phdr_base = Some(base);
            break;
        }
    }
    let base = interp_phdr_base.expect("source ELF64 binary must have PT_INTERP");

    let new_offset = bytes.len() as u64;
    let interp_bytes = new_interp.as_os_str().as_bytes();
    let new_size = (interp_bytes.len() + 1) as u64;
    bytes.extend_from_slice(interp_bytes);
    bytes.push(0);

    // Patch `p_offset` (+8), `p_filesz` (+32), and `p_memsz` (+40).
    bytes[base + 8..base + 16].copy_from_slice(&new_offset.to_le_bytes());
    bytes[base + 32..base + 40].copy_from_slice(&new_size.to_le_bytes());
    bytes[base + 40..base + 48].copy_from_slice(&new_size.to_le_bytes());

    fs::write(dst, &bytes).expect("write patched helper ELF64");
    set_mode(dst, 0o755).unwrap();
}

/// Write a minimal synthetic ELF64 binary with custom `(e_phnum, phdrs)`.
fn write_synthetic_elf64(path: &Path, e_phnum: u16, phdrs: &[(u32, u64, u64)], payload: &[u8]) {
    let mut buf = Vec::new();
    let mut ehdr = [0u8; 64];
    ehdr[0..4].copy_from_slice(b"\x7fELF");
    ehdr[4] = 2;
    ehdr[5] = 1;
    ehdr[32..40].copy_from_slice(&64u64.to_le_bytes());
    ehdr[54..56].copy_from_slice(&56u16.to_le_bytes());
    ehdr[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    buf.extend_from_slice(&ehdr);
    for &(p_type, p_offset, p_filesz) in phdrs {
        let mut phdr = [0u8; 56];
        phdr[0..4].copy_from_slice(&p_type.to_le_bytes());
        phdr[8..16].copy_from_slice(&p_offset.to_le_bytes());
        phdr[32..40].copy_from_slice(&p_filesz.to_le_bytes());
        buf.extend_from_slice(&phdr);
    }
    buf.extend_from_slice(payload);
    fs::write(path, &buf).unwrap();
    set_mode(path, 0o755).unwrap();
}

#[test]
fn distinct_helper_with_multihop_pt_interp_executes_and_rejects_invalid_helpers() {
    const PROBE_ENV: &str = "ANNEAL_HELPER_INTERP_PROBE";
    const PROBE_OK: &str = "ANNEAL_HELPER_INTERP_OK";

    if env::var_os(PROBE_ENV).is_some() {
        println!("{PROBE_OK}");
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let Some(orig_interp) = parse_elf64_pt_interp(&exe).unwrap() else {
        eprintln!("skipping helper PT_INTERP test: static test binary");
        return;
    };
    let host_loader = fs::canonicalize(&orig_interp).unwrap();

    let base_dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(base_dir.path()).unwrap();
    let stage = base.join("stage");
    let out_dir = stage.join("out");
    let tmp_dir = stage.join("tmp");
    let helper_dir = base.join("helpers");
    let loader_dir = base.join("custom-loader");
    let hop1_dir = base.join("hop1");
    let hop2_dir = base.join("hop2");
    for d in [&stage, &out_dir, &tmp_dir, &helper_dir, &loader_dir, &hop1_dir, &hop2_dir] {
        create_dir_mode(d, 0o700).unwrap();
    }

    // Distinct copy of the real dynamic linker outside standard `/lib*` roots
    // so both Tier 1 (`bwrap` mounts) and Tier 2 (Landlock `LL_EXEC_FILE` on
    // the distinct loader inode) must resolve the helper's `PT_INTERP`.
    let custom_loader = loader_dir.join("ld-custom.so");
    fs::copy(&host_loader, &custom_loader).unwrap();
    set_mode(&custom_loader, 0o755).unwrap();

    // Two-hop symlink chain mixing a relative `../` hop and an absolute hop.
    let hop2_link = hop2_dir.join("ld-mid.so");
    symlink(Path::new("../custom-loader/ld-custom.so"), &hop2_link).unwrap();
    let hop1_link = hop1_dir.join("ld-entry.so");
    symlink(&hop2_link, &hop1_link).unwrap();

    let helper_ok = helper_dir.join("helper_ok");
    clone_elf64_with_pt_interp(&exe, &helper_ok, &hop1_link);

    // Positive control 2: symlinked parent directory containing a relative
    // `../` file symlink (`dir_sym -> real_tree/sub`,
    // `real_tree/sub/ld-entry.so -> ../other/ld-real.so`). Tier 1 must recreate
    // `dir_sym` as a symlink rather than a bind mount so `..` resolves from
    // `real_tree/sub` to `real_tree/other`, matching the host kernel and
    // Tier 2 Landlock.
    let real_tree_sub = base.join("real_tree/sub");
    let real_tree_other = base.join("real_tree/other");
    create_dir_mode(&real_tree_sub, 0o700).unwrap();
    create_dir_mode(&real_tree_other, 0o700).unwrap();
    let real_tree_loader = real_tree_other.join("ld-real.so");
    fs::copy(&host_loader, &real_tree_loader).unwrap();
    set_mode(&real_tree_loader, 0o755).unwrap();
    symlink(Path::new("../other/ld-real.so"), real_tree_sub.join("ld-entry.so")).unwrap();
    let dir_sym = base.join("dir_sym");
    symlink(&real_tree_sub, &dir_sym).unwrap();
    let helper_dir_sym_rel = helper_dir.join("helper_dir_sym_rel");
    clone_elf64_with_pt_interp(&exe, &helper_dir_sym_rel, &dir_sym.join("ld-entry.so"));

    // Positive control 3: nested directory symlink inside a symlinked parent
    // (`dir_sym -> real_tree/sub`, `real_tree/sub/inner_sym -> ../../real_b`,
    // `real_tree/sub/ld-nested.so -> <base>/dir_sym/inner_sym/ld-final.so`).
    // Tier 1 must omit the nested `--symlink` beneath `dir_sym` so `bwrap`
    // does not collide with `inner_sym` inside the read-only mount.
    let real_b = base.join("real_b");
    create_dir_mode(&real_b, 0o700).unwrap();
    let real_b_loader = real_b.join("ld-final.so");
    fs::copy(&host_loader, &real_b_loader).unwrap();
    set_mode(&real_b_loader, 0o755).unwrap();
    symlink(Path::new("../../real_b"), real_tree_sub.join("inner_sym")).unwrap();
    symlink(dir_sym.join("inner_sym/ld-final.so"), real_tree_sub.join("ld-nested.so")).unwrap();
    let helper_nested_sym = helper_dir.join("helper_nested_sym");
    clone_elf64_with_pt_interp(&exe, &helper_nested_sym, &dir_sym.join("ld-nested.so"));

    // Negative control 1: intermediate hop located inside `stage_root`.
    let stage_hop_dir = stage.join("bad-hop");
    let hop1_bad_dir = base.join("hop1-bad");
    create_dir_mode(&stage_hop_dir, 0o700).unwrap();
    create_dir_mode(&hop1_bad_dir, 0o700).unwrap();
    let stage_hop_link = stage_hop_dir.join("ld-stage.so");
    symlink(&custom_loader, &stage_hop_link).unwrap();
    let hop1_bad_link = hop1_bad_dir.join("ld-entry.so");
    symlink(&stage_hop_link, &hop1_bad_link).unwrap();
    let helper_stage_overlap = helper_dir.join("helper_stage_overlap");
    clone_elf64_with_pt_interp(&exe, &helper_stage_overlap, &hop1_bad_link);

    // Negative control 1b: unnormalized `/lib64/../../...` traversal, relative
    // `PT_INTERP`, `stage_root` directory symlink targeting `/lib64`, and
    // ancestor-symlinked `stage_root` overlap.
    let helper_dotdot_std = helper_dir.join("helper_dotdot_std");
    let dotdot_std_interp = PathBuf::from(format!("/lib64/..{}", stage_hop_link.display()));
    clone_elf64_with_pt_interp(&exe, &helper_dotdot_std, &dotdot_std_interp);

    let helper_dotdot_work = helper_dir.join("helper_dotdot_work");
    clone_elf64_with_pt_interp(&exe, &helper_dotdot_work, Path::new("/lib64/../../work/out/ld.so"));

    let helper_rel_interp = helper_dir.join("helper_rel_interp");
    clone_elf64_with_pt_interp(&exe, &helper_rel_interp, Path::new("relative/ld.so"));

    let stage_linked_custom = stage.join("linked-custom");
    symlink(&loader_dir, &stage_linked_custom).unwrap();
    let alias_base = base.join("alias-base");
    symlink(&base, &alias_base).unwrap();
    let helper_ancestor_stage = helper_dir.join("helper_ancestor_stage");
    clone_elf64_with_pt_interp(
        &exe,
        &helper_ancestor_stage,
        &alias_base.join("stage/linked-custom/ld-custom.so"),
    );

    let helper_stage_to_lib64 = if Path::new("/lib64").is_dir() {
        let stage_to_lib64 = stage.join("sym-to-lib64");
        symlink("/lib64", &stage_to_lib64).unwrap();
        let bin = helper_dir.join("helper_stage_to_lib64");
        clone_elf64_with_pt_interp(&exe, &bin, &stage_to_lib64.join("ld-linux-x86-64.so.2"));
        Some(bin)
    } else {
        None
    };

    // Negative control 2: symlink chain exceeding `MAX_PT_INTERP_SYMLINK_HOPS`.
    let chain_dir = base.join("over-cap-chain");
    create_dir_mode(&chain_dir, 0o700).unwrap();
    let mut prev = custom_loader.clone();
    for i in 1..=(MAX_PT_INTERP_SYMLINK_HOPS + 1) {
        let link = chain_dir.join(format!("hop-{i}"));
        symlink(&prev, &link).unwrap();
        prev = link;
    }
    let helper_over_cap = helper_dir.join("helper_over_cap");
    clone_elf64_with_pt_interp(&exe, &helper_over_cap, &prev);

    // Negative control 3: malformed ELF helpers (`PN_XNUM` and duplicate
    // `PT_INTERP` segments).
    let helper_pn_xnum = helper_dir.join("helper_pn_xnum");
    write_synthetic_elf64(&helper_pn_xnum, 0xffff, &[], &[]);

    let helper_dup_interp = helper_dir.join("helper_dup_interp");
    let interp_payload = b"/lib64/ld-linux-x86-64.so.2\0";
    let off = (64 + 2 * 56) as u64;
    let sz = interp_payload.len() as u64;
    write_synthetic_elf64(&helper_dup_interp, 2, &[(3, off, sz), (3, off, sz)], interp_payload);

    let mut t1 = force_tier1_runtime(&exe, &exe_dir).unwrap();
    t1.stage_root = Some(stage.clone());
    let mut t2 = force_tier2_runtime(&exe, &exe_dir).unwrap();
    t2.stage_root = Some(stage.clone());

    let sub = module_path!().split_once("::").unwrap().1;
    let test_name = format!(
        "{sub}::distinct_helper_with_multihop_pt_interp_executes_and_rejects_invalid_helpers"
    );

    let mk_policy = |bin: &Path, child_name: &str| SandboxPolicy {
        exec_bin: bin.to_path_buf(),
        args: vec!["--exact".into(), test_name.clone(), "--nocapture".into()],
        ro_mounts: vec![MountSpec {
            host: bin.to_path_buf(),
            child: PathBuf::from(format!("/toolchain/bin/{child_name}")),
        }],
        rw_out: MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") },
        rw_tmp: MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") },
        child_cwd: None,
        extra_env: BTreeMap::from([(PROBE_ENV.to_owned(), "1".to_owned())]),
        timeout: Duration::from_secs(30),
    };

    for (label, rt) in [("tier1", &t1), ("tier2", &t2)] {
        // Positive: distinct multi-hop helper and symlinked-parent relative-hop
        // helper both execute cleanly under both read-only profiles.
        for (bin_label, bin) in [
            ("helper_ok", &helper_ok),
            ("helper_dir_sym_rel", &helper_dir_sym_rel),
            ("helper_nested_sym", &helper_nested_sym),
        ] {
            for profile in [SeccompProfile::ReadOnlyStream, SeccompProfile::PureKernel] {
                let out = rt
                    .execute_with_profile(&mk_policy(bin, bin_label), profile)
                    .unwrap_or_else(|e| panic!("{label} {profile:?} {bin_label} failed: {e}"));
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                assert!(
                    out.status.success() && stdout.contains(PROBE_OK),
                    "{label} {profile:?} {bin_label} did not succeed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
                );
            }
        }

        // Negative controls must fail closed before spawning any child.
        let mut negative_cases: Vec<(&str, &Path, &str)> = vec![
            ("stage_overlap", &helper_stage_overlap, "overlapping staging directory"),
            ("dotdot_std", &helper_dotdot_std, "non-normalized"),
            ("dotdot_work", &helper_dotdot_work, "non-normalized"),
            ("rel_interp", &helper_rel_interp, "non-absolute"),
            ("ancestor_stage", &helper_ancestor_stage, "overlapping staging directory"),
            ("over_hop_cap", &helper_over_cap, "exceeded"),
            ("pn_xnum", &helper_pn_xnum, "PN_XNUM"),
            ("dup_pt_interp", &helper_dup_interp, "duplicate PT_INTERP"),
        ];
        if let Some(ref bin) = helper_stage_to_lib64 {
            negative_cases.push(("stage_to_lib64", bin, "overlapping staging directory"));
        }
        for (case, bin, want) in negative_cases {
            let err = rt
                .execute_with_profile(&mk_policy(bin, case), SeccompProfile::ReadOnlyStream)
                .unwrap_err();
            assert_eq!((err.code, err.phase.as_str()), (2, "sandbox"), "{label}/{case}: {err}");
            assert!(err.message.contains(want), "{label}/{case}: expected `{want}` in {err}");
        }
    }

    // Verify `SandboxRuntime::probe` itself populates `stage_root` and enforces
    // `stage_root` non-overlap on helper binaries without manual mutation.
    let lean = fs::canonicalize(installed_lean()).unwrap();
    let real_prefix = lean_prefix(&lean).unwrap();
    let probed =
        SandboxRuntime::probe(SandboxMode::PreferBwrapOrLandlock, &lean, &real_prefix, &stage)
            .unwrap();
    assert_eq!(probed.stage_root.as_deref(), Some(stage.as_path()));
    let probed_err = probed
        .execute_with_profile(
            &mk_policy(&helper_stage_overlap, "probed_stage_overlap"),
            SeccompProfile::ReadOnlyStream,
        )
        .unwrap_err();
    assert_eq!((probed_err.code, probed_err.phase.as_str()), (2, "sandbox"), "{probed_err}");
    assert!(
        probed_err.message.contains("overlapping staging directory"),
        "expected stage_root overlap from probed runtime: {probed_err}"
    );

    make_tree_writable(&base);
}

#[test]
fn readonly_stream_and_pure_kernel_omit_rw_out_while_elaborator_writes() {
    const MODE_ENV: &str = "ANNEAL_RW_OUT_PROFILE_MODE";
    const TIER_ENV: &str = "ANNEAL_RW_OUT_PROFILE_TIER";
    const OUT_ENV: &str = "ANNEAL_RW_OUT_PROFILE_DIR";
    const OK_MARKER: &str = "ANNEAL_RW_OUT_PROFILE_OK";

    if let Ok(mode) = env::var(MODE_ENV) {
        let tier = env::var(TIER_ENV).unwrap();
        let out = PathBuf::from(env::var(OUT_ENV).unwrap());
        let sentinel = out.join("sentinel.txt");
        let target = out.join("written.txt");
        match mode.as_str() {
            "elaborator" => {
                assert_eq!(fs::read(&sentinel).unwrap(), b"preexisting");
                fs::write(&target, b"written-ok").unwrap();
            }
            "readonly_stream" | "pure_kernel" => {
                // Write fails at seccomp (`EPERM`), and even an `O_RDONLY` read
                // of a preexisting file inside `rw_out` (permitted by seccomp)
                // fails at the filesystem layer (`ENOENT` because Tier 1 omits
                // the `rw_out` bind mount; `EACCES` because Tier 2 omits
                // `LL_RW_SCRATCH_DIR` on `rw_out`).
                assert_eq!(
                    fs::write(&target, b"blocked").unwrap_err().raw_os_error(),
                    Some(libc::EPERM),
                    "{tier}/{mode} write must be blocked"
                );
                let expected_read_errno = if tier == "tier1" { libc::ENOENT } else { libc::EACCES };
                assert_eq!(
                    fs::read(&sentinel).unwrap_err().raw_os_error(),
                    Some(expected_read_errno),
                    "{tier}/{mode} read of omitted rw_out must fail at filesystem layer"
                );
            }
            "tier1_mount_only_ro" | "tier1_mount_only_pure" => {
                // With seccomp disabled on Tier 1 to isolate mount confinement,
                // writing into `/work/out` still fails closed because
                // `/work/out` is not bind-mounted at all.
                assert_eq!(
                    fs::write(&target, b"blocked").unwrap_err().raw_os_error(),
                    Some(libc::ENOENT),
                    "{tier}/{mode} mount-only write must fail with ENOENT"
                );
            }
            other => panic!("unexpected mode {other}"),
        }
        println!("{OK_MARKER}={tier}:{mode}");
        return;
    }

    let exe = fs::canonicalize(env::current_exe().unwrap()).unwrap();
    let exe_dir = exe.parent().unwrap().to_path_buf();
    let t1 = force_tier1_runtime(&exe, &exe_dir).unwrap();
    let t2 = force_tier2_runtime(&exe, &exe_dir).unwrap();

    let sub = module_path!().split_once("::").unwrap().1;
    let test_name =
        format!("{sub}::readonly_stream_and_pure_kernel_omit_rw_out_while_elaborator_writes");

    for (tier, rt) in [("tier1", t1.clone()), ("tier2", t2)] {
        for (mode, profile) in [
            ("elaborator", SeccompProfile::Elaborator),
            ("readonly_stream", SeccompProfile::ReadOnlyStream),
            ("pure_kernel", SeccompProfile::PureKernel),
        ] {
            let dir = tempfile::tempdir().unwrap();
            let base = fs::canonicalize(dir.path()).unwrap();
            let out_dir = base.join("out");
            let tmp_dir = base.join("tmp");
            create_dir_mode(&out_dir, 0o700).unwrap();
            create_dir_mode(&tmp_dir, 0o700).unwrap();
            fs::write(out_dir.join("sentinel.txt"), b"preexisting").unwrap();

            let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
            let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
            let mapper = PathMapper::new(&rt, &[], &rw_out, &rw_tmp);
            let policy = SandboxPolicy {
                exec_bin: exe.clone(),
                args: vec!["--exact".into(), test_name.clone(), "--nocapture".into()],
                ro_mounts: Vec::new(),
                rw_out,
                rw_tmp,
                child_cwd: None,
                extra_env: BTreeMap::from([
                    (MODE_ENV.to_owned(), mode.to_owned()),
                    (TIER_ENV.to_owned(), tier.to_owned()),
                    (OUT_ENV.to_owned(), mapper.map_str(&out_dir).unwrap()),
                ]),
                timeout: Duration::from_secs(30),
            };
            let out = rt.execute_with_profile(&policy, profile).unwrap();
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                out.status.success() && stdout.contains(&format!("{OK_MARKER}={tier}:{mode}")),
                "{tier}/{mode} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
            );
            if profile.allows_rw_out() {
                assert_eq!(fs::read(out_dir.join("written.txt")).unwrap(), b"written-ok");
            } else {
                assert!(!out_dir.join("written.txt").exists(), "{tier}/{mode}");
            }
        }
    }

    // Also verify Tier 1 mount-namespace omission directly with seccomp
    // disabled so mount confinement is proven independently of seccomp.
    let mut t1_mount_only = t1;
    t1_mount_only.bwrap_seccomp_active = false;
    for (mode, profile) in [
        ("tier1_mount_only_ro", SeccompProfile::ReadOnlyStream),
        ("tier1_mount_only_pure", SeccompProfile::PureKernel),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let base = fs::canonicalize(dir.path()).unwrap();
        let out_dir = base.join("out");
        let tmp_dir = base.join("tmp");
        create_dir_mode(&out_dir, 0o700).unwrap();
        create_dir_mode(&tmp_dir, 0o700).unwrap();
        let rw_out = MountSpec { host: out_dir.clone(), child: PathBuf::from("/work/out") };
        let rw_tmp = MountSpec { host: tmp_dir.clone(), child: PathBuf::from("/work/tmp") };
        let mapper = PathMapper::new(&t1_mount_only, &[], &rw_out, &rw_tmp);
        let policy = SandboxPolicy {
            exec_bin: exe.clone(),
            args: vec!["--exact".into(), test_name.clone(), "--nocapture".into()],
            ro_mounts: Vec::new(),
            rw_out,
            rw_tmp,
            child_cwd: None,
            extra_env: BTreeMap::from([
                (MODE_ENV.to_owned(), mode.to_owned()),
                (TIER_ENV.to_owned(), "tier1".to_owned()),
                (OUT_ENV.to_owned(), mapper.map_str(&out_dir).unwrap()),
            ]),
            timeout: Duration::from_secs(30),
        };
        let out = t1_mount_only.execute_with_profile(&policy, profile).unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && stdout.contains(&format!("{OK_MARKER}=tier1:{mode}")),
            "tier1/{mode} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
        );
        assert!(!out_dir.join("written.txt").exists(), "{mode}");
    }
}
