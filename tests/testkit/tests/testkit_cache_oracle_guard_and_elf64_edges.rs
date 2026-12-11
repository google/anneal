// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for `anneal_testkit` covering `SharedOleanCache`
//! permission failures, `oracle_core` UB classification and compatibility,
//! `ReadOnlyTreeGuard` and `WorkspaceBuilder`/`RunDirectory` permission edges,
//! `reject_symlink_components`, and `store_sim` ELF64 boundary checks.

#![forbid(unsafe_code)]

use std::{fs, path::Path, time::Duration};

use anneal_testkit::{
    RunDirectory, SharedOleanCache, UbFaultClass, WorkspaceBuilder, classify_ub_fault_detail,
    inspect_elf64, reject_symlink_components,
    store_sim::{Elf64Spec, build_elf64_image},
    ub_fault_causes_compatible,
};
use tempfile::TempDir;

#[cfg(unix)]
mod unix_helpers {
    use std::{
        fs, io,
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
    };

    use tempfile::TempDir;

    pub struct ChmodRestoreGuard(PathBuf);

    impl Drop for ChmodRestoreGuard {
        fn drop(&mut self) {
            let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o700));
        }
    }

    // Declare `_guard` before `_dir` so `0o700` restoration always precedes
    // `TempDir::drop` cleanup, even across test panics.
    pub struct LockedDir {
        _guard: ChmodRestoreGuard,
        _dir: TempDir,
        pub path: PathBuf,
    }

    pub fn make_locked_dir(prefix: &str, subpath: Option<&str>) -> LockedDir {
        let dir = tempfile::Builder::new().prefix(prefix).tempdir().unwrap();
        let root = fs::canonicalize(dir.path()).unwrap();
        let locked = match subpath {
            Some(rel) => {
                let p = root.join(rel);
                fs::create_dir_all(&p).unwrap();
                p
            }
            None => root,
        };
        let guard = ChmodRestoreGuard(locked.clone());
        fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
        LockedDir { _guard: guard, _dir: dir, path: locked }
    }

    pub fn lock_existing_dir(path: &Path) -> ChmodRestoreGuard {
        let guard = ChmodRestoreGuard(path.to_path_buf());
        fs::set_permissions(path, fs::Permissions::from_mode(0o000)).unwrap();
        guard
    }

    pub fn set_mode(path: &Path, mode: u32) {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    }

    pub fn mode_of(path: &Path) -> u32 {
        fs::metadata(path).unwrap().permissions().mode()
    }

    pub fn dac_enforced() -> bool {
        let probe = make_locked_dir("tk-dac-probe-", None);
        matches!(
            fs::symlink_metadata(probe.path.join("x")),
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied
        )
    }
}

#[cfg(unix)]
#[test]
fn shared_olean_cache_and_reject_symlink_permission_edges() {
    let dac = unix_helpers::dac_enforced();
    let tmp = tempfile::Builder::new().prefix("tk-seed-miss-").tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();

    // Negative control: nonexistent seed path returns Ok with 0 seeded entries.
    let ok_missing = SharedOleanCache::from_seed_dir(Some(&base.join("missing")), false)
        .expect("missing seed path must succeed");
    assert_eq!(ok_missing.seeded_entries(), 0);

    // Positive control: readable empty seed without `v2/` returns Ok(0).
    let empty_seed = base.join("empty-seed");
    fs::create_dir(&empty_seed).unwrap();
    let ok_empty = SharedOleanCache::from_seed_dir(Some(&empty_seed), false).unwrap();
    assert_eq!(ok_empty.seeded_entries(), 0);

    reject_symlink_components(&base.join("absent/leaf"))
        .expect("missing path must succeed in reject_symlink_components");

    if dac {
        // 1. EACCES inspecting `seed_root` when its parent denies search.
        let parent_lock = unix_helpers::make_locked_dir("tk-seed-parent-", None);
        let blocked_seed = parent_lock.path.join("seed");
        let err = SharedOleanCache::from_seed_dir(Some(&blocked_seed), false)
            .err()
            .expect("EACCES on seed_root parent must fail closed");
        assert!(err.contains("inspect"), "unexpected seed_root error: {err}");

        // 2. EACCES inspecting `seed_root/v2` when `seed_root` itself is
        // `0o000`.
        let seed_lock = unix_helpers::make_locked_dir("tk-seed-self-", Some("seed"));
        let err_v2 = SharedOleanCache::from_seed_dir(Some(&seed_lock.path), false)
            .err()
            .expect("EACCES on seed_root/v2 must fail closed");
        assert!(
            err_v2.contains("inspect") && err_v2.contains("v2"),
            "unexpected v2 error: {err_v2}"
        );

        // 3. `reject_symlink_components` fails on EACCES (never swallows it).
        let blocked_child = parent_lock.path.join("child");
        let sym_err = reject_symlink_components(&blocked_child)
            .expect_err("EACCES inside reject_symlink_components must error");
        assert!(sym_err.contains("inspect"), "unexpected symlink-check error: {sym_err}");
    }
}

#[test]
fn oracle_core_ub_fault_branches_and_unclassified_compat() {
    let cases = [
        ("Miri UB: unchecked_shr count out of bounds", UbFaultClass::UncheckedShiftOverflow),
        ("Miri UB: unchecked_mul integer wrap", UbFaultClass::UncheckedArithOrDivOverflow),
        ("attempted division by zero", UbFaultClass::UncheckedArithOrDivOverflow),
        ("UB triggered: min / -1", UbFaultClass::UncheckedArithOrDivOverflow),
        ("null pointer encountered", UbFaultClass::PointerOrMemoryAccess),
        ("dangling reference observed", UbFaultClass::PointerOrMemoryAccess),
        ("out-of-bounds offset", UbFaultClass::PointerOrMemoryAccess),
        ("copy_nonoverlapping precondition violated", UbFaultClass::PointerOrMemoryAccess),
        ("invalid boolean byte pattern 0x02", UbFaultClass::InvalidValueOrUninit),
        ("invalid discriminant 0xff", UbFaultClass::InvalidValueOrUninit),
        ("completely unknown fault message", UbFaultClass::Unclassified),
    ];
    for (msg, expected) in cases {
        assert_eq!(classify_ub_fault_detail(msg), expected, "detail: {msg}");
    }

    // Two distinct unclassified faults never match as compatible, whereas
    // identical trimmed unclassified tokens and same-class faults match.
    assert!(!ub_fault_causes_compatible("opaque fault alpha", "opaque fault beta"));
    assert!(ub_fault_causes_compatible("opaque fault alpha", " opaque fault alpha "));
    assert!(ub_fault_causes_compatible("attempted division by zero", "remainder by zero fault"));
}

#[cfg(unix)]
#[test]
fn readonly_tree_guard_restore_permission_missing_and_writable_file_edges() {
    use anneal_testkit::ReadOnlyTreeGuard;

    // 1. EACCES inspecting a frozen tree whose parent directory was locked.
    if unix_helpers::dac_enforced() {
        let outer = tempfile::Builder::new().prefix("tk-ro-eacces-").tempdir().unwrap();
        let parent = outer.path().join("parent");
        let tree = parent.join("tree");
        fs::create_dir_all(&tree).unwrap();
        fs::write(tree.join("leaf.txt"), b"leaf").unwrap();
        let mut guard = ReadOnlyTreeGuard::freeze(&tree).unwrap();
        let parent_lock = unix_helpers::lock_existing_dir(&parent);
        let err = guard.restore().expect_err("restore behind 0o000 parent must fail");
        assert!(err.contains("inspect"), "unexpected restore error: {err}");
        drop(parent_lock);
        ReadOnlyTreeGuard::freeze(&tree).unwrap().restore().unwrap();
    }

    // 2. `NotFound` during `restore()` is idempotent (`Ok(())`).
    let gone_base = tempfile::Builder::new().prefix("tk-ro-gone-").tempdir().unwrap();
    let gone = gone_base.path().join("gone");
    fs::create_dir(&gone).unwrap();
    let mut gone_guard = ReadOnlyTreeGuard::freeze(&gone).unwrap();
    fs::remove_dir(&gone).unwrap();
    gone_guard.restore().expect("restore on already-removed root must succeed");

    // 3. `restore()` preserves `0o644` and restores `0o444` -> `0o644`.
    let keep_base = tempfile::Builder::new().prefix("tk-ro-bit-").tempdir().unwrap();
    let keep_tree = keep_base.path().join("tree");
    fs::create_dir(&keep_tree).unwrap();
    let file = keep_tree.join("f.txt");
    let ro_file = keep_tree.join("ro.txt");
    fs::write(&file, b"ok").unwrap();
    fs::write(&ro_file, b"ro").unwrap();
    let mut keep_guard = ReadOnlyTreeGuard::freeze(&keep_tree).unwrap();
    unix_helpers::set_mode(&file, 0o644);
    unix_helpers::set_mode(&ro_file, 0o444);
    keep_guard.restore().unwrap();
    assert_eq!(unix_helpers::mode_of(&file) & 0o777, 0o644, "existing writable mode not preserved");
    assert_eq!(unix_helpers::mode_of(&ro_file) & 0o777, 0o644, "read-only file must regain +w");
}

#[cfg(unix)]
#[test]
fn resolve_destination_eacces_surfaces_resolve_error_in_workspace_and_runner() {
    let dac = unix_helpers::dac_enforced();
    let ok_dest = tempfile::Builder::new().prefix("tk-export-ok-").tempdir().unwrap();
    let mut retained = RetainedGuard::default();

    // Positive controls: writable destination exports cleanly on failure.
    let staged_ok =
        WorkspaceBuilder::new("tk-ws-ok-", Duration::from_secs(5)).unwrap().stage().unwrap();
    let ok_err = retained.track(
        staged_ok
            .finish_with_options(Err::<(), String>("boom".into()), false, Some(ok_dest.path()))
            .unwrap_err(),
    );
    assert!(ok_err.contains("evidence exported to"), "expected export note, got: {ok_err}");

    let run_ok = RunDirectory::new("rev", Duration::from_secs(5)).unwrap();
    let run_ok_err =
        retained.track(run_ok.finish(Err("boom".into()), Some(ok_dest.path())).unwrap_err());
    assert!(run_ok_err.contains("evidence exported to"), "expected run export note: {run_ok_err}");

    if dac {
        let dest_lock = unix_helpers::make_locked_dir("tk-export-eacces-", None);

        // 1. `StagedWorkspace::finish_with_options` surfaces `resolve` on
        // EACCES.
        let mut builder = WorkspaceBuilder::new("tk-ws-exp-", Duration::from_secs(5)).unwrap();
        builder.write_work_file("a.txt", b"a").unwrap();
        let staged = builder.stage().unwrap();
        let err = retained.track(
            staged
                .finish_with_options(Err::<(), String>("boom".into()), false, Some(&dest_lock.path))
                .unwrap_err(),
        );
        assert!(err.contains("resolve "), "expected workspace resolve error, got: {err}");

        // 2. `RunDirectory::finish` fails at `resolve ...` on EACCES.
        let run = RunDirectory::new("rev", Duration::from_secs(5)).unwrap();
        let run_err =
            retained.track(run.finish(Err("boom".into()), Some(&dest_lock.path)).unwrap_err());
        assert!(run_err.contains("resolve "), "expected run resolve error, got: {run_err}");
    }
}

#[cfg(unix)]
#[derive(Default)]
struct RetainedGuard(Vec<String>);

#[cfg(unix)]
impl RetainedGuard {
    fn track(&mut self, err: String) -> &str {
        self.0.push(err);
        self.0.last().unwrap()
    }
}

#[cfg(unix)]
impl Drop for RetainedGuard {
    fn drop(&mut self) {
        for err in &self.0 {
            for line in err.lines() {
                for prefix in ["evidence retained at ", "evidence exported to "] {
                    if let Some(p) = line.strip_prefix(prefix) {
                        let _ = fs::remove_dir_all(Path::new(p.trim()));
                    }
                }
            }
        }
    }
}

fn minimal_elf64_header(e_phoff: u64, e_phnum: u16) -> [u8; 64] {
    let mut hdr = [0u8; 64];
    hdr[0..4].copy_from_slice(b"\x7fELF");
    hdr[4] = 2;
    hdr[5] = 1;
    hdr[6] = 1;
    hdr[16..18].copy_from_slice(&2u16.to_le_bytes());
    hdr[18..20].copy_from_slice(&62u16.to_le_bytes());
    hdr[20..24].copy_from_slice(&1u32.to_le_bytes());
    hdr[32..40].copy_from_slice(&e_phoff.to_le_bytes());
    hdr[52..54].copy_from_slice(&64u16.to_le_bytes());
    hdr[54..56].copy_from_slice(&56u16.to_le_bytes());
    hdr[56..58].copy_from_slice(&e_phnum.to_le_bytes());
    hdr
}

fn find_pt_dynamic_phdr(img: &[u8]) -> usize {
    let e_phoff = u64::from_le_bytes(img[32..40].try_into().unwrap()) as usize;
    let e_phentsize = u16::from_le_bytes(img[54..56].try_into().unwrap()) as usize;
    let e_phnum = u16::from_le_bytes(img[56..58].try_into().unwrap()) as usize;
    (0..e_phnum)
        .map(|i| e_phoff + i * e_phentsize)
        .find(|&off| u32::from_le_bytes(img[off..off + 4].try_into().unwrap()) == 2)
        .expect("missing PT_DYNAMIC program header")
}

#[test]
fn store_sim_elf64_exact_bounds_dt_null_and_phdr_vaddr() {
    let dir: TempDir = tempfile::Builder::new().prefix("tk-elf-edges-").tempdir().unwrap();

    // 1. Exact 64-byte ELF64 header (`e_phnum == 0`) succeeds; 63 bytes fails.
    let hdr_path = dir.path().join("exact64.elf");
    let hdr = minimal_elf64_header(0, 0);
    fs::write(&hdr_path, hdr).unwrap();
    let info64 = inspect_elf64(&hdr_path).expect("exact 64B ELF64 header must parse");
    assert!(info64.is_executable_or_dyn);

    let short_path = dir.path().join("short63.elf");
    fs::write(&short_path, &hdr[..63]).unwrap();
    assert!(inspect_elf64(&short_path).is_err(), "63B truncated header must fail");

    // 2. Exact 120B ELF64 image (`ph_end == bytes.len()`) passes; 119B fails.
    let ph_path = dir.path().join("exact120.elf");
    let mut img120 = Vec::with_capacity(120);
    img120.extend_from_slice(&minimal_elf64_header(64, 1));
    let mut phdr = [0u8; 56];
    phdr[0..4].copy_from_slice(&1u32.to_le_bytes());
    phdr[4..8].copy_from_slice(&5u32.to_le_bytes());
    phdr[16..24].copy_from_slice(&0x0040_0000u64.to_le_bytes());
    phdr[24..32].copy_from_slice(&0x0040_0000u64.to_le_bytes());
    phdr[32..40].copy_from_slice(&120u64.to_le_bytes());
    phdr[40..48].copy_from_slice(&120u64.to_le_bytes());
    phdr[48..56].copy_from_slice(&0x1000u64.to_le_bytes());
    img120.extend_from_slice(&phdr);
    fs::write(&ph_path, &img120).unwrap();
    assert!(inspect_elf64(&ph_path).is_ok(), "120B exact ph_end image must parse");

    let ph_short = dir.path().join("short119.elf");
    fs::write(&ph_short, &img120[..119]).unwrap();
    assert!(inspect_elf64(&ph_short).is_err(), "119B truncated phdrs must fail");

    // 3. `PT_DYNAMIC` `p_vaddr` equals `0x0040_0000 + p_offset`.
    let spec_empty = Elf64Spec {
        is_shared_object: false,
        pt_interp: None,
        dt_needed: Vec::new(),
        dt_runpath: None,
        dt_rpath: None,
    };
    let built = build_elf64_image(&spec_empty);
    let dyn_ph = find_pt_dynamic_phdr(&built);
    let dyn_off = u64::from_le_bytes(built[dyn_ph + 8..dyn_ph + 16].try_into().unwrap());
    let dyn_vaddr = u64::from_le_bytes(built[dyn_ph + 16..dyn_ph + 24].try_into().unwrap());
    assert!(dyn_off > 0);
    assert_eq!(dyn_vaddr, 0x0040_0000 + dyn_off, "PT_DYNAMIC vaddr mismatch");

    // 4. `DT_NULL` stops `.dynamic` iteration before trailing `DT_NEEDED`.
    let spec_needed = Elf64Spec {
        is_shared_object: false,
        pt_interp: None,
        dt_needed: vec!["libfirst.so".into(), "libsecond.so".into()],
        dt_runpath: None,
        dt_rpath: None,
    };
    let baseline = build_elf64_image(&spec_needed);
    let base_path = dir.path().join("needed_base.elf");
    fs::write(&base_path, &baseline).unwrap();
    assert_eq!(
        inspect_elf64(&base_path).unwrap().dt_needed,
        vec!["libfirst.so".to_string(), "libsecond.so".to_string()]
    );

    let mut nul_early = baseline;
    let dyn_ph_nul = find_pt_dynamic_phdr(&nul_early);
    let d_off =
        u64::from_le_bytes(nul_early[dyn_ph_nul + 8..dyn_ph_nul + 16].try_into().unwrap()) as usize;
    nul_early[d_off..d_off + 16].fill(0);
    let nul_path = dir.path().join("needed_dt_null.elf");
    fs::write(&nul_path, &nul_early).unwrap();
    let parsed_early = inspect_elf64(&nul_path).unwrap();
    assert!(parsed_early.dt_needed.is_empty(), "DT_NULL must halt .dynamic scan");
}
