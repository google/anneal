// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;

use super::*;

struct Fx {
    _root: tempfile::TempDir,
    _out: tempfile::TempDir,
    checkout: PathBuf,
    outside: PathBuf,
    vendor: PathBuf,
    fake_lean: PathBuf,
}

impl Fx {
    fn new() -> Self {
        let _root = tempfile::tempdir().unwrap();
        let _out = tempfile::tempdir().unwrap();
        let checkout = fs::canonicalize(_root.path()).unwrap();
        let outside = fs::canonicalize(_out.path()).unwrap();
        let vendor = checkout.join("vendor/lean-miri");
        fs::create_dir_all(&vendor).unwrap();
        let fake_lean = outside.join("fake-lean");
        Self { _root, _out, checkout, outside, vendor, fake_lean }
    }

    fn chk(&self) -> Checker {
        Checker::new_with_env(&self.checkout, Some(&self.fake_lean), BTreeMap::new()).unwrap()
    }

    fn vendor(&self, rel: &str, bytes: &[u8]) -> String {
        let path = self.vendor.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        sha256_bytes(bytes)
    }

    fn err(
        &self,
        chk: &mut Checker,
        entries: &[MiriClosureEntry],
        srcs: &BTreeMap<String, String>,
        code: i32,
        phase: &str,
        needle: &str,
    ) {
        let e = chk.verify_and_stage_miri_entries(&self.vendor, entries, srcs).unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (code, phase), "{e}");
        assert!(e.message.contains(needle), "expected {needle:?} in {e}");
    }

    fn cold(
        &self,
        chk: &mut Checker,
        entries: &[MiriClosureEntry],
        srcs: &BTreeMap<String, String>,
        label: &str,
    ) {
        let e = chk.verify_and_stage_miri_entries(&self.vendor, entries, srcs).unwrap_err();
        assert_adm(e, label);
    }
}

fn cache_file(dir: &Path, rel: &str, bytes: &[u8]) -> String {
    let path = dir.join(rel);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, bytes).unwrap();
    sha256_bytes(bytes)
}

fn entry(
    module: &str,
    path: &str,
    olean: &str,
    srv: Option<&str>,
    priv_: Option<&str>,
) -> MiriClosureEntry {
    MiriClosureEntry {
        module: module.into(),
        path: path.into(),
        olean_sha256: olean.into(),
        olean_server_sha256: srv.map(Into::into),
        olean_private_sha256: priv_.map(Into::into),
    }
}

fn assert_adm(err: anneal_audit::Failure, label: &str) {
    assert_eq!((err.code, err.phase.as_str()), (2, "admission"), "{label}: {err}");
    assert!(err.message.contains("tool_admission must succeed"), "{label}: {err}");
}

#[test]
fn verify_and_stage_miri_entries_rejects_bad_inputs_and_stamps_cache_hits() {
    let fx = Fx::new();
    let (src_a, src_b) = (b"-- Miri.A stub\n", b"-- Miri.Sub.B stub\n");
    let (sha_a, sha_b) = (fx.vendor("Miri/A.lean", src_a), fx.vendor("Miri/Sub/B.lean", src_b));

    let cache = fx.outside.join("cache");
    let (oa, ob, sb, pb) = (b"olean-a", b"olean-b", b"srv-b", b"priv-b");
    let oa_sha = cache_file(&cache, "Miri/A.olean", oa);
    let ob_sha = cache_file(&cache, "Miri/Sub/B.olean", ob);
    let sb_sha = cache_file(&cache, "Miri/Sub/B.olean.server", sb);
    let pb_sha = cache_file(&cache, "Miri/Sub/B.olean.private", pb);

    let entries = vec![
        entry("Miri.A", "Miri/A.lean", &oa_sha, None, None),
        entry("Miri.Sub.B", "Miri/Sub/B.lean", &ob_sha, Some(&sb_sha), Some(&pb_sha)),
    ];
    let srcs = BTreeMap::from([("Miri/A.lean".into(), sha_a), ("Miri/Sub/B.lean".into(), sha_b)]);

    let mut chk = fx.chk();
    chk.set_miri_cache_dir(Some(fx.checkout.join("bad-cache")));
    fx.err(&mut chk, &entries, &srcs, 1, "miri-pin", "must reside outside the repository checkout");

    chk.set_miri_cache_dir(Some(cache));
    let dup = vec![
        entry("Miri.A", "Miri/A.lean", &oa_sha, None, None),
        entry("Miri.A", "Miri/Sub/B.lean", &oa_sha, None, None),
    ];
    fx.err(&mut chk, &dup, &srcs, 1, "miri-pin", "duplicate Miri closure module Miri.A");

    let only_b = BTreeMap::from([("Miri/Sub/B.lean".into(), srcs["Miri/Sub/B.lean"].clone())]);
    fx.err(&mut chk, &entries[..1], &only_b, 1, "miri-pin", "missing pinned source digest");

    let bad_sha = BTreeMap::from([("Miri/A.lean".into(), "0".repeat(64))]);
    fx.err(&mut chk, &entries[..1], &bad_sha, 1, "miri-pin", "staged Miri source SHA-256 mismatch");

    let miss = [entry("Miri.Miss", "Miri/Miss.lean", &oa_sha, None, None)];
    let miss_srcs = BTreeMap::from([("Miri/Miss.lean".into(), "0".repeat(64))]);
    fx.err(&mut chk, &miss, &miss_srcs, 2, "miri-pin", "cannot inspect");

    // Confirm cache-hit staging replaces existing artifacts with exact bytes.
    let stale_lib = chk.stage().join("miri-lib/Miri/A.olean");
    fs::create_dir_all(stale_lib.parent().unwrap()).unwrap();
    fs::write(&stale_lib, b"stale").unwrap();

    let lib = chk.verify_and_stage_miri_entries(&fx.vendor, &entries, &srcs).unwrap();
    assert_eq!(lib, chk.stage().join("miri-lib"));
    assert_eq!(fs::read(lib.join("Miri/A.olean")).unwrap(), oa);
    assert!(!lib.join("Miri/A.olean.server").exists());
    assert!(!lib.join("Miri/A.olean.private").exists());
    assert_eq!(fs::read(lib.join("Miri/Sub/B.olean")).unwrap(), ob);
    assert_eq!(fs::read(lib.join("Miri/Sub/B.olean.server")).unwrap(), sb);
    assert_eq!(fs::read(lib.join("Miri/Sub/B.olean.private")).unwrap(), pb);

    let empty = chk.verify_and_stage_miri_entries(&fx.vendor, &[], &BTreeMap::new()).unwrap();
    assert_eq!(empty, lib);
}

#[test]
fn verify_and_stage_miri_entries_enforces_sidecar_digests_and_cold_gate() {
    let fx = Fx::new();
    let srcs = BTreeMap::from([
        ("Miri/A.lean".into(), fx.vendor("Miri/A.lean", b"-- A\n")),
        ("Miri/B.lean".into(), fx.vendor("Miri/B.lean", b"-- B\n")),
    ]);
    let base = fx.outside.join("base-cache");
    let oa_sha = cache_file(&base, "Miri/A.olean", b"oa");
    let ob_sha = cache_file(&base, "Miri/B.olean", b"ob");
    let srv_sha = cache_file(&base, "Miri/B.olean.server", b"srv-b");
    let priv_sha = cache_file(&base, "Miri/B.olean.private", b"priv-b");
    let entries = vec![
        entry("Miri.A", "Miri/A.lean", &oa_sha, None, None),
        entry("Miri.B", "Miri/B.lean", &ob_sha, Some(&srv_sha), Some(&priv_sha)),
    ];

    let mut chk = fx.chk();
    fx.cold(&mut chk, &entries, &srcs, "no cache dir");
    chk.set_miri_cache_dir(Some(fx.outside.join("absent-cache")));
    fx.cold(&mut chk, &entries, &srcs, "absent cache");

    let mutate = |tag: &str, rel: &str, data: Option<&[u8]>| {
        let dir = fx.outside.join(format!("cache-{tag}"));
        copy_dir_all(&base, &dir).unwrap();
        match data {
            Some(bytes) => fs::write(dir.join(rel), bytes).unwrap(),
            None => fs::remove_file(dir.join(rel)).unwrap(),
        }
        dir
    };
    for (tag, rel, data) in [
        ("corrupt-ol", "Miri/B.olean", Some(b"x".as_slice())),
        ("miss-srv", "Miri/B.olean.server", None),
        ("bad-srv", "Miri/B.olean.server", Some(b"x")),
        ("miss-priv", "Miri/B.olean.private", None),
        ("bad-priv", "Miri/B.olean.private", Some(b"x")),
        ("extra-srv", "Miri/A.olean.server", Some(b"x")),
        ("extra-priv", "Miri/A.olean.private", Some(b"x")),
        ("part-miss", "Miri/B.olean", None),
    ] {
        chk.set_miri_cache_dir(Some(mutate(tag, rel, data)));
        fx.cold(&mut chk, &entries, &srcs, tag);
    }

    chk.set_miri_cache_dir(Some(base));
    assert!(chk.verify_and_stage_miri_entries(&fx.vendor, &entries, &srcs).is_ok());
    chk.set_miri_cache_dir(None);
    fx.cold(&mut chk, &entries, &srcs, "disabled cache");
}

#[cfg(unix)]
#[test]
fn verify_and_stage_miri_entries_rejects_symlinks_in_sources_and_cache() {
    let fx = Fx::new();
    let src_bytes = b"-- Symlink probe\n";
    let real_src = fx.outside.join("real.lean");
    fs::write(&real_src, src_bytes).unwrap();
    let expected = BTreeMap::from([("Miri/A.lean".into(), sha256_bytes(src_bytes))]);
    let stub = [entry("Miri.A", "Miri/A.lean", &"a".repeat(64), None, None)];

    let mut chk = fx.chk();
    fs::create_dir_all(fx.vendor.join("Miri")).unwrap();
    symlink(&real_src, fx.vendor.join("Miri/A.lean")).unwrap();
    fx.err(&mut chk, &stub, &expected, 1, "miri-pin", "expected a regular file:");

    fs::remove_file(fx.vendor.join("Miri/A.lean")).unwrap();
    fs::create_dir(fx.vendor.join("Miri/A.lean")).unwrap();
    fx.err(&mut chk, &stub, &expected, 1, "miri-pin", "expected a regular file:");

    fs::remove_dir(fx.vendor.join("Miri/A.lean")).unwrap();
    fs::write(fx.vendor.join("Miri/A.lean"), src_bytes).unwrap();
    let rc = fx.outside.join("real-cache");
    let oa_sha = cache_file(&rc, "Miri/A.olean", b"oa");
    let ob_sha = cache_file(&rc, "Miri/B.olean", b"ob");
    let srv_sha = cache_file(&rc, "Miri/B.olean.server", b"srv");
    let priv_sha = cache_file(&rc, "Miri/B.olean.private", b"priv");
    let full_srcs = BTreeMap::from([
        ("Miri/A.lean".into(), sha256_bytes(src_bytes)),
        ("Miri/B.lean".into(), fx.vendor("Miri/B.lean", src_bytes)),
    ]);
    let entry_a = [entry("Miri.A", "Miri/A.lean", &oa_sha, None, None)];
    let entry_b = [entry("Miri.B", "Miri/B.lean", &ob_sha, Some(&srv_sha), Some(&priv_sha))];

    let sym_root = fx.outside.join("sym-root");
    symlink(&rc, &sym_root).unwrap();
    let file_root = fx.outside.join("file-root");
    fs::write(&file_root, b"not-dir").unwrap();
    let sym_parent = fx.outside.join("sym-parent");
    fs::create_dir(&sym_parent).unwrap();
    symlink(rc.join("Miri"), sym_parent.join("Miri")).unwrap();
    let sym_olean = fx.outside.join("sym-olean");
    fs::create_dir_all(sym_olean.join("Miri")).unwrap();
    symlink(rc.join("Miri/A.olean"), sym_olean.join("Miri/A.olean")).unwrap();

    for (path, msg) in [
        (&sym_root, "cache root must be a regular directory"),
        (&file_root, "cache root must be a regular directory"),
        (&sym_parent, "symlink or non-directory forbidden in cache path"),
        (&sym_olean, "symlink or non-regular file forbidden at cache entry"),
    ] {
        chk.set_miri_cache_dir(Some(path.clone()));
        fx.err(&mut chk, &entry_a, &full_srcs, 1, "miri-pin", msg);
    }

    for (tag, target, dst) in [
        ("srv", "Miri/B.olean.server", "Miri/B.olean.server"),
        ("priv", "Miri/B.olean.private", "Miri/B.olean.private"),
    ] {
        let dir = fx.outside.join(format!("sym-sidecar-{tag}"));
        copy_dir_all(&rc, &dir).unwrap();
        fs::remove_file(dir.join(dst)).unwrap();
        symlink(rc.join(target), dir.join(dst)).unwrap();
        chk.set_miri_cache_dir(Some(dir));
        fx.err(&mut chk, &entry_b, &full_srcs, 1, "miri-pin", "forbidden at cache entry");
    }

    for (tag, dst) in [("rogue-srv", "Miri/A.olean.server"), ("rogue-priv", "Miri/A.olean.private")]
    {
        let dir = fx.outside.join(tag);
        copy_dir_all(&rc, &dir).unwrap();
        symlink(rc.join("Miri/B.olean.server"), dir.join(dst)).unwrap();
        chk.set_miri_cache_dir(Some(dir));
        fx.err(&mut chk, &entry_a, &full_srcs, 1, "miri-pin", "forbidden at cache entry");
    }

    let inside = fx.checkout.join("escaped-target");
    fs::create_dir(&inside).unwrap();
    let esc = fx.outside.join("escape-into-checkout");
    symlink(&inside, &esc).unwrap();
    chk.set_miri_cache_dir(Some(esc.join("sub")));
    fx.err(&mut chk, &entry_a, &full_srcs, 1, "miri-pin", "must reside outside");

    let in_link = fx.checkout.join("link-out");
    symlink(&rc, &in_link).unwrap();
    let trav = fx.outside.join("trav-in");
    symlink(&in_link, &trav).unwrap();
    chk.set_miri_cache_dir(Some(trav.join("sub")));
    fx.err(&mut chk, &entry_a, &full_srcs, 1, "miri-pin", "must not traverse a symlink inside");
}

#[test]
fn checker_pure_rust_env_accessors_admission_gates_and_reset_stage() {
    let fx = Fx::new();
    let ambient = BTreeMap::from([
        ("PATH".into(), "/custom/bin".into()),
        ("LEAN_PATH".into(), "/bad/lean".into()),
        ("LEAN_SRC_PATH".into(), "/bad/src".into()),
        ("LAKE_HOME".into(), "/bad/lake".into()),
        ("ELAN_HOME".into(), "/bad/elan".into()),
        ("LD_PRELOAD".into(), "/bad/preload.so".into()),
        ("LD_LIBRARY_PATH".into(), "/bad/lib".into()),
        ("DYLD_LIBRARY_PATH".into(), "/bad/dyld".into()),
        ("ANNEAL_MIRI_CACHE_DIR".into(), "/bad/cache".into()),
        ("RUST_LOG".into(), "debug".into()),
    ]);

    let mut chk = Checker::new_with_env(&fx.checkout, Some(&fx.fake_lean), ambient).unwrap();
    let env = chk.environment();
    assert_eq!(env.get("PATH").map(String::as_str), Some("/usr/bin:/bin"));
    for key in [
        "LEAN_PATH",
        "LEAN_SRC_PATH",
        "LAKE_HOME",
        "ELAN_HOME",
        "LD_PRELOAD",
        "LD_LIBRARY_PATH",
        "DYLD_LIBRARY_PATH",
        "ANNEAL_MIRI_CACHE_DIR",
        "RUST_LOG",
    ] {
        assert!(!env.contains_key(key), "expected {key} stripped: {env:?}");
    }
    assert!(!chk.execution_began() && chk.modules().is_empty() && chk.theory_modules().is_empty());
    assert!(chk.stage().is_dir());

    assert_adm(chk.admitted().unwrap_err(), "admitted");
    assert_adm(chk.admitted_mut().unwrap_err(), "admitted_mut");
    assert_adm(chk.write_setup_json("Miri.A", &[]).unwrap_err(), "write_setup_json");
    assert_adm(chk.ensure_sysroot_foundation().unwrap_err(), "ensure_sysroot");
    assert_adm(chk.set_sysroot_foundation_for_test(vec!["Trusted".into()]).unwrap_err(), "set_sys");
    let pre = InspectorRequest::Preflight {
        sources: vec![],
        base_trusted_sources: vec![],
        allow_local_semireducible: false,
    };
    let c_pre = InspectorRequest::CorrespondencePreflight {
        search_path: vec![],
        trusted: vec![],
        theory: vec![],
        vendor_miri: vec![],
        base_trusted_sources: vec![],
        sources: vec![],
    };
    let aud =
        InspectorRequest::Audit { trusted: vec![], theory: vec![], module_tiers: BTreeMap::new() };
    let c_aud = InspectorRequest::CorrespondenceAudit {
        search_path: vec![],
        trusted: vec![],
        corr_trusted: vec![],
        theory: vec![],
        corr_theory: vec![],
        vendor_miri: vec![],
        module_tiers: BTreeMap::new(),
    };
    for (label, req) in [("Pre", pre), ("CorrPre", c_pre), ("Audit", aud), ("CorrAud", c_aud)] {
        assert_adm(chk.inspect(req).unwrap_err(), label);
    }

    let ro_dir = chk.stage().join("ro-subdir");
    let ro_file = ro_dir.join("locked.olean");
    fs::create_dir_all(&ro_dir).unwrap();
    fs::write(&ro_file, b"locked").unwrap();
    #[cfg(unix)]
    {
        fs::set_permissions(&ro_file, fs::Permissions::from_mode(0o444)).unwrap();
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o500)).unwrap();
    }
    chk.set_require_correspondence(false);
    chk.set_require_mir_wp(false);
    chk.reset_stage().unwrap();

    assert!(!ro_dir.exists() && chk.stage().is_dir());
    #[cfg(unix)]
    assert_eq!(fs::symlink_metadata(chk.stage()).unwrap().permissions().mode() & 0o777, 0o700);
    assert!(!chk.execution_began() && chk.modules().is_empty() && chk.theory_modules().is_empty());

    let plain = Checker::new(&fx.checkout, Some(&fx.fake_lean)).unwrap();
    assert!(!plain.execution_began() && plain.stage().is_dir());
}
