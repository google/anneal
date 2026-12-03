// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The precompiled `lean --run` inspector's cache key and environment.

use super::*;

#[test]
fn precompiled_inspector_cache_keys_on_inspector_source_digest() {
    let mut fix = TempFixture::isolated(Some(&format!("{HEADER}def ok : Nat := 1\n")));

    // 1. First run compiles `TrustedBoundary.lean` into `.olean` and populates
    // the in-process cache.
    fix.check_expected(None, None, None).unwrap();

    let orig_inspector = fs::read_to_string(fix.root.join("trusted/audit/TrustedBoundary.lean"))
        .expect("read staged TrustedBoundary.lean");

    // 2. A syntactically or type-invalid edit to `TrustedBoundary.lean` must
    // miss the cache and fail closed in `compile-inspector` rather than
    // reusing the cached `.olean`.
    fs::write(
        fix.root.join("trusted/audit/TrustedBoundary.lean"),
        format!("{orig_inspector}\ndef brokenInspectorType : Nat := \"not a nat\"\n"),
    )
    .unwrap();
    let err_compile =
        fix.check_expected(Some(2), Some("compile-inspector"), Some(false)).unwrap_err();
    assert!(
        err_compile.message.contains("Lean exited"),
        "expected compile-inspector failure, got: {err_compile}"
    );

    // 3. A valid edit to `TrustedBoundary.lean` that changes policy behavior
    // must recompile and execute the modified inspector rather than serving
    // stale cached `.olean` bytes.
    let needle = "  | \"preflight\" =>";
    let replacement =
        "  | \"preflight\" =>\n    throw <| IO.userError \"policy: mutated inspector sentinel\"";
    assert!(
        orig_inspector.contains(needle),
        "expected preflight dispatch arm in TrustedBoundary.lean"
    );
    fs::write(
        fix.root.join("trusted/audit/TrustedBoundary.lean"),
        orig_inspector.replacen(needle, replacement, 1),
    )
    .unwrap();
    let err_policy = fix.check_expected(Some(1), Some("preflight"), Some(false)).unwrap_err();
    assert!(
        err_policy.message.contains("mutated inspector sentinel"),
        "expected modified inspector policy error, got: {err_policy}"
    );
}

#[cfg(unix)]
#[test]
fn precompiled_inspector_handles_colon_in_tmpdir_and_drops_lean_path() {
    let fix = TempFixture::isolated(Some(&format!("{HEADER}def ok : Nat := 1\n")));

    // Construct a `TMPDIR` containing the Unix `LEAN_PATH` delimiter (`:`) and
    // place a corrupt decoy `TrustedBoundary.olean` at the split prefix so any
    // non-relative `LEAN_PATH` serialization fails immediately.
    let outer = tempfile::Builder::new().prefix("anneal-colon-tmp-").tempdir().unwrap();
    let split_prefix = outer.path().join("evil");
    fs::create_dir_all(&split_prefix).unwrap();
    fs::write(split_prefix.join("TrustedBoundary.olean"), b"corrupt-decoy").unwrap();
    let colon_tmpdir = outer.path().join("evil:sub");
    fs::create_dir_all(&colon_tmpdir).unwrap();

    // Run `anneal-audit` in a child process with `TMPDIR=<outer>/evil:sub`
    // (avoiding mutating the test binary's global `TMPDIR`) and verify the
    // relative `LEAN_PATH="control"` succeeds without touching the decoy.
    // Note: `TempFixture` omits `Trusted.MirAst`/`Anneal.MirWp`, so the binary
    // executes `"preflight"`, compiles `Trusted.lean`, and reaches `"audit"`
    // cleanly before `require_mir_wp` checks MIR modules; reaching the
    // `"audit"` phase proves both preflight and audit inspector runs succeeded
    // under the colon-containing `TMPDIR`.
    let lean = default_lean_path();
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"))
        .arg("--anneal-root")
        .arg(&fix.root)
        .arg("--lean")
        .arg(&lean)
        .env("TMPDIR", &colon_tmpdir)
        .output()
        .expect("run anneal-audit with colon TMPDIR");
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        combined.contains("Trusted check failed (audit):") || output.status.success(),
        "expected inspector preflight+audit to run under colon TMPDIR, got {:?}: {combined}",
        output.status.code()
    );
    assert!(
        !combined.contains("unknown module prefix 'TrustedBoundary'")
            && !combined.contains("corrupt-decoy"),
        "colon TMPDIR must not split LEAN_PATH or read decoy prefix: {combined}"
    );

    // Part 2: verify `TrustedBoundary.initHermeticSearchPath` drops the
    // bootstrap `LEAN_PATH="control"` from `Lean.searchPathRef` before
    // `importCorrEnv` loads modules, so `control/TrustedBoundary.olean` is
    // never visible as an importable module.
    let mut checker = fix.checker_with_lean(Some(&lean));
    checker.set_require_mir_wp(false);
    checker.run().unwrap();
    let sysroot = checker.admitted().unwrap().prefix.clone();
    let req_path = checker.stage().join("drop-lean-path-req.json");
    let res_path = checker.stage().join("drop-lean-path-res.json");
    let req = json!({
        "mode": "correspondence-preflight",
        "sysroot": sysroot.to_string_lossy(),
        "searchPath": [],
        "foundation": ["TrustedBoundary"],
        "sysrootFoundation": [],
        "trusted": [],
        "theory": [],
        "vendorMiri": [],
        "moduleTiers": [],
        "sources": [],
    });
    fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
    let drop_out = Command::new(&lean)
        .current_dir(checker.stage())
        .env_clear()
        .env("LEAN_PATH", "control")
        .args([
            "-j1",
            "-M2048",
            "--run",
            checker.stage().join("control/TrustedBoundaryEntry.lean").to_str().unwrap(),
            req_path.to_str().unwrap(),
            res_path.to_str().unwrap(),
        ])
        .output()
        .expect("run precompiled inspector for initHermeticSearchPath check");
    assert_eq!(
        drop_out.status.code(),
        Some(2),
        "expected exit code 2 when initHermeticSearchPath drops LEAN_PATH: stdout={} stderr={}",
        String::from_utf8_lossy(&drop_out.stdout),
        String::from_utf8_lossy(&drop_out.stderr),
    );
    let drop_res = fs::read_to_string(&res_path).expect("read inspector result json");
    assert!(
        drop_res.contains("unknown module prefix 'TrustedBoundary'"),
        "initHermeticSearchPath must drop LEAN_PATH before importCorrEnv, got: {drop_res}"
    );
}

#[cfg(unix)]
#[test]
fn precompiled_inspector_cache_key_perms_tamper_and_envelope() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let b = fs::canonicalize(dir.path()).unwrap();
    let [r, pfx, pb, lean, flag, resp] =
        ["b", "sys", "pb", "lean", "fail", "resp"].map(|x| b.join(x));
    for d in [pfx.join("lib/lean/Init"), pb.clone(), r.join("trusted/audit")] {
        fs::create_dir_all(d).unwrap();
    }
    let tb = r.join("trusted/audit/TrustedBoundary.lean");
    fs::write(&tb, b"-- s1\n").unwrap();
    fs::write(&lean, format!(
        "#!/bin/sh\ncase $1 in --v*) echo Lean 4.34.1; exit;; --p*) echo {}; exit;; esac\n\
         case \" $* \" in *\" --run \"*) for a do out=$a; done; [ -f {} ] && cat {} > \"$out\" && exit 1; printf '{{\"ok\":true,\"result\":{{}}}}' > \"$out\"; exit 0;; esac\n\
         [ -f {} ] && exit 99\nfor f in -j1 -t0 -DElab.async=false -Ddebug.skipKernelTC=false; do case \" $* \" in *\" $f \"*) ;; *) exit 98;; esac; done\n\
         while [ $# -gt 1 ]; do [ $1 = -o ] && printf 'olean\\0024.34.1\\000s' > $2 && exit 0; shift; done; exit 1\n",
        pfx.display(), resp.display(), resp.display(), flag.display()
    )).unwrap();
    fs::set_permissions(&lean, PermissionsExt::from_mode(0o755)).unwrap();
    let mk_c = |pbd: Option<&Path>, rq: bool, nr: bool| {
        let env = [("HOME".into(), b.to_string_lossy().into())];
        let mut c = cargo_anneal::Checker::new_with_env(&r, Some(&lean), env).unwrap();
        c.set_allow_unpinned_lean(true);
        c.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
        c.set_prebuilt_olean_dir(pbd.map(Path::to_path_buf));
        c.set_require_prebuilt_olean_dir(rq);
        c.set_no_rebuild_bundled(nr);
        c.tool_admission().unwrap();
        c
    };
    let chk_perms = |st: &Path| {
        let mode = |p: PathBuf| fs::metadata(p).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode(st.join("control")), 0o500);
        assert_eq!(mode(st.join("control/TrustedBoundary.olean")), 0o444);
        assert_eq!(mode(st.join("control/TrustedBoundaryEntry.lean")), 0o444);
        let ent = fs::read_to_string(st.join("control/TrustedBoundaryEntry.lean")).unwrap();
        assert_eq!(ent, "import TrustedBoundary\n");
    };
    let wj =
        |p: PathBuf, v: &serde_json::Value| fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
    let wm = |e: &serde_json::Value| {
        wj(pb.join("manifest.json"), &json!({"schema_version": 2, "entries": [e]}))
    };
    let call_err =
        |mut c: cargo_anneal::Checker| c.invoke_inspector("preflight", &json!({})).unwrap_err();
    // 1. Fresh compile writes v2 inspector cache, promotes, and locks modes.
    let mut c1 = mk_c(None, false, false);
    assert_eq!(
        c1.invoke_inspector("sysroot-consts", &json!({})).unwrap_err().phase,
        "sysroot-consts"
    );
    c1.invoke_inspector("preflight", &json!({})).unwrap();
    chk_perms(c1.stage());
    let cr = b.join(if cfg!(target_os = "macos") { "Library/Caches" } else { ".cache" });
    let rd = fs::read_dir(cr.join("anneal/olean-cache/v2")).unwrap();
    let ep = rd.flatten().map(|e| e.path()).find(|p| p.is_dir()).unwrap();
    let mb = fs::read(ep.join("metadata.json")).unwrap();
    let mut inp = serde_json::from_slice::<serde_json::Value>(&mb).unwrap()["input"].take();
    assert_eq!((&inp["kind"], &inp["module"]), (&json!("inspector"), &json!("TrustedBoundary")));
    let raw = fs::read(ep.join("module.olean")).unwrap();
    fs::write(pb.join("I.olean"), &raw).unwrap();
    inp["parts"] = json!([{"suffix": "olean", "path": "I.olean", "sha256": sha256_bytes(&raw)}]);
    fs::remove_dir_all(&cr).unwrap();
    fs::write(&flag, b"1").unwrap();
    // 2. Global cache hit, tamper check, and required-prebuilt override.
    mk_c(None, false, false).invoke_inspector("preflight", &json!({})).unwrap();
    let c3 = mk_c(None, false, false);
    let ctl = c3.stage().join("control");
    fs::set_permissions(&ctl, PermissionsExt::from_mode(0o700)).unwrap();
    fs::remove_file(ctl.join("TrustedBoundary.lean")).unwrap();
    fs::write(ctl.join("TrustedBoundary.lean"), b"-- tampered\n").unwrap();
    fs::set_permissions(&ctl, PermissionsExt::from_mode(0o500)).unwrap();
    assert!(call_err(c3).message.contains("changed before compilation"));
    let mut bad_inp = inp.clone();
    bad_inp["source_sha256"] = json!("0".repeat(64));
    wm(&bad_inp);
    assert_eq!(call_err(mk_c(Some(&pb), true, false)).phase, "olean-cache");
    // 3. `module` keyword mismatch fails closed; valid prebuilt materializes.
    let src2 = b"-- hdr\nmodule\n-- pb\n";
    fs::write(&tb, src2).unwrap();
    inp["source_sha256"] = json!(sha256_bytes(src2));
    wm(&inp);
    assert_eq!(call_err(mk_c(Some(&pb), true, false)).phase, "olean-cache");
    inp["is_module"] = json!(true);
    wm(&inp);
    let mut c4 = mk_c(Some(&pb), false, true);
    c4.invoke_inspector("preflight", &json!({})).unwrap();
    chk_perms(c4.stage());
    // 4. Policy vs operational JSON envelope enforcement on exit code 1.
    for (cat, msg, exp) in
        [("operational", "policy: spoofed", 2), ("policy", "bad", 2), ("policy", "policy: rej", 1)]
    {
        wj(resp.clone(), &json!({"ok": false, "category": cat, "message": msg}));
        assert_eq!(c4.invoke_inspector("preflight", &json!({})).unwrap_err().code, exp);
    }
}
