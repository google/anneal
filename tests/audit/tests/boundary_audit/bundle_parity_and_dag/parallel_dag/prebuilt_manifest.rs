// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

/// Negative and compatibility regressions at the `cargo_anneal::Checker`
/// boundary for prebuilt `.olean` `manifest.json` admission: malformed JSON,
/// unknown fields on `schema_version: 1`, and `schema_version: 2` entries
/// omitting `transitive_sha256` must all fail closed with exit code `2`
/// (`olean-cache`), whereas well-formed `schema_version: 1` manifests skip
/// cleanly by default and fail closed (`code = 2`) under
/// `--no-rebuild-bundled`.
#[test]
fn prebuilt_olean_manifest_admission_rejects_malformed_and_missing_transitive_sha256() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    let root = base.join("bundle");
    let prefix = base.join("sysroot");
    let prebuilt = base.join("prebuilt");
    let cache_home = base.join("xdg-cache");
    fs::create_dir_all(prefix.join("lib/lean/Init")).unwrap();
    fs::create_dir_all(&prebuilt).unwrap();
    fs::create_dir_all(&cache_home).unwrap();

    let inspector_src = root.join("trusted/audit/TrustedBoundary.lean");
    fs::create_dir_all(inspector_src.parent().unwrap()).unwrap();
    fs::write(&inspector_src, "-- synthetic inspector\n").unwrap();

    let lean = base.join("lean");
    fs::write(
        &lean,
        format!(
            r#"#!/bin/sh
case "$1" in
    --version) printf 'Lean 4.34.1\n'; exit ;;
    --print-prefix) printf '%s\n' '{}'; exit ;;
esac
out=""
while [ "$#" -gt 0 ]; do
    case "$1" in
        -o) out="$2"; shift 2 ;;
        *) shift ;;
    esac
done
if [ -n "$out" ]; then
    printf 'olean\0024.34.1\000synthetic' > "$out"
    exit 0
fi
exit 1
"#,
            prefix.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();

    let mod_src = base.join("MirAst.lean");
    fs::write(&mod_src, "prelude\n").unwrap();
    let order = vec!["Trusted.MirAst".to_owned()];
    let sources = BTreeMap::from([("Trusted.MirAst".to_owned(), mod_src)]);
    let imports = BTreeMap::from([("Trusted.MirAst".to_owned(), Vec::new())]);
    let is_module = BTreeMap::from([("Trusted.MirAst".to_owned(), false)]);

    let env_vars = [
        ("HOME".to_owned(), base.to_string_lossy().into_owned()),
        ("XDG_CACHE_HOME".to_owned(), cache_home.to_string_lossy().into_owned()),
    ];

    // 1. Malformed JSON, unknown top-level fields on `schema_version: 1`, and
    //    `schema_version: 2` entries omitting `transitive_sha256` must all fail
    //    closed with exit code `2` in phase `olean-cache`.
    for (case, bad_manifest) in [
        ("malformed-json", br#"{not json"#.as_slice()),
        ("v1-unknown-field", br#"{"schema_version":1,"entries":[],"bogus":1}"#.as_slice()),
        (
            "v2-missing-transitive-sha",
            br#"{"schema_version":2,"entries":[{"kind":"module","module":"M","lean_sha256":"a","sysroot_manifest_sha256":"b","source_sha256":"c","is_module":false,"flags":[],"imports":[{"module":"I","is_exported":true,"import_all":false,"is_meta":false,"part_sha256s":[]}],"parts":[]}]}"#.as_slice(),
        ),
    ] {
        fs::write(prebuilt.join("manifest.json"), bad_manifest).unwrap();
        let mut checker =
            cargo_anneal::Checker::new_with_env(&root, Some(&lean), env_vars.clone()).unwrap();
        checker.set_allow_unpinned_lean(true);
        checker.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
        checker.set_use_olean_cache(true);
        checker.set_prebuilt_olean_dir(Some(prebuilt.clone()));
        checker.tool_admission().unwrap();
        let err = checker
            .compile_lean_modules_parallel(
                &order, &sources, &imports, &is_module, "lib", false, false, 1,
            )
            .unwrap_err();
        assert_eq!(err.code, 2, "{case}: expected exit code 2, got {err}");
        assert_eq!(err.phase, "olean-cache", "{case}: {err}");
        assert!(err.message.contains("invalid prebuilt olean manifest"), "{case}: {err}");
    }

    // 2. Well-formed `schema_version: 1` prebuilt manifest skips cleanly by
    //    default (falls back to compiling `Trusted.MirAst`) and fails closed
    //    with exit code `2` when `--no-rebuild-bundled` is active against an
    //    empty disk cache.
    let valid_v1 = json!({
        "schema_version": 1,
        "entries": [{
            "kind": "module",
            "module": "Trusted.MirAst",
            "lean_sha256": "a".repeat(64),
            "sysroot_manifest_sha256": "b".repeat(64),
            "source_sha256": "c".repeat(64),
            "is_module": false,
            "flags": [],
            "imports": [{
                "module": "Init.Core",
                "is_exported": true,
                "import_all": false,
                "is_meta": false,
                "part_sha256s": ["d".repeat(64)],
            }],
            "parts": [{
                "suffix": "olean",
                "path": "lib/Trusted/MirAst.olean",
                "sha256": "0".repeat(64),
            }],
        }],
    });
    fs::write(prebuilt.join("manifest.json"), serde_json::to_vec(&valid_v1).unwrap()).unwrap();

    let mut no_rebuild =
        cargo_anneal::Checker::new_with_env(&root, Some(&lean), env_vars.clone()).unwrap();
    no_rebuild.set_allow_unpinned_lean(true);
    no_rebuild.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
    no_rebuild.set_use_olean_cache(true);
    no_rebuild.set_prebuilt_olean_dir(Some(prebuilt.clone()));
    no_rebuild.set_no_rebuild_bundled(true);
    no_rebuild.tool_admission().unwrap();
    let err = no_rebuild
        .compile_lean_modules_parallel(
            &order, &sources, &imports, &is_module, "lib", false, false, 1,
        )
        .unwrap_err();
    assert_eq!(err.code, 2, "{err}");
    assert_eq!(err.phase, "olean-cache", "{err}");
    assert!(err.message.contains("--no-rebuild-bundled"), "{err}");
    assert!(err.message.contains("schema_version 1 != 2"), "{err}");

    let mut default_checker =
        cargo_anneal::Checker::new_with_env(&root, Some(&lean), env_vars).unwrap();
    default_checker.set_allow_unpinned_lean(true);
    default_checker.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
    default_checker.set_use_olean_cache(true);
    default_checker.set_prebuilt_olean_dir(Some(prebuilt));
    default_checker.tool_admission().unwrap();
    default_checker
        .compile_lean_modules_parallel(
            &order, &sources, &imports, &is_module, "lib", false, false, 1,
        )
        .unwrap();
}

#[test]
fn prebuilt_v2_manifest_keys_unknown_fields_and_parts() {
    let dir = tempfile::tempdir().unwrap();
    let b = fs::canonicalize(dir.path()).unwrap();
    let [r, pfx, pb, lean, flag, mf] =
        ["b", "sys", "pb", "lean", "fail", "pb/manifest.json"].map(|x| b.join(x));
    for p in [pfx.join("lib/lean/Init"), pb.join("lib"), r.join("trusted/audit")] {
        fs::create_dir_all(p).unwrap();
    }
    fs::write(r.join("trusted/audit/TrustedBoundary.lean"), "-- s\n").unwrap();
    fs::write(&lean, format!(
        "#!/bin/sh\ncase $1 in --v*) echo Lean 4.34.1;; --p*) echo {};; *) [ -f {} ] && exit 99; while [ $# -gt 1 ]; do [ $1 = -o ] && printf 'olean\\0024.34.1\\000s' > $2 && exit 0; shift; done; exit 1;; esac\n",
        pfx.display(), flag.display()
    )).unwrap();
    fs::set_permissions(&lean, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    let (d, m, src) = ("Trusted.Dep".to_owned(), "Trusted.MirAst".to_owned(), b.join("S.lean"));
    fs::write(&src, "prelude\n").unwrap();
    let ed = ImportEdge { module: d.clone(), is_exported: true, import_all: false, is_meta: false };
    let s = BTreeMap::from([(d.clone(), src.clone()), (m.clone(), src)]);
    let i = BTreeMap::from([(d.clone(), vec![]), (m.clone(), vec![ed])]);
    let f = BTreeMap::new();
    let run = |pbd: Option<&Path>, rq: bool, nr: bool| -> Result<(), anneal_audit::Failure> {
        let env = [("HOME".into(), b.to_string_lossy().into())];
        let mut c = cargo_anneal::Checker::new_with_env(&r, Some(&lean), env).unwrap();
        c.set_allow_unpinned_lean(true);
        c.set_sandbox_mode(cargo_anneal::SandboxMode::Unsandboxed);
        c.set_prebuilt_olean_dir(pbd.map(Path::to_path_buf));
        c.set_require_prebuilt_olean_dir(rq);
        c.set_no_rebuild_bundled(nr);
        c.tool_admission().unwrap();
        c.compile_lean_modules_parallel(&[d.clone(), m.clone()], &s, &i, &f, "lib", false, false, 1)
    };
    run(None, false, false).unwrap();
    let cr = b.join(if cfg!(target_os = "macos") { "Library/Caches" } else { ".cache" });
    let (mut dep, mut mir) = (json!(0), json!(0));
    let v2 = fs::read_dir(cr.join("anneal/olean-cache/v2")).unwrap();
    for ep in v2.map(|e| e.unwrap().path()).filter(|p| p.is_dir()) {
        let raw = fs::read(ep.join("module.olean")).unwrap();
        let mb = fs::read(ep.join("metadata.json")).unwrap();
        let mut x = serde_json::from_slice::<serde_json::Value>(&mb).unwrap()["input"].take();
        let rel = if x["module"] == d { "lib/D.olean" } else { "lib/M.olean" };
        fs::write(pb.join(rel), &raw).unwrap();
        x["parts"] = json!([{"suffix": "olean", "path": rel, "sha256": sha256_bytes(&raw)}]);
        *if rel == "lib/D.olean" { &mut dep } else { &mut mir } = x;
    }
    let (sha, rel) = (mir["parts"][0]["sha256"].as_str().unwrap(), "lib/M.olean");
    fs::remove_dir_all(&cr).unwrap();
    fs::write(&flag, b"1").unwrap();
    let wm = |v: &serde_json::Value| fs::write(&mf, serde_json::to_vec(v).unwrap()).unwrap();
    let chk = |pbd: Option<&Path>, rq: bool, ndl: &str| {
        let e = run(pbd, rq, ndl == "--no-rebuild-bundled").unwrap_err();
        assert!(e.code == 2 && e.phase == "olean-cache" && e.message.contains(ndl), "{ndl}: {e}");
    };
    wm(&json!({"schema_version": 2, "entries": [&dep, &mir]}));
    run(Some(&pb), true, true).unwrap();
    let (ld, ok) = (b.join("pb-link"), b.join("ok.json"));
    symlink(&pb, &ld).unwrap();
    chk(None, true, "none is configured");
    chk(Some(&b.join("no")), true, "does not exist");
    chk(Some(&ld), true, "regular non-symlink directory");
    fs::rename(&mf, &ok).unwrap();
    chk(Some(&pb), true, "does not exist");
    symlink(&ok, &mf).unwrap();
    chk(Some(&pb), true, "regular non-symlink file");
    fs::remove_file(&mf).unwrap();
    for v in [0, 3] {
        wm(&json!({"schema_version": v, "entries": [&dep]}));
        chk(Some(&pb), true, "schema_version 2");
    }
    let mut_e = |p: &str, v: serde_json::Value, rq: bool, ndl: &str| {
        let mut x = mir.clone();
        let s = x.pointer_mut(p).unwrap();
        *if v.is_null() { &mut s["x"] } else { s } = v.clone();
        wm(&json!({"schema_version": 2, "entries": [&dep, &x]}));
        chk(Some(&pb), rq, ndl);
    };
    for p in ["", "/imports/0", "/parts/0"] {
        mut_e(p, json!(null), true, "unknown field");
    }
    let z = "0".repeat(64);
    mut_e("/lean_sha256", json!(z), true, "different inputs");
    mut_e("/sysroot_manifest_sha256", json!(z), true, "different inputs");
    mut_e("/source_sha256", json!(z), true, "different inputs");
    mut_e("/imports/0/transitive_sha256", json!(z), true, "different inputs");
    mut_e("/is_module", json!(true), true, "different inputs");
    mut_e("/flags", json!(["-j1"]), true, "different inputs");
    mut_e("/kind", json!("inspector"), true, "--no-rebuild-bundled");
    mut_e("/imports", json!([]), true, "different inputs");
    symlink(pb.join(rel), pb.join("lib/Link.olean")).unwrap();
    let mk = |path: &str, h: &str| json!([{"suffix": "olean", "path": path, "sha256": h}]);
    let bs = json!([{"suffix": "olean", "path": rel, "sha256": sha}, {"suffix": "ilean", "path": rel, "sha256": sha}]);
    mut_e("/parts", json!([]), false, "missing primary olean");
    mut_e("/parts", bs, false, "unsupported cached olean suffix");
    mut_e("/parts", mk(rel, &"z".repeat(64)), false, "invalid cached SHA-256");
    mut_e("/parts", mk("../e.olean", sha), false, "invalid relative cache part path");
    mut_e("/parts", mk("lib/Miss.olean", sha), false, "missing cached file");
    mut_e("/parts", mk("lib/Link.olean", sha), false, "refusing symlink");
    mut_e("/parts", mk(rel, &"f".repeat(64)), false, "SHA-256 mismatch");
    fs::write(pb.join(rel), b"bad").unwrap();
    mut_e("/parts", mk(rel, &sha256_bytes(b"bad")), false, "malformed .olean artifact");
}
