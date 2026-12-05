// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::{env, ffi::OsStr, fs, path::Path, process::Output};

use serde_json::Value;

use super::*;

struct Env<'a> {
    wd: &'a Path,
    ch: &'a Path,
}

impl<'a> Env<'a> {
    fn json(&self, rt: Route, args: &[&OsStr], vars: &[(&str, &OsStr)]) -> (Output, Value) {
        let mut ps =
            vec![self.wd.join("cargo-home/bin"), Path::new(env!("CARGO")).parent().unwrap().into()];
        if let Some(op) = env::var_os("PATH") {
            ps.extend(env::split_paths(&op));
        }
        let mut c = command(rt, self.wd);
        c.env("PATH", env::join_paths(ps).unwrap())
            .env("CARGO_HOME", self.ch)
            .env_remove("ANNEAL_OLEAN_CACHE_DIR")
            .env_remove("NO_COLOR")
            .env_remove("TERM")
            .args(["verify", "--format", "json"]);
        for &(k, v) in vars {
            c.env(k, v);
        }
        let o = c.args(args).output().unwrap();
        let rec = serde_json::from_slice(&o.stdout).unwrap_or_else(|e| {
            let so = String::from_utf8_lossy(&o.stdout);
            let se = String::from_utf8_lossy(&o.stderr);
            panic!("json fail ({e}): {} stdout={so:?} stderr={se:?}", o.status);
        });
        (o, rec)
    }

    fn run(&self, rt: Route, lead: &[&OsStr], vars: &[(&str, &OsStr)]) -> (Output, Value) {
        let mut a = lead.to_vec();
        a.extend(["--capture", "mc", "--sysroot", ".", "--lean", "ml"].map(s));
        self.json(rt, &a, vars)
    }

    fn pkg(&self, rt: Route, p: &Path, ex: &[&str], vars: &[(&str, &OsStr)]) -> (Output, Value) {
        let (m, pf) = (p.join("Cargo.toml"), p.join("proof"));
        let mut a = vec![s("--manifest-path"), m.as_os_str(), s("--proof-dir"), pf.as_os_str()];
        a.extend(ex.iter().map(|x| s(x)));
        self.run(rt, &a, vars)
    }
}

fn s(x: &str) -> &OsStr {
    OsStr::new(x)
}

fn setup_pkg(root: &Path, rel: &str, extra: &str) -> std::path::PathBuf {
    let p = root.join(rel);
    fs::create_dir_all(p.join("src")).unwrap();
    fs::create_dir_all(p.join("proof")).unwrap();
    let tm = format!("[package]\nname=\"ep\"\nversion=\"0.1.0\"\nedition=\"2024\"\n{extra}");
    fs::write(p.join("Cargo.toml"), tm).unwrap();
    fs::write(p.join("src/lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(p.join("proof/Spec.lean"), b"-- spec\n").unwrap();
    fs::write(p.join("proof/Proof.lean"), b"-- proof\n").unwrap();
    p
}

fn seed_art(dir: &Path) {
    fs::create_dir_all(dir).unwrap();
    fs::write(dir.join(".cargo-anneal-artifacts"), "cargo-anneal verification artifacts\n")
        .unwrap();
    fs::write(dir.join("result.json"), b"{\"status\":\"crate_verified\"}").unwrap();
}

fn assert_rec(out: &(Output, Value), code: i32, st: &str, ph: &str, pat: &str) {
    assert_result(&out.0, code, "", "");
    let dtl = out.1["detail"].as_str().unwrap_or("");
    let ok = out.1["status"] == st && out.1["phase"] == ph && dtl.contains(pat);
    assert!(ok, "expected ({st}, {ph}, {pat:?}), got {}", out.1);
}

fn hint(out: &(Output, Value)) -> &str {
    out.1["hint"].as_str().unwrap_or("")
}

#[test]
fn cargo_config_admits_subset_and_rejects_tables_and_syntax() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let (wd, ch) = (r.join("wd"), r.join("ch"));
    fs::create_dir_all(wd.join(".cargo")).unwrap();
    fs::create_dir_all(&ch).unwrap();
    let pkg = setup_pkg(r, "wd/pkg", "");
    fs::create_dir_all(pkg.join(".cargo")).unwrap();
    let ev = Env { wd: &wd, ch: &ch };
    let cfg = pkg.join(".cargo/config.toml");

    // Admitted workspace tables plus CRLF, escapes, arrays, bools, and ints.
    let ok_ws = concat!(
        "# c\r\n[alias]\r\nb=[\"build\",\"\\n\\t\\\"\\\\\\r\\b\\f\\u00e9\\U00000041\",'lit']\r\n",
        "[term]\r\nquiet=true\r\ncolor='never'\r\n",
        "[doc]\r\nbrowser=[\r\n # x\r\n \"echo\",\r\n]\r\n",
        "[cargo-new]\r\nvcs=\"none\"\r\n[future-incompat-report]\r\nfrequency=\"always\"\r\n",
        "[term.progress]\r\nwidth=-1_000\r\nwhen=false\r\n",
    );
    fs::write(&cfg, ok_ws).unwrap();
    for rt in [Route::Direct, Route::Cargo] {
        assert_rec(&ev.pkg(rt, &pkg, &[], &[]), 2, "tool_failed", "capture-tool", "cannot inspect");
    }

    // Host CARGO_HOME admits non-compilation tables and rejects overrides.
    fs::remove_file(&cfg).unwrap();
    fs::write(ch.join("config.toml"), "[net]\nretry=1\n[term]\nquiet=true\n").unwrap();
    assert_rec(
        &ev.pkg(Route::Direct, &pkg, &[], &[]),
        2,
        "tool_failed",
        "capture-tool",
        "cannot inspect",
    );
    for bad in ["[build]\nrustflags=[]\n", "[env]\nK=\"V\"\n", "[profile.dev]\nopt-level=0\n"] {
        fs::write(ch.join("config.toml"), bad).unwrap();
        assert_rec(&ev.pkg(Route::Direct, &pkg, &[], &[]), 1, "unsupported", "cargo", "table [");
    }
    fs::remove_file(ch.join("config.toml")).unwrap();

    // Workspace-local disallowed tables, parser errors, and size/type limits.
    for (body, pat) in [
        ("[source.crates-io]\nreplace-with=\"v\"\n", "table [source]"),
        ("[registries.r]\nindex=\"u\"\n", "table [registries]"),
        ("[registry]\ndefault=\"r\"\n", "table [registry]"),
        ("[target.'cfg(all())']\nrustflags=[]\n", "table [target]"),
        ("[profile.dev]\nopt-level=0\n", "table [profile]"),
        ("[patch.crates-io]\na=\"b\"\n", "table [patch]"),
        ("[unstable]\nbuild-std=[\"core\"]\n", "table [unstable]"),
        ("[http]\ntimeout=10\n", "table [http]"),
        ("[install]\nroot=\"/tmp\"\n", "table [install]"),
        ("[resolver]\nincompatible-versions=\"allow\"\n", "table [resolver]"),
        ("\u{feff}[alias]\n", "byte-order mark"),
        ("[[alias]]\n", "array of tables"),
        ("[alias]\n[alias]\n", "duplicate table [alias]"),
        ("[alias]\nb=\"x\"\nb=\"y\"\n", "duplicate key alias.b"),
        ("[alias]\nb={ x=1 }\n", "inline table"),
        ("[alias]\nb=\"\"\"x\"\"\"\n", "multi-line string"),
        ("[alias]\nb='''x'''\n", "multi-line string"),
        ("[alias]\nb=\"x\n", "unterminated string"),
        ("[alias]\nb='x\n", "unterminated literal string"),
        ("[alias]\nb=\"\\q\"\n", "invalid string escape"),
        ("[alias]\nb=[[\"x\"]]\n", "nested array"),
        ("[alias]\nb=[\n\"x\"\n", "line 2: unterminated array"),
        ("[alias]\nb=[\n\"x\" \"y\"\n]\n", "line 3: malformed array"),
        ("[alias]\n\"b\"=\"x\"\n", "unsupported key"),
        ("[alias] extra\n", "unexpected trailing text"),
        ("[alias]\nb=0x10\n", "unsupported value"),
        ("[alias]\nb\n", "unrecognized line"),
        ("[alias]\n# \x07\n", "control character"),
    ] {
        fs::write(&cfg, body).unwrap();
        assert_rec(&ev.pkg(Route::Direct, &pkg, &[], &[]), 1, "unsupported", "cargo", pat);
    }
    fs::write(&cfg, "#".repeat(65537)).unwrap();
    assert_rec(&ev.pkg(Route::Direct, &pkg, &[], &[]), 1, "unsupported", "cargo", "65536");
    fs::remove_file(&cfg).unwrap();
    fs::create_dir(&cfg).unwrap();
    assert_rec(&ev.pkg(Route::Direct, &pkg, &[], &[]), 1, "unsupported", "cargo", "regular file");
}

#[cfg(unix)]
#[test]
fn prebuilt_cache_and_beside_default_cache_boundaries() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let (h, ch, ext) = (r.join("home"), r.join("ch"), r.join("ext"));
    let h_xdg = h.join(".xdg");
    fs::create_dir_all(&h_xdg).unwrap();
    fs::create_dir_all(&ext).unwrap();
    let req = ext.join("req.json");
    fs::write(&req, b"{").unwrap();
    let hev = Env { wd: &h, ch: &ch };

    // Beside-default cache admission in `h` when `XDG_CACHE_HOME = h/.xdg`.
    for (cache, xdg, code, st, ph, pat) in [
        (h_xdg.join("shared"), h_xdg.as_path(), 1, "unsupported", "request", "EOF while parsing"),
        (h.join("other"), h_xdg.as_path(), 2, "tool_failed", "olean-cache", "working directory"),
        (h.join("shared"), h.as_path(), 2, "tool_failed", "olean-cache", "working directory"),
    ] {
        let a = [s("--request"), req.as_os_str(), s("--olean-cache-dir"), cache.as_os_str()];
        let vars = [("HOME", h.as_os_str()), ("XDG_CACHE_HOME", xdg.as_os_str())];
        assert_rec(&hev.run(Route::Direct, &a, &vars), code, st, ph, pat);
    }

    // Cargo package overlap vs `cwd` beside-default exception.
    let sub_pkg = setup_pkg(&h, "sub/pkg", "");
    let cs = h_xdg.join("shared").to_string_lossy().into_owned();
    let xh = [("HOME", h.as_os_str()), ("XDG_CACHE_HOME", h_xdg.as_os_str())];
    let ok_sub = hev.pkg(Route::Direct, &sub_pkg, &["--olean-cache-dir", &cs], &xh);
    assert_rec(&ok_sub, 2, "tool_failed", "capture-tool", "cannot inspect");
    let root_pkg = setup_pkg(r, "home", "");
    let bad_root = hev.pkg(Route::Direct, &root_pkg, &["--olean-cache-dir", &cs], &xh);
    assert_rec(&bad_root, 2, "tool_failed", "olean-cache", "manifest directory");

    // --prebuilt-dir overlap with Cargo/rustc inputs and symlinked manifest.
    let wd = r.join("wd");
    fs::create_dir_all(&wd).unwrap();
    let wev = Env { wd: &wd, ch: &ch };
    let pb_pkg = setup_pkg(r, "pb_ext/pkg", "");
    let pb_root = r.join("pb_ext");
    fs::write(pb_root.join("manifest.json"), b"{}").unwrap();
    let pb_cargo =
        wev.pkg(Route::Direct, &pb_pkg, &["--prebuilt-dir", pb_root.to_str().unwrap()], &[]);
    assert_rec(&pb_cargo, 2, "tool_failed", "olean-cache", "manifest directory");

    let rs = r.join("pb_rustc/lib.rs");
    fs::create_dir_all(rs.parent().unwrap()).unwrap();
    fs::write(&rs, b"pub fn z() -> u64 { 0 }\n").unwrap();
    let pbr = r.join("pb_rustc");
    fs::write(pbr.join("manifest.json"), b"{}").unwrap();
    let sp = format!("Spec={}", pb_pkg.join("proof/Spec.lean").display());
    let pf = format!("Proof={}", pb_pkg.join("proof/Proof.lean").display());
    let ra = [
        s("rustc"),
        s("--crate-name"),
        s("ep"),
        s("--crate-type"),
        s("lib"),
        s("--spec-file"),
        s(&sp),
        s("--proof-file"),
        s(&pf),
        s("--prebuilt-dir"),
        pbr.as_os_str(),
        rs.as_os_str(),
    ];
    assert_rec(
        &wev.run(Route::Direct, &ra, &[]),
        2,
        "tool_failed",
        "olean-cache",
        "crate directory",
    );

    let sym_pb = r.join("sym_manifest_pb");
    fs::create_dir_all(&sym_pb).unwrap();
    symlink(pbr.join("manifest.json"), sym_pb.join("manifest.json")).unwrap();
    let sa = [s("--request"), req.as_os_str(), s("--prebuilt-dir"), sym_pb.as_os_str()];
    assert_rec(&wev.run(Route::Direct, &sa, &[]), 2, "tool_failed", "olean-cache", "regular file");
}

#[cfg(unix)]
#[test]
fn overwrite_protects_prebuilt_cache_symlink_dotdot_and_rustc_inputs() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let (wd, ch) = (r.join("wd"), r.join("ch"));
    fs::create_dir_all(&wd).unwrap();
    let ev = Env { wd: &wd, ch: &ch };
    let pkg = setup_pkg(r, "pkg", "");

    // Protects `--prebuilt-dir` directly and via `<symlink>/../pb`.
    let out = r.join("out");
    seed_art(&out);
    let (pb, other_sub, out_s) = (out.join("pb"), r.join("other/sub"), out.to_str().unwrap());
    fs::create_dir_all(&pb).unwrap();
    fs::write(pb.join("manifest.json"), b"{}").unwrap();
    fs::create_dir_all(&other_sub).unwrap();
    symlink(&other_sub, out.join("link")).unwrap();
    for pb_arg in [pb.clone(), out.join("link/../pb")] {
        let pbs = pb_arg.to_str().unwrap();
        let ex = ["--overwrite-artifacts", "--artifacts", out_s, "--prebuilt-dir", pbs];
        assert_rec(
            &ev.pkg(Route::Direct, &pkg, &ex, &[]),
            2,
            "tool_failed",
            "retention",
            "contains verification input",
        );
        assert!(pb.join("manifest.json").is_file() && out.join("result.json").is_file());
    }

    let cache = out.join("cache");
    fs::create_dir_all(&cache).unwrap();
    fs::write(cache.join("keep.olean"), b"keep").unwrap();
    let cs = cache.to_str().unwrap();
    let ex = ["--overwrite-artifacts", "--artifacts", out_s, "--olean-cache-dir", cs];
    assert_rec(
        &ev.pkg(Route::Direct, &pkg, &ex, &[]),
        2,
        "tool_failed",
        "retention",
        "contains verification input",
    );
    assert_eq!(fs::read(cache.join("keep.olean")).unwrap(), b"keep");

    let xdg_dir = out.join("xdg");
    let xdg_vars = [("XDG_CACHE_HOME", xdg_dir.as_os_str())];
    let xdg_res =
        ev.pkg(Route::Direct, &pkg, &["--overwrite-artifacts", "--artifacts", out_s], &xdg_vars);
    assert_rec(&xdg_res, 2, "tool_failed", "retention", "verification input");
    assert!(out.join("result.json").is_file());

    let (rs, closure) = (out.join("lib.rs"), out.join("closure.json"));
    fs::write(&rs, b"pub fn z() -> u64 { 0 }\n").unwrap();
    fs::write(&closure, b"{}").unwrap();
    let sp = format!("Spec={}", pkg.join("proof/Spec.lean").display());
    let pf = format!("Proof={}", pkg.join("proof/Proof.lean").display());
    let pkg_rs = pkg.join("src/lib.rs");
    for use_closure in [false, true] {
        let mut a = vec![
            s("rustc"),
            s("--crate-name"),
            s("ep"),
            s("--crate-type"),
            s("lib"),
            s("--spec-file"),
            s(&sp),
            s("--proof-file"),
            s(&pf),
        ];
        if use_closure {
            a.extend([s("--spec-closure"), closure.as_os_str()]);
        }
        a.extend([s("--overwrite-artifacts"), s("--artifacts"), out.as_os_str()]);
        a.push(if use_closure { pkg_rs.as_os_str() } else { rs.as_os_str() });
        assert_rec(
            &ev.run(Route::Direct, &a, &[]),
            2,
            "tool_failed",
            "retention",
            "contains verification input",
        );
    }
    assert!(rs.is_file() && closure.is_file());
}

#[test]
fn failure_hints_pin_cargo_capture_and_retention_messages() {
    let d = tempfile::tempdir().unwrap();
    let r = d.path();
    let (wd, ch) = (r.join("wd"), r.join("ch"));
    fs::create_dir_all(&wd).unwrap();
    let ev = Env { wd: &wd, ch: &ch };

    let ws = r.join("ws");
    let _m = setup_pkg(r, "ws/m", "");
    fs::write(ws.join("Cargo.toml"), "[workspace]\nmembers=[\"m\"]\n").unwrap();
    let (ws_p, ws_pf) = (ws.join("Cargo.toml"), ws.join("m/proof"));
    let wsa = [s("--manifest-path"), ws_p.as_os_str(), s("--proof-dir"), ws_pf.as_os_str()];
    let ws_out = ev.run(Route::Direct, &wsa, &[]);
    assert_rec(&ws_out, 1, "unsupported", "cargo", "virtual workspace");
    assert!(hint(&ws_out).contains("concrete workspace member"));

    let pkg = setup_pkg(r, "pkg", "[features]\ndefault=[]\n");
    let f_out = ev.pkg(Route::Direct, &pkg, &["--features", "unknown_feat"], &[]);
    assert_rec(&f_out, 1, "unsupported", "cargo", "does not have feature");
    assert!(hint(&f_out).contains("Check `[features]`"));

    fs::create_dir_all(pkg.join(".cargo")).unwrap();
    fs::write(pkg.join(".cargo/config.toml"), "[build]\nrustflags=[]\n").unwrap();
    let cfg_out = ev.pkg(Route::Direct, &pkg, &[], &[]);
    assert_rec(&cfg_out, 1, "unsupported", "cargo", "explicit configured compilation");
    assert!(hint(&cfg_out).contains("[alias]") && hint(&cfg_out).contains("--request"));
    fs::remove_dir_all(pkg.join(".cargo")).unwrap();

    let cap_out = ev.pkg(Route::Cargo, &pkg, &[], &[]);
    assert_rec(&cap_out, 2, "tool_failed", "capture-tool", "cannot inspect");
    let chint = hint(&cap_out);
    assert!(
        chint.contains("same Anneal toolchain: capture schema ")
            && chint.contains("built from `rust-lang/rust` commit `")
    );
    #[cfg(feature = "setup")]
    assert!(chint.contains("cargo anneal setup --local-archive"), "{chint}");
    #[cfg(not(feature = "setup"))]
    assert!(chint.contains("rebuild with the default `setup` feature"), "{chint}");

    let out = r.join("existing_out");
    seed_art(&out);
    let ret_out = ev.pkg(Route::Direct, &pkg, &["--artifacts", out.to_str().unwrap()], &[]);
    assert_rec(&ret_out, 2, "tool_failed", "retention", "already exists");
    assert!(
        hint(&ret_out).contains("--artifacts <dir>")
            && hint(&ret_out).contains("--overwrite-artifacts")
    );
}
