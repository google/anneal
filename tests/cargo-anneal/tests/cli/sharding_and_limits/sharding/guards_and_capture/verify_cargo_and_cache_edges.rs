// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use serde_json::{Value, json};

use super::*;

fn s(p: &Path) -> &str {
    p.to_str().unwrap()
}

struct Cx<'a>(&'a Path, [String; 6]);

impl<'a> Cx<'a> {
    fn new(d: &'a Path, tools_dir: &Path) -> Self {
        let p = |n| tools_dir.join(n).display().to_string();
        Self(d, ["--capture".into(), p("c"), "--sysroot".into(), p("s"), "--lean".into(), p("l")])
    }

    fn chk(&self, cwd: &Path, ex: &[&str], c: i32, st: &str, ph: &str, pat: &str) {
        let mut cmd = command(Route::Direct, cwd);
        let out = cmd.args(["verify", "--format=json"]).args(&self.1).args(ex).output().unwrap();
        let r: Value = serde_json::from_slice(&out.stdout)
            .unwrap_or_else(|e| panic!("bad JSON ({e}): {:?} {:?}", out.stdout, out.stderr));
        assert_eq!(
            (out.status.code().unwrap(), r["status"].as_str(), r["phase"].as_str()),
            (c, Some(st), Some(ph)),
            "{r}"
        );
        assert!(r["detail"].as_str().unwrap().contains(pat), "{r}");
    }

    fn pkg(&self, pkg: &Path, ex: &[&str], c: i32, st: &str, ph: &str, pat: &str) {
        let (m, p) = (pkg.join("Cargo.toml"), pkg.join("proof"));
        let base = ["--manifest-path", s(&m), "--proof-dir", s(&p)];
        self.chk(self.0, &[&base[..], ex].concat(), c, st, ph, pat);
    }

    fn ro(&self, ro: &str, ex: &[&str], pat: &str) {
        let base = ["--receipt-out", ro, "--request=r.json"];
        self.chk(self.0, &[&base[..], ex].concat(), 2, "tool_failed", "receipt-out", pat);
    }
}

fn write_pkg(dir: &Path, body: &str) {
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::create_dir_all(dir.join("proof")).unwrap();
    fs::write(dir.join("src/lib.rs"), b"pub fn id() {}\n").unwrap();
    let hdr = "[package]\nname=\"p\"\nversion=\"0.1.0\"\nedition=\"2024\"\n";
    fs::write(dir.join("Cargo.toml"), format!("{hdr}{body}")).unwrap();
}

#[test]
fn cargo_dependency_rename_weak_features_and_target_root_escape_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let cx = Cx::new(d, d);

    let dep = d.join("dep");
    fs::create_dir_all(dep.join("src")).unwrap();
    let dt =
        "[package]\nname=\"actual\"\nversion=\"0.1.0\"\nedition=\"2024\"\n[features]\nstd=[]\n";
    fs::write(dep.join("Cargo.toml"), dt).unwrap();
    fs::write(dep.join("src/lib.rs"), b"").unwrap();

    // Renamed optional dep, weak `?/`, optional build-dep, and default feat.
    let pkg = d.join("pkg");
    write_pkg(
        &pkg,
        "[dependencies]\naliased={package=\"actual\",path=\"../dep\",optional=true}\n\
         [build-dependencies]\nbdep={package=\"actual\",path=\"../dep\",optional=true}\n\
         [dev-dependencies]\ndev={package=\"actual\",path=\"../dep\"}\n\
         [features]\ndefault=[\"dep:aliased\"]\nf1=[]\nf2=[]\n\
         weak_ok=[\"aliased?/std\"]\nsub=[\"aliased/std\"]\nuse_b=[\"dep:bdep\"]\n",
    );

    cx.pkg(&pkg, &[], 1, "unsupported", "cargo", "activates dependency `aliased`");
    for ok in
        [&["--no-default-features"][..], &["--no-default-features", "--features", "f1, f2 weak_ok"]]
    {
        cx.pkg(&pkg, ok, 2, "tool_failed", "capture-tool", "");
    }
    for (feat, want) in [
        ("sub", "activates dependency `aliased`"),
        ("use_b", "activates dependency `bdep`"),
        ("nope", "package `p` does not have feature `nope`"),
    ] {
        let args = ["--no-default-features", "--features", feat];
        cx.pkg(&pkg, &args, 1, "unsupported", "cargo", want);
    }
    cx.pkg(
        &pkg,
        &["--no-default-features", "--all-features"],
        1,
        "unsupported",
        "cargo",
        "activates dependency",
    );

    // `lib + bin` multi-target and `../outside.rs` undeclared `crate_root`.
    let dual = d.join("dual");
    write_pkg(&dual, "[lib]\npath=\"src/lib.rs\"\n[[bin]]\nname=\"b\"\npath=\"src/main.rs\"\n");
    fs::write(dual.join("src/main.rs"), b"fn main() {}\n").unwrap();
    cx.pkg(&dual, &[], 1, "unsupported", "cargo", "single library or binary target");

    let esc = d.join("esc");
    fs::write(d.join("outside.rs"), b"pub fn x() {}\n").unwrap();
    write_pkg(&esc, "[lib]\npath=\"../outside.rs\"\n");
    cx.pkg(&esc, &[], 1, "unsupported", "inputs", "crate_root is not a declared source");
}

#[test]
fn receipt_out_aliasing_protected_dirs_and_pre_stage_leaf_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let cx = Cx::new(d, d);
    let art = d.join("art");
    fs::create_dir_all(&art).unwrap();
    let reg_parent = d.join("reg_file");
    fs::write(&reg_parent, b"not a dir").unwrap();

    for ro in ["sub/", "sub/.", "sub/.."] {
        cx.ro(ro, &[], "invalid receipt destination path");
    }
    cx.ro("missing/r.json", &[], "cannot canonicalize receipt parent directory");
    cx.ro(s(&reg_parent.join("r.json")), &[], "receipt parent path is not a directory");
    let art_msg = "must not alias or reside inside --artifacts";
    cx.ro(s(&art.join("sub.json")), &["--artifacts", s(&art)], art_msg);
    cx.ro(s(&d.join("outer")), &["--artifacts", s(&d.join("outer/sub"))], art_msg);

    #[cfg(unix)]
    {
        let dang = d.join("dangling.json");
        std::os::unix::fs::symlink(d.join("missing-target.json"), &dang).unwrap();
        cx.ro(s(&dang), &[], "must not be a symlink");
    }

    // Protected `--sysroot` and `--olean-cache-dir` containment.
    let (sys_dir, cache_dir) = (d.join("sys_dir"), tempfile::tempdir().unwrap());
    fs::create_dir(&sys_dir).unwrap();
    let prot = "toolchain or .olean cache directory";
    cx.ro(s(&cache_dir.path().join("r.json")), &["--olean-cache-dir", s(cache_dir.path())], prot);
    let mut cmd = command(Route::Direct, d);
    let sys_ro = sys_dir.join("r.json");
    cmd.args(["verify", "--format=json", "--receipt-out", s(&sys_ro), "--request=r.json"]).args([
        "--sysroot",
        s(&sys_dir),
        "--capture=c",
        "--lean=l",
    ]);
    let r: Value = serde_json::from_slice(&cmd.output().unwrap().stdout).unwrap();
    assert_eq!(r["phase"], "receipt-out", "{r}");
    assert!(r["detail"].as_str().unwrap().contains(prot), "{r}");

    // Cwd `Cargo.toml`, missing `--proof-dir`, `--verify-shard-plan`, closure.
    let cwd_pkg = d.join("cwd_pkg");
    write_pkg(&cwd_pkg, "");
    let alias = "aliases verification input";
    let cwd_a = ["--manifest-path=Cargo.toml", "--receipt-out=Cargo.toml", "--proof-dir=proof"];
    cx.chk(&cwd_pkg, &cwd_a, 2, "tool_failed", "receipt-out", "must not target a Rust/Lean source");
    let cwd_mp = cwd_pkg.join("Cargo.toml");
    let m_a = ["--manifest-path", s(&cwd_mp), "--proof-dir=no_pd", "--receipt-out=no_pd"];
    cx.chk(d, &m_a, 2, "tool_failed", "receipt-out", alias);

    let sp = d.join("plan.json");
    fs::write(&sp, b"{}").unwrap();
    cx.ro(s(&sp), &["--verify-shard-plan", s(&sp)], alias);

    let req_dir = d.join("req_dir");
    fs::create_dir_all(req_dir.join("prf")).unwrap();
    let (req_p, closure_p) = (req_dir.join("req.json"), req_dir.join("prf/closure.json"));
    fs::write(&closure_p, b"{}").unwrap();
    let comp =
        json!({"source_root":".","crate_root":"lib.rs","crate_name":"c","source_files":["lib.rs"]});
    let prf = json!({"source_root":"prf","sources":[],"spec_closure":"closure.json"});
    let rq = json!({"schema_version":1,"compilation":comp,"scope":{"kind":"crate"},"proof":prf});
    fs::write(&req_p, rq.to_string()).unwrap();
    let rq_a = ["--request", s(&req_p), "--receipt-out", s(&closure_p)];
    cx.chk(d, &rq_a, 2, "tool_failed", "receipt-out", alias);

    fs::write(d.join("Spec.lean"), b"-- s\n").unwrap();
    fs::write(d.join("Proof.lean"), b"-- p\n").unwrap();
    fs::write(d.join("lib.rs"), b"pub fn f() {}\n").unwrap();
    let sc_cli = d.join("cli_sc.json");
    fs::write(&sc_cli, b"{}").unwrap();
    let sc_a = [
        "--receipt-out",
        s(&sc_cli),
        "rustc",
        "lib.rs",
        "--crate-name=c",
        "--spec-file=Spec=Spec.lean",
        "--proof-file=Proof=Proof.lean",
        "--spec-closure",
        s(&sc_cli),
    ];
    cx.chk(d, &sc_a, 2, "tool_failed", "receipt-out", alias);
}

#[test]
fn olean_cache_dir_and_prebuilt_dir_validation_cli_edges() {
    let dir = tempfile::tempdir().unwrap();
    let (d, ext, ext2) = (dir.path(), tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
    let e = ext.path();
    let cx = Cx::new(d, e);

    // Non-regular `manifest.json` & `--prebuilt-dir` wrapping `--proof-dir`.
    let (pb_bad, oc, reg) = (e.join("pb_dir_manifest"), "olean-cache", "is not a regular file");
    fs::create_dir_all(pb_bad.join("manifest.json")).unwrap();
    let pb_a = ["--prebuilt-dir", s(&pb_bad), "--request=r.json"];
    cx.chk(d, &pb_a, 2, "tool_failed", oc, reg);

    #[cfg(unix)]
    {
        let (pb_sym, real_m) = (e.join("pb_sym_manifest"), e.join("real_m.json"));
        fs::create_dir(&pb_sym).unwrap();
        fs::write(&real_m, b"{}").unwrap();
        std::os::unix::fs::symlink(&real_m, pb_sym.join("manifest.json")).unwrap();
        cx.chk(d, &["--prebuilt-dir", s(&pb_sym), "--request=r.json"], 2, "tool_failed", oc, reg);
    }

    let pb_wrap = e.join("pb_wrap");
    let inner_prf = pb_wrap.join("inner_proof");
    fs::create_dir_all(&inner_prf).unwrap();
    fs::write(pb_wrap.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
    let wrap_a =
        ["--prebuilt-dir", s(&pb_wrap), "--manifest-path=Cargo.toml", "--proof-dir", s(&inner_prf)];
    cx.chk(d, &wrap_a, 2, "tool_failed", "olean-cache", "--proof-dir");

    // `rustc`-mode common Rust source dir refused as `--olean-cache-dir`.
    let common = e.join("common");
    fs::create_dir_all(common.join("a")).unwrap();
    fs::create_dir_all(common.join("b")).unwrap();
    fs::write(common.join("a/lib.rs"), b"pub fn x() {}\n").unwrap();
    fs::write(common.join("b/sub.rs"), b"pub fn y() {}\n").unwrap();
    fs::write(e.join("Spec.lean"), b"-- s\n").unwrap();
    fs::write(e.join("Proof.lean"), b"-- p\n").unwrap();
    let sp_a = format!("Spec={}", e.join("Spec.lean").display());
    let pr_a = format!("Proof={}", e.join("Proof.lean").display());
    let (ca, al, bs) = (common.join("cache"), common.join("a/lib.rs"), common.join("b/sub.rs"));
    let comm_a = [
        "--olean-cache-dir",
        s(&ca),
        "rustc",
        s(&al),
        "--crate-name=demo",
        "--source-file",
        s(&bs),
        "--spec-file",
        &sp_a,
        "--proof-file",
        &pr_a,
    ];
    cx.chk(d, &comm_a, 2, "tool_failed", "olean-cache", "Rust source common directory");

    // `ANNEAL_OLEAN_CACHE_DIR` precedence, `--no-cache`, user cache bases.
    let ext_req = e.join("r.json");
    let run_env = |env_k: Option<&Path>, home: Option<&Path>, extra: &[&str]| -> Value {
        let mut cmd = command(Route::Direct, d);
        if let Some(p) = env_k {
            cmd.env("ANNEAL_OLEAN_CACHE_DIR", p);
        }
        if let Some(h) = home {
            cmd.env("HOME", h).env_remove("XDG_CACHE_HOME").env_remove("ANNEAL_OLEAN_CACHE_DIR");
        }
        let a = ["verify", "--format=json", "--request", s(&ext_req)];
        serde_json::from_slice(&cmd.args(a).args(&cx.1).args(extra).output().unwrap().stdout)
            .unwrap()
    };
    let (in_cwd, ok_c) = (d.join("in_cwd_cache"), ext2.path().join("ok_c"));
    assert_eq!(run_env(Some(&in_cwd), None, &[])["phase"], "olean-cache");
    assert_eq!(run_env(Some(&in_cwd), None, &["--olean-cache-dir", s(&ok_c)])["phase"], "request");
    assert_eq!(run_env(Some(&in_cwd), None, &["--no-cache"])["phase"], "request");

    let uhome = d.join("uhome");
    let cache_rel =
        if cfg!(target_os = "macos") { "Library/Caches/custom" } else { ".cache/custom" };
    let (ucache, other) = (uhome.join(cache_rel), d.join("other"));
    assert_eq!(run_env(None, Some(&uhome), &["--olean-cache-dir", s(&ucache)])["phase"], "request");
    assert_eq!(
        run_env(None, Some(&uhome), &["--olean-cache-dir", s(&other)])["phase"],
        "olean-cache"
    );
}

#[test]
fn request_validation_shard_plan_and_sibling_hermeticity_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let cx = Cx::new(d, d);
    fs::write(d.join("lib.rs"), b"pub fn id() {}\n").unwrap();
    let req = d.join("req.json");

    let mk = |ver: u32, srcs: &[&str], stdlib: bool, spec: &str, thm: &str, sm: &str, tm: &str| {
        let mut comp =
            json!({"source_root":".","crate_root":"lib.rs","crate_name":"c","source_files":srcs});
        if stdlib {
            comp["stdlib_crate"] = json!("core");
        }
        let mut prf = json!({"source_root":".","sources":[],"specification":spec,"theorem":thm});
        if !sm.is_empty() {
            prf["specification_module"] = json!(sm);
        }
        if !tm.is_empty() {
            prf["theorem_module"] = json!(tm);
        }
        let sc = json!(if stdlib {
            json!({"kind":"selected_unit","roots":["id"]})
        } else {
            json!({"kind":"crate"})
        });
        json!({"schema_version":ver,"compilation":comp,"scope":sc,"proof":prf}).to_string()
    };
    let (u, t) = ("unsupported", "tool_failed");
    let em = "unsupported or empty compilation request";
    let id_m = "invalid Lean declaration identifier";
    let sm = "--allow-unstable-feature cannot be used with a stdlib_crate request";
    let al = ["--allow-unstable-feature=doc_cfg"];
    for (body, ex, code, st, pat) in [
        (mk(2, &["lib.rs"], false, "Spec.s", "Proof.t", "", ""), &[][..], 1, u, em),
        (mk(1, &[], false, "Spec.s", "Proof.t", "", ""), &[], 1, u, em),
        (mk(1, &["lib.rs"], true, "Spec.s", "Proof.t", "", ""), &al, 2, t, sm),
        (mk(1, &["lib.rs"], false, "Bad..Ident", "Proof.t", "", ""), &[], 1, u, id_m),
        (mk(1, &["lib.rs"], false, "Spec.s", "Bad..Thm", "", ""), &[], 1, u, id_m),
        (
            mk(1, &["lib.rs"], false, "Spec.s", "Proof.t", "7Bad", ""),
            &[],
            1,
            u,
            "specification module",
        ),
        (mk(1, &["lib.rs"], false, "Spec.s", "Proof.t", "", "7Bad"), &[], 1, u, "theorem module"),
    ] {
        fs::write(&req, body).unwrap();
        cx.chk(d, &[&["--request", s(&req)][..], ex].concat(), code, st, "request", pat);
    }

    fs::write(&req, mk(1, &["lib.rs"], false, "Spec.s", "Proof.t", "", "")).unwrap();
    let sp = d.join("sp.json");
    let bad_ver = json!({
        "schema_version": 99, "sharded": false, "scope": "crate",
        "shard_min_bodies": 1, "shard_max_bodies": 1, "shard_max_ast_nodes": 1,
        "total_bodies": 0, "total_shards": 0, "id_tree_sha256": null, "shards": []
    })
    .to_string();
    for (bytes, pat) in [("{", "invalid shard plan"), (bad_ver.as_str(), "schema_version 99")] {
        fs::write(&sp, bytes).unwrap();
        let a = ["--request", s(&req), "--verify-shard-plan", s(&sp)];
        cx.chk(d, &a, 1, "unsupported", "shard-plan", pat);
    }

    #[cfg(unix)]
    {
        let (ext, bin_dir, pkg) = (tempfile::tempdir().unwrap(), d.join("bin"), d.join("h_pkg"));
        fs::create_dir(&bin_dir).unwrap();
        let real_bin = Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
        let (cli_s, cap_s) = (bin_dir.join("cargo-anneal"), bin_dir.join("anneal-rustc-capture"));
        let cp_sh = "ln \"$1\" \"$2\" 2>/dev/null || cp \"$1\" \"$2\"; \
                     printf '#!/bin/sh\\nexit 99\\n' > \"$3\" && chmod 0755 \"$3\"";
        let st = std::process::Command::new("/bin/sh")
            .args(["-ceu", cp_sh, "sh"])
            .args([real_bin, &cli_s, &cap_s])
            .status()
            .unwrap();
        assert!(st.success());
        write_pkg(&pkg, "");
        let pb = ext.path().join("pb");
        fs::create_dir(&pb).unwrap();
        fs::write(pb.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
        let (mp, pd) = (pkg.join("Cargo.toml"), pkg.join("proof"));
        let mut cmd = std::process::Command::new(&cli_s);
        cmd.current_dir(d).env("CARGO_HOME", d.join("ch"));
        cmd.args(["verify", "--format=json", "--no-rebuild-bundled", "--prebuilt-dir", s(&pb)]);
        let a = ["--manifest-path", s(&mp), "--proof-dir", s(&pd)];
        let out = cmd.args(&cx.1).args(a).output().unwrap();
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        let got = (out.status.code(), r["phase"].as_str());
        assert_eq!(got, (Some(2), Some("capture-tool")), "{r}");
        let det = r["detail"].as_str().unwrap();
        assert!(!det.contains("99") && det.contains("cannot inspect"), "{r}");
    }
}
