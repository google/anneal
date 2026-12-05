// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Extra CLI, request, scope-binding, shard-plan, and census tests.

use serde_json::{Value, json};

use super::*;

const DBG: &str = "core::fmt::Debug";
const DISP: &str = "core::fmt::Display";
const ERR_T: &str = "core::error::Error";

#[derive(Clone, Copy)]
enum CliMode {
    Cargo,
    RustcPre,
    RustcPost,
    Raw,
}

fn cli_args<'a>(mode: CliMode, extra: &[&'a str]) -> Vec<&'a str> {
    let r_head = ["rustc", "lib.rs", "--crate-name", "demo"];
    let r_tail = ["--spec-file", "Spec=Spec.lean", "--proof-file", "Proof=Proof.lean"];
    let c_head = ["verify", "--manifest-path", "Cargo.toml", "--proof-dir", "p"];
    match mode {
        CliMode::Cargo => [&c_head[..], extra].concat(),
        CliMode::RustcPre => [&["verify"][..], extra, &r_head[..], &r_tail[..]].concat(),
        CliMode::RustcPost => [&["verify"][..], &r_head[..], extra, &r_tail[..]].concat(),
        CliMode::Raw => extra.to_vec(),
    }
}

#[derive(Clone, Copy)]
enum TestScope {
    Empty,
    Dbg,
    Disp,
    Unit,
}

impl TestScope {
    fn json(self) -> Value {
        match self {
            Self::Empty => json!({"kind": "crate"}),
            Self::Dbg => json!({"kind": "crate", "excluded_traits": [DBG]}),
            Self::Disp => json!({"kind": "crate", "excluded_traits": [DISP]}),
            Self::Unit => json!({"kind": "selected_unit", "roots": ["zero"]}),
        }
    }
}

#[cfg(unix)]
#[derive(Clone, Copy)]
enum FwdMode {
    Cargo,
    Rustc,
    ShardPlan,
}

#[cfg(unix)]
#[derive(Clone, Copy)]
enum TestCensus {
    Empty,
    NonArray,
    NonObj,
    BadExType,
    DispEx,
    DbgEx(Option<bool>),
    ValidPair,
}

#[cfg(unix)]
impl TestCensus {
    fn json(self) -> Value {
        let row = |ex: Value, sel: Option<bool>| {
            let mut obj = json!({
                "def_id": 1, "path": "demo::item", "kind": "fn",
                "has_body": true, "required": true, "excluded_by": ex,
            });
            if let Some(s) = sel {
                obj["selected"] = json!(s);
            }
            obj
        };
        match self {
            Self::Empty => json!([]),
            Self::NonArray => json!({}),
            Self::NonObj => json!([42]),
            Self::BadExType => json!([row(json!(123), Some(false))]),
            Self::DispEx => json!([row(json!(DISP), Some(false))]),
            Self::DbgEx(sel) => json!([row(json!(DBG), sel)]),
            Self::ValidPair => json!([row(Value::Null, Some(true)), row(json!(DBG), Some(false))]),
        }
    }
}

#[cfg(unix)]
struct CaptureRow(&'static str, TestScope, TestScope, TestCensus, &'static str, &'static str);

fn crate_scope(traits: &[&str]) -> Value {
    if traits.is_empty() {
        json!({"kind": "crate"})
    } else {
        json!({"kind": "crate", "excluded_traits": traits})
    }
}

fn write_req(dir: &Path, name: &str, scope: &Value) -> std::path::PathBuf {
    let path = dir.join(name);
    let req = json!({
        "schema_version": 1, "scope": scope,
        "compilation": {
            "source_root": "pkg/src", "crate_root": "lib.rs", "crate_name": "demo",
            "crate_type": "lib", "panic": "unwind", "overflow_checks": false,
            "edition": "2024", "target": "x86_64-unknown-linux-gnu", "cfg": [],
            "source_files": ["lib.rs"],
        },
        "proof": {"source_root": "pkg/proof", "sources": [
            {"module": "Spec", "path": "Spec.lean", "role": "specification"},
            {"module": "Proof", "path": "Proof.lean", "role": "proof"},
        ]},
    });
    std::fs::write(&path, req.to_string()).unwrap();
    path
}

fn verify_cmd(dir: &Path, t: [&str; 3]) -> std::process::Command {
    let mut cmd = command(Route::Direct, dir);
    cmd.args(["verify", "--format", "json", "--capture", t[0], "--sysroot", t[1], "--lean", t[2]]);
    cmd
}

fn assert_req_err(dir: &Path, t: [&str; 3], req: &Path, exp: (&str, i32, &str, &str, &str)) {
    let out = verify_cmd(dir, t).arg("--request").arg(req).output().unwrap();
    assert_eq!(out.status.code(), Some(exp.1), "{}: {out:?}", exp.0);
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!((&r["status"], &r["phase"]), (&json!(exp.2), &json!(exp.3)), "{}: {r}", exp.0);
    assert!(r["detail"].as_str().unwrap_or("").contains(exp.4), "{}: {r}", exp.0);
}

#[cfg(unix)]
struct FakeToolchain(std::path::PathBuf);

#[cfg(unix)]
impl FakeToolchain {
    fn setup(root: &Path) -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};

        for rel in ["pkg/src", "pkg/proof", "sysroot"] {
            fs::create_dir_all(root.join(rel)).unwrap();
        }
        let w = |rel: &str, data: &str| fs::write(root.join(rel), data).unwrap();
        let toml = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
        w("pkg/Cargo.toml", toml);
        w("pkg/src/lib.rs", "pub fn zero() -> u64 { 0 }\n");
        w("pkg/proof/Spec.lean", "prelude\n");
        w("pkg/proof/Proof.lean", "prelude\n");
        w("scope.json", r#"{"kind":"crate"}"#);
        w("census.json", "[]");
        w("fake-lean", "#!/bin/sh\nexit 1\n");
        fs::set_permissions(root.join("fake-lean"), fs::Permissions::from_mode(0o755)).unwrap();

        let cfg = json!({
            "crate_root": "lib.rs", "crate_name": "demo", "crate_type": "lib", "panic": "unwind",
            "overflow_checks": false, "target": "x86_64-unknown-linux-gnu", "edition": "2024",
            "cfg": [], "env": {},
        });
        let script = format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$@\" > {log:?}\nout_dir=''\n\
             while [ \"$#\" -gt 0 ]; do\n  \
             if [ \"$1\" = '--out-dir' ]; then shift; out_dir=\"$1\"; fi\n  shift\ndone\n\
             mkdir -p \"$out_dir\"\nscope_json=$(cat {scope:?})\n\
             census_json=$(cat {census:?})\ncat > \"$out_dir/capture.json\" <<JSON\n\
             {{\"schema_version\":5,\
             \"compiler\":{{\"commit\":\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\
             \"configuration\":{cfg},\"source_files\":[],\"census\":$census_json,\
             \"selected\":[],\"program\":{{\"scope\":$scope_json,\"bodies\":[]}}}}\nJSON\n\
             printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
             printf '{{\"status\":\"captured\"}}\\n'\n",
            log = root.join("args.txt"),
            scope = root.join("scope.json"),
            census = root.join("census.json"),
        );
        let cap = root.join("fake-capture");
        fs::write(&cap, script).unwrap();
        fs::set_permissions(&cap, fs::Permissions::from_mode(0o755)).unwrap();
        Self(root.to_path_buf())
    }

    fn tools(&self) -> [String; 3] {
        let s = |rel| self.0.join(rel).to_str().unwrap().to_owned();
        [s("fake-capture"), s("sysroot"), s("fake-lean")]
    }

    fn write_scope_and_census(&self, scope: &Value, census: &Value) {
        std::fs::write(self.0.join("scope.json"), scope.to_string()).unwrap();
        std::fs::write(self.0.join("census.json"), census.to_string()).unwrap();
    }

    fn check_forwarded(&self, mode: FwdMode, traits: &[&str], expected: &[&str]) {
        let _ = std::fs::remove_file(self.0.join("args.txt"));
        self.write_scope_and_census(&crate_scope(expected), &json!([]));
        let t = self.tools();
        let (mut cmd, want) = match mode {
            FwdMode::ShardPlan => {
                let req = write_req(&self.0, "shard_req.json", &crate_scope(traits));
                let mut c = command(Route::Direct, &self.0);
                c.args(["shard-plan", "--capture", &t[0], "--sysroot", &t[1], "--request"]);
                c.arg(&req);
                (c, 0)
            }
            FwdMode::Cargo | FwdMode::Rustc => {
                let mut c = verify_cmd(&self.0, [&t[0], &t[1], &t[2]]);
                if matches!(mode, FwdMode::Rustc) {
                    c.args(["rustc", "pkg/src/lib.rs", "--crate-name", "demo"]);
                    c.args(["--spec-file", "Spec=pkg/proof/Spec.lean"]);
                    c.args(["--proof-file", "Proof=pkg/proof/Proof.lean"]);
                } else {
                    c.args(["--manifest-path", "pkg/Cargo.toml", "--proof-dir", "pkg/proof"]);
                }
                traits.iter().for_each(|tr| {
                    c.args(["--exclude-trait", tr]);
                });
                (c, 2)
            }
        };
        assert_eq!(cmd.output().unwrap().status.code(), Some(want));
        let logged = std::fs::read_to_string(self.0.join("args.txt")).unwrap();
        let lines: Vec<&str> = logged.lines().collect();
        let got: Vec<_> =
            lines.windows(2).filter_map(|p| (p[0] == "--exclude-trait").then_some(p[1])).collect();
        assert_eq!(got, expected);
    }
}

#[test]
fn exclude_trait_cli_conflicts_dedup_error_trait_and_color_envs() {
    use CliMode as M;
    const INST: &str = r#"{"path":"f","args":["usize"]}"#;
    const ALLOW: &[&str] = &["error:", "--exclude-trait allowlist"];
    const CONF: &[&str] = &["error:", "cannot be used with"];
    const R_PAR: &[&str] = &["error:", "parent --exclude-trait", "`rustc` subcommand"];
    const MAN_N: &[&str] = &["error:", "--manifest-path"];
    let shard = ["shard-plan", "--manifest-path", "Cargo.toml", "--exclude-trait", DBG];
    let project = tempfile::tempdir().unwrap();
    let cases = [
        ("empty trait", M::Cargo, &["--exclude-trait", ""][..], ALLOW),
        ("trailing space", M::Cargo, &["--exclude-trait", "core::fmt::Debug "], ALLOW),
        ("verify inst", M::Cargo, &["--instantiate", INST, "--exclude-trait", DBG], CONF),
        ("parent on rustc", M::RustcPre, &["--exclude-trait", DBG], R_PAR),
        ("rustc inst", M::RustcPost, &["--instantiate", INST, "--exclude-trait", DBG], CONF),
        ("missing manifest", M::Raw, &["verify", "--exclude-trait", DBG], MAN_N),
        ("shard rejects", M::Raw, &shard, &["error:", "--exclude-trait"]),
    ];

    for env in [("CARGO_TERM_COLOR", "always"), ("CLICOLOR_FORCE", "1"), ("NO_COLOR", "1")] {
        for (label, mode, extra, needles) in &cases {
            let out = command(Route::Direct, project.path())
                .env(env.0, env.1)
                .args(cli_args(*mode, extra))
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(2), "{label} ({env:?})");
            assert!(out.stdout.is_empty(), "{label} ({env:?}): {out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            for needle in *needles {
                assert!(stderr.contains(needle), "{label} missing `{needle}`:\n{stderr}");
            }
        }
    }

    #[cfg(unix)]
    {
        let tc = FakeToolchain::setup(project.path());
        tc.check_forwarded(FwdMode::Cargo, &[DISP, ERR_T, DBG, DISP], &[ERR_T, DBG, DISP]);
        tc.check_forwarded(FwdMode::Rustc, &[DISP, ERR_T, DISP], &[ERR_T, DISP]);
        tc.check_forwarded(FwdMode::ShardPlan, &[DISP, ERR_T, DISP], &[ERR_T, DISP]);
    }
}

#[test]
fn exclude_trait_request_scope_binding_and_census_validation() {
    let project = tempfile::tempdir().unwrap();
    let base_dir = project.path();
    #[cfg(unix)]
    let tc = FakeToolchain::setup(base_dir);
    #[cfg(unix)]
    let ts = tc.tools();
    #[cfg(unix)]
    let tools = [&*ts[0], &*ts[1], &*ts[2]];
    #[cfg(not(unix))]
    let tools = ["cap", "sys", "lean"];

    let mut unit_ex = TestScope::Unit.json();
    unit_ex["excluded_traits"] = json!([DBG]);
    let bad = [
        ("non-allowlisted Drop", crate_scope(&["core::ops::Drop"]), "unknown variant"),
        ("empty trait in req", crate_scope(&[""]), "unknown variant"),
        ("selected_unit ex", unit_ex, "unknown field"),
    ];
    for (idx, (label, scope, needle)) in bad.iter().enumerate() {
        let req = write_req(base_dir, &format!("bad_req_{idx}.json"), scope);
        assert_req_err(base_dir, tools, &req, (label, 1, "unsupported", "request", needle));
    }

    #[cfg(unix)]
    {
        use TestCensus as C;
        use TestScope as S;
        const MIS: &str = "capture differs from the requested compilation or scope";
        const SEL_ERR: &str = "capture marked an excluded census item as selected";
        const META: &str = "malformed capture census metadata";
        const ENTRY: &str = "malformed capture census entry";
        const EX_T: &str = "malformed capture census excluded_by field";
        const N_DISP: &str = "unrequested trait `core::fmt::Display`";
        const N_DBG: &str = "unrequested trait `core::fmt::Debug`";
        const SHA_N: &str = "Lean binary SHA-256";
        let cases = [
            CaptureRow("omits requested", S::Dbg, S::Empty, C::Empty, "capture", MIS),
            CaptureRow("invents unrequested", S::Empty, S::Dbg, C::Empty, "capture", MIS),
            CaptureRow("swaps trait", S::Dbg, S::Disp, C::Empty, "capture", MIS),
            CaptureRow("non-array census", S::Empty, S::Empty, C::NonArray, "capture", META),
            CaptureRow("non-object entry", S::Empty, S::Empty, C::NonObj, "capture", ENTRY),
            CaptureRow("bad excluded_by", S::Dbg, S::Dbg, C::BadExType, "capture", EX_T),
            CaptureRow("unrequested crate", S::Dbg, S::Dbg, C::DispEx, "capture", N_DISP),
            CaptureRow("excluded unit", S::Unit, S::Unit, C::DbgEx(Some(false)), "capture", N_DBG),
            CaptureRow("selected=true", S::Dbg, S::Dbg, C::DbgEx(Some(true)), "capture", SEL_ERR),
            CaptureRow("missing selected", S::Dbg, S::Dbg, C::DbgEx(None), "capture", SEL_ERR),
            CaptureRow("valid excluded", S::Dbg, S::Dbg, C::ValidPair, "audit", SHA_N),
        ];

        for (idx, case) in cases.iter().enumerate() {
            let _ = std::fs::remove_file(tc.0.join("args.txt"));
            tc.write_scope_and_census(&case.2.json(), &case.3.json());
            let req = write_req(base_dir, &format!("cap_req_{idx}.json"), &case.1.json());
            assert_req_err(base_dir, tools, &req, (case.0, 2, "tool_failed", case.4, case.5));
        }
    }
}
