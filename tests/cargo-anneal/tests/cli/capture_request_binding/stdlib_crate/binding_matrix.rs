// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Request, `shard-plan`, and `rustc` `--stdlib-crate` binding matrix tests.

use std::{fs, os::unix::fs::PermissionsExt, path::Path};

use super::*;

#[derive(Clone, Copy)]
enum ScopeKind {
    Instantiate,
    EmptySelected,
    Crate,
    RootF,
}

impl ScopeKind {
    fn as_json(self) -> &'static str {
        match self {
            Self::Instantiate => {
                r#"{"kind":"selected_unit","roots":[],"instantiations":[{"path":"f","args":[]}]}"#
            }
            Self::EmptySelected => r#"{"kind":"selected_unit","roots":[]}"#,
            Self::Crate => r#"{"kind":"crate"}"#,
            Self::RootF => r#"{"kind":"selected_unit","roots":["f"]}"#,
        }
    }
}

enum Expect {
    Json(i32, &'static str, &'static str, &'static str),
    Stderr(i32, &'static str),
    ShardPlanOk,
}

struct Case {
    label: &'static str,
    req_extra: &'static str,
    scope: ScopeKind,
    cap_stdlib: &'static str,
    args: &'static str,
    expect: Expect,
    expected_argv: &'static [&'static str],
}

impl Case {
    const fn new(
        label: &'static str,
        req_extra: &'static str,
        scope: ScopeKind,
        cap_stdlib: &'static str,
        args: &'static str,
        expect: Expect,
        expected_argv: &'static [&'static str],
    ) -> Self {
        Self { label, req_extra, scope, cap_stdlib, args, expect, expected_argv }
    }
}

fn write_request(dir: &Path, extra_fields: &str, scope_json: &str) {
    let body = format!(
        concat!(
            r#"{{"schema_version":1,"compilation":{{"source_root":".","#,
            r#""crate_root":"lib.rs","crate_name":"core","crate_type":"bin","#,
            r#""panic":"abort","overflow_checks":true,"edition":"2021","#,
            r#""cfg":["f1"]{extra}}},"scope":{scope},"#,
            r#""proof":{{"source_root":".","specification":"Spec.specs","#,
            r#""theorem":"Proof.verify","sources":["#,
            r#"{{"module":"Spec","path":"Spec.lean","role":"specification"}},"#,
            r#"{{"module":"Proof","path":"Proof.lean","role":"proof"}}]}}}}"#,
        ),
        extra = extra_fields,
        scope = scope_json,
    );
    fs::write(dir.join("r.json"), body).unwrap();
}

fn write_capture(dir: &Path, stdlib_field: &str, scope_json: &str) {
    let body = format!(
        concat!(
            r#"{{"schema_version":5,"#,
            r#""compiler":{{"commit":"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"}},"#,
            r#""configuration":{{"crate_root":"lib.rs","crate_name":"core","#,
            r#""crate_type":"bin","panic":"abort","overflow_checks":true,"#,
            r#""target":"x86_64-unknown-linux-gnu","edition":"2021","#,
            r#""cfg":["f1"],"env":{{}}{stdlib}}},"#,
            r#""source_files":[],"census":[],"selected":[],"#,
            r#""program":{{"scope":{scope},"bodies":[]}}}}"#,
        ),
        stdlib = stdlib_field,
        scope = scope_json,
    );
    fs::write(dir.join("c.json"), body).unwrap();
}

const FAKE_CAPTURE_TEMPLATE: &str = concat!(
    "#!/bin/sh\n",
    "printf '%s\\n' \"$@\" > \"{DIR}/argv.txt\"\n",
    "o=''\n",
    "while [ \"$#\" -gt 0 ]; do\n",
    "  if [ \"$1\" = \"--out-dir\" ]; then shift; o=\"$1\"; fi\n",
    "  shift\n",
    "done\n",
    "mkdir -p \"$o\"\n",
    "cp \"{DIR}/c.json\" \"$o/capture.json\"\n",
    "echo '-- cap' > \"$o/Captured.lean\"\n",
    "printf '{\"status\":\"captured\"}\\n'\n",
);

const REQ_CORE: &str = r#","source_files":["lib.rs"],"stdlib_crate":"core""#;
const REQ_ALLOC: &str = r#","source_files":["lib.rs"],"stdlib_crate":"alloc""#;
const REQ_EMPTY: &str = r#","source_files":[]"#;
const REQ_SRCS: &str = r#","source_files":["lib.rs"]"#;
const REQ_BAD_ENV: &str = r#","source_files":["lib.rs"],"env":{"A=B":"1"}"#;
const CAP_CORE: &str = r#","stdlib_crate":"core""#;
const CAP_ALLOC: &str = r#","stdlib_crate":"alloc""#;
const V_REQ: &str = "verify --format json --request r.json";
const S_REQ: &str = "shard-plan --request r.json";
const SPECS: &str = "--spec-file Spec=Spec.lean --proof-file Proof=Proof.lean";
const FWD_FULL: &[&str] = &["--overflow-checks", "--cfg=f1", "2021", "--stdlib-crate", "core"];
const FWD_STDLIB: &[&str] = &["--stdlib-crate", "core"];
const RUSTC_POS_ARGS: &str = concat!(
    "verify --format json rustc lib.rs --crate-name core --crate-type bin ",
    "--panic abort --overflow-checks --edition 2021 --cfg f1 --stdlib-crate core ",
    r#"--instantiate {"path":"f","args":[]}"#,
);
const RUSTC_BAD_ED_ARGS: &str = concat!(
    "verify --format json rustc lib.rs --crate-name core --crate-type bin ",
    "--panic abort --overflow-checks --edition 2024 --cfg f1 --stdlib-crate core --select f",
);

use Expect::{Json, ShardPlanOk, Stderr};
use ScopeKind::{Crate, EmptySelected, Instantiate, RootF};

const CASES: &[Case] = &[
    Case::new(
        "req pos inst",
        REQ_CORE,
        Instantiate,
        CAP_CORE,
        V_REQ,
        Json(2, "tool_failed", "audit", "SHA-256"),
        FWD_FULL,
    ),
    Case::new(
        "rustc pos inst",
        "",
        Instantiate,
        CAP_CORE,
        RUSTC_POS_ARGS,
        Json(2, "tool_failed", "audit", "SHA-256"),
        FWD_FULL,
    ),
    Case::new(
        "req alloc",
        REQ_ALLOC,
        RootF,
        "",
        V_REQ,
        Json(1, "unsupported", "request", "unknown variant"),
        &[],
    ),
    Case::new(
        "req empty src",
        REQ_EMPTY,
        RootF,
        "",
        V_REQ,
        Json(1, "unsupported", "request", "unsupported or empty"),
        &[],
    ),
    Case::new(
        "req empty sel",
        REQ_SRCS,
        EmptySelected,
        "",
        V_REQ,
        Json(1, "unsupported", "request", "empty selected scope"),
        &[],
    ),
    Case::new(
        "req cap mismatch",
        REQ_CORE,
        RootF,
        CAP_ALLOC,
        V_REQ,
        Json(2, "tool_failed", "capture", "capture differs"),
        &[],
    ),
    Case::new(
        "rustc bad edition",
        "",
        RootF,
        CAP_CORE,
        RUSTC_BAD_ED_ARGS,
        Json(2, "tool_failed", "capture", "capture differs"),
        &[],
    ),
    Case::new(
        "rustc dot root",
        "",
        RootF,
        "",
        "verify --format json rustc . --crate-name core",
        Json(1, "unsupported", "inputs", "must name a file"),
        &[],
    ),
    Case::new(
        "rustc dotdot src",
        "",
        RootF,
        "",
        "verify --format json rustc lib.rs --source-file ../x.rs --crate-name core",
        Json(1, "unsupported", "inputs", "must not contain '..'"),
        &[],
    ),
    Case::new(
        "rustc mixed src",
        "",
        RootF,
        "",
        "verify --format json rustc lib.rs --source-file /a/x.rs --crate-name core",
        Json(1, "unsupported", "inputs", "cannot mix relative"),
        &[],
    ),
    Case::new(
        "rustc abs root",
        "",
        RootF,
        "",
        "verify --format json rustc /lib.rs --crate-name core",
        Json(1, "unsupported", "inputs", "common directory prefix"),
        &[],
    ),
    Case::new(
        "rustc unstable conflict",
        "",
        RootF,
        "",
        "verify --allow-unstable-feature doc_cfg rustc lib.rs --crate-name core --stdlib-crate core",
        Stderr(2, "--allow-unstable-feature cannot be used with --stdlib-crate"),
        &[],
    ),
    Case::new(
        "shard crate stdlib",
        REQ_CORE,
        Crate,
        "",
        S_REQ,
        Stderr(1, "--stdlib-crate requires selected scope"),
        &[],
    ),
    Case::new(
        "shard empty src",
        REQ_EMPTY,
        Crate,
        "",
        S_REQ,
        Stderr(1, "empty compilation source list"),
        &[],
    ),
    Case::new(
        "shard bad env",
        REQ_BAD_ENV,
        Crate,
        "",
        S_REQ,
        Stderr(1, "must not contain '='"),
        &[],
    ),
    Case::new("shard cap mismatch", REQ_CORE, RootF, "", S_REQ, Stderr(2, "capture differs"), &[]),
    Case::new(
        "shard write pos",
        REQ_CORE,
        RootF,
        CAP_CORE,
        "shard-plan --request r.json --write sp.json",
        ShardPlanOk,
        FWD_STDLIB,
    ),
];

#[test]
fn stdlib_crate_request_shard_plan_and_rustc_binding_matrix() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let capture_script = FAKE_CAPTURE_TEMPLATE.replace("{DIR}", &root.display().to_string());
    fs::write(root.join("lib.rs"), "pub fn f() {}\n").unwrap();
    fs::write(root.join("Spec.lean"), "").unwrap();
    fs::write(root.join("Proof.lean"), "").unwrap();
    fs::write(root.join("lean"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::write(root.join("cap"), capture_script).unwrap();
    fs::set_permissions(root.join("lean"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::set_permissions(root.join("cap"), fs::Permissions::from_mode(0o755)).unwrap();
    fs::create_dir(root.join("sys")).unwrap();

    let verify_tools = ["--capture", "cap", "--sysroot", "sys", "--lean", "lean"];
    let argv_path = root.join("argv.txt");
    let shard_plan_path = root.join("sp.json");

    for case in CASES {
        let _ = fs::remove_file(&argv_path);
        let _ = fs::remove_file(&shard_plan_path);
        let scope_json = case.scope.as_json();
        write_request(root, case.req_extra, scope_json);
        write_capture(root, case.cap_stdlib, scope_json);

        let tool_args =
            if case.args.starts_with("verify") { &verify_tools[..] } else { &verify_tools[..4] };
        let mut cmd = command(Route::Direct, root);
        cmd.args(case.args.split(' '));
        if case.args.contains(" rustc ") {
            cmd.args(SPECS.split(' '));
        }
        let output = cmd.args(tool_args).output().unwrap();

        match case.expect {
            Json(code, status, phase, needle) => {
                assert_result(&output, code, "", "");
                let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
                assert!(
                    output.stderr.is_empty()
                        && receipt["status"] == status
                        && receipt["phase"] == phase
                        && receipt["detail"].as_str().unwrap_or("").contains(needle),
                    "{}: {receipt}",
                    case.label,
                );
            }
            Stderr(code, needle) => {
                assert_result(&output, code, "", needle);
                assert!(output.stdout.is_empty(), "{}: unexpected stdout: {output:?}", case.label);
            }
            ShardPlanOk => {
                assert_result(&output, 0, "", "");
                assert!(shard_plan_path.is_file(), "{}: missing sp.json: {output:?}", case.label);
            }
        }

        if !case.expected_argv.is_empty() {
            let recorded = fs::read_to_string(&argv_path).unwrap();
            for token in case.expected_argv {
                assert!(
                    recorded.lines().any(|line| line == *token),
                    "{}: missing {token:?} in:\n{recorded}",
                    case.label,
                );
            }
        }
    }
}
