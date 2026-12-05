// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// End-to-end CLI tests for `cargo_config` TOML-subset parser and policy rules.

use std::{fs, path::PathBuf};

use super::*;

#[derive(Clone, Copy)]
enum PolicySlot {
    Workspace,
    CargoHome,
}

#[derive(Clone, Copy)]
enum Outcome {
    Admit,
    Reject(&'static str),
}

struct ConfigCase {
    label: &'static str,
    slot: PolicySlot,
    body: &'static str,
    outcome: Outcome,
}

struct Fixture {
    _dir: tempfile::TempDir,
    root: PathBuf,
    path_env: std::ffi::OsString,
}

impl Fixture {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().to_path_buf();
        for sub in ["pkg/src", "pkg/proof", "pkg/.cargo", "cargo-home"] {
            fs::create_dir_all(root.join(sub)).unwrap();
        }
        fs::write(
            root.join("pkg/Cargo.toml"),
            "[package]\nname = \"cfgchk\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(root.join("pkg/src/lib.rs"), "pub fn zero() -> u64 { 0 }\n").unwrap();
        fs::write(root.join("pkg/proof/Spec.lean"), "-- stub\n").unwrap();
        let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
        if let Some(existing) = env::var_os("PATH") {
            paths.extend(env::split_paths(&existing));
        }
        let path_env = env::join_paths(paths).unwrap();
        Self { _dir: dir, root, path_env }
    }

    fn verify_json(&self) -> (i32, serde_json::Value) {
        let mut cmd = command(Route::Direct, &self.root);
        cmd.env("PATH", &self.path_env)
            .env("CARGO_HOME", self.root.join("cargo-home"))
            .env("TMPDIR", &self.root)
            .args([
                "verify",
                "--format=json",
                "--manifest-path=pkg/Cargo.toml",
                "--proof-dir=pkg/proof",
                "--capture=missing-capture",
                "--sysroot=.",
            ]);
        #[cfg(not(feature = "setup"))]
        cmd.args(["--lean", "missing-lean"]);
        let out = cmd.output().unwrap();
        let code = out.status.code().expect("exit code");
        assert!(
            out.stderr.is_empty(),
            "unexpected stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let rec = serde_json::from_slice(&out.stdout).expect("valid json stdout");
        (code, rec)
    }

    fn run_case(&self, case: &ConfigCase) {
        let ws_cfg = self.root.join("pkg/.cargo/config.toml");
        let ch_cfg = self.root.join("cargo-home/config.toml");
        let _ = fs::remove_file(&ws_cfg);
        let _ = fs::remove_file(&ch_cfg);
        let target = match case.slot {
            PolicySlot::Workspace => &ws_cfg,
            PolicySlot::CargoHome => &ch_cfg,
        };
        fs::write(target, case.body).unwrap();
        let (code, rec) = self.verify_json();
        match case.outcome {
            Outcome::Admit => {
                assert_eq!(code, 2, "{}: {rec}", case.label);
                assert_eq!(rec["phase"], "capture-tool", "{}: {rec}", case.label);
            }
            Outcome::Reject(needle) => {
                assert_eq!(code, 1, "{}: {rec}", case.label);
                assert_eq!(rec["status"], "unsupported", "{}: {rec}", case.label);
                assert_eq!(rec["phase"], "cargo", "{}: {rec}", case.label);
                let detail = rec["detail"].as_str().unwrap_or("");
                assert!(detail.contains(needle), "{}: expected {needle:?}: {rec}", case.label);
            }
        }
        let _ = fs::remove_file(target);
    }
}

fn case(label: &'static str, slot: PolicySlot, body: &'static str, outcome: Outcome) -> ConfigCase {
    ConfigCase { label, slot, body, outcome }
}

// Verifies file-size/directory checks and `InWorkspace` vs `AmbientHost`
// table policies.
#[test]
fn cargo_home_file_limits_and_two_policy_matrix() {
    let fix = Fixture::new();
    let ch_cfg = fix.root.join("cargo-home/config.toml");

    // 1. Oversized (> 65536 bytes) and directory `$CARGO_HOME/config.toml`.
    let mut big = "[net]\n".to_owned();
    while big.len() <= 65_536 {
        big.push_str("# padding line for size bound check\n");
    }
    fs::write(&ch_cfg, big).unwrap();
    let (code, rec) = fix.verify_json();
    assert_eq!((code, rec["phase"].as_str()), (1, Some("cargo")), "{rec}");
    assert!(rec["detail"].as_str().unwrap_or("").contains("larger than 65536 bytes"), "{rec}");
    fs::remove_file(&ch_cfg).unwrap();

    fs::create_dir(&ch_cfg).unwrap();
    let (code, rec) = fix.verify_json();
    assert_eq!((code, rec["phase"].as_str()), (1, Some("cargo")), "{rec}");
    assert!(rec["detail"].as_str().unwrap_or("").contains("not a regular file"), "{rec}");
    fs::remove_dir(&ch_cfg).unwrap();

    // 2. Policy differences across workspace vs ambient cargo home.
    let cases = [
        case(
            "workspace-all-five-benign-tables",
            PolicySlot::Workspace,
            "[alias]\nb = \"build\"\n[term]\nverbose = false\n[doc]\nbrowser = \"echo\"\n\
             [cargo-new]\nvcs = \"none\"\n[future-incompat-report]\nfrequency = \"never\"\n",
            Outcome::Admit,
        ),
        case(
            "workspace-rejects-registries",
            PolicySlot::Workspace,
            "[registries.r]\nindex = \"sparse+https://example.invalid/\"\n",
            Outcome::Reject("table [registries]"),
        ),
        case(
            "workspace-rejects-registry",
            PolicySlot::Workspace,
            "[registry]\ndefault = \"r\"\n",
            Outcome::Reject("table [registry]"),
        ),
        case(
            "workspace-rejects-source",
            PolicySlot::Workspace,
            "[source.crates-io]\nreplace-with = \"v\"\n",
            Outcome::Reject("table [source]"),
        ),
        case(
            "ambient-rejects-profile",
            PolicySlot::CargoHome,
            "[profile.dev]\nopt-level = 1\n",
            Outcome::Reject("table [profile]"),
        ),
        case(
            "ambient-rejects-unstable",
            PolicySlot::CargoHome,
            "[unstable]\nbuild-std = [\"core\"]\n",
            Outcome::Reject("table [unstable]"),
        ),
        case(
            "ambient-rejects-http",
            PolicySlot::CargoHome,
            "[http]\nproxy = \"http://localhost:1\"\n",
            Outcome::Reject("table [http]"),
        ),
        case(
            "ambient-rejects-install",
            PolicySlot::CargoHome,
            "[install]\nroot = \"/tmp/cargo-root\"\n",
            Outcome::Reject("table [install]"),
        ),
        case(
            "ambient-rejects-resolver",
            PolicySlot::CargoHome,
            "[resolver]\nincompatible-rust-versions = \"allow\"\n",
            Outcome::Reject("table [resolver]"),
        ),
    ];
    for item in &cases {
        fix.run_case(item);
    }
}

// Verifies table, header, scalar, escape, integer, and array scanner guards.
#[test]
fn cargo_home_toml_subset_headers_scalars_escapes_and_arrays() {
    use Outcome::{Admit, Reject};
    use PolicySlot::CargoHome as Home;

    let fix = Fixture::new();
    let cases = [
        case("utf8-bom", Home, "\u{feff}[net]\n", Reject("byte-order mark")),
        case("array-of-tables", Home, "[[net]]\n", Reject("array of tables")),
        case("header-trailing", Home, "[net] extra\n", Reject("unexpected trailing text")),
        case("header-comment-admit", Home, "[net] # comment\n", Admit),
        case("header-quoted-key", Home, "[net.\"x\"]\n", Reject("malformed header")),
        case("duplicate-table", Home, "[net]\n[net]\n", Reject("duplicate table [net]")),
        case("bare-line", Home, "[net]\nbare\n", Reject("unrecognized line")),
        case("quoted-key", Home, "[net]\n\"retry\" = 1\n", Reject("unsupported key")),
        case(
            "duplicate-key",
            Home,
            "[net]\nretry = 1\nretry = 2\n",
            Reject("duplicate key net.retry"),
        ),
        case(
            "multiline-basic",
            Home,
            "[alias]\nb = \"\"\"\nx\"\"\"\n",
            Reject("multi-line string"),
        ),
        case("multiline-literal", Home, "[alias]\nb = '''x'''\n", Reject("multi-line string")),
        case(
            "unterminated-lit",
            Home,
            "[alias]\nb = 'abc\n",
            Reject("unterminated literal string"),
        ),
        case("unterminated-basic", Home, "[alias]\nb = \"abc\n", Reject("unterminated string")),
        case("inline-table", Home, "[net]\nx = { retry = 1 }\n", Reject("inline table")),
        case("bad-escape-q", Home, "[alias]\nb = \"\\q\"\n", Reject("invalid string escape")),
        case("bad-escape-x", Home, "[alias]\nb = \"\\x1\"\n", Reject("invalid string escape")),
        case("bad-escape-u", Home, "[alias]\nb = \"\\u001\"\n", Reject("invalid string escape")),
        case(
            "bad-escape-big-u",
            Home,
            "[alias]\nb = \"\\U0000001\"\n",
            Reject("invalid string escape"),
        ),
        case(
            "valid-scalars-and-escapes",
            Home,
            "[alias]\ne = \"\\b\\t\\n\\f\\r\\e\\\"\\\\\\x41\\u00e9\\U00000041\"\n\
             s = 'abc'\nt = true\nf = false\nz = 0\np = +42\nn = -1_000\n",
            Admit,
        ),
        case("leading-zero-int", Home, "[net]\nretry = 01\n", Reject("unsupported value")),
        case("double-underscore-int", Home, "[net]\nretry = 1__0\n", Reject("unsupported value")),
        case("leading-underscore-int", Home, "[net]\nretry = _1\n", Reject("unsupported value")),
        case("trailing-underscore-int", Home, "[net]\nretry = 1_\n", Reject("unsupported value")),
        case("hex-int", Home, "[net]\nretry = 0x10\n", Reject("unsupported value")),
        case("float-value", Home, "[net]\nretry = 1.5\n", Reject("unsupported value")),
        case("bare-plus", Home, "[net]\nretry = +\n", Reject("unsupported value")),
        case("bare-minus", Home, "[net]\nretry = -\n", Reject("unsupported value")),
        case(
            "scalar-trailing",
            Home,
            "[net]\nretry = 1 extra\n",
            Reject("unexpected trailing text"),
        ),
        case(
            "valid-multiline-array",
            Home,
            "[alias]\na = [\n  # leading comment\n  'a',\n  \"b\", # inline\n  1,\n]\n",
            Admit,
        ),
        case("nested-array", Home, "[alias]\na = [[\"a\"]]\n", Reject("nested array")),
        case(
            "missing-comma-array",
            Home,
            "[alias]\na = [\"a\" \"b\"]\n",
            Reject("malformed array"),
        ),
        case(
            "unterminated-array",
            Home,
            "[alias]\na = [\n  \"a\",\n",
            Reject("unterminated array"),
        ),
        case(
            "control-in-array",
            Home,
            "[alias]\na = [\n  \"a\u{7}\",\n]\n",
            Reject("control character in array"),
        ),
        case(
            "array-trailing",
            Home,
            "[alias]\na = [\"a\"] extra\n",
            Reject("unexpected trailing text"),
        ),
    ];
    for item in &cases {
        fix.run_case(item);
    }
}
