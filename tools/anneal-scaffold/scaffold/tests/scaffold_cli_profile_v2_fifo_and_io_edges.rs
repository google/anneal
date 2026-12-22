// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-scaffold` profile v2 CLI output, empty and
//! trailing JSON rejections, Unix FIFO and permission edges, and library API
//! contracts.

#![forbid(unsafe_code)]

use std::{
    error::Error as StdError,
    fmt::Display,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

use anneal_scaffold::{render, validate_module_name, Error, MAX_JSON_DEPTH, SCHEMA_VERSION};

static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    dir: PathBuf,
    #[cfg(unix)]
    restore: Vec<(PathBuf, u32)>,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal-scaffold-v2-{}-{id}-{label}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self {
            dir,
            #[cfg(unix)]
            restore: Vec::new(),
        }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.path(name);
        fs::write(&path, text).unwrap();
        path
    }

    #[cfg(unix)]
    fn chmod(&mut self, path: &Path, mode: u32, restore_mode: u32) {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
        self.restore.push((path.to_path_buf(), restore_mode));
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            for (path, mode) in self.restore.drain(..).rev() {
                let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
            }
        }
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn scaffold() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-scaffold"))
}

fn run_cli(capture: &Path, mode: &str, target: &Path, module: Option<&str>) -> Output {
    let mut cmd = scaffold();
    cmd.arg("--capture").arg(capture).arg(mode).arg(target);
    if let Some(name) = module {
        cmd.arg("--module").arg(name);
    }
    cmd.output().unwrap()
}

fn body_json(
    identity: &str,
    is_unsafe: bool,
    param_kind: &str,
    blocks: serde_json::Value,
) -> serde_json::Value {
    serde_json::json!({
        "identity": identity,
        "arg_count": 1,
        "is_unsafe": is_unsafe,
        "local_tys": [
            { "kind": "unit" },
            { "kind": param_kind },
        ],
        "blocks": blocks,
    })
}

fn cyclic_blocks() -> serde_json::Value {
    serde_json::json!([
        { "statements": [{}], "terminator": { "kind": "goto", "block": 1 } },
        { "statements": [], "terminator": { "kind": "goto", "block": 0 } },
    ])
}

fn acyclic_blocks() -> serde_json::Value {
    serde_json::json!([
        { "statements": [{}], "terminator": { "kind": "goto", "block": 1 } },
        { "statements": [], "terminator": { "kind": "ret" } },
    ])
}

fn profile_v2_capture(bodies: Vec<serde_json::Value>) -> String {
    serde_json::json!({
        "schema_version": 5,
        "program": {
            "mir_profile_version": 2,
            "bodies": bodies,
        },
    })
    .to_string()
}

fn assert_std_error<E: StdError + Display>(err: &E) -> String {
    assert!(err.source().is_none());
    let rendered = err.to_string();
    assert_eq!(rendered, format!("{err}"));
    rendered
}

#[test]
fn cli_profile_v2_colliding_slugs_order_and_check_drift() {
    let dir = TempDir::new("v2_slugs");
    let body_a = || body_json("rust-path-v1::a::b", true, "bool", cyclic_blocks());
    let body_b = || body_json("rust-path-v1::a_b", false, "unit", acyclic_blocks());

    // Reverse order places `a_b` at index 0 and `a::b` at index 1.
    let cap_rev = dir.write("cap_rev.json", &profile_v2_capture(vec![body_b(), body_a()]));
    let cap_fwd = dir.write("cap_fwd.json", &profile_v2_capture(vec![body_a(), body_b()]));
    let body_a_safe = body_json("rust-path-v1::a::b", false, "bool", cyclic_blocks());
    let cap_mod = dir.write("cap_mod.json", &profile_v2_capture(vec![body_b(), body_a_safe]));
    let out = dir.path("ProofV2.lean");

    let res = run_cli(&cap_rev, "--out", &out, Some("Proof.V2"));
    assert_eq!(res.status.code(), Some(0), "{}", String::from_utf8_lossy(&res.stderr));
    assert!(res.stdout.is_empty() && res.stderr.is_empty());

    let rendered = fs::read_to_string(&out).unwrap();
    assert!(rendered.contains("namespace Proof.V2"));
    assert!(rendered.contains("BodyStaticAdmittedV2"));
    assert!(rendered.contains("{specs : SpecsV2}"));
    assert!(rendered.contains("BodyVerifiedV2"));
    assert!(!rendered.contains("BodyStaticAdmitted "));
    assert!(!rendered.contains("{specs : Specs}"));
    assert!(!rendered.contains("BodyVerified "));

    // Colliding base slugs (`b_a_b`) sort independently of body array order.
    let pos_1 = rendered.find("namespace b_a_b_1").expect("b_a_b_1 missing");
    let pos_2 = rendered.find("namespace b_a_b_2").expect("b_a_b_2 missing");
    assert!(pos_1 < pos_2);

    let ns_1 = &rendered[pos_1..pos_1 + rendered[pos_1..].find("end b_a_b_1").unwrap()];
    assert!(ns_1.contains("abbrev defId : DefId := 1"));
    assert!(ns_1.contains("theorem isUnsafe_eq : body.isUnsafe = true := rfl"));
    assert!(!ns_1.contains("abbrev fuel"));

    let ns_2 = &rendered[pos_2..pos_2 + rendered[pos_2..].find("end b_a_b_2").unwrap()];
    assert!(ns_2.contains("abbrev defId : DefId := 0"));
    assert!(ns_2.contains("theorem isUnsafe_eq : body.isUnsafe = false := rfl"));
    assert!(ns_2.contains("abbrev fuel : Nat := 3"));

    let bv = &rendered[rendered.find("theorem bodiesVerified").unwrap()..];
    let (sig, proof) = bv.split_once("0 Captured.program.bodies :=").unwrap();
    assert!(sig.find("(h_a_b_1 :").unwrap() < sig.find("(h_a_b_2 :").unwrap());
    assert!(proof.find("h_a_b_2,").unwrap() < proof.find("h_a_b_1,").unwrap());

    // Matching capture passes --check; reordered or edited capture exits 1.
    let ok_chk = run_cli(&cap_rev, "--check", &out, Some("Proof.V2"));
    assert_eq!(ok_chk.status.code(), Some(0));
    assert!(ok_chk.stdout.is_empty() && ok_chk.stderr.is_empty());

    for drifted in [&cap_fwd, &cap_mod] {
        let chk = run_cli(drifted, "--check", &out, Some("Proof.V2"));
        assert_eq!(chk.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&chk.stderr).contains("is stale"));
    }

    fs::write(&out, rendered.replace("rfl", "trivial")).unwrap();
    let hand_edit = run_cli(&cap_rev, "--check", &out, Some("Proof.V2"));
    assert_eq!(hand_edit.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&hand_edit.stderr).contains("is stale"));
}

#[test]
fn cli_empty_and_trailing_json_captures_exit_one_without_writing() {
    let dir = TempDir::new("empty_trailing");
    let cases = [
        ("empty.json", "", "no JSON value"),
        ("spaces.json", "   \n\t  ", "no JSON value"),
        ("trailing.json", "{} {}", "more than one JSON value"),
    ];
    for (idx, (name, contents, expected_msg)) in cases.iter().enumerate() {
        let cap = dir.write(name, contents);
        let out = dir.path(&format!("Out_{idx}.lean"));
        let res = run_cli(&cap, "--out", &out, None);
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert_eq!(res.status.code(), Some(1), "{name}: {stderr}");
        assert!(stderr.contains(expected_msg), "{name}: {stderr}");
        assert!(!out.exists(), "{name} must not create output");
    }
}

#[cfg(unix)]
fn run_cli_timeout(
    capture: &Path,
    mode: &str,
    target: &Path,
    timeout: std::time::Duration,
) -> Output {
    use std::process::Stdio;
    let mut child = scaffold()
        .arg("--capture")
        .arg(capture)
        .arg(mode)
        .arg(target)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            return child.wait_with_output().unwrap();
        }
        if start.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            panic!("command timed out after {timeout:?}: {mode} {}", target.display());
        }
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
}

#[cfg(unix)]
#[test]
fn unix_fifo_fails_immediately_for_capture_out_and_check() {
    let dir = TempDir::new("fifo");
    let fifo = dir.path("pipe.fifo");
    let mkfifo = Command::new("mkfifo").arg(&fifo).status().unwrap();
    assert!(mkfifo.success(), "mkfifo failed: {mkfifo}");

    let good = dir.write(
        "good.json",
        &profile_v2_capture(vec![body_json("rust-path-v1::a", false, "unit", acyclic_blocks())]),
    );
    let out = dir.path("Out.lean");
    let timeout = std::time::Duration::from_secs(10);

    for (cap, mode, target) in
        [(&fifo, "--out", &out), (&good, "--out", &fifo), (&good, "--check", &fifo)]
    {
        let res = run_cli_timeout(cap, mode, target, timeout);
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert_eq!(res.status.code(), Some(2), "{mode}: {stderr}");
        assert!(stderr.contains("is not a regular file"), "{mode}: {stderr}");
    }
    assert!(!out.exists());
}

#[cfg(unix)]
#[test]
fn unix_permission_edges_read_only_capture_and_unwritable_parent_dir() {
    let mut dir = TempDir::new("perms");
    let cap = dir.write(
        "ro_cap.json",
        &profile_v2_capture(vec![body_json("rust-path-v1::a", false, "unit", acyclic_blocks())]),
    );
    dir.chmod(&cap, 0o444, 0o644);

    let out = dir.path("Out.lean");
    let ok = run_cli(&cap, "--out", &out, None);
    assert_eq!(ok.status.code(), Some(0), "{}", String::from_utf8_lossy(&ok.stderr));
    let chk = run_cli(&cap, "--check", &out, None);
    assert_eq!(chk.status.code(), Some(0), "{}", String::from_utf8_lossy(&chk.stderr));

    // A 0o444 target inside a 0o555 parent directory cannot be replaced.
    let locked_dir = dir.path("locked");
    fs::create_dir(&locked_dir).unwrap();
    let existing = locked_dir.join("Existing.lean");
    fs::write(&existing, "untouched").unwrap();
    dir.chmod(&existing, 0o444, 0o644);
    dir.chmod(&locked_dir, 0o555, 0o755);

    // Skip write-denial assertions when running with root/override privileges.
    let probe = locked_dir.join(".write-probe");
    if let Ok(_f) = fs::OpenOptions::new().write(true).create_new(true).open(&probe) {
        let _ = fs::remove_file(&probe);
        return;
    }

    let fresh = locked_dir.join("Fresh.lean");
    for target in [&existing, &fresh] {
        let res = run_cli(&cap, "--out", target, None);
        let stderr = String::from_utf8_lossy(&res.stderr);
        assert_eq!(res.status.code(), Some(2), "{}: {stderr}", target.display());
        assert!(stderr.contains("cannot write"), "{}: {stderr}", target.display());
    }

    dir.chmod(&locked_dir, 0o755, 0o755);
    assert_eq!(fs::read_to_string(&existing).unwrap(), "untouched");
    assert!(!fresh.exists());
    let entries: Vec<_> = fs::read_dir(&locked_dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert!(!entries.iter().any(|n| n.contains(".tmp-")), "stray temp: {entries:?}");
}

#[test]
fn library_api_contracts_and_reserved_module_roots() {
    assert_eq!(SCHEMA_VERSION, 5);
    assert_eq!(MAX_JSON_DEPTH, 4096);

    let parse_err: Error = render("{", "AutoScaffold").unwrap_err();
    assert!(assert_std_error(&parse_err).contains("malformed capture"));

    let reserved_roots = [
        "Captured",
        "Expected",
        "Trusted",
        "Anneal",
        "Init",
        "Std",
        "Lean",
        "Lake",
        "TrustedBoundary",
        "SpecPreflight",
    ];
    for root in reserved_roots {
        for name in [root.to_owned(), format!("{root}.Sub")] {
            let err = validate_module_name(&name).unwrap_err();
            let msg = assert_std_error(&err);
            assert!(msg.contains("reserved Lean module name"), "{name}: {msg}");
            assert!(!msg.contains("invalid Lean module name"), "{name}: {msg}");
            assert!(msg.contains(root), "{name}: {msg}");
        }
    }

    for invalid in ["", "lower", "A.lower", "A..B", ".A", "A.", "A.1B", "A-B", "A B", "A\u{e9}"] {
        let err = validate_module_name(invalid).unwrap_err();
        let msg = assert_std_error(&err);
        assert!(msg.contains("invalid Lean module name"), "{invalid}: {msg}");
        assert!(!msg.contains("reserved Lean module name"), "{invalid}: {msg}");
    }

    for valid in ["AutoScaffold", "A", "Foo.Bar_1", "Init2", "TrustedFoo.Bar", "Std_1"] {
        assert_eq!(validate_module_name(valid), Ok(()), "{valid}");
    }
}
