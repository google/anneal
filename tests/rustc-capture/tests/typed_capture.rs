// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Check explicit typed capture and its separation from raw compiler arguments.

// The packaged compiler has only its native standard library. The typed
// capture profile requires the x86-64 Linux standard library.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    fmt::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;
use sha2::{Digest, Sha256};

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

struct Capture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl Capture {
    fn new(source: &[u8]) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn command(&self) -> Command {
        self.command_with("session", true)
    }

    fn command_with(&self, crate_name: &str, declare_source: bool) -> Command {
        self.command_in(&sysroot(), crate_name, declare_source)
    }

    fn command_in(&self, sysroot: &Path, crate_name: &str, declare_source: bool) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg(format!("--crate-name={crate_name}"))
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot);
        if declare_source {
            command.arg("--source-file").arg(&self.source);
        }
        command
    }

    fn selected_command(&self) -> Command {
        let mut command = self.command();
        command.arg("--select=selected");
        command
    }

    fn lean_source(&self) -> String {
        std::fs::read_to_string(self.output.join("Captured.lean")).expect("read Captured.lean")
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }

    fn assert_no_capture_artifacts(&self) {
        for name in ["capture.json", "Captured.lean"] {
            assert!(
                std::fs::symlink_metadata(self.output.join(name)).is_err(),
                "capture artifact {name} exists after failure"
            );
        }
    }
}

/// The right-hand side of `abbrev {name} : Trusted.MirAst.MirTy` in a
/// rendered capture, which names each struct and enum type once.
fn ty_def_rhs<'a>(lean: &'a str, name: &str) -> &'a str {
    let header = format!("abbrev {name} : Trusted.MirAst.MirTy :=\n  ");
    let start = lean.find(&header).unwrap_or_else(|| panic!("{header}: {lean}")) + header.len();
    &lean[start..start + lean[start..].find("\n\n").unwrap_or(lean.len() - start)]
}

/// The name of the first type definition in a rendered capture whose
/// right-hand side contains `needle`.
fn ty_def_named(lean: &str, needle: &str) -> String {
    lean.match_indices("abbrev ty_")
        .map(|(at, _)| {
            let name_end = at + 7 + lean[at + 7..].find(' ').unwrap();
            lean[at + 7..name_end].to_owned()
        })
        .find(|name| ty_def_rhs(lean, name).contains(needle))
        .unwrap_or_else(|| panic!("no type definition contains {needle}: {lean}"))
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn status(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).expect("typed capture returns one JSON status")
}

#[test]
fn no_arguments_show_help_without_running_the_compiler() {
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .output()
        .expect("run capture without arguments");
    assert!(output.status.success(), "{output:?}");
    assert!(stdout(&output).contains("Usage:"), "{output:?}");
    assert!(stdout(&output).contains("capture"), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn explicit_capture_requires_typed_arguments_and_has_its_own_help() {
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .arg("capture")
        .output()
        .expect("run capture without typed arguments");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .args(["capture", "--help"])
        .output()
        .expect("run typed capture help");
    assert!(output.status.success(), "{output:?}");
    assert!(stdout(&output).contains("--crate-root"), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn separator_preserves_a_raw_input_named_capture() {
    let fixture = Capture::new(b"pub fn selected() {}\n");
    let source = fixture.directory.path().join("capture");
    std::fs::rename(&fixture.source, &source).expect("name raw source capture");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .args([
            "--",
            "capture",
            "--crate-name=session",
            "--crate-type=lib",
            "--emit=metadata",
            "-o",
            "session.rmeta",
        ])
        .arg("--sysroot")
        .arg(sysroot())
        .output()
        .expect("run raw source named capture");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(
        stderr(&output).contains("compiler analysis callback reached; verification not performed"),
        "{output:?}"
    );
    assert!(fixture.directory.path().join("session.rmeta").is_file());
}

#[test]
fn typed_options_do_not_select_typed_mode_without_the_subcommand() {
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .args(["--crate-root", "input.rs"])
        .output()
        .expect("pass typed option to raw compiler mode");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(stderr(&output).contains("Unrecognized option"), "{output:?}");
    assert!(stderr(&output).contains("crate-root"), "{output:?}");
}

#[test]
fn selected_capture_keeps_unselected_unsupported_items_in_the_census() {
    let fixture = Capture::new(
        b"pub fn selected(value: u64) -> u64 { value }\n\
          pub fn unsupported(value: f64) -> f64 { value * 2.0 }\n",
    );
    let output = fixture.selected_command().output().expect("capture selected supported function");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(status(&output)["status"], "captured", "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert!(manifest.get("scope").is_none(), "{manifest}");
    assert_eq!(manifest["program"]["scope"]["kind"], "selected_unit");
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    let census = manifest["census"].as_array().expect("complete census");
    for (path, selected) in [("selected", true), ("unsupported", false)] {
        let item = census
            .iter()
            .find(|item| item["path"] == path)
            .expect("both function bodies are inventoried");
        assert_eq!(item["has_body"], true);
        assert_eq!(item["required"], true);
        assert_eq!(item["selected"], selected);
    }
    assert!(fixture.output.join("Captured.lean").is_file());
}

#[test]
fn whole_crate_capture_refuses_an_unsupported_function() {
    let fixture = Capture::new(
        b"pub fn selected(value: u64) -> u64 { value }\n\
          pub fn unsupported(value: f64) -> f64 { value * 2.0 }\n",
    );
    let output = fixture
        .command()
        .arg("--scope=crate")
        .output()
        .expect("capture crate with an unsupported function");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{output:?}");
    assert!(
        failure["unsupported"]
            .as_array()
            .expect("unsupported obligations")
            .iter()
            .any(|item| item["path"] == "unsupported"),
        "{failure}"
    );
    fixture.assert_no_capture_artifacts();
}

#[test]
fn source_hashes_bind_the_exact_crlf_input_bytes() {
    let source = b"pub fn selected(value: u64) -> u64 {\r\n    value\r\n}\r\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().expect("capture CRLF source input");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let files = manifest["source_files"].as_array().expect("source records");
    assert_eq!(files.len(), 1, "{manifest}");
    assert_eq!(files[0]["sha256"], sha256_hex(source));
    assert_eq!(files[0]["read_kind"], "text");
}

#[test]
fn typed_argument_and_compiler_failures_leave_no_capture_artifacts() {
    let fixture = Capture::new(b"pub fn selected() {}\n");
    let output = fixture
        .selected_command()
        .arg("--unknown-anneal-test-option")
        .output()
        .expect("run invalid typed arguments");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
    fixture.assert_no_capture_artifacts();

    for source in [
        b"pub fn selected( {\n".as_slice(),
        b"pub fn selected() -> u64 { \"wrong type\" }\n".as_slice(),
    ] {
        let fixture = Capture::new(source);
        let output =
            fixture.selected_command().output().expect("run typed capture with compiler errors");
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn metadata_failure_after_typed_analysis_prohibits_capture_artifacts() {
    let fixture = Capture::new(b"pub fn selected() {}\n");
    // The name is valid Rust but its metadata filename exceeds supported hosts'
    // filesystem component limit. This fails after typed analysis without
    // pre-creating an output directory that the publisher must now refuse.
    let output = fixture
        .command_with(&"m".repeat(256), true)
        .arg("--select=selected")
        .output()
        .expect("run typed capture with metadata output failure");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    fixture.assert_no_capture_artifacts();
}

#[cfg(unix)]
#[test]
fn typed_non_utf8_program_name_is_rejected_before_the_ice_hook() {
    use std::os::unix::{ffi::OsStringExt, process::CommandExt};

    let fixture = Capture::new(b"pub fn selected() {}\n");
    let output = fixture
        .selected_command()
        .arg0(std::ffi::OsString::from_vec(vec![0xff]))
        .env_remove("RUST_BACKTRACE")
        .output()
        .expect("run typed capture with non-UTF-8 program name");
    assert!(!output.status.success(), "{output:?}");
    assert!(stderr(&output).contains("compiler program name is not UTF-8"), "{output:?}");
    assert!(!stderr(&output).contains("panicked"), "{output:?}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn source_allowlist_is_required_and_enforced_for_modules() {
    let fixture = Capture::new(b"mod side;\npub fn selected(value: u64) -> u64 { value }\n");
    let side = fixture.directory.path().join("side.rs");
    std::fs::write(&side, "pub fn unselected() {}\n").unwrap();
    let output = fixture
        .command_with("session", false)
        .arg("--select=selected")
        .output()
        .expect("omit the source allowlist");
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(status(&output)["diagnostics"].to_string().contains("--source-file"));
    fixture.assert_no_capture_artifacts();

    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    // An undeclared ordinary module is absent to module resolution. Explicit
    // include reads are checked separately below so refusal remains required
    // even when rustc can recover from the loader's I/O error.
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("file not found for module"), "{output:?}");
    fixture.assert_no_capture_artifacts();

    let output = fixture.selected_command().arg("--source-file").arg(side).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["source_files"].as_array().unwrap().len(), 2);
}

#[test]
fn monomorphization_errors_outside_the_selected_body_prohibit_capture() {
    // The selected body's syntax is unchanged between the two cases. The
    // separate exported function makes ordinary code generation evaluate the
    // generic constant, so only the compiler-completion guard distinguishes it.
    for (argument, success) in [(0, false), (1, true)] {
        let source = format!(
            "pub fn selected(value: u64) -> u64 {{ value }}\n\
             fn generic<const N: usize>() {{ const {{ assert!(N > 0); }} }}\n\
             pub fn other() {{ generic::<{argument}>(); }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.success(), success, "{output:?}");
        if success {
            assert_eq!(status(&output)["status"], "captured", "{output:?}");
            assert_eq!(std::fs::read_dir(&fixture.output).unwrap().count(), 2);
        } else {
            assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
            assert!(stderr(&output).contains("E0080"), "{output:?}");
            fixture.assert_no_capture_artifacts();
            assert!(!fixture.output.exists());
        }
    }
}

#[test]
fn existing_destinations_are_refused_without_changing_their_contents() {
    for populated in [false, true] {
        let fixture = Capture::new(b"pub fn selected() {}\n");
        std::fs::create_dir(&fixture.output).unwrap();
        if populated {
            std::fs::write(fixture.output.join("caller-data"), b"preserve").unwrap();
        }
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(stdout(&output).contains("new output directory"), "{output:?}");
        fixture.assert_no_capture_artifacts();
        assert_eq!(std::fs::read_dir(&fixture.output).unwrap().count(), usize::from(populated));
        if populated {
            assert_eq!(std::fs::read(fixture.output.join("caller-data")).unwrap(), b"preserve");
        }
    }
}

#[cfg(unix)]
#[test]
fn existing_output_symlink_is_refused_without_touching_its_target() {
    let fixture = Capture::new(b"pub fn selected() {}\n");
    let target = fixture.directory.path().join("caller-directory");
    std::fs::create_dir(&target).unwrap();
    std::fs::write(target.join("caller-data"), b"preserve").unwrap();
    std::os::unix::fs::symlink(&target, &fixture.output).unwrap();
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(stdout(&output).contains("new output directory"), "{output:?}");
    assert_eq!(std::fs::read(target.join("caller-data")).unwrap(), b"preserve");
    assert_eq!(std::fs::read_dir(target).unwrap().count(), 1);
    assert!(std::fs::symlink_metadata(&fixture.output).unwrap().file_type().is_symlink());
}

#[test]
fn unicode_function_identity_is_data_in_the_captured_subject() {
    // The manifest keeps UTF-8 text while Lean receives numeric character data.
    // Check both representations at a non-ASCII boundary used by real names.
    let fixture = Capture::new("pub unsafe fn café() -> u64 { 0 }\n".as_bytes());
    let output = fixture
        .command()
        .arg("--select=café")
        .output()
        .expect("capture a Unicode function identity");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["bodies"][0]["identity"], "rust-path-v1::café");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(!lean.contains("café"));
    assert!(lean.contains("(_root_.Char.ofNat 233)"));
}

#[test]
fn function_identities_survive_unrelated_impl_insertion_and_reordering() {
    // Impl ordinals change when another impl is inserted. The same method name
    // on different self types must keep its own semantic owner in the key.
    let before = Capture::new(
        b"pub struct A; pub struct B;\n\
          impl A { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl B { pub unsafe fn entry() -> u64 { 0 } }\n",
    );
    let after = Capture::new(
        b"pub struct A; pub struct B; pub struct C;\n\
          impl C { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl B { pub unsafe fn entry() -> u64 { 0 } }\n\
          impl A { pub unsafe fn entry() -> u64 { 0 } }\n",
    );
    let identities = |fixture: &Capture| {
        let output = fixture
            .command()
            .args(["--select=A::entry", "--select=B::entry"])
            .output()
            .expect("capture selected associated functions");
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .map(|selected| {
                let index = selected["body_index"].as_u64().unwrap() as usize;
                (
                    selected["path"].as_str().unwrap().to_owned(),
                    manifest["program"]["bodies"][index]["identity"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    let expected = std::collections::BTreeMap::from([
        ("A::entry".to_owned(), "rust-path-v1::A::entry".to_owned()),
        ("B::entry".to_owned(), "rust-path-v1::B::entry".to_owned()),
    ]);
    assert_eq!(identities(&before), expected);
    assert_eq!(identities(&after), expected);
}

#[test]
fn trait_impl_identity_uses_the_semantic_owner() {
    // Trait members can share a name across impls. Their contract keys must
    // retain the self/trait owner rather than collapse to that member name.
    let fixture = Capture::new(
        b"pub struct A; pub struct B;\n\
          pub trait T { unsafe fn entry() -> u64; }\n\
          impl T for A { unsafe fn entry() -> u64 { 0 } }\n\
          impl T for B { unsafe fn entry() -> u64 { 0 } }\n",
    );
    let output = fixture
        .command()
        .args(["--select=<A as T>::entry", "--select=<B as T>::entry"])
        .output()
        .expect("capture selected trait-implementation functions");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let identities: std::collections::BTreeSet<_> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|body| body["identity"].as_str().unwrap())
        .collect();
    assert_eq!(
        identities,
        std::collections::BTreeSet::from([
            "rust-path-v1::<A as T>::entry",
            "rust-path-v1::<B as T>::entry",
        ])
    );
}

#[test]
fn cfg_values_are_literals_not_response_files() {
    // Keep the response file outside the declared source inventory. Expansion
    // would inject `injected`, bypassing this source's compilation guard while
    // the capture manifest still reported the original @path as its cfg.
    const SOURCE: &[u8] = b"#[cfg(not(injected))]\ncompile_error!(\"missing declared cfg\");\npub fn selected() -> u64 { 0 }\n";
    let external = tempfile::tempdir().unwrap();
    let response = external.path().join("compiler-flags.rsp");
    std::fs::write(&response, b"dummy\n--cfg\ninjected\n").unwrap();
    for path in [response, external.path().join("missing.rsp")] {
        let fixture = Capture::new(SOURCE);
        let cfg = format!("@{}", path.to_str().unwrap());
        let output = fixture.selected_command().arg(format!("--cfg={cfg}")).output().unwrap();
        assert!(
            !output.status.success(),
            "cfg response path was accepted:\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
        assert_eq!(status(&output)["status"], "compiler_failed");
        // Both an existing response and a nonexistent path must reach rustc's
        // cfg parser. A response-file read would instead load extra flags or
        // produce an argument-file I/O error before cfg parsing.
        assert!(stderr(&output).contains("invalid `--cfg` argument"));
        assert!(!stderr(&output).contains("failed to load argument file"));
        fixture.assert_no_capture_artifacts();
    }

    // Preserve ordinary flag and quoted-string cfgs, including @ inside a
    // legitimate string value. Rustc remains the authority for cfg grammar.
    let fixture = Capture::new(SOURCE);
    let output = fixture
        .selected_command()
        .arg("--cfg=injected")
        .arg(r#"--cfg=feature="@literal""#)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(
        fixture.manifest()["configuration"]["cfg"],
        serde_json::json!([r#"feature="@literal""#, "injected"])
    );
}

// Compare complete artifacts, not only exit status: an ambient file must not
// silently change the compiler census, captured body, or recorded read set.
fn capture_pair(fixture: &Capture) -> [Vec<u8>; 2] {
    ["capture.json", "Captured.lean"].map(|name| {
        std::fs::read(fixture.output.join(name)).expect("read successful capture artifact")
    })
}

#[test]
fn declared_namespace_hides_ambient_module_alternatives() {
    let mut fixture = Capture::new(b"mod side;\npub fn selected() -> u64 { 0 }\n");
    let side = fixture.directory.path().join("side.rs");
    let secondary = fixture.directory.path().join("side/mod.rs");
    std::fs::write(&side, "pub fn other() {}\n").unwrap();
    let output = fixture.selected_command().arg("--source-file").arg(&side).output().unwrap();
    assert!(output.status.success(), "initial declared module: {output:?}");
    let expected = capture_pair(&fixture);

    std::fs::create_dir(secondary.parent().unwrap()).unwrap();
    std::fs::write(&secondary, "pub fn ambient() {}\n").unwrap();
    fixture.output = fixture.directory.path().join("with-ambient-file");
    let output = fixture.selected_command().arg("--source-file").arg(&side).output().unwrap();
    assert!(output.status.success(), "undeclared alternative changed compilation: {output:?}");
    assert_eq!(capture_pair(&fixture), expected);

    // Declaring both names deliberately changes the configured compilation.
    // Hiding all module probes would miss rustc's required ambiguity error.
    fixture.output = fixture.directory.path().join("both-declared");
    let output = fixture
        .selected_command()
        .arg("--source-file")
        .arg(&side)
        .arg("--source-file")
        .arg(&secondary)
        .output()
        .unwrap();
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    assert!(stderr(&output).contains("found at both"), "{output:?}");
    fixture.assert_no_capture_artifacts();

    fixture.output = fixture.directory.path().join("secondary-declared");
    let output = fixture.selected_command().arg("--source-file").arg(&secondary).output().unwrap();
    assert!(output.status.success(), "declared secondary module: {output:?}");
    assert_eq!(fixture.manifest()["source_files"].as_array().unwrap().len(), 2);

    #[cfg(unix)]
    {
        // Target membership alone would expose this unlisted alias and restore
        // the same hidden ambiguity, despite the target's declared bytes.
        std::fs::remove_file(&secondary).unwrap();
        std::os::unix::fs::symlink(&side, &secondary).unwrap();
        fixture.output = fixture.directory.path().join("with-ambient-alias");
        let output = fixture.selected_command().arg("--source-file").arg(&side).output().unwrap();
        assert!(output.status.success(), "undeclared alias changed compilation: {output:?}");
        assert_eq!(capture_pair(&fixture), expected);
    }
}

#[test]
fn declared_namespace_preserves_parent_paths_and_hides_missing_prefixes() {
    let mut fixture = Capture::new(b"pub fn selected() -> u64 { 0 }\n");
    let sub = fixture.directory.path().join("sub");
    std::fs::create_dir(&sub).unwrap();
    fixture.source = sub.join("input.rs");
    std::fs::write(
        &fixture.source,
        "#[path=\"../shared.rs\"] mod shared;\npub fn selected() -> u64 { 0 }\n",
    )
    .unwrap();
    let shared = fixture.directory.path().join("shared.rs");
    std::fs::write(&shared, "pub fn other() {}\n").unwrap();
    let output = fixture.selected_command().arg("--source-file").arg(&shared).output().unwrap();
    assert!(output.status.success(), "declared ancestor ../ path: {output:?}");

    // A canceled directory still has to exist in the declared namespace. The
    // answer must stay the same when the ambient directory appears later.
    std::fs::write(
        &fixture.source,
        "#[path=\"missing/../../shared.rs\"] mod shared;\npub fn selected() -> u64 { 0 }\n",
    )
    .unwrap();
    for present in [false, true] {
        if present {
            std::fs::create_dir(sub.join("missing")).unwrap();
        }
        fixture.output = fixture.directory.path().join(format!("missing-prefix-{present}"));
        let output = fixture.selected_command().arg("--source-file").arg(&shared).output().unwrap();
        assert!(!output.status.success(), "ambient prefix admitted: {output:?}");
        assert!(stdout(&output).contains("undeclared compiler read"), "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn declared_namespace_guards_text_and_binary_include_reads() {
    let mut fixture = Capture::new(
        b"const TEXT: &str = include_str!(\"text.txt\");\n\
        const BINARY: &[u8] = include_bytes!(\"binary.dat\");\n\
        pub fn selected() -> u64 { 0 }\n",
    );
    let text = fixture.directory.path().join("text.txt");
    let binary = fixture.directory.path().join("binary.dat");
    std::fs::write(&text, b"line one\r\nline two\r\n").unwrap();
    std::fs::write(&binary, [0, 255, 13, 10]).unwrap();
    let output = fixture
        .selected_command()
        .arg("--source-file")
        .arg(&text)
        .arg("--source-file")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(output.status.success(), "declared text/binary include: {output:?}");
    let sources = fixture.manifest()["source_files"].as_array().unwrap().clone();
    for (path, bytes, kind) in [
        (&text, std::fs::read(&text).unwrap(), "binary"),
        (&binary, std::fs::read(&binary).unwrap(), "binary"),
    ] {
        let entry = sources.iter().find(|entry| entry["path"] == path.to_str().unwrap()).unwrap();
        assert_eq!(entry["sha256"], sha256_hex(&bytes));
        assert_eq!(entry["read_kind"], kind);
    }
    fixture.output = fixture.directory.path().join("undeclared-include");
    let output = fixture.selected_command().arg("--source-file").arg(&text).output().unwrap();
    assert_eq!(status(&output)["status"], "unsupported", "{output:?}");
    assert!(stdout(&output).contains("undeclared compiler read"), "{output:?}");
    fixture.assert_no_capture_artifacts();

    #[cfg(unix)]
    {
        let alias = fixture.directory.path().join("text-alias.txt");
        std::os::unix::fs::symlink(&text, &alias).unwrap();
        std::fs::write(&fixture.source,
            "const TEXT: &str = include_str!(\"text-alias.txt\");\npub fn selected() -> u64 { 0 }\n").unwrap();
        fixture.output = fixture.directory.path().join("undeclared-include-alias");
        let output = fixture.selected_command().arg("--source-file").arg(&text).output().unwrap();
        assert!(!output.status.success(), "undeclared read alias admitted: {output:?}");
        assert!(stdout(&output).contains("undeclared compiler read"), "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[cfg(unix)]
#[test]
fn inputs_through_a_moving_symlink_capture_one_resolved_snapshot() {
    use std::os::unix::fs::symlink;

    // Two snapshots of a two-file crate that differ only in `sub.rs`, reached
    // through `current`, as with a symlink that is atomically retargeted.
    let mut fixture = Capture::new(b"");
    let base = fixture.directory.path().canonicalize().unwrap();
    for (snapshot, value) in [("snap_v1", 1), ("snap_v2", 2)] {
        let src = base.join(snapshot).join("src");
        std::fs::create_dir_all(&src).unwrap();
        std::fs::write(src.join("lib.rs"), "mod sub;\npub fn selected() -> u64 { sub::value() }\n")
            .unwrap();
        std::fs::write(src.join("sub.rs"), format!("pub fn value() -> u64 {{ {value} }}\n"))
            .unwrap();
    }
    let current = base.join("current");
    symlink("snap_v1", &current).unwrap();
    let path_str = |path: PathBuf| path.to_str().unwrap().to_owned();
    let v1_sub_sha = sha256_hex(&std::fs::read(base.join("snap_v1/src/sub.rs")).unwrap());
    let v2_sub_sha = sha256_hex(&std::fs::read(base.join("snap_v2/src/sub.rs")).unwrap());

    // `--crate-root` and `--source-file` name the same file through the link.
    // rustc receives the resolved crate root, so `mod sub;` resolves inside
    // the snapshot, and the manifest names only resolved paths.
    fixture.source = current.join("src/lib.rs");
    let sub = current.join("src/sub.rs");
    let output = fixture.selected_command().arg("--source-file").arg(&sub).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let configuration = &manifest["configuration"];
    assert_eq!(configuration["crate_root"], path_str(base.join("snap_v1/src/lib.rs")));
    assert_eq!(
        configuration["declared_source_files"],
        serde_json::json!([
            path_str(base.join("snap_v1/src/lib.rs")),
            path_str(base.join("snap_v1/src/sub.rs")),
        ])
    );
    let sources = manifest["source_files"].as_array().unwrap();
    assert_eq!(sources.len(), 2, "{sources:?}");
    let sub_entry = sources
        .iter()
        .find(|entry| entry["path"] == path_str(base.join("snap_v1/src/sub.rs")))
        .unwrap();
    assert_eq!(sub_entry["sha256"], v1_sub_sha);

    // A `--source-root` reached through the same link resolves into the same
    // snapshot, so the crate root and sources normalize under it.
    fixture.output = base.join("output-source-root");
    let output = fixture
        .selected_command()
        .arg("--source-file")
        .arg(&sub)
        .arg("--source-root")
        .arg(&current)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["configuration"]["crate_root"], "src/lib.rs");

    // Resolution happens once per invocation: after the link moves, the next
    // capture reads the new snapshot.
    symlink("snap_v2", base.join("next")).unwrap();
    std::fs::rename(base.join("next"), &current).unwrap();
    fixture.output = base.join("output-v2");
    let output = fixture.selected_command().arg("--source-file").arg(&sub).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["configuration"]["crate_root"], path_str(base.join("snap_v2/src/lib.rs")));
    let sources = manifest["source_files"].as_array().unwrap();
    let sub_entry = sources
        .iter()
        .find(|entry| entry["path"] == path_str(base.join("snap_v2/src/sub.rs")))
        .unwrap();
    assert_eq!(sub_entry["sha256"], v2_sub_sha);

    // An undeclared sibling module stays absent through the link.
    fixture.output = base.join("output-undeclared-sub");
    let output = fixture.selected_command().output().unwrap();
    assert!(!output.status.success(), "undeclared sibling admitted: {output:?}");
    fixture.assert_no_capture_artifacts();

    // A crate root that resolves outside the declared files fails before the
    // compiler runs. This is what a link that moved between resolving
    // `--crate-root` and resolving `--source-file` would produce, and also
    // covers an undeclared crate root and a directory crate root.
    for (name, crate_root) in
        [("other-snapshot", base.join("snap_v1/src/lib.rs")), ("directory", current.join("src"))]
    {
        fixture.source = crate_root.clone();
        fixture.output = base.join(format!("output-{name}"));
        let output = fixture
            .command_with("session", false)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(current.join("src/lib.rs"))
            .arg("--source-file")
            .arg(&sub)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        assert_eq!(status(&output)["status"], "unsupported", "{name}: {output:?}");
        let expected = format!(
            "--crate-root is not a declared --source-file: {}",
            crate_root.canonicalize().unwrap().display()
        );
        assert!(stdout(&output).contains(&expected), "{name}: {output:?}");
        fixture.assert_no_capture_artifacts();
    }

    // A missing crate root fails during resolution.
    fixture.source = current.join("src/missing.rs");
    fixture.output = base.join("output-missing");
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
    fixture.assert_no_capture_artifacts();
}

#[cfg(unix)]
#[test]
fn non_utf8_output_destinations_fail_before_publication_and_remain_retryable() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt};

    for form in ["final", "ancestor", "relative", "symlink"] {
        let mut fixture = Capture::new(b"pub fn selected() -> u64 { 0 }\n");
        let non_utf8 = OsString::from_vec(b"output-\xff".to_vec());
        let native_parent = fixture.directory.path().join(&non_utf8);
        let mut cwd = fixture.directory.path().to_path_buf();
        let destination = if form == "final" {
            fixture.directory.path().join(&non_utf8)
        } else {
            std::fs::create_dir(&native_parent).unwrap();
            native_parent.join("output")
        };
        fixture.output = match form {
            "relative" => {
                // A UTF-8 argv spelling can resolve through a native cwd.
                cwd = native_parent.clone();
                PathBuf::from("output")
            }
            "symlink" => {
                // The publisher canonicalizes parents. Its returned receipt
                // path must be checked, not just the UTF-8 symlink spelling.
                let alias = fixture.directory.path().join("alias");
                std::os::unix::fs::symlink(&native_parent, &alias).unwrap();
                alias.join("output")
            }
            _ => destination.clone(),
        };
        for attempt in 0..2 {
            let output = fixture.selected_command().current_dir(&cwd).output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{form}/{attempt}: {output:?}");
            assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
            assert!(
                !destination.exists(),
                "failed receipt left a published destination ({form}/{attempt}): {output:?}"
            );
            assert!(
                stdout(&output).contains("output destination must be UTF-8"),
                "{form}/{attempt}: {output:?}"
            );
            assert!(output.stderr.is_empty(), "{form}/{attempt}: {output:?}");
            let parent = destination.parent().unwrap();
            assert!(std::fs::read_dir(parent).unwrap().all(|entry| {
                !entry.unwrap().file_name().to_string_lossy().starts_with(".anneal-capture-")
            }));
        }
        // Refusal reserves no output name and leaves the source usable. A
        // corrected UTF-8 destination can publish the complete pair normally.
        fixture.output = fixture.directory.path().join("valid-output");
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{form}: {output:?}");
        assert_eq!(status(&output)["status"], "captured");
        assert_eq!(std::fs::read_dir(&fixture.output).unwrap().count(), 2);
    }
}

#[test]
fn captured_safety_bits_follow_safe_and_unsafe_declarations() {
    let fixture = Capture::new(
        b"pub fn safe_entry() -> u64 { 0 }\n\
          pub unsafe fn unsafe_entry() -> u64 { 0 }\n",
    );
    let output =
        fixture.command().args(["--select=safe_entry", "--select=unsafe_entry"]).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 2);
    for (identity, expected) in
        [("rust-path-v1::safe_entry", false), ("rust-path-v1::unsafe_entry", true)]
    {
        let body = bodies.iter().find(|body| body["identity"] == identity).unwrap();
        assert_eq!(body["is_unsafe"], expected, "{body}");
    }
}

#[test]
fn enum_representations_follow_admitted_zst_and_scalar_tag_rules() {
    let empty_source = b"pub enum Empty {}\npub fn selected(x: Empty) -> u64 { match x {} }\n";
    for crate_scope in [false, true] {
        let fixture = Capture::new(empty_source);
        let mut cmd = if crate_scope {
            let mut cmd = fixture.command();
            cmd.arg("--scope=crate");
            cmd
        } else {
            fixture.selected_command()
        };
        let output = cmd.output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        assert_eq!(manifest["program"]["mir_profile_version"], 1, "{manifest}");
        let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
        assert_eq!(ty["kind"], "never", "{ty}");
    }

    let repr_single =
        b"#[repr(isize)]\npub enum ReprSingle { Only = 7 }\npub fn selected(x: ReprSingle) -> isize { match x { ReprSingle::Only => 7 } }\n";
    let fixture = Capture::new(repr_single);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["discr_width"], "isize", "{ty}");
    assert_eq!(ty["discr_signed"], true, "{ty}");
    assert_eq!(ty["tag_repr"]["kind"], "scalar", "{ty}");
    assert_eq!(ty["tag_repr"]["width"], "i64", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["7"]), "{ty}");

    let zst_single =
        b"pub enum Single { Only = 42 }\npub fn selected(x: Single) -> isize { match x { Single::Only => 42 } }\n";
    let fixture = Capture::new(zst_single);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["tag_repr"]["kind"], "zero_sized", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["42"]), "{ty}");

    let repr_u8 = b"#[repr(u8)]\npub enum ExplicitU8 { Ten = 10, Twenty = 20 }\npub fn selected(x: ExplicitU8) -> u8 { match x { ExplicitU8::Ten => 10, ExplicitU8::Twenty => 20 } }\n";
    let fixture = Capture::new(repr_u8);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["discr_width"], "i8", "{ty}");
    assert_eq!(ty["discr_signed"], false, "{ty}");
    assert_eq!(ty["tag_repr"]["width"], "i8", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["10", "20"]), "{ty}");

    let empty_crate = Capture::new(b"");
    let output = empty_crate.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("captured program contains no executable bodies"),
        "{failure}"
    );
    empty_crate.assert_no_capture_artifacts();
}

#[test]
fn negative_isize_enum_discriminants_are_captured_as_64_bit_twos_complement() {
    let source = b"\
        #[repr(isize)]\n\
        pub enum Signed {\n\
            Neg = -1,\n\
            Zero = 0,\n\
            Pos = 1,\n\
        }\n\
        pub fn selected(s: Signed) -> isize {\n\
            match s {\n\
                Signed::Neg => -1,\n\
                Signed::Zero => 0,\n\
                Signed::Pos => 1,\n\
            }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().expect("capture signed repr(isize) enum");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let discriminants = manifest["program"]["bodies"][0]["local_tys"][1]["discriminants"]
        .as_array()
        .expect("enum discriminants");
    let values: Vec<&str> =
        discriminants.iter().map(|v| v.as_str().expect("decimal string discriminant")).collect();
    assert_eq!(values, vec!["18446744073709551615", "0", "1"]);
    let lean =
        std::fs::read_to_string(fixture.output.join("Captured.lean")).expect("read Captured.lean");
    assert!(
        lean.contains("[18446744073709551615, 0, 1]"),
        "expected 64-bit two's-complement discriminant list in Captured.lean:\n{lean}"
    );
}

#[test]
fn retag_flags_are_recorded_on_scalar_use_and_reference_assignments_are_refused() {
    let scalar_fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let output = scalar_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = scalar_fixture.manifest();
    let stmt = &manifest["program"]["bodies"][0]["blocks"][0]["statements"][0];
    assert_eq!(stmt["value"]["kind"], "use", "{stmt}");
    assert_eq!(stmt["value"]["with_retag"], true, "{stmt}");
    let lean = std::fs::read_to_string(scalar_fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.Rvalue.use"), "{lean}");
    assert!(!lean.contains("Rvalue.unsupported"), "{lean}");

    let ref_fixture = Capture::new(b"pub fn selected(x: &u64) -> &u64 { x }\n");
    let output = ref_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(ref_fixture.manifest()["program"]["mir_profile_version"], 2);
    let ref_lean = std::fs::read_to_string(ref_fixture.output.join("Captured.lean")).unwrap();
    assert!(ref_lean.contains("Trusted.MirAst.Rvalue.useRetag"), "{ref_lean}");

    let unsupported_ref = Capture::new(b"pub fn selected(x: &mut str) -> &mut str { x }\n");
    let output = unsupported_ref.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "unsupported", "{output:?}");
    unsupported_ref.assert_no_capture_artifacts();
}

#[test]
fn tuple_aggregate_empty() {
    let fixture = Capture::new(b"pub fn selected() -> () { let x = (); x }\n");
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.Rvalue.aggregateTuple [])"), "{lean}");
}

#[test]
fn tuple_aggregate_non_empty() {
    // `(int, bool)` stays `ir::Ty::Tuple` (`OverflowPair`), so constructing it
    // emits `Rvalue.aggregateTuple`; owned non-overflow primitive tuples such
    // as `(u64, u64)` lower to layout-verified synthetic structs
    // (`Rvalue.aggregateStruct`).
    let overflow_fixture =
        Capture::new(b"pub fn selected(x: u64, b: bool) -> (u64, bool) { (x, b) }\n");
    let overflow_output = overflow_fixture.selected_command().output().unwrap();
    assert!(overflow_output.status.success(), "{overflow_output:?}");
    assert_eq!(overflow_fixture.manifest()["program"]["mir_profile_version"], 2);
    let overflow_lean =
        std::fs::read_to_string(overflow_fixture.output.join("Captured.lean")).unwrap();
    assert!(overflow_lean.contains("Trusted.MirAst.Rvalue.aggregateTuple"), "{overflow_lean}");

    let pair_fixture = Capture::new(b"pub fn selected(x: u64) -> (u64, u64) { (x, x) }\n");
    let pair_output = pair_fixture.selected_command().output().unwrap();
    assert!(pair_output.status.success(), "{pair_output:?}");
    assert_eq!(pair_fixture.manifest()["program"]["mir_profile_version"], 2);
    let pair_lean = std::fs::read_to_string(pair_fixture.output.join("Captured.lean")).unwrap();
    assert!(pair_lean.contains("Trusted.MirAst.Rvalue.aggregateStruct"), "{pair_lean}");
}

#[test]
fn whole_crate_admits_pure_anon_consts_and_refuses_unsafe_or_call_anon_consts() {
    // Implicit-discriminant fieldless enums and pure literal/negated-literal
    // explicit fieldless enum discriminants capture cleanly in crate scope.
    for (name, source) in [
        (
            "implicit_enums",
            b"pub enum E { A, B }\n\
              pub enum Single { Only }\n\
              pub fn tag(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n\
              pub fn match_single(v: Single) -> u8 { match v { Single::Only => 1 } }\n"
                .as_slice(),
        ),
        (
            "explicit_u8_literal",
            b"#[repr(u8)]\n\
              pub enum ExplicitU8 { Ten = 10, Twenty = 20 }\n\
              pub fn tag(x: ExplicitU8) -> u8 {\n\
                  match x { ExplicitU8::Ten => 10, ExplicitU8::Twenty => 20 }\n\
              }\n"
            .as_slice(),
        ),
        (
            "explicit_negative_literal",
            b"pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
              pub fn read_discr(v: NarrowSigned) -> isize {\n\
                  match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
              }\n"
            .as_slice(),
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let manifest = fixture.manifest();
        assert_eq!(manifest["schema_version"], 5, "{name}");
    }

    // Pure arithmetic array-length `AnonConst` (`2 + 2`) is admitted: simple
    // `[0u8; 2 + 2]` `.len()` bodies capture in crate scope, while an array of
    // references (`[&u8; 2 + 2]`) still fails closed on the unsupported element
    // type rather than on `AnonConst`.
    let array_ok_fixture =
        Capture::new(b"pub fn len_only() -> usize { let a = [0u8; 2 + 2]; a.len() }\n");
    let array_ok_out = array_ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(array_ok_out.status.success(), "{array_ok_out:?}");

    let array_len_fixture = Capture::new(
        b"pub fn len_only<'a>(x: &'a u8) -> usize { let a = [x; 2 + 2]; a.len() }\n",
    );
    let array_len_out = array_len_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(array_len_out.status.code(), Some(1), "{array_len_out:?}");
    let array_len_failure = status(&array_len_out);
    assert_eq!(array_len_failure["status"], "unsupported", "{array_len_failure}");
    assert!(
        !array_len_failure.to_string().contains("AnonConst")
            && array_len_failure
                .to_string()
                .contains("outside the Profile v2 type fragment"),
        "{array_len_failure}"
    );
    array_len_fixture.assert_no_capture_artifacts();

    // Whole-crate scope continues to refuse `DefKind::AnonConst` items with
    // calls, `unsafe` blocks, external constants, or nested items fail-closed.
    let refused_anon_const_cases: &[(&str, &[u8])] = &[
        (
            "nested_array_in_discr",
            b"pub enum Nested { A = [0u8; 1].len() as isize, B = 2 }\n\
              pub fn tag(x: Nested) -> isize { match x { Nested::A => 1, Nested::B => 2 } }\n",
        ),
        (
            "const_unsafe_fn_call",
            b"const unsafe fn h(x: isize) -> isize { x }\n\
              pub enum E { A = unsafe { h(3) }, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "const_fn_call",
            b"const fn helper() -> isize { 5 }\n\
              pub enum E { A = helper(), B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "external_size_of_call",
            b"pub enum E { A = core::mem::size_of::<usize>() as isize, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "unsafe_block_literal",
            b"pub enum E { A = unsafe { 1 }, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "external_const_ref",
            b"pub enum E { A = isize::MAX, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "nested_const_unsafe_fn",
            b"pub enum E {\n\
                  A = {\n\
                      const unsafe fn h(x: isize) -> isize { x }\n\
                      unsafe { h(3) }\n\
                  },\n\
                  B = 7,\n\
              }\n",
        ),
        (
            "nested_type_alias",
            b"pub enum E {\n\
                  A = {\n\
                      type Alias = isize;\n\
                      3 as Alias\n\
                  },\n\
                  B = 7,\n\
              }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "nested_mod_fn",
            b"pub enum E {\n\
                  A = {\n\
                      mod m { pub fn f() -> u8 { 0 } }\n\
                      3\n\
                  },\n\
                  B = 7,\n\
              }\n",
        ),
    ];
    for (name, source) in refused_anon_const_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("whole-crate obligation is unsupported: AnonConst"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // A payload enum with explicit discriminants is a payload enum whose
    // direct tag holds those discriminants.
    let payload_enum = b"\
        #[repr(u8)]\n\
        pub enum WithPayload { A = 1, B(u8) = 2 }\n\
        pub fn get(w: &WithPayload) -> u8 { match w { WithPayload::A => 0, WithPayload::B(x) => *x } }\n";
    let fixture = Capture::new(payload_enum);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("AdtTagEncoding.direct"), "{lean}");
    assert!(lean.contains("[1, 2]"), "{lean}");
}

#[test]
fn selected_unit_captures_explicit_fieldless_enum_discriminants_and_variant_aggregates() {
    // Default-repr narrow signed enum (`discr = isize`, `tag = i8`): in
    // `selected_unit` scope, `rustc`'s evaluated discriminants record the
    // 64-bit two's-complement discriminant alongside the signed 8-bit tag.
    let default_narrow = b"\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        pub fn read_discr(v: NarrowSigned) -> isize {\n\
            match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
        }\n";
    let fixture = Capture::new(default_narrow);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.scalar Trusted.MirAst.IntWidth.i8 true"), "{lean}");
    assert!(lean.contains("[18446744073709551615, 1]"), "{lean}");

    // `#[repr(i8)]` fieldless enum records 8-bit signed tag and 8-bit
    // discriminants `[255, 1]`.
    let repr_i8 = b"\
        #[repr(i8)]\n\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        pub fn read_discr(v: NarrowSigned) -> isize {\n\
            match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
        }\n";
    let fixture = Capture::new(repr_i8);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.scalar Trusted.MirAst.IntWidth.i8 true"), "{lean}");
    assert!(lean.contains("[255, 1]"), "{lean}");

    // 1-variant ZST fieldless enum with explicit discriminant captures cleanly
    // in `selected_unit` scope with `EnumTagRepr.zeroSized`.
    let single_zst = b"\
        pub enum SingleExplicit { Only = 42 }\n\
        pub fn read_discr(v: SingleExplicit) -> isize {\n\
            match v { SingleExplicit::Only => 42 }\n\
        }\n";
    let fixture = Capture::new(single_zst);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.zeroSized"), "{lean}");
    assert!(lean.contains("[42]"), "{lean}");

    // Constructing a local fieldless enum's variant is
    // `Rvalue.aggregateAdtEnum` at the `.enum` type with the variant index
    // (not the discriminant) and no operands, for a direct tag and for a
    // 1-variant ZST alike.
    let variant_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "direct_narrow_signed_aggregate",
            b"#[repr(i8)]\n\
              pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
              pub fn make() -> NarrowSigned { NarrowSigned::Neg }\n",
            &["--select=make"],
            " 0 [])",
        ),
        (
            "direct_shifted_discr_aggregate",
            b"#[repr(u8)]\n\
              pub enum Shifted { A = 10, B = 20 }\n\
              pub fn make() -> Shifted { Shifted::B }\n",
            &["--select=make"],
            " 1 [])",
        ),
        (
            "direct_single_zst_aggregate",
            b"pub enum Single { Only }\n\
              pub fn make() -> Single { Single::Only }\n",
            &["--scope=crate"],
            " 0 [])",
        ),
    ];
    for (name, source, scope_args, variant) in variant_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().args(*scope_args).output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        let (_, aggregate) = lean
            .split_once("Rvalue.aggregateAdtEnum")
            .unwrap_or_else(|| panic!("{name}: missing aggregate: {lean}"));
        let aggregate = &aggregate[..aggregate.find(variant).unwrap_or_else(|| {
            panic!("{name}: expected variant {variant:?}: {lean}")
        })];
        // The aggregate names the enum's type definition (`abbrev ty_<k>`).
        let rhs = aggregate
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .find(|w| w.starts_with("ty_"))
            .map(|name| ty_def_rhs(&lean, name))
            .unwrap_or_else(|| panic!("{name}: no type definition: {lean}"));
        assert!(rhs.starts_with("(Trusted.MirAst.MirTy.enum "), "{name}: {lean}");
    }

    // Aggregates other than `()`, `core::cmp::Ordering`, admitted structs,
    // payload enums, and local fieldless enums (`AggregateKind::Adt`),
    // including non-local enums, must all fail closed.
    let refused_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "non_local_enum",
            b"pub fn f(x: core::sync::atomic::Ordering) -> core::sync::atomic::Ordering { x }\n",
            &["--scope=crate"],
            "unsupported type",
        ),
    ];
    for (name, source, scope_args, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().args(*scope_args).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn intrinsic_fallback_bodies_are_refused_in_selected_and_crate_scope() {
    // On normal crates, `#![feature(intrinsics)]` is refused before macro
    // expansion by the closed positive feature allowlist.
    let source = b"#![feature(intrinsics)]\n\
        #![allow(internal_features)]\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    for scope in ["--select=unreachable", "--scope=crate"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{scope}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{scope}: {failure}");
        assert!(
            failure.to_string().contains("#![feature(intrinsics)] is unsupported"),
            "{scope}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Under `--stdlib-crate=core` (where `intrinsics` is in the pinned
    // allowlist), `extract::body` still refuses `#[rustc_intrinsic]` fallback
    // bodies directly: rustc lowers calls to `Unreachable`, so capturing the
    // benign loop fallback body would verify code no caller executes.
    let core_intrinsic = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unreachable() -> ! { loop {} }\n";
    let fixture = Capture::new(core_intrinsic);
    let output = fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=unreachable"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("intrinsic `unreachable` is unsupported"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn entry_conditions_outside_the_scalar_model_are_refused() {
    // Each selected body is otherwise admissible scalar MIR, so the refusal
    // must come from its entry condition (or the closed feature allowlist for
    // `c_variadic`, with `signature.c_variadic()` retained as defense in
    // depth).
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "generic",
            b"pub fn selected<T>(value: u64) -> u64 { value }\n",
            "generic functions require quantified instantiation obligations",
        ),
        (
            "extern_c",
            b"pub extern \"C\" fn selected(value: u64) -> u64 { value }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "c_variadic",
            b"#![feature(c_variadic)]\n\
              pub unsafe extern \"C\" fn selected(value: i32, mut args: ...) -> i32 { value }\n",
            "#![feature(c_variadic)] is unsupported during capture",
        ),
        (
            "target_feature",
            b"#[target_feature(enable = \"avx2\")]\n\
              pub fn selected(value: u64) -> u64 { value }\n",
            "target-feature entry obligations are unsupported",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

// Closed where-clauses on definitions without generic parameters, such as
// `where Self: Sized` on a method of an impl for a concrete type. Capture
// admits them only when trait solving proves every bound outright.

const CLOSED_SELF_SIZED_IMPL: &[u8] = b"pub trait Tr { fn only() where Self: Sized; }\n\
    pub struct S;\n\
    impl Tr for S { fn only() where Self: Sized {} }\n\
    pub fn selected(x: u32) -> u32 { <S as Tr>::only(); x }\n";

#[test]
fn closed_where_clauses_on_non_generic_definitions_are_admitted() {
    let selected_cases: &[(&str, &[u8], &str)] = &[
        ("free fn", b"pub fn selected(x: u32) -> u32 where u32: Copy { x }\n", "selected"),
        // `'a` is late-bound, so it is not a generic parameter of `selected`.
        (
            "late-bound lifetime",
            b"pub fn selected<'a>(x: &'a u32) -> u32 where u32: Copy { *x }\n",
            "selected",
        ),
        ("call of impl method", CLOSED_SELF_SIZED_IMPL, "selected"),
        ("impl method root", CLOSED_SELF_SIZED_IMPL, "<S as Tr>::only"),
    ];
    for (name, source, root) in selected_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
        assert_eq!(status(&output)["status"], "captured", "{name}");
    }
    // The call reaches the impl method's body as a definition-keyed callee.
    let fixture = Capture::new(CLOSED_SELF_SIZED_IMPL);
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let bodies = fixture.lean_source().lines().filter(|line| line.starts_with("def body_")).count();
    assert_eq!(bodies, 2, "{}", fixture.lean_source());
    // Whole-crate capture requires every body, including the impl method.
    let fixture = Capture::new(CLOSED_SELF_SIZED_IMPL);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "whole crate: {output:?}");
}

#[test]
fn where_clauses_that_are_not_closed_proven_trait_bounds_are_refused() {
    let trivial_bounds: &[&str] = &["--allow-unstable-feature=trivial_bounds"];
    let refused_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "unsatisfiable bound",
            b"#![feature(trivial_bounds)]\n\
              pub struct NotCopy;\n\
              pub fn selected(x: u32) -> u32 where NotCopy: Copy { x }\n",
            trivial_bounds,
            "closed bound trait or well-formedness predicates unsatisfied",
        ),
        (
            "outlives bound",
            b"pub fn selected(x: u32) -> u32 where u32: 'static { x }\n",
            &[],
            "is not a closed positive trait predicate",
        ),
        (
            "trait bound naming a region",
            b"pub fn selected(x: u32) -> u32 where &'static u32: Copy { x }\n",
            &[],
            "is not a closed positive trait predicate",
        ),
        (
            "trait bound with a nested late-bound region",
            b"pub fn selected(x: u32) -> u32 where fn(&u32): Copy { x }\n",
            &[],
            "is not a closed positive trait predicate",
        ),
        (
            "bound in an impl with an early-bound lifetime",
            b"pub struct S<'a>(pub &'a u32);\n\
              impl<'a> S<'a> { pub fn selected(x: u32) -> u32 where u32: Copy { x } }\n",
            &["--scope=crate"],
            "functions with generic or lifetime bounds are unsupported",
        ),
    ];
    for (name, source, args, expected) in refused_cases {
        let fixture = Capture::new(source);
        let mut command = fixture.command();
        if !args.iter().any(|arg| arg.starts_with("--scope=")) {
            command.arg("--select=selected");
        }
        let output = command.args(*args).output().unwrap();
        assert_refused(name, &fixture, &output, expected);
        let failure = status(&output);
        assert!(
            failure["status"] == "unsupported" && failure.to_string().contains(expected),
            "{name}: {failure}"
        );
    }
    // A closed bound whose solving overflows (the only way a closed goal is
    // ambiguous) never reaches capture: `rustc` rejects the crate even under
    // `trivial_bounds`. Capture's own refusal of ambiguous obligations is
    // defense in depth.
    let overflowing = Capture::new(
        b"#![feature(trivial_bounds)]\n\
          #![recursion_limit = \"16\"]\n\
          pub struct W<T>(T);\n\
          pub trait Tr {}\n\
          impl<T> Tr for T where W<T>: Tr {}\n\
          pub fn selected(x: u32) -> u32 where u8: Tr { x }\n",
    );
    let output = overflowing.selected_command().args(trivial_bounds).output().unwrap();
    assert_refused("overflowing bound", &overflowing, &output, "rustc rejected the compilation");
    assert_eq!(status(&output)["status"], "compiler_failed");
}

#[test]
fn unmodeled_codegen_attributes_are_refused_in_selected_and_crate_scope() {
    // Linked calls need not execute a weak or available_externally body, and
    // symbol or section attributes carry link-time obligations that the
    // captured safety bit does not record. `#[linkage]` additionally requires
    // `#![feature(linkage)]`, which the closed positive feature allowlist now
    // refuses first (while `extract::codegen_attrs` retains the `Linkage`
    // guard as defense in depth).
    const BODY: &str = "pub fn selected(value: u64) -> u64 { value }\n";
    let refused_cases: &[(&str, &str, &str)] = &[
        (
            "linkage_weak",
            "#![feature(linkage)]\n#[linkage = \"weak\"]\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "linkage_available_externally",
            "#![feature(linkage)]\n#[linkage = \"available_externally\"]\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "no_mangle",
            "#[unsafe(no_mangle)]\n",
            "codegen attribute flags NO_MANGLE are unsupported",
        ),
        (
            "export_name",
            "#[unsafe(export_name = \"custom_symbol\")]\n",
            "exported symbol name `custom_symbol` is unsupported",
        ),
        (
            "link_section",
            "#[unsafe(link_section = \".text.custom\")]\n",
            "link section `.text.custom` is unsupported",
        ),
    ];
    for (name, attributes, expected) in refused_cases {
        for scope in ["--select=selected", "--scope=crate"] {
            let fixture = Capture::new(format!("{attributes}{BODY}").as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{name} {scope}: {output:?}");
            let failure = status(&output);
            assert_eq!(failure["status"], "unsupported", "{name} {scope}: {failure}");
            assert!(
                failure.to_string().contains(expected),
                "{name} {scope}: expected {expected:?}, got {failure}"
            );
            fixture.assert_no_capture_artifacts();
        }
    }

    // The same body is captured with no attribute and with hints that leave
    // its meaning unchanged, so each refusal above is specific to its
    // attribute rather than to the body or the scope.
    for attributes in ["", "#[inline(always)]\n#[cold]\n#[track_caller]\n"] {
        for scope in ["--select=selected", "--scope=crate"] {
            let fixture = Capture::new(format!("{attributes}{BODY}").as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert!(output.status.success(), "{attributes:?} {scope}: {output:?}");
            let manifest = fixture.manifest();
            assert_eq!(
                manifest["selected"][0]["path"], "selected",
                "{attributes:?} {scope}: {manifest}"
            );
        }
    }
}

#[test]
fn cleanup_blocks_are_refused_before_local_types() {
    // Capture passes no `-Cpanic`, so this target unwinds and the call to
    // `callee` keeps a cleanup edge that drops the guard. The guard's struct
    // type is unsupported as well; checking blocks first reports the cleanup.
    let source = b"pub struct Guard;\n\
        impl Drop for Guard { fn drop(&mut self) {} }\n\
        pub fn callee() {}\n\
        pub fn selected() { let _guard = Guard; callee(); }\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("cleanup block bb"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn environment_reads_are_refused_even_when_the_variable_is_absent() {
    // Reading an absent variable is still an input: setting it later would
    // change the expansion without changing any declared source byte.
    const VARIABLE: &str = "ANNEAL_CAPTURE_TEST_ENV";
    let cases: &[(&str, &[u8], Option<&str>)] = &[
        (
            "option_env_absent",
            b"pub const INPUT: Option<&str> = option_env!(\"ANNEAL_CAPTURE_TEST_ENV\");\n\
              pub fn selected() -> u64 { 0 }\n",
            None,
        ),
        (
            "env_present",
            b"pub const INPUT: &str = env!(\"ANNEAL_CAPTURE_TEST_ENV\");\n\
              pub fn selected() -> u64 { 0 }\n",
            Some("present"),
        ),
    ];
    for (name, source, value) in cases {
        let fixture = Capture::new(source);
        let mut command = fixture.selected_command();
        match value {
            Some(value) => command.env(VARIABLE, value),
            None => command.env_remove(VARIABLE),
        };
        let output = command.output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("environment-dependent source inputs are unsupported"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn enum_ids_survive_unrelated_item_insertion() {
    // `EnumTy.id` enters Lean type equality, and reviewed specifications can
    // name it as a literal. Inserting items before the enum moves its compiler
    // index, which the census exposes, but must not move the captured key.
    const ENUM_AND_SELECTED: &str = "pub enum E { A, B }\n\
        pub fn selected(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n";
    let capture_ids = |source: &str| {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        let census_index = manifest["census"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["path"] == "E")
            .expect("the enum is inventoried")["def_id"]
            .as_u64()
            .unwrap();
        let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
        assert_eq!(ty["kind"], "enum", "{ty}");
        (ty["id"].as_u64().unwrap(), census_index)
    };
    let (before, before_index) = capture_ids(ENUM_AND_SELECTED);
    let inserted = format!(
        "pub enum Inserted {{ X }}\npub struct Other;\npub fn other() {{}}\n{ENUM_AND_SELECTED}"
    );
    let (after, after_index) = capture_ids(inserted.as_str());
    assert_ne!(before_index, after_index, "the insertion must move the DefIndex");
    assert_eq!(before, after);
    // Pin the documented scheme: the first four digest bytes, big-endian.
    let digest = Sha256::digest(b"anneal:enum:v1:rust-path-v1::E");
    let expected = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    assert_eq!(before, u64::from(expected));
}

#[test]
fn enum_id_collisions_between_distinct_local_enums_are_refused() {
    // Same-named enums in sibling blocks print the same semantic path, so
    // their keys collide although they are distinct types. Whole-crate scope
    // admits every local enum and refuses the collision even when no body uses
    // either enum; selected-unit scope refuses whenever a captured body
    // references the colliding enum.
    let unreferenced_source = b"pub fn selected() -> u64 {\n\
            { enum E { A } }\n\
            { enum E { B } }\n\
            0\n\
        }\n";
    let crate_fixture = Capture::new(unreferenced_source);
    let crate_output = crate_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(crate_output.status.code(), Some(1), "{crate_output:?}");
    let failure = status(&crate_output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("enum identity collision"), "{failure}");
    crate_fixture.assert_no_capture_artifacts();

    let referenced_source = b"pub fn outer() {\n\
            {\n\
                pub enum E { A, B }\n\
                pub fn selected(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n\
            }\n\
            { enum E { C, D } }\n\
        }\n";
    for scope in ["--select=outer::selected", "--scope=crate"] {
        let fixture = Capture::new(referenced_source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{scope}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{scope}: {failure}");
        assert!(failure.to_string().contains("enum identity collision"), "{scope}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn enum_id_collisions_outside_selected_scope_do_not_block_capture() {
    // Macro-expanded `const _: () = { enum ... }` blocks and sibling-block
    // enums elsewhere in a crate share printed paths (`_::CastToWrapper`,
    // `other::E`). Selected-unit capture must ignore collisions that do not
    // enter any captured body while still admitting non-colliding enums used
    // by the selected function.
    let source = b"\
        macro_rules! dup_const_enum {\n\
            () => {\n\
                const _: () = {\n\
                    #[allow(dead_code)]\n\
                    enum CastToWrapper {}\n\
                };\n\
            };\n\
        }\n\
        dup_const_enum!();\n\
        dup_const_enum!();\n\
        #[allow(dead_code)]\n\
        pub fn other() -> u64 {\n\
            { enum E { A } }\n\
            { enum E { B } }\n\
            0\n\
        }\n\
        pub enum Good { X, Y }\n\
        pub fn selected(g: Good) -> u8 {\n\
            match g { Good::X => 1, Good::Y => 2 }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    let digest = Sha256::digest(b"anneal:enum:v1:rust-path-v1::Good");
    let expected = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    assert_eq!(ty["id"].as_u64().unwrap(), u64::from(expected));
}

#[test]
fn identically_named_enums_in_distinct_modules_capture_with_distinct_ids() {
    let source = b"\
        pub mod a { pub enum E { A } }\n\
        pub mod b { pub enum E { B } }\n\
        pub fn selected(_x: a::E, _y: b::E) -> u8 { 0 }\n";
    for scope in ["--select=selected", "--scope=crate"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert!(output.status.success(), "{scope}: {output:?}");
        let manifest = fixture.manifest();
        let ty_a = &manifest["program"]["bodies"][0]["local_tys"][1];
        let ty_b = &manifest["program"]["bodies"][0]["local_tys"][2];
        assert_eq!(ty_a["kind"], "enum", "{ty_a}");
        assert_eq!(ty_b["kind"], "enum", "{ty_b}");
        let id_a = ty_a["id"].as_u64().unwrap();
        let id_b = ty_b["id"].as_u64().unwrap();
        assert_ne!(id_a, id_b);
        let digest_a = Sha256::digest(b"anneal:enum:v1:rust-path-v1::a::E");
        let digest_b = Sha256::digest(b"anneal:enum:v1:rust-path-v1::b::E");
        assert_eq!(
            id_a,
            u64::from(u32::from_be_bytes([digest_a[0], digest_a[1], digest_a[2], digest_a[3],]))
        );
        assert_eq!(
            id_b,
            u64::from(u32::from_be_bytes([digest_b[0], digest_b[1], digest_b[2], digest_b[3],]))
        );
    }
}

#[test]
fn explicit_env_bindings_admit_env_macros_override_ambient_and_bind_manifest() {
    // Mirrors real-world crates using `#[doc = concat!(...,
    // env!("CARGO_PKG_VERSION"))]` alongside macro-expanded anonymous
    // `const _` blocks.
    let source = b"\
        macro_rules! dup_wrapper {\n\
            () => {\n\
                const _: () = {\n\
                    #[allow(dead_code)]\n\
                    enum CastToWrapper {}\n\
                };\n\
            };\n\
        }\n\
        dup_wrapper!();\n\
        dup_wrapper!();\n\
        #[doc = concat!(\"version \", env!(\"CARGO_PKG_VERSION\"))]\n\
        pub const TAG: Option<&str> = option_env!(\"ANNEAL_BUILD_TAG\");\n\
        pub fn selected(x: usize) -> usize { x }\n";

    // 1. Declared `--env` bindings admit both `env!` and `option_env!`,
    //    override conflicting ambient process environment values, and record
    //    a deterministically sorted `configuration.env` map.
    let fixture_a = Capture::new(source);
    let mut cmd_a = fixture_a.selected_command();
    cmd_a
        .arg("--env=CARGO_PKG_VERSION=0.8.64")
        .arg("--env=ANNEAL_BUILD_TAG=rc1")
        .env("CARGO_PKG_VERSION", "99.99.99-ambient")
        .env("ANNEAL_BUILD_TAG", "ambient-ignored");
    let out_a = cmd_a.output().unwrap();
    assert!(out_a.status.success(), "{out_a:?}");
    let manifest_a = fixture_a.manifest();
    assert_eq!(
        manifest_a["configuration"]["env"],
        serde_json::json!({
            "ANNEAL_BUILD_TAG": "rc1",
            "CARGO_PKG_VERSION": "0.8.64",
        })
    );
    let bytes_a = std::fs::read(fixture_a.output.join("capture.json")).unwrap();

    // 2. Changing an `--env` value changes the recorded `capture.json` digest.
    let fixture_b = Capture::new(source);
    let mut cmd_b = fixture_b.selected_command();
    cmd_b.arg("--env=ANNEAL_BUILD_TAG=rc1").arg("--env=CARGO_PKG_VERSION=0.8.65");
    let out_b = cmd_b.output().unwrap();
    assert!(out_b.status.success(), "{out_b:?}");
    let bytes_b = std::fs::read(fixture_b.output.join("capture.json")).unwrap();
    assert_ne!(Sha256::digest(&bytes_a), Sha256::digest(&bytes_b));

    // 3. Omitting a single accessed variable (`ANNEAL_BUILD_TAG`) still fails
    //    closed, even when `CARGO_PKG_VERSION` is declared.
    let partial = Capture::new(source);
    let mut cmd_partial = partial.selected_command();
    cmd_partial.arg("--env=CARGO_PKG_VERSION=0.8.64").env_remove("ANNEAL_BUILD_TAG");
    let out_partial = cmd_partial.output().unwrap();
    assert_eq!(out_partial.status.code(), Some(1), "{out_partial:?}");
    let failure = status(&out_partial);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("environment-dependent source inputs are unsupported")
            && failure.to_string().contains("ANNEAL_BUILD_TAG"),
        "{failure}"
    );
    partial.assert_no_capture_artifacts();

    // 4. Conflicting duplicate `--env` keys fail closed as `tool_failed`.
    let dup = Capture::new(source);
    let mut cmd_dup = dup.selected_command();
    cmd_dup
        .arg("--env=CARGO_PKG_VERSION=0.8.64")
        .arg("--env=CARGO_PKG_VERSION=0.8.65")
        .arg("--env=ANNEAL_BUILD_TAG=rc1");
    let out_dup = cmd_dup.output().unwrap();
    assert_eq!(out_dup.status.code(), Some(1), "{out_dup:?}");
    let failure = status(&out_dup);
    assert_eq!(failure["status"], "tool_failed", "{failure}");
    assert!(
        failure.to_string().contains("duplicate --env binding for CARGO_PKG_VERSION"),
        "{failure}"
    );
    dup.assert_no_capture_artifacts();
}

#[test]
fn pre_capture_identity_check_rejects_missing_or_mismatched_sysroot_as_tool_failed() {
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    fixture.assert_no_capture_artifacts();

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};

        let real_sysroot = sysroot();
        let fake_sysroot = fixture.directory.path().join("fake-sysroot");
        std::fs::create_dir_all(fake_sysroot.join("bin")).unwrap();
        std::fs::create_dir_all(fake_sysroot.join("lib")).unwrap();
        symlink(real_sysroot.join("lib/rustlib"), fake_sysroot.join("lib/rustlib")).unwrap();
        let fake_rustc = fake_sysroot.join("bin/rustc");
        std::fs::write(
            &fake_rustc,
            "#!/bin/sh\n\
             printf 'rustc 1.98.0-nightly (f8a08b688 2026-05-30)\\n'\n\
             printf 'binary: rustc\\n'\n\
             printf 'commit-hash: 0000000000000000000000000000000000000000\\n'\n\
             printf 'host: x86_64-unknown-linux-gnu\\n'\n",
        )
        .unwrap();
        std::fs::set_permissions(&fake_rustc, std::fs::Permissions::from_mode(0o755)).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&fixture.output)
            .arg("--sysroot")
            .arg(&fake_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "tool_failed", "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

#[cfg(target_os = "linux")]
#[test]
fn linux_residency_accepts_symlinked_sysroot_and_rejects_mismatched_driver_inode() {
    use std::os::unix::fs::symlink;

    let real_sysroot = sysroot();
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let link_sysroot = fixture.directory.path().join("symlinked-sysroot");
    std::fs::create_dir_all(link_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(link_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), link_sysroot.join("bin/rustc")).unwrap();
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == "rustlib" {
            continue;
        }
        symlink(entry.path(), link_sysroot.join("lib").join(entry.file_name())).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        symlink(
            entry.path(),
            link_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(entry.file_name()),
        )
        .unwrap();
    }

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(&link_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["schema_version"], 5);

    // Replacing the driver symlink with a distinct regular file inode must fail
    // closed.
    let bad_sysroot = fixture.directory.path().join("bad-driver-sysroot");
    std::fs::create_dir_all(bad_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(bad_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), bad_sysroot.join("bin/rustc")).unwrap();
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("librustc_driver-")
            && name_str.ends_with(".so")
        {
            continue;
        }
        symlink(
            entry.path(),
            bad_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(name),
        )
        .unwrap();
    }
    std::fs::write(
        bad_sysroot.join("lib/librustc_driver-0000000000000000.so"),
        b"not the loaded driver",
    )
    .unwrap();
    let bad_output_dir = fixture.directory.path().join("bad-output");
    let bad_output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&bad_output_dir)
        .arg("--sysroot")
        .arg(&bad_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert_eq!(bad_output.status.code(), Some(1), "{bad_output:?}");
    assert_eq!(status(&bad_output)["status"], "tool_failed", "{bad_output:?}");
    assert!(!bad_output_dir.exists());
}

#[cfg(target_os = "linux")]
#[test]
fn logical_symlinked_sysroot_preserves_path_and_rejects_mismatched_libllvm_and_loader_injection() {
    use std::os::unix::fs::symlink;

    let real_sysroot = sysroot();
    let fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");

    // 1. Virtual CAS-style symlink forest accessed through a top-level logical
    //    directory symlink, with a decoy `./lib/rustlib` in `AT_FDCWD`.
    //    Capture must succeed, preserve the logical sysroot path rather than
    //    canonicalizing it away, and never consult `./lib/rustlib`.
    let tree_sysroot = fixture.directory.path().join("cas-tree-sysroot");
    std::fs::create_dir_all(tree_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(tree_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap();
    symlink(real_sysroot.join("bin/rustc"), tree_sysroot.join("bin/rustc")).unwrap();
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == "rustlib" {
            continue;
        }
        symlink(entry.path(), tree_sysroot.join("lib").join(entry.file_name())).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        symlink(
            entry.path(),
            tree_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(entry.file_name()),
        )
        .unwrap();
    }
    let logical_sysroot = fixture.directory.path().join("logical-sysroot-link");
    symlink(&tree_sysroot, &logical_sysroot).unwrap();

    // Plant a decoy `./lib/rustlib` inside `AT_FDCWD` to confirm explicit
    // `--sysroot` overrides `rustc`'s default relative lookup unconditionally.
    std::fs::create_dir_all(fixture.directory.path().join("lib/rustlib")).unwrap();
    std::fs::write(fixture.directory.path().join("lib/rustlib/decoy.rlib"), b"decoy").unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=session")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(&logical_sysroot)
        .arg("--select=selected")
        .arg("--source-file")
        .arg(&fixture.source)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "logical symlinked sysroot capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(
        manifest["compiler"]["sysroot"],
        logical_sysroot.to_str().unwrap(),
        "expected logical sysroot path to be preserved without canonicalization: {manifest}"
    );
    let is_sha256 = |val: &serde_json::Value| {
        val.as_str().is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
    };
    assert!(
        is_sha256(&manifest["compiler"]["rustc_sha256"]),
        "expected 64-hex rustc_sha256 in manifest: {manifest}"
    );
    let driver = &manifest["compiler"]["driver"];
    let linkage = driver["linkage"].as_str().unwrap();
    assert!(matches!(linkage, "dynamic_dso" | "static_exe"), "unexpected driver linkage: {driver}");
    assert!(
        is_sha256(&driver["driver_sha256"]),
        "expected 64-hex driver_sha256 in manifest: {driver}"
    );
    let dso_digests = driver["dso_digests"].as_object().unwrap();
    for (name, digest) in dso_digests {
        assert!(is_sha256(digest), "expected 64-hex digest for {name}: {driver}");
    }
    if linkage == "dynamic_dso" {
        assert!(
            dso_digests.iter().any(|(name, digest)| name.starts_with("librustc_driver-")
                && digest == &driver["driver_sha256"]),
            "expected dynamic driver digest recorded in dso_digests: {driver}"
        );
    }

    // 2. Replacing `libLLVM*` in the sysroot with a distinct file inode while
    //    keeping `librustc_driver-*.so` matching simulates a spliced mismatched
    //    `libLLVM.so` via `LD_LIBRARY_PATH` and must fail closed as `tool_failed`.
    //    Replace `libLLVM*` in both `lib/` and `lib/rustlib/<host>/lib/` because
    //    multi-component sysroots (such as those including `llvm-tools`) place a
    //    copy in both directories that deduplicating stores can hardlink to the
    //    same `(st_dev, st_ino)`.
    let bad_llvm_sysroot = fixture.directory.path().join("bad-llvm-sysroot");
    std::fs::create_dir_all(bad_llvm_sysroot.join("bin")).unwrap();
    std::fs::create_dir_all(bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
        .unwrap();
    symlink(real_sysroot.join("bin/rustc"), bad_llvm_sysroot.join("bin/rustc")).unwrap();
    let mut replaced_llvm = false;
    for entry in std::fs::read_dir(real_sysroot.join("lib")).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "rustlib" {
            continue;
        }
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("libLLVM")
        {
            std::fs::write(bad_llvm_sysroot.join("lib").join(&name), b"mismatched-llvm").unwrap();
            replaced_llvm = true;
            continue;
        }
        symlink(entry.path(), bad_llvm_sysroot.join("lib").join(name)).unwrap();
    }
    for entry in
        std::fs::read_dir(real_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib")).unwrap()
    {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if let Some(name_str) = name.to_str()
            && name_str.starts_with("libLLVM")
        {
            std::fs::write(
                bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(&name),
                b"mismatched-llvm",
            )
            .unwrap();
            replaced_llvm = true;
            continue;
        }
        symlink(
            entry.path(),
            bad_llvm_sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib").join(name),
        )
        .unwrap();
    }
    if dso_digests.keys().any(|k| k.starts_with("libLLVM")) {
        assert!(
            replaced_llvm,
            "expected sysroot to contain libLLVM* when dynamic libLLVM is mapped"
        );
    }
    if replaced_llvm {
        let bad_llvm_out = fixture.directory.path().join("bad-llvm-out");
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&bad_llvm_out)
            .arg("--sysroot")
            .arg(&bad_llvm_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "tool_failed", "{failure}");
        assert!(
            failure.to_string().contains("libLLVM")
                && failure.to_string().contains("does not match any library in sysroot"),
            "expected closed-world libLLVM residency rejection, got {failure}"
        );
        assert!(!bad_llvm_out.exists());
    }

    // 3. Ambient dynamic-linker injection variables must fail closed on
    //    presence (including empty-string values for presence-triggered flags)
    //    before entering the compiler session.
    for (idx, (var, val)) in
        [("LD_DYNAMIC_WEAK", "1"), ("LD_DYNAMIC_WEAK", ""), ("DYLD_FORCE_FLAT_NAMESPACE", "")]
            .into_iter()
            .enumerate()
    {
        let preload_out = fixture.directory.path().join(format!("preload-out-{idx}"));
        let output = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(fixture.directory.path())
            .env(var, val)
            .arg("capture")
            .arg("--crate-root")
            .arg(&fixture.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&preload_out)
            .arg("--sysroot")
            .arg(&logical_sysroot)
            .arg("--select=selected")
            .arg("--source-file")
            .arg(&fixture.source)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{var}={val:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "tool_failed", "{var}={val:?}: {failure}");
        assert!(
            failure
                .to_string()
                .contains(&format!("forbidden dynamic linker environment variable is set: {var}")),
            "{var}={val:?}: {failure}"
        );
        assert!(!preload_out.exists());
    }
}

#[test]
fn sysroot_only_gate_admits_no_std_core_and_refuses_proc_macro_and_extern_crates() {
    let no_std_fixture = Capture::new(b"#![no_std]\npub fn selected(x: u64) -> u64 { x }\n");
    let output = no_std_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(no_std_fixture.manifest()["schema_version"], 5);

    let proc_macro_fixture = Capture::new(
        b"#![crate_type = \"proc-macro\"]\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = proc_macro_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_ne!(status(&output)["status"], "captured", "{output:?}");
    proc_macro_fixture.assert_no_capture_artifacts();

    let extern_proc_macro_fixture = Capture::new(
        b"extern crate proc_macro;\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = extern_proc_macro_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_ne!(status(&output)["status"], "captured", "{output:?}");
    extern_proc_macro_fixture.assert_no_capture_artifacts();

    let extern_crate_fixture = Capture::new(
        b"extern crate nonexistent_external_dep;\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = extern_crate_fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
    extern_crate_fixture.assert_no_capture_artifacts();

    // `#![feature(rustc_private)]` and `#![cfg_attr(..., crate_type = ...)]`
    // must be rejected before macro expansion so sysroot `rustc-dev` proc
    // macros can never load or run.
    for pre_expansion_src in [
        b"#![feature(rustc_private)]\n\
          extern crate rustc_macros;\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
        b"#![cfg_attr(all(), feature(rustc_private))]\n\
          extern crate rustc_macros;\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
        b"#![cfg_attr(all(), crate_type = \"proc-macro\")]\n\
          pub fn selected(x: u64) -> u64 { x }\n"
            .as_slice(),
    ] {
        let fixture = Capture::new(pre_expansion_src);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert_eq!(status(&output)["status"], "unsupported", "{output:?}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Compile `Captured.lean` against `Trusted.MirAst` with the pinned `lean`
/// executable under its default `maxRecDepth` whenever `../lean` is present in
/// the source tree (all local and CI workspace runs; inside Nix's isolated
/// `rustcCaptureSourceFiles` derivation `../lean` is intentionally absent).
fn compile_captured_lean_if_trusted_sources_present(captured_lean: &std::path::Path) -> bool {
    let lean_src_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../trusted/lean");
    if !lean_src_root.join("Trusted/MirAst.lean").is_file() {
        return false;
    }
    let lean_bin = anneal_testkit::default_lean_path().expect("resolve pinned Lean executable");
    let stage = tempfile::tempdir().expect("create temporary Lean build directory");
    let lean_lib = stage.path().join("lib");
    std::fs::create_dir_all(lean_lib.join("Trusted/MirAst")).unwrap();

    for rel in [
        "Trusted/MirAst/Types",
        "Trusted/MirAst/Places",
        "Trusted/MirAst/Rvalues",
        "Trusted/MirAst/Statements",
        "Trusted/MirAst/Terminators",
        "Trusted/MirAst/Body",
        "Trusted/MirAst",
    ] {
        let src = lean_src_root.join(format!("{rel}.lean"));
        let olean = lean_lib.join(format!("{rel}.olean"));
        let out = Command::new(&lean_bin)
            .current_dir(&lean_src_root)
            .env("LEAN_PATH", &lean_lib)
            .arg("-DwarningAsError=true")
            .arg("-o")
            .arg(&olean)
            .arg(&src)
            .output()
            .expect("invoke pinned lean on Trusted.MirAst");
        assert!(
            out.status.success(),
            "failed compiling {}: {}\n{}",
            src.display(),
            stdout(&out),
            stderr(&out)
        );
    }

    let captured_dir = captured_lean.parent().expect("Captured.lean parent");
    let shard_dir = captured_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<_> = std::fs::read_dir(&shard_dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|ext| ext == "lean"))
            .collect();
        shards.sort();
        std::fs::create_dir_all(lean_lib.join("Captured")).unwrap();
        for shard_src in shards {
            let stem = shard_src.file_stem().unwrap().to_str().unwrap();
            let shard_olean = lean_lib.join(format!("Captured/{stem}.olean"));
            let out = Command::new(&lean_bin)
                .current_dir(captured_dir)
                .env("LEAN_PATH", &lean_lib)
                .arg("-DwarningAsError=true")
                .arg("-o")
                .arg(&shard_olean)
                .arg(&shard_src)
                .output()
                .expect("invoke pinned lean on Captured shard");
            let combined = format!("{}{}", stdout(&out), stderr(&out));
            assert!(
                out.status.success(),
                "{} failed Lean compilation:\n{combined}",
                shard_src.display()
            );
        }
    }

    let captured_olean = lean_lib.join("Captured.olean");
    let out = Command::new(&lean_bin)
        .current_dir(captured_lean.parent().expect("Captured.lean parent"))
        .env("LEAN_PATH", &lean_lib)
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&captured_olean)
        .arg(captured_lean)
        .output()
        .expect("invoke pinned lean on Captured.lean");
    let combined = format!("{}{}", stdout(&out), stderr(&out));
    assert!(
        !combined.contains("maximum recursion depth"),
        "Captured.lean hit recursion-depth limit:\n{combined}"
    );
    assert!(out.status.success(), "Captured.lean failed Lean compilation:\n{combined}");
    assert!(captured_olean.is_file());
    true
}

#[test]
fn scalar_cast_cmp_div_unary_and_overflow_pair_constructs_capture_and_typecheck_in_lean() {
    // Part 1: Normal-crate capture with zero `#![feature(...)]` covers 128-bit
    // scalars, unary `Not`/`Neg`, `char`, `IntToInt` casts, `Ordering` matches,
    // and `(u64, bool)` overflow-pair types.
    let normal_source = br#"
#[repr(u128)]
pub enum WideImplicit {
    Zero,
    One,
}

pub fn wide_scalars(a: u128, b: i128, tag: WideImplicit) -> u128 {
    let max_val: u128 = 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_u128;
    let min_val: i128 = -0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff_i128 - 1;
    let neg_b: i128 = -b;
    let not_a: u128 = !a;
    let tag_val: u128 = match tag {
        WideImplicit::Zero => 0,
        WideImplicit::One => 1,
    };
    match a {
        0 => (min_val as u128) ^ tag_val,
        340282366920938463463374607431768211455 => not_a,
        _ => max_val & (neg_b as u128),
    }
}

pub fn char_and_casts(c: char, byte: u8, flag: bool, signed: i16) -> u32 {
    let from_byte: char = byte as char;
    let flag_int: i64 = flag as i64;
    let ext: i128 = signed as i128;
    if c < from_byte || c == '\u{03bb}' || c >= '\u{10ffff}' {
        (c as u32) ^ (flag_int as u32)
    } else {
        match c {
            'a' => 1,
            '\u{e000}' => ext as u32,
            _ => 0,
        }
    }
}

pub fn match_ordering(ord: core::cmp::Ordering) -> i8 {
    match ord {
        core::cmp::Ordering::Less => -1i8,
        core::cmp::Ordering::Equal => 0i8,
        core::cmp::Ordering::Greater => 1i8,
    }
}

pub fn pass_overflow_pair(p: (u64, bool)) -> (u64, bool) {
    p
}
"#;

    let fixture = Capture::new(normal_source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "expected crate capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 4);

    let manifest_text = std::fs::read_to_string(fixture.output.join("capture.json")).unwrap();
    assert!(
        manifest_text.contains("\"340282366920938463463374607431768211455\""),
        "expected canonical decimal string for u128::MAX in capture.json:\n{manifest_text}"
    );
    assert!(manifest_text.contains("\"kind\": \"overflow_pair\""));
    assert!(manifest_text.contains("\"kind\": \"ordering\""));
    assert!(manifest_text.contains("\"kind\": \"char\""));
    assert!(manifest_text.contains("\"cast_kind\": \"int_to_int\""));

    let lean_path = fixture.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    for expected_token in [
        "Trusted.MirAst.IntWidth.i128",
        "Trusted.MirAst.MirTy.char",
        "Trusted.MirAst.MirTy.ordering",
        "(Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false), Trusted.MirAst.MirTy.bool])",
        "Trusted.MirAst.UnOp.not",
        "Trusted.MirAst.UnOp.neg",
        "Trusted.MirAst.CastKind.intToInt",
        "BitVec.ofNat 128 340282366920938463463374607431768211455",
    ] {
        assert!(
            lean_src.contains(expected_token),
            "Captured.lean missing {expected_token:?}:\n{lean_src}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Part 2: Direct intrinsic-lowered Profile v1 `BinOp.cmp`, unchecked
    // `BinOp.div`/`rem`, and `BinOp.*WithOverflow` are exercised under
    // `--stdlib-crate=core`, where `#![feature(intrinsics)]` is in the pinned
    // allowlist.
    let core_intrinsics_src = br#"#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for bool {}
impl Copy for char {}
impl Copy for i8 {}
impl Copy for i64 {}
impl Copy for u64 {}
impl Copy for u128 {}
impl Copy for Ordering {}

#[lang = "Ordering"]
#[repr(i8)]
pub enum Ordering {
    Less = 0xff_u8 as i8,
    Equal = 0,
    Greater = 1,
}

#[rustc_intrinsic]
pub fn three_way_compare<T: Copy>(lhs: T, rhs: T) -> Ordering;
#[rustc_intrinsic]
pub unsafe fn unchecked_div<T: Copy>(x: T, y: T) -> T;
#[rustc_intrinsic]
pub unsafe fn unchecked_rem<T: Copy>(x: T, y: T) -> T;
#[rustc_intrinsic]
pub fn add_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);
#[rustc_intrinsic]
pub fn sub_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);
#[rustc_intrinsic]
pub fn mul_with_overflow<T: Copy>(x: T, y: T) -> (T, bool);

pub fn ordering_and_cmp(x: i64, y: i64, c1: char, c2: char) -> i8 {
    let ord_i: Ordering = three_way_compare(x, y);
    let ord_c: Ordering = three_way_compare(c1, c2);
    let first = match ord_i {
        Ordering::Less => 0xff_u8 as i8,
        Ordering::Equal => 0i8,
        Ordering::Greater => 1i8,
    };
    let second = match ord_c {
        Ordering::Less => 0xff_u8 as i8,
        Ordering::Equal => 0i8,
        Ordering::Greater => 1i8,
    };
    match first {
        0 => second,
        _ => first,
    }
}

pub unsafe fn unchecked_div_rem(a: i64, b: i64, u: u128, v: u128) -> u128 {
    let q: i64 = unsafe { unchecked_div(a, b) };
    let r: i64 = unsafe { unchecked_rem(a, b) };
    let uq: u128 = unsafe { unchecked_div(u, v) };
    let ur: u128 = unsafe { unchecked_rem(u, v) };
    match q {
        0 => match r {
            0 => uq,
            _ => ur,
        },
        _ => ur,
    }
}

pub fn overflow_pairs(a: u64, b: u64, take_add: bool) -> (u64, bool) {
    let p_add: (u64, bool) = add_with_overflow(a, b);
    let _p_sub: (u64, bool) = sub_with_overflow(a, b);
    let p_mul: (u64, bool) = mul_with_overflow(a, b);
    let copied: (u64, bool) = p_add;
    if take_add {
        copied
    } else {
        p_mul
    }
}
"#;
    let core_fixture = Capture::new(core_intrinsics_src);
    let core_out = core_fixture
        .command_with("core", true)
        .args([
            "--stdlib-crate=core",
            "--select=ordering_and_cmp",
            "--select=unchecked_div_rem",
            "--select=overflow_pairs",
        ])
        .output()
        .unwrap();
    assert!(
        core_out.status.success(),
        "expected --stdlib-crate=core intrinsics capture to succeed:\n{}\n{}",
        stdout(&core_out),
        stderr(&core_out)
    );
    let core_lean_path = core_fixture.output.join("Captured.lean");
    let core_lean_src = std::fs::read_to_string(&core_lean_path).unwrap();
    for expected_token in [
        "Trusted.MirAst.MirTy.ordering",
        "(Trusted.MirAst.MirTy.tuple [(Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false), Trusted.MirAst.MirTy.bool])",
        "Trusted.MirAst.BinOp.div",
        "Trusted.MirAst.BinOp.rem",
        "Trusted.MirAst.BinOp.addWithOverflow",
        "Trusted.MirAst.BinOp.subWithOverflow",
        "Trusted.MirAst.BinOp.mulWithOverflow",
        "Trusted.MirAst.BinOp.cmp",
    ] {
        assert!(
            core_lean_src.contains(expected_token),
            "core Captured.lean missing {expected_token:?}:\n{core_lean_src}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&core_lean_path);

    // Explicit 128-bit signed enum discriminants (`-1i128 == u128::MAX`) also
    // capture cleanly in `selected_unit` scope.
    let i128_enum_src = br#"#[repr(i128)]
pub enum Signed128 {
    NegOne = -1,
    Zero = 0,
    High = 1 << 100,
}
pub fn selected(x: Signed128) -> i128 {
    match x {
        Signed128::NegOne => -1,
        Signed128::Zero => 0,
        Signed128::High => 1 << 100,
    }
}
"#;
    let i128_fixture = Capture::new(i128_enum_src);
    let i128_out = i128_fixture.selected_command().output().unwrap();
    assert!(i128_out.status.success(), "{i128_out:?}");
    let i128_manifest = i128_fixture.manifest();
    assert_eq!(
        i128_manifest["program"]["bodies"][0]["local_tys"][1]["discriminants"],
        serde_json::json!([
            "340282366920938463463374607431768211455",
            "0",
            "1267650600228229401496703205376"
        ])
    );
    compile_captured_lean_if_trusted_sources_present(&i128_fixture.output.join("Captured.lean"));
}

#[test]
fn unmodeled_projections_tuples_casts_and_operators_fail_closed() {
    // Under Profile v2, tuple aggregates, `.field` projections, and
    // `TerminatorKind::Assert` are captured at `mir_profile_version == 2`.
    let v2_admitted_cases: &[(&str, &[u8])] = &[
        (
            "overflow_pair_field_0_projection",
            b"pub fn selected(p: (u32, bool)) -> u32 { p.0 }\n",
        ),
        (
            "overflow_pair_field_1_projection",
            b"pub fn selected(p: (u32, bool)) -> bool { p.1 }\n",
        ),
        (
            "overflow_pair_tuple_aggregate",
            b"pub fn selected(x: u32, flag: bool) -> (u32, bool) { (x, flag) }\n",
        ),
        (
            "non_overflow_pair_tuple_bool_int",
            b"pub fn selected(p: (bool, u32)) -> (bool, u32) { p }\n",
        ),
        (
            "non_overflow_pair_tuple_char_bool",
            b"pub fn selected(p: (char, bool)) -> (char, bool) { p }\n",
        ),
        (
            "triple_tuple",
            b"pub fn selected(p: (u32, bool, bool)) -> (u32, bool, bool) { p }\n",
        ),
        (
            "checked_div_with_ref_param",
            b"pub fn selected(a: &u32, b: u32) -> u32 { *a / b }\n",
        ),
        (
            "checked_add_option_call",
            b"pub fn selected(a: u32, b: u32) -> Option<u32> { a.checked_add(b) }\n",
        ),
        (
            "slice_index_projection",
            b"pub fn selected(s: &[u8], i: usize) -> u8 { s[i] }\n",
        ),
    ];
    for (name, source) in v2_admitted_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2, "{name}");
    }

    // Primitive checked division without Profile v2 locals stays on Profile v1
    // with its `TerminatorKind.assert` preserved verbatim.
    let v1_div = Capture::new(b"pub fn selected(a: u32, b: u32) -> u32 { a / b }\n");
    let v1_div_out = v1_div.selected_command().output().unwrap();
    assert!(v1_div_out.status.success(), "{v1_div_out:?}");
    assert_eq!(v1_div.manifest()["program"]["mir_profile_version"], 1);
    assert!(v1_div.lean_source().contains("TerminatorKind.assert"));

    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "checked_div_option_call",
            b"pub fn selected(a: u32, b: u32) -> Option<u32> { a.checked_div(b) }\n",
            "unsupported",
        ),
        (
            "transmute_cast_kind",
            b"pub unsafe fn selected(x: u32) -> i32 {\n\
                  unsafe { core::mem::transmute::<u32, i32>(x) }\n\
              }\n",
            "unsupported cast Transmute",
        ),
        (
            "raw_slice_len_core_call_unsupported",
            b"pub fn selected(p: *const [u8]) -> usize { p.len() }\n",
            "unsupported",
        ),
    ];

    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // `BinOp::{ShlUnchecked, ShrUnchecked}` capture cleanly in Profile v1 under
    // `--stdlib-crate=core` (including distinct RHS integer widths).
    let unchecked_shifts_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u32 {}\n\
        impl Copy for u8 {}\n\
        impl Copy for i8 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_shl<T: Copy, U: Copy>(x: T, y: U) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_shr<T: Copy, U: Copy>(x: T, y: U) -> T;\n\
        pub unsafe fn selected(a: u32, b: u8, c: i8) -> u32 {\n\
            let x = unsafe { unchecked_shl(a, b) };\n\
            unsafe { unchecked_shr(x, c) }\n\
        }\n";
    let shift_fixture = Capture::new(unchecked_shifts_core);
    let shift_output = shift_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert!(shift_output.status.success(), "{shift_output:?}");
    let shift_manifest = shift_fixture.manifest();
    assert_eq!(shift_manifest["program"]["mir_profile_version"], 1);
    let shift_lean = shift_fixture.lean_source();
    for tok in ["BinOp.shlUnchecked", "BinOp.shrUnchecked"] {
        assert!(shift_lean.contains(tok), "missing {tok}:\n{shift_lean}");
    }
}

#[test]
fn ptr_to_ptr_distinct_slice_elements_and_usize_offset_capture() {
    // Distinct admitted slice element `PtrToPtr` casts capture cleanly in
    // Profile v2, while `*const [T] as *mut [U]` remains refused fail-closed.
    let slice_casts_ok = b"pub fn slice_const_cast(p: *const [u8]) -> *const [u16] {\n\
            p as *const [u16]\n\
        }\n\
        pub fn slice_mut_cast(p: *mut [u8]) -> *mut [u32] {\n\
            p as *mut [u32]\n\
        }\n\
        pub fn slice_mut_to_const_cast(p: *mut [u32]) -> *const [u8] {\n\
            p as *const [u8]\n\
        }\n";
    let ok_fixture = Capture::new(slice_casts_ok);
    let ok_out = ok_fixture
        .command()
        .args([
            "--select=slice_const_cast",
            "--select=slice_mut_cast",
            "--select=slice_mut_to_const_cast",
        ])
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    let ok_manifest = ok_fixture.manifest();
    assert_eq!(ok_manifest["program"]["mir_profile_version"], 2);
    let ok_lean = ok_fixture.lean_source();
    assert!(ok_lean.contains("CastKind.ptrToPtr"), "{ok_lean}");

    let slice_const_to_mut = b"pub fn selected(p: *const [u8]) -> *mut [u16] {\n\
            p as *mut [u16]\n\
        }\n";
    let bad_fixture = Capture::new(slice_const_to_mut);
    let bad_out = bad_fixture.selected_command().output().unwrap();
    assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
    let bad_status = status(&bad_out);
    assert_eq!(bad_status["status"], "unsupported", "{bad_status}");
    assert!(
        bad_status.to_string().contains("`*const T` to `*mut T`"),
        "expected const-to-mut refusal, got {bad_status}"
    );
    bad_fixture.assert_no_capture_artifacts();

    // End-to-end `rustc` MIR extraction and `ir::Program::try_new` admission
    // of `BinOp::Offset` with `usize` RHS under `--stdlib-crate=core`:
    // `core::intrinsics::offset(p, n: usize)` clears `extract` and
    // `check_binary_types` (`unsupported: []`) and stops solely at
    // `--stdlib-crate`'s Profile-v1-only policy gate, whereas a non-pointer-
    // width `u32` RHS is rejected per-body inside `check_binary_types`.
    let offset_usize_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u16 {}\n\
        impl Copy for usize {}\n\
        impl Copy for *const u16 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn offset<Ptr: Copy, Delta: Copy>(dst: Ptr, offset: Delta) -> Ptr;\n\
        pub unsafe fn selected(p: *const u16, n: usize) -> *const u16 {\n\
            unsafe { offset(p, n) }\n\
        }\n";
    let off_ok_fix = Capture::new(offset_usize_core);
    let off_ok_out = off_ok_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(off_ok_out.status.code(), Some(1), "{off_ok_out:?}");
    let off_ok_status = status(&off_ok_out);
    assert_eq!(off_ok_status["status"], "unsupported", "{off_ok_status}");
    assert_eq!(
        off_ok_status["unsupported"],
        serde_json::json!([]),
        "usize BinOp::Offset must clear body extraction & IR checks: {off_ok_status}"
    );
    assert!(
        off_ok_status.to_string().contains("--stdlib-crate admits only Profile v1 bodies"),
        "expected Profile-v1-only stdlib gate after IR admission, got {off_ok_status}"
    );
    off_ok_fix.assert_no_capture_artifacts();

    let offset_u32_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u16 {}\n\
        impl Copy for u32 {}\n\
        impl Copy for *const u16 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn offset<Ptr: Copy, Delta: Copy>(dst: Ptr, offset: Delta) -> Ptr;\n\
        pub unsafe fn selected(p: *const u16, n: u32) -> *const u16 {\n\
            unsafe { offset(p, n) }\n\
        }\n";
    let off_bad_fix = Capture::new(offset_u32_core);
    let off_bad_out = off_bad_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(off_bad_out.status.code(), Some(1), "{off_bad_out:?}");
    let off_bad_status = status(&off_bad_out);
    assert_eq!(off_bad_status["status"], "unsupported", "{off_bad_status}");
    assert!(
        off_bad_status.to_string().contains("invalid pointer offset types"),
        "expected check_binary_types refusal on u32 RHS, got {off_bad_status}"
    );
    off_bad_fix.assert_no_capture_artifacts();
}

#[test]
fn unchecked_arith_intrinsics_and_intra_crate_and_sysroot_num_calls_capture() {
    // Direct unchecked_add/sub/mul intrinsics capture as `BinOp.*Unchecked`
    // under `--stdlib-crate=core` (where `#![feature(intrinsics)]` is pinned).
    let intrinsics_source = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u32 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_add<T: Copy>(x: T, y: T) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_sub<T: Copy>(x: T, y: T) -> T;\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn unchecked_mul<T: Copy>(x: T, y: T) -> T;\n\
        pub unsafe fn selected(a: u32, b: u32) -> u32 {\n\
            let s = unsafe { unchecked_add(a, b) };\n\
            let d = unsafe { unchecked_sub(s, 1) };\n\
            unsafe { unchecked_mul(d, 2) }\n\
        }\n";
    let intrinsics_fixture = Capture::new(intrinsics_source);
    let out = intrinsics_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = intrinsics_fixture.lean_source();
    for tok in ["BinOp.addUnchecked", "BinOp.subUnchecked", "BinOp.mulUnchecked"] {
        assert!(subject.contains(tok), "missing {tok}:\n{subject}");
    }

    // `zerocopy::layout::add_scaled_metadata` pattern (`usize::unchecked_mul`
    // + `usize::unchecked_add`) captures cleanly as `sysrootCall` on
    // `selected`.
    let add_scaled_source = b"pub unsafe fn add_scaled_metadata(base: usize, metadata: usize, multiple: usize) -> usize {\n\
            let scaled = unsafe { metadata.unchecked_mul(multiple) };\n\
            unsafe { base.unchecked_add(scaled) }\n\
        }\n";
    let scaled_fixture = Capture::new(add_scaled_source);
    let out = scaled_fixture
        .command()
        .arg("--select=add_scaled_metadata")
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = scaled_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && subject.contains("Trusted.MirAst.SysrootNumKind.uncheckedMul")
            && subject.contains("Trusted.MirAst.SysrootNumKind.uncheckedAdd")
            && subject.contains("Trusted.MirAst.IntWidth.isize false"),
        "{subject}"
    );
    let manifest = scaled_fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    assert_eq!(manifest["selected"][0]["path"], "add_scaled_metadata");
    assert_eq!(manifest["selected"][0]["body_index"], 0);

    // All 6 whitelisted `core::num` ops capture across signed/unsigned types.
    let all_sysroot_source = b"pub unsafe fn selected(a: u16, b: i128) -> u16 {\n\
            let u0 = a.wrapping_add(1);\n\
            let u1 = u0.wrapping_sub(2);\n\
            let u2 = u1.wrapping_mul(3);\n\
            let u3 = unsafe { u2.unchecked_add(1) };\n\
            let u4 = unsafe { u3.unchecked_sub(1) };\n\
            let u5 = unsafe { u4.unchecked_mul(2) };\n\
            let _s0 = b.wrapping_add(1);\n\
            let _s1 = unsafe { b.unchecked_sub(1) };\n\
            u5\n\
        }\n";
    let all_sysroot_fixture = Capture::new(all_sysroot_source);
    let out = all_sysroot_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = all_sysroot_fixture.lean_source();
    for kind in [
        "SysrootNumKind.wrappingAdd",
        "SysrootNumKind.wrappingSub",
        "SysrootNumKind.wrappingMul",
        "SysrootNumKind.uncheckedAdd",
        "SysrootNumKind.uncheckedSub",
        "SysrootNumKind.uncheckedMul",
    ] {
        assert!(subject.contains(kind), "missing {kind}:\n{subject}");
    }

    // Intra-crate multi-hop calls pull private helpers into `program.bodies`
    // while keeping `--select` root at `body_index: 0` and leaving
    // `census.selected` strictly for `--select` roots.
    let call_source = b"#[inline(never)] fn leaf(x: u16) -> u16 { x.wrapping_add(3) }\n\
        #[inline(never)] fn mid(x: u16) -> u16 { leaf(x).wrapping_mul(2) }\n\
        #[allow(dead_code)] fn unused_ptr(p: *const u8) -> *const u8 { p }\n\
        pub fn selected(x: u16) -> u16 { mid(x) }\n";
    let call_fixture = Capture::new(call_source);
    let out = call_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = call_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.call")
            && subject.contains("body_0")
            && subject.contains("body_1")
            && subject.contains("body_2"),
        "{subject}"
    );
    let manifest = call_fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    // Reachable helpers stay out of `selected` (and so out of the receipt).
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 1, "{manifest}");
    assert_eq!(manifest["selected"][0]["path"], "selected");
    assert_eq!(manifest["selected"][0]["body_index"], 0);
    let census = manifest["census"].as_array().unwrap();
    let mid_census = census.iter().find(|item| item["path"] == "mid").unwrap();
    assert_eq!(mid_census["selected"], false, "{mid_census}");

    // A top-level crate-local `mod core` transitive callee fails closed on
    // external-crate shadowing rather than emitting a `core::...` identity,
    // while a nested crate-local look-alike of `core::num::wrapping_add` stays
    // an ordinary intra-crate `call`, never a pinned `sysrootCall`.
    let shadow_callee_source = b"mod core {\n\
            pub mod num {\n\
                #[inline(never)]\n\
                pub fn wrapping_add(a: u16, b: u16) -> u16 { a ^ b }\n\
            }\n\
        }\n\
        pub fn selected(x: u16) -> u16 { crate::core::num::wrapping_add(x, 1) }\n";
    let shadow_fixture = Capture::new(shadow_callee_source);
    let shadow_out = shadow_fixture.selected_command().output().unwrap();
    assert_eq!(shadow_out.status.code(), Some(1), "{shadow_out:?}");
    let shadow_body = status(&shadow_out);
    assert_eq!(shadow_body["status"], "unsupported", "{shadow_body}");
    assert!(
        shadow_body.to_string().contains("external crate shadowing"),
        "top-level mod core callee must fail closed: {shadow_body}"
    );
    shadow_fixture.assert_no_capture_artifacts();

    let spoof_source = b"mod local {\n\
            pub mod core {\n\
                pub mod num {\n\
                    #[inline(never)]\n\
                    pub fn wrapping_add(a: u16, b: u16) -> u16 { a ^ b }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(x: u16) -> u16 { crate::local::core::num::wrapping_add(x, 1) }\n";
    let spoof_fixture = Capture::new(spoof_source);
    let out = spoof_fixture.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let subject = spoof_fixture.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.call")
            && !subject.contains("sysrootCall")
            && !subject.contains("SysrootNumKind"),
        "{subject}"
    );
}

#[test]
fn unsupported_calls_fail_closed() {
    let bad_call_cases: &[(&str, &[u8], &str)] = &[
        (
            "indirect_fn_ptr_call",
            b"pub fn selected(f: fn(u16) -> u16, x: u16) -> u16 { f(x) }\n",
            "unsupported",
        ),
        (
            "external_non_whitelisted_core_call",
            b"pub fn selected(x: u16) -> u16 { x.swap_bytes() }\n",
            "unsupported core call",
        ),
        (
            "track_caller_intra_crate_callee",
            b"#[track_caller] fn helper(x: u16) -> u16 { x }\n\
              pub fn selected(x: u16) -> u16 { helper(x) }\n",
            "#[track_caller]",
        ),
        (
            "transitive_unsupported_helper",
            b"fn bad_helper(a: f32) -> f32 { a + 1.0 }\n\
              pub fn selected(a: u32) -> u32 { let _ = bad_helper(1.0); a }\n",
            "unsupported",
        ),
    ];
    for (name, source, expected) in bad_call_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn each_sysroot_num_method_captures_its_own_kind() {
    // Each `core::num` method maps to exactly one `SysrootNumKind`; a swapped
    // entry would otherwise still emit some valid kind.
    let kinds = [
        ("unchecked_add", "uncheckedAdd"),
        ("unchecked_sub", "uncheckedSub"),
        ("unchecked_mul", "uncheckedMul"),
        ("wrapping_add", "wrappingAdd"),
        ("wrapping_sub", "wrappingSub"),
        ("wrapping_mul", "wrappingMul"),
    ];
    for (method, kind) in kinds {
        let source = format!(
            "pub unsafe fn selected(a: u16, b: u16) -> u16 {{\n\
                 #[allow(unused_unsafe)]\n\
                 unsafe {{ a.{method}(b) }}\n\
             }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{method}: {output:?}");
        let subject = fixture.lean_source();
        for (_, other) in kinds {
            let needle = format!("Trusted.MirAst.SysrootNumKind.{other} ");
            assert_eq!(
                subject.contains(&needle),
                other == kind,
                "{method} must capture only `{kind}`:\n{subject}"
            );
        }
    }
}

#[test]
fn profile_v1_calls_and_profile_v2_core_calls_stay_disjoint() {
    // `usize::unchecked_sub` is in the Profile v2 `CoreCallOp` table, so it
    // lowers to `coreCall` rather than the Profile v1 `sysrootCall` path.
    let core_call = Capture::new(
        b"pub unsafe fn selected(a: usize, b: usize) -> usize {\n\
              unsafe { a.unchecked_sub(b) }\n\
          }\n",
    );
    let output = core_call.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let subject = core_call.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.coreCall")
            && subject.contains("Trusted.MirAst.CoreCallOp.usizeUncheckedSub")
            && !subject.contains("Trusted.MirAst.TerminatorKind.sysrootCall"),
        "{subject}"
    );

    // Primitive division-by-zero `Assert` stays on Profile v1, so intra-crate
    // calls to `helper` remain admitted in Profile v1.
    let v1_div_call = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b) }\n",
    );
    let v1_div_call_out = v1_div_call.selected_command().output().unwrap();
    assert!(v1_div_call_out.status.success(), "{v1_div_call_out:?}");
    assert_eq!(v1_div_call.manifest()["program"]["mir_profile_version"], 1);

    // Lowering `assert!` to `CoreCallOp.panicAbort` under `--panic=abort` makes
    // `helper` a Profile v2 body. Intra-crate calls are admitted in both
    // profiles, so the whole program is captured as Profile v2.
    let v2_call = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { assert!(b != 0); a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b) }\n",
    );
    let output = v2_call.selected_command().arg("--panic=abort").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(v2_call.manifest()["program"]["mir_profile_version"], 2);
    assert!(v2_call.lean_source().contains("Trusted.MirAst.TerminatorKind.call\n"));

    // Profile v2 also admits the `core::num` sysroot path, which stays a
    // `sysrootCall` rather than a `coreCall`.
    let mixed = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { assert!(b != 0); a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b).wrapping_add(1) }\n",
    );
    let output = mixed.selected_command().arg("--panic=abort").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(mixed.manifest()["program"]["mir_profile_version"], 2);
    let mixed_lean = mixed.lean_source();
    assert!(
        mixed_lean.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && mixed_lean.contains("Trusted.MirAst.SysrootNumKind.wrappingAdd"),
        "{mixed_lean}"
    );
}

/// A single body whose blocks carry several thousand numeric literals exceeds
/// Lean's default `maxRecDepth` when emitted as one definition, so capture
/// splits its blocks into 16-block chunk definitions.
#[test]
fn many_block_body_compiles_in_lean_under_default_max_rec_depth() {
    let mut source =
        String::from("pub fn many_blocks(x: u32) -> u32 {\n    let mut acc: u32 = x;\n");
    for idx in 0..96u32 {
        let _ = writeln!(
            source,
            "    if acc == {idx}u32 {{ acc = ((acc ^ {}u32) & {}u32) | {}u32; }}",
            idx * 7919 + 1,
            idx * 104_729 + 3,
            idx * 15_485_863 + 5
        );
    }
    source.push_str("    acc\n}\n");
    let fixture = Capture::new(source.as_bytes());
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "expected many-block capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    let blocks = manifest["program"]["bodies"][0]["blocks"].as_array().unwrap().len();
    assert!(blocks >= 160, "expected at least 160 blocks, got {blocks}");

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    let last_chunk = (blocks - 1) / 16;
    assert!(lean_text.contains(&format!(
        "def body_0_blocks_c{last_chunk} : _root_.List Trusted.MirAst.BasicBlock :="
    )));
    assert!(!lean_text.contains(&format!("def body_0_blocks_c{}", last_chunk + 1)));

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn core_num_calls_beside_a_profile_v2_trigger_capture_under_profile_v2() {
    // Each case pairs a `core::num` sysroot call with a construct that selects
    // Profile v2, in another body or the same one. Profile v2 admits the
    // sysroot call, so the crate captures under Profile v2.
    // (name, source, extra flags)
    type Case<'a> = (&'a str, &'a [u8], &'a [&'a str]);
    let cases: [Case<'_>; 2] = [
        (
            // `--overflow-checks` gives `helper` an optional `Add` overflow
            // `Assert`, which selects Profile v2 for `caller`'s intra-crate
            // call and `wrapping_add` sysroot call too.
            "overflow_checks",
            b"pub fn helper(x: u32) -> u32 { x + 1 }\n\
              pub fn caller(x: u32) -> u32 { helper(x).wrapping_add(1) }\n",
            &["--overflow-checks"],
        ),
        (
            // Building the `(u64, bool)` return value with a tuple aggregate
            // selects Profile v2 for the body's own `wrapping_sub` call.
            "tuple_return",
            b"pub fn sub_borrow(a: u64, b: u32) -> (u64, bool) {\n\
                  let c = b as u64;\n\
                  (a.wrapping_sub(c), a < c)\n\
              }\n",
            &[],
        ),
    ];
    for (name, source, flags) in cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").args(flags).output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2, "{name}");
    }
}

#[test]
fn thousand_one_hundred_function_crate_compiles_in_lean_under_default_max_rec_depth() {
    let mut source = String::with_capacity(64 * 1024);
    for idx in 0..1_100usize {
        let _ = writeln!(source, "pub fn f_{idx}(x: u64) -> u64 {{ (x ^ {idx}u64) + 1u64 }}");
    }
    let fixture = Capture::new(source.as_bytes());
    let output = fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=2000")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected 1,100-function crate capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1_100);

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("def body_0 : Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def body_1099 : Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def bodies_chunk_0 : _root_.List Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def bodies_chunk_68 : _root_.List Trusted.MirAst.Body :="));
    assert!(!lean_text.contains("def bodies_chunk_69"));
    assert!(lean_text.contains("(_root_.List.append "));

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn mir_preserve_ub_retains_bare_and_projected_place_mentions() {
    // `-Zmir-preserve-ub` disables `RemovePlaceMention` before
    // `Runtime(PostCleanup)`. A bare unprojected `Sized` local mention survives
    // into `capture.json` as `place_mention` and renders cleanly to Lean.
    let bare = Capture::new(
        b"pub fn selected(x: u64) -> u64 {\n\
              let _ = x;\n\
              x\n\
          }\n",
    );
    let output = bare.selected_command().output().unwrap();
    assert!(
        output.status.success(),
        "bare PlaceMention capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = bare.manifest();
    assert_eq!(manifest["configuration"]["mir_preserve_ub"], true);
    let has_place_mention = manifest["program"]["bodies"][0]["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|bb| bb["statements"].as_array().unwrap())
        .any(|stmt| stmt["kind"] == "place_mention");
    assert!(
        has_place_mention,
        "expected -Zmir-preserve-ub to preserve PlaceMention in Runtime(PostCleanup) MIR: {manifest}"
    );
    let captured_lean = bare.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        lean_text.contains("Trusted.MirAst.StatementKind.nop"),
        "expected bare PlaceMention to render as StatementKind.nop in Captured.lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);

    // `let _ = p.0;` emits a projected `PlaceMention((_1.0: u64))`. Without
    // `-Zmir-preserve-ub`, `RemovePlaceMention` would erase it; with it,
    // capture records it as `place_mention_place`, which renders as
    // `StatementKind.placeMention` (a non-moving read in Profile v2).
    let projected = Capture::new(
        b"pub fn selected(p: (u64, bool)) -> u64 {\n\
              let _ = p.0;\n\
              p.0\n\
          }\n",
    );
    assert_projected_place_mention_captured(&projected);

    // `match (*p).f { .. }` mentions the scrutinee through the reference
    // (`PlaceMention((*_1).1)`) before reading its discriminant.
    let deref = Capture::new(
        b"pub struct S {\n\
              pub a: u32,\n\
              pub f: Option<u64>,\n\
          }\n\
          pub fn selected(p: &S) -> u64 {\n\
              match p.f {\n\
                  Some(x) => x,\n\
                  None => 0,\n\
              }\n\
          }\n",
    );
    assert_projected_place_mention_captured(&deref);

    // A mention is checked as a read of its place: `let _ = *s;` with an
    // unsized pointee is refused as any unsized deref read is.
    let unsized_deref = Capture::new(
        b"pub fn selected(s: &[u8]) -> usize {\n\
              let _ = *s;\n\
              0\n\
          }\n",
    );
    let output = unsized_deref.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("unsized deref of"),
        "expected the mentioned place to be checked as a read, got {failure}"
    );
    unsized_deref.assert_no_capture_artifacts();
}

/// Assert that `capture` succeeds, records a `place_mention_place`
/// statement, and renders it as `StatementKind.placeMention`.
fn assert_projected_place_mention_captured(capture: &Capture) {
    let output = capture.selected_command().output().unwrap();
    assert!(
        output.status.success(),
        "projected PlaceMention capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = capture.manifest();
    let has_projected = manifest["program"]["bodies"][0]["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|bb| bb["statements"].as_array().unwrap())
        .any(|stmt| stmt["kind"] == "place_mention_place");
    assert!(has_projected, "expected a place_mention_place statement: {manifest}");
    let captured_lean = capture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        lean_text.contains("Trusted.MirAst.StatementKind.placeMention"),
        "expected StatementKind.placeMention in Captured.lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn ergonomic_clones_and_call_source_use_fail_closed_at_capture() {
    // Even on a pure scalar function, enabling `#![feature(ergonomic_clones)]`
    // activates post-capture `optimize_use_clone` in `rustc_codegen_ssa` and
    // must fail closed during capture.
    let feature_only = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = feature_only.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal, got {failure}"
    );
    feature_only.assert_no_capture_artifacts();

    // Concrete `.use` syntax requires `#![feature(ergonomic_clones)]`. Here
    // `Wrapper` is `!Copy`, so `rustc_mir_build` lowers `x.use` to
    // `TerminatorKind::Call { call_source: CallSource::Use, .. }` rather than
    // `Rvalue::Use(Copy)` (`capture::collect`, with `extract::body` in defense
    // in depth, rejects `ergonomic_clones` first with no published capture
    // artifacts, while `extract::tests` directly unit-tests
    // `check_call_source(mir::CallSource::Use)` via
    // `call_source_use_fails_closed_while_other_call_sources_pass_guard`).
    let use_site = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          use core::clone::UseCloned;\n\
          pub struct Wrapper(pub u32);\n\
          impl Clone for Wrapper {\n\
              fn clone(&self) -> Self { Wrapper(self.0 + 1) }\n\
          }\n\
          impl UseCloned for Wrapper {}\n\
          pub fn selected(x: Wrapper) -> u32 {\n\
              let a = x.use;\n\
              a.0\n\
          }\n",
    );
    let output = use_site.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal on use site, got {failure}"
    );
    use_site.assert_no_capture_artifacts();

    // Even a bodyless crate enabling `#![feature(ergonomic_clones)]` under
    // `--scope=crate` must fail closed before reaching per-body extraction.
    let bodyless_crate = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          pub struct Empty;\n",
    );
    let output = bodyless_crate.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal on bodyless crate, got {failure}"
    );
    bodyless_crate.assert_no_capture_artifacts();
}

#[test]
fn whole_crate_refuses_exported_macros_but_allows_crate_private_macro_rules() {
    let exported = b"#[macro_export]\n\
        macro_rules! read_at {\n\
            ($a:expr) => { unsafe { ::core::ptr::read($a as *const u8) } };\n\
        }\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(exported);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("Macro("),
        "expected exported macro refusal, got {failure}"
    );
    fixture.assert_no_capture_artifacts();

    // Crate-private helper `macro_rules!` only affects crate-local bodies that
    // are already captured in MIR, so whole-crate capture continues to admit it.
    let private_helper = b"macro_rules! zero_lit {\n\
            () => { 0u64 };\n\
        }\n\
        pub fn zero() -> u64 { zero_lit!() }\n";
    let ok_fixture = Capture::new(private_helper);
    let ok_output = ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_output.status.success(),
        "crate-private macro_rules! should pass whole-crate capture:\n{}\n{}",
        stdout(&ok_output),
        stderr(&ok_output)
    );
    let manifest = ok_fixture.manifest();
    let macro_entry = manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["path"] == "zero_lit")
        .expect("private macro should appear in census");
    assert_eq!(macro_entry["required"], false, "{macro_entry}");
    assert_eq!(macro_entry["selected"], false, "{macro_entry}");
}

#[test]
fn whole_crate_refuses_exported_macro_rules_without_unsafe_tokens() {
    // The first eight definitions spell neither `unsafe` nor `global_asm`,
    // yet each lets a downstream `#![forbid(unsafe_code)]` crate emit global
    // assembly, an unsafe block, or an unsafe function that the `unsafe_code`
    // lint does not report, because the construct takes a span from the
    // external definition. The last one can carry no unsafe code at all:
    // exported macros stay refused regardless of their tokens.
    let cases: [(&str, &[u8]); 9] = [
        // `up::m!(core::arch::global_asm);`
        (
            "path metavariable",
            b"#[macro_export] macro_rules! m { ($p:path) => { $p!(\"nop\"); }; }\n",
        ),
        // `up::m!(global_asm);` through a glob re-export.
        (
            "glob re-export",
            b"pub use core::arch::*;\n\
              #[macro_export]\n\
              macro_rules! m { ($x:ident) => { $crate::$x!(\"nop\"); }; }\n",
        ),
        // `up::m!(global_asm);`
        (
            "ident metavariable",
            b"#[macro_export] macro_rules! m { ($m:ident) => { core::arch::$m!(\"nop\"); }; }\n",
        ),
        // `use core::arch::global_asm as inner; up::m!();`
        ("call-site name", b"#[macro_export] macro_rules! m { () => { inner!(\"nop\"); }; }\n"),
        // `use core::arch::global_asm as g; up::m!();`
        (
            "call-site crate path",
            b"#[macro_export] macro_rules! m { () => { crate::g!(\"nop\"); }; }\n",
        ),
        // `up::m!(core::arch::global_asm, !);`
        (
            "caller-supplied bang",
            b"#[macro_export] macro_rules! m { ($p:path, $b:tt) => { $p $b (\"nop\"); }; }\n",
        ),
        // `up::m!(unsafe *p)`: the block ends in definition tokens.
        (
            "caller-supplied unsafe",
            b"#[macro_export] macro_rules! m { ($u:tt $($b:tt)*) => { $u { $($b)* } }; }\n",
        ),
        // `up::m!(pub unsafe fn g());`
        (
            "caller-supplied unsafe fn",
            b"#[macro_export] macro_rules! m { ($($t:tt)*) => { $($t)* {} }; }\n",
        ),
        // A recursive tt-muncher with no reachable unsafe construct.
        (
            "tt-muncher",
            b"#[macro_export]\n\
              macro_rules! count_tts {\n\
                  () => { 0usize };\n\
                  ($head:tt $($tail:tt)*) => { 1usize + $crate::count_tts!($($tail)*) };\n\
              }\n",
        ),
    ];
    for (name, source) in cases {
        let mut full = source.to_vec();
        full.extend_from_slice(b"pub fn zero() -> u64 { 0 }\n");
        let fixture = Capture::new(&full);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("Macro("),
            "{name}: expected exported macro refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // `macro` 2.0 (`#![feature(decl_macro)]`) is now blocked even earlier by
    // the closed positive feature allowlist (while `DefKind::Macro` remains
    // required as defense in depth).
    let decl_macro_fixture = Capture::new(
        b"#![feature(decl_macro)]\npub macro zero_v2() { 0u64 }\npub fn zero() -> u64 { 0 }\n",
    );
    let decl_out = decl_macro_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(decl_out.status.code(), Some(1), "{decl_out:?}");
    let decl_failure = status(&decl_out);
    assert_eq!(decl_failure["status"], "unsupported", "{decl_failure}");
    assert!(
        decl_failure.to_string().contains("#![feature(decl_macro)] is unsupported"),
        "expected decl_macro refusal, got {decl_failure}"
    );
    decl_macro_fixture.assert_no_capture_artifacts();
}

#[test]
fn whole_crate_admits_inline_hints_on_trait_method_declarations_only() {
    // rustc ignores (with a warning) `#[inline]` on a bodyless trait method;
    // capture admits the same modes `codegen_attrs` admits on bodies.
    let source = b"#![allow(unused_attributes)]\n\
        pub trait ConstantTimeEq {\n\
            #[inline]\n\
            fn ct_eq(&self, other: &Self) -> u8;\n\
            #[inline(always)]\n\
            fn ct_ne(&self, other: &Self) -> u8;\n\
            #[inline(never)]\n\
            fn ct_id(&self) -> u8;\n\
        }\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "inline hints on trait method declarations should pass whole-crate capture:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );

    // Other attributes on declarations, and `#[inline]` on non-method items,
    // stay refused.
    for (expected, source) in [
        (
            "AssocFn: unmodeled attribute",
            b"#![allow(unused_attributes)]\n\
              pub trait T { #[cold] fn f(&self) -> u8; }\n"
                .as_slice(),
        ),
        (
            "AssocConst",
            b"#![allow(unused_attributes)]\n\
              pub trait T { #[inline] const C: u8; }\n"
                .as_slice(),
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{expected}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{expected}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "expected {expected:?} refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn crate_type_attribute_is_admitted_only_when_it_restates_lib() {
    for attr in ["#![crate_type = \"rlib\"]\n", "#![crate_type = \"lib\"]\n"] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        for scope in ["--scope=crate", "--select=selected"] {
            let fixture = Capture::new(source.as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert!(
                output.status.success(),
                "{attr:?} {scope} should be admitted:\n{}\n{}",
                stdout(&output),
                stderr(&output)
            );
        }
    }

    let refused_lib_sources = [
        "#![crate_type = \"dylib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"cdylib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"staticlib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"proc-macro\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"bin\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"rlib\"]\n#![crate_type = \"proc-macro\"]\n\
         pub fn selected(x: u64) -> u64 { x }\n",
        "#![cfg_attr(all(), crate_type = \"rlib\")]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![cfg_attr(any(), crate_type = \"rlib\")]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type]\npub fn selected(x: u64) -> u64 { x }\n",
    ];
    for source in refused_lib_sources {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{source:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{source:?}: {failure}");
        assert!(failure.to_string().contains("crate_type"), "{source:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // A `lib`/`rlib` attribute does not match a binary capture.
    let bin = Capture::new(b"#![crate_type = \"rlib\"]\nfn main() {}\n");
    let output = bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("crate_type"), "{failure}");
    bin.assert_no_capture_artifacts();
}

#[test]
fn crate_root_cfg_attr_with_non_literal_arguments_is_refused() {
    // `Attribute::meta` cannot parse a non-literal value such as
    // `concat!(..)`, so the pre-expansion check must refuse the whole
    // attribute rather than skip the `feature` or `crate_type` inside it.
    // The same holds for brackets in place of parentheses.
    for attr in [
        "#![cfg_attr(all(), doc = concat!(\"a\"), feature(rustc_private))]\n",
        "#![cfg_attr(any(), doc = concat!(\"a\"), crate_type = \"rlib\")]\n",
        "#![cfg_attr(any(), crate_type = concat!(\"r\", \"lib\"))]\n",
        "#![cfg_attr(any(), doc = concat!(\"a\"), crate_type = \"proc-macro\")]\n",
        "#![cfg_attr[all(), feature(rustc_private)]]\n",
    ] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{attr:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{attr:?}: {failure}");
        assert!(failure.to_string().contains("unparsed"), "{attr:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // `Attribute::meta` reads `unsafe(..)` inside a `cfg_attr` as a meta item
    // named `unsafe`; what it wraps must be checked too.
    for (attr, expected) in [
        ("#![cfg_attr(all(), unsafe(feature(rustc_private)))]\n", "rustc_private"),
        ("#![cfg_attr(all(), unsafe(r#feature(r#rustc_private)))]\n", "rustc_private"),
        ("#![cfg_attr(all(), unsafe(cfg_attr(all(), feature(rustc_private))))]\n", "rustc_private"),
        ("#![cfg_attr(any(), unsafe(crate_type = \"proc-macro\"))]\n", "crate_type"),
        ("#![cfg_attr(any(), unsafe(crate_type = \"rlib\"))]\n", "crate_type"),
    ] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{attr:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{attr:?}: {failure}");
        assert!(failure.to_string().contains(expected), "{attr:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // A non-literal crate-level `doc` stays admitted.
    let fixture = Capture::new(b"#![doc = concat!(\"a\")]\npub fn selected(x: u64) -> u64 { x }\n");
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "non-literal crate doc should pass:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
}

#[test]
fn whole_crate_refuses_itemless_link_foreign_block_and_native_libraries() {
    let linked_foreign = b"#[link(name = \"nonexistent_native_lib\")]\n\
        unsafe extern \"C\" {}\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(linked_foreign);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ForeignMod"),
        "expected ForeignMod refusal, got {failure}"
    );
    fixture.assert_no_capture_artifacts();

    // Even in selected-unit mode, crate-local native library directives are
    // refused by the belt-and-suspenders `native_libraries` check.
    let sel_fixture = Capture::new(linked_foreign);
    let sel_output = sel_fixture.command().arg("--select=zero").output().unwrap();
    assert_eq!(sel_output.status.code(), Some(1), "{sel_output:?}");
    let sel_failure = status(&sel_output);
    assert_eq!(sel_failure["status"], "unsupported", "{sel_failure}");
    assert!(
        sel_failure.to_string().contains("crate-local native libraries are unsupported"),
        "expected native_libraries refusal, got {sel_failure}"
    );
    sel_fixture.assert_no_capture_artifacts();
}

#[test]
fn nostd_nomain_binary_selected_unit_captures_panic_handler_and_diverging_call() {
    let nostd_src = br#"#![no_std]
#![no_main]

use core::panic::PanicInfo;

unsafe extern "C" {
    fn zx_process_exit(code: i32) -> !;
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    unsafe { zx_process_exit(1) }
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    unsafe { zx_process_exit(0) }
}

#[inline(never)]
fn loop_forever() -> ! {
    loop {}
}

pub unsafe fn guarded_exit(x: u64) -> u64 {
    if x == 0 {
        unsafe { zx_process_exit(1) }
    }
    x
}

pub unsafe fn guarded_local_diverge(flag: bool) -> u64 {
    if flag {
        42
    } else {
        loop_forever()
    }
}

pub fn spin_never() -> ! {
    loop {}
}
"#;

    // 1. Selected function with diverging foreign `-> !` call compiles and captures
    // under `--crate-type=bin --panic=abort`, emitting `.unsupported` for `target: None`.
    let fixture = Capture::new(nostd_src);
    let output = fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=guarded_exit"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest_raw = std::fs::read_to_string(fixture.output.join("capture.json")).unwrap();
    let manifest: serde_json::Value = serde_json::from_str(&manifest_raw).unwrap();
    assert_eq!(manifest["configuration"]["crate_type"], "bin");
    assert_eq!(manifest["configuration"]["panic"], "abort");
    assert_eq!(manifest["program"]["panic"], "abort");
    assert_eq!(manifest["program"]["has_local_panic_handler"], true);
    let lean_path = fixture.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean_src.contains("hasLocalPanicHandler := true"),
        "expected crate-local #[panic_handler] to emit hasLocalPanicHandler := true:\n{lean_src}"
    );
    assert!(
        lean_src.contains("Trusted.MirAst.TerminatorKind.unsupported"),
        "expected diverging `-> !` call to emit TerminatorKind.unsupported:\n{lean_src}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // 2. Selected function calling a local `-> !` helper also lowers `target: None`
    // cleanly without accepting returning calls.
    let local_div_fixture = Capture::new(nostd_src);
    let local_div_out = local_div_fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=guarded_local_diverge"])
        .output()
        .unwrap();
    assert!(local_div_out.status.success(), "{local_div_out:?}");
    compile_captured_lean_if_trusted_sources_present(
        &local_div_fixture.output.join("Captured.lean"),
    );

    // 3. Selected function returning `!` (`MirTy.never`) captures cleanly.
    let spin_fixture = Capture::new(nostd_src);
    let spin_out = spin_fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=spin_never"])
        .output()
        .unwrap();
    assert!(spin_out.status.success(), "{spin_out:?}");
    compile_captured_lean_if_trusted_sources_present(&spin_fixture.output.join("Captured.lean"));

    // 4. Selecting `_start` (`no_mangle` + `extern "C"`) or `panic` (`&PanicInfo`)
    // must still fail closed.
    for forbidden_root in ["_start", "panic"] {
        let bad_sel = Capture::new(nostd_src);
        let bad_out = bad_sel
            .command()
            .args(["--crate-type=bin", "--panic=abort", &format!("--select={forbidden_root}")])
            .output()
            .unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{forbidden_root}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{failure}");
        bad_sel.assert_no_capture_artifacts();
    }

    // 5. Whole-crate mode refuses the `#![no_std]` binary crate because `#[panic_handler]`
    // (`PanicImpl`), `ForeignMod`, and `_start` ABI/`no_mangle` are excluded from crate scope.
    let crate_bad = Capture::new(nostd_src);
    let crate_out = crate_bad
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert_eq!(crate_out.status.code(), Some(1), "{crate_out:?}");
    let crate_status = status(&crate_out);
    assert_eq!(crate_status["status"], "unsupported");
    assert!(
        crate_status.to_string().contains("PanicImpl"),
        "expected PanicImpl whole-crate refusal, got {crate_status}"
    );
    crate_bad.assert_no_capture_artifacts();

    // 6. Omitting `--panic=abort` defaults to `--panic=unwind` and fails closed.
    let unwind_bad = Capture::new(nostd_src);
    let unwind_out =
        unwind_bad.command().args(["--crate-type=bin", "--select=guarded_exit"]).output().unwrap();
    assert_eq!(unwind_out.status.code(), Some(1), "{unwind_out:?}");
    assert_eq!(status(&unwind_out)["status"], "compiler_failed");
    unwind_bad.assert_no_capture_artifacts();
}

#[test]
fn binary_capture_boundaries_admit_std_bin_and_refuse_lib_panic_impl_returning_calls_and_static() {
    // 1. Standard library-backed binary (`fn main() {}`) passes whole-crate capture.
    let std_bin = b"pub fn answer() -> u64 { 42 }\nfn main() {}\n";
    let ok_bin = Capture::new(std_bin);
    let ok_out = ok_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    let manifest_raw = std::fs::read_to_string(ok_bin.output.join("capture.json")).unwrap();
    let manifest: serde_json::Value = serde_json::from_str(&manifest_raw).unwrap();
    assert_eq!(manifest["configuration"]["crate_type"], "bin");
    assert_eq!(manifest["configuration"]["panic"], "unwind");
    compile_captured_lean_if_trusted_sources_present(&ok_bin.output.join("Captured.lean"));

    // 2. Crate-local `#[panic_handler]` (`LangItem::PanicImpl`) remains refused on `--crate-type=lib`.
    let nostd_lib_with_panic = br#"#![no_std]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! { loop {} }
pub fn id(x: u64) -> u64 { x }
"#;
    let bad_lib = Capture::new(nostd_lib_with_panic);
    let bad_lib_out = bad_lib
        .command()
        .args(["--crate-type=lib", "--panic=abort", "--select=id"])
        .output()
        .unwrap();
    assert_eq!(bad_lib_out.status.code(), Some(1), "{bad_lib_out:?}");
    let bad_lib_status = status(&bad_lib_out);
    assert_eq!(bad_lib_status["status"], "unsupported", "{bad_lib_status}");
    assert!(
        bad_lib_status.to_string().contains("PanicImpl")
            || bad_lib_status.to_string().contains("lang item"),
        "expected PanicImpl refusal on lib crate, got {bad_lib_status}"
    );
    bad_lib.assert_no_capture_artifacts();

    // 3. Crate-level `#![crate_type = "bin"]` attribute stays refused even when `--crate-type=bin`
    // is explicitly requested on the CLI.
    let attr_bin = Capture::new(b"#![crate_type = \"bin\"]\nfn main() {}\n");
    let attr_out = attr_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert_eq!(attr_out.status.code(), Some(1), "{attr_out:?}");
    let attr_status = status(&attr_out);
    assert_eq!(attr_status["status"], "unsupported", "{attr_status}");
    assert!(
        attr_status.to_string().contains("crate_type"),
        "expected crate_type attribute refusal, got {attr_status}"
    );
    attr_bin.assert_no_capture_artifacts();

    // 4. Intra-crate returning calls (`target: Some(_)`) succeed in `bin`,
    // while unsupported external returning calls remain refused in both `bin`
    // and `lib`.
    let returning_call = b"#[inline(never)] fn helper() -> u64 { 1 }\npub fn caller() -> u64 { helper() }\nfn main() {}\n";
    let call_bin = Capture::new(returning_call);
    let call_out =
        call_bin.command().args(["--crate-type=bin", "--select=caller"]).output().unwrap();
    assert!(call_out.status.success(), "{call_out:?}");

    let unsupported_call =
        b"pub fn caller(x: u64) -> u64 { x.swap_bytes() }\nfn main() {}\n";
    let unsup_bin = Capture::new(unsupported_call);
    let unsup_out =
        unsup_bin.command().args(["--crate-type=bin", "--select=caller"]).output().unwrap();
    assert_eq!(unsup_out.status.code(), Some(1), "{unsup_out:?}");
    assert_eq!(status(&unsup_out)["status"], "unsupported");
    unsup_bin.assert_no_capture_artifacts();

    // 5. `static` items remain refused (`StaticDef` / `GlobalAlloc::Static`).
    let static_src = b"static S: u64 = 7;\npub fn read_static() -> u64 { S }\n";
    let static_bad = Capture::new(static_src);
    let static_out = static_bad.command().args(["--select=read_static"]).output().unwrap();
    assert_eq!(static_out.status.code(), Some(1), "{static_out:?}");
    assert_eq!(status(&static_out)["status"], "unsupported");
    static_bad.assert_no_capture_artifacts();
}

#[test]
fn required_consts_and_unevaluated_constants_capture_and_typecheck_in_lean() {
    let source = b"#[repr(i8)]\n\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        const NEG: NarrowSigned = NarrowSigned::Neg;\n\
        const ANSWER: u64 = 19 + 23;\n\
        const UNIT: () = ();\n\
        pub fn make_neg() -> NarrowSigned { NEG }\n\
        pub fn inline_const_ok() -> u64 {\n\
            const { assert!(core::mem::size_of::<usize>() == 8); }\n\
            ANSWER\n\
        }\n\
        pub fn make_unit() -> () { UNIT }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args(["--select=make_neg", "--select=inline_const_ok", "--select=make_unit"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected required_consts capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    let lean_text = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 255)"),
        "expected evaluated NarrowSigned::Neg (-1i8 = 255) in Lean:\n{lean_text}"
    );
    assert!(
        lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 42)"),
        "expected evaluated ANSWER (42) in Lean:\n{lean_text}"
    );
    assert!(
        lean_text.contains("ConstLit.zeroSized"),
        "expected evaluated UNIT zeroSized constant in Lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn required_consts_post_monomorphization_errors_fail_closed() {
    let dead_branch_pme = b"pub fn pme<T>() -> usize {\n\
            if false {\n\
                const { assert!(core::mem::size_of::<T>() > 0); }\n\
            }\n\
            1\n\
        }\n";
    let ok_fixture = Capture::new(dead_branch_pme);
    let ok_out = ok_fixture
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"pme","args":["usize"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected non-ZST PME check to pass:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );

    let fail_fixture = Capture::new(dead_branch_pme);
    let fail_out = fail_fixture
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"pme","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(1), "{fail_out:?}");
    let failure = status(&fail_out);
    assert!(
        failure["status"] == "compiler_failed" || failure["status"] == "unsupported",
        "expected fail-closed PME refusal, got {failure}"
    );
    fail_fixture.assert_no_capture_artifacts();

    let promoted_pme = b"pub fn promoted_pme<T>() -> usize {\n\
            if false {\n\
                let _ = &const { assert!(core::mem::size_of::<T>() > 0); };\n\
            }\n\
            2\n\
        }\n";
    let promo_fail = Capture::new(promoted_pme);
    let promo_out = promo_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"promoted_pme","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(promo_out.status.code(), Some(1), "{promo_out:?}");
    let promo_failure = status(&promo_out);
    assert!(
        promo_failure["status"] == "compiler_failed" || promo_failure["status"] == "unsupported",
        "expected fail-closed promoted PME refusal, got {promo_failure}"
    );
    promo_fail.assert_no_capture_artifacts();

    let assoc_const_pme = b"pub trait Guard: Sized {\n\
            const OK: usize = {\n\
                assert!(core::mem::size_of::<Self>() > 0);\n\
                core::mem::size_of::<Self>()\n\
            };\n\
        }\n\
        impl Guard for u64 {}\n\
        impl Guard for () {}\n\
        pub fn read_guard<T: Guard>() -> usize { T::OK }\n";
    let assoc_ok = Capture::new(assoc_const_pme);
    let assoc_ok_out = assoc_ok
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"read_guard","args":["u64"]}"#)
        .output()
        .unwrap();
    assert!(
        assoc_ok_out.status.success(),
        "expected associated const Guard::<u64> to pass:\n{}\n{}",
        stdout(&assoc_ok_out),
        stderr(&assoc_ok_out)
    );
    let assoc_lean = std::fs::read_to_string(assoc_ok.output.join("Captured.lean")).unwrap();
    assert!(assoc_lean.contains("ConstLit.scalar (BitVec.ofNat 128 8)"), "{assoc_lean}");

    let assoc_fail = Capture::new(assoc_const_pme);
    let assoc_fail_out = assoc_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"read_guard","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(assoc_fail_out.status.code(), Some(1), "{assoc_fail_out:?}");
    assoc_fail.assert_no_capture_artifacts();
}

#[test]
fn explicit_concrete_monomorphization_captures_generics_consts_lifetimes_and_trait_impls() {
    let source = b"pub fn non_generic(x: u64) -> u64 { x }\n\
        pub fn id<T>(x: T) -> T { x }\n\
        pub fn add_const<const N: usize>(x: usize) -> usize { x + N }\n\
        pub fn with_lt<'a, T: 'a>(x: u64) -> u64 { x }\n\
        pub trait Tag {\n\
            fn tag() -> u8;\n\
        }\n\
        impl Tag for core::mem::ManuallyDrop<u8> {\n\
            fn tag() -> u8 { 7 }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .arg("--select=non_generic")
        .arg("--instantiate")
        .arg(r#"{"path":"id","args":["usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"id","args":["bool"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"add_const","args":["42"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"with_lt","args":["'static","usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"with_lt","args":["usize"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"Tag::tag","args":["core::mem::ManuallyDrop<u8>"]}"#)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected monomorphic instantiation capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    let identities: Vec<&str> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    // `with_lt<'static, usize>` and `with_lt<usize>` normalize to the same
    // concrete `ty::Instance` and deduplicate to one body.
    assert_eq!(identities.len(), 6, "unexpected identities: {identities:?}");
    assert!(identities.contains(&"rust-path-v1::non_generic"));
    assert!(identities.contains(&"rust-path-v1::id::<usize>"));
    assert!(identities.contains(&"rust-path-v1::id::<bool>"));
    assert!(identities.contains(&"rust-path-v1::add_const::<42>"));
    assert!(identities.iter().any(|id| id.contains("with_lt") && id.contains("usize")));
    assert!(identities.iter().any(|id| id.contains("ManuallyDrop<u8> as Tag>::tag")));
    let lean_text = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 42)"), "{lean_text}");
    assert!(lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 7)"), "{lean_text}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn non_generic_instantiation_shares_body_with_reachable_calls() {
    let source = b"#[inline(never)] pub fn helper(x: u16) -> u16 { x.wrapping_add(1) }\n\
        pub fn selected(x: u16) -> u16 { helper(x) }\n\
        #[inline(never)]\n\
        pub fn countdown(n: u16) -> u16 {\n\
            if n == 0 { 0 } else { countdown(n.wrapping_sub(1)) }\n\
        }\n";
    let identities = |manifest: &Value| -> Vec<String> {
        manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["identity"].as_str().unwrap().to_owned())
            .collect()
    };
    let call_callees = |body: &Value| -> Vec<u64> {
        body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|block| block["terminator"]["kind"] == "call")
            .map(|block| block["terminator"]["callee"].as_u64().unwrap())
            .collect()
    };

    // A `--select` root calls a non-generic helper that is also passed via
    // `--instantiate`: the call must reuse the instantiated body.
    let fixture = Capture::new(source);
    let output = fixture
        .selected_command()
        .arg("--instantiate")
        .arg(r#"{"path":"helper","args":[]}"#)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let ids = identities(&manifest);
    assert_eq!(ids, ["rust-path-v1::selected", "rust-path-v1::helper"], "{manifest}");
    let selected = manifest["selected"].as_array().unwrap();
    assert_eq!(selected.len(), 2, "{manifest}");
    assert_eq!(selected[0]["path"], "selected");
    assert_eq!(selected[0]["body_index"], 0);
    assert_eq!(selected[1]["body_index"], 1);
    assert_eq!(call_callees(&manifest["program"]["bodies"][0]), [1]);

    // A self-recursive non-generic instantiation resolves its own call to
    // its own body index rather than re-extracting itself.
    let recursive = Capture::new(source);
    let output = recursive
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"countdown","args":[]}"#)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = recursive.manifest();
    assert_eq!(identities(&manifest), ["rust-path-v1::countdown"], "{manifest}");
    assert_eq!(manifest["selected"].as_array().unwrap().len(), 1, "{manifest}");
    assert_eq!(call_callees(&manifest["program"]["bodies"][0]), [0]);
    compile_captured_lean_if_trusted_sources_present(&recursive.output.join("Captured.lean"));
}

#[test]
fn explicit_concrete_monomorphization_refuses_unsatisfied_bounds_and_invalid_requests() {
    let source = b"pub trait Tag { fn tag() -> u8; }\n\
        impl Tag for u8 { fn tag() -> u8 { 1 } }\n\
        pub fn id<T>(x: T) -> T { x }\n\
        pub extern \"C\" fn bad_abi<T>(x: u64) -> u64 { x }\n\
        #[target_feature(enable = \"avx2\")]\n\
        pub fn bad_tf<T>(x: u64) -> u64 { x }\n";

    let cases: &[(&str, &str, &str)] = &[
        (
            "unsatisfied_trait_bound",
            r#"{"path":"Tag::tag","args":["bool"]}"#,
            "trait or well-formedness predicates unsatisfied",
        ),
        ("wrong_arity", r#"{"path":"id","args":["usize","u8"]}"#, "expects 1 generic arguments"),
        ("malformed_arg_syntax", r#"{"path":"id","args":["usize u8"]}"#, "trailing tokens"),
        ("unknown_path", r#"{"path":"missing_fn","args":["usize"]}"#, "was not found"),
        (
            "bad_abi_generic",
            r#"{"path":"bad_abi","args":["usize"]}"#,
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "bad_target_feature_generic",
            r#"{"path":"bad_tf","args":["usize"]}"#,
            "target-feature entry obligations are unsupported",
        ),
    ];

    for (name, inst_json, expected) in cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn explicit_monomorphization_enforces_crate_roots_region_bounds_and_self_const_fn() {
    // External crate roots must not silently fall back to local crate types,
    // and leading `::` must require a known crate root.
    let path_source = b"pub struct LocalOnly;\n\
        pub fn tag<T>() -> u64 { 1 }\n";
    for (name, inst_json, expected) in [
        (
            "missing_external_does_not_fallback_to_local",
            r#"{"path":"tag","args":["core::LocalOnly"]}"#,
            "could not be resolved",
        ),
        (
            "leading_colons_reject_unqualified_local_type",
            r#"{"path":"tag","args":["::LocalOnly"]}"#,
            "unknown crate `LocalOnly`",
        ),
        (
            "leading_colons_reject_crate_keyword",
            r#"{"path":"tag","args":["::crate::LocalOnly"]}"#,
            "invalid leading `::crate`",
        ),
    ] {
        let fixture = Capture::new(path_source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Higher-ranked region/outlives obligations must be checked by region
    // resolution, while valid `'static` impls must not feed `ReErased` back
    // into `InferCtxt`.
    let region_source = b"pub trait Hr<'a> {}\n\
        impl Hr<'static> for u8 {}\n\
        pub fn hrtb_outlives<T>() -> u64 where for<'a> &'a T: 'static { 1 }\n\
        pub fn hrtb_trait<T>() -> u64 where for<'a> T: Hr<'a> { 2 }\n\
        pub trait StaticOnly { fn v() -> u64; }\n\
        impl StaticOnly for &'static u8 { fn v() -> u64 { 9 } }\n\
        pub fn call_static<T: StaticOnly>() -> u64 { 3 }\n";
    for (name, inst_json) in [
        ("hrtb_outlives_unsatisfied", r#"{"path":"hrtb_outlives","args":["u8"]}"#),
        ("hrtb_trait_unsatisfied", r#"{"path":"hrtb_trait","args":["u8"]}"#),
    ] {
        let fixture = Capture::new(region_source);
        let output = fixture.command().arg("--instantiate").arg(inst_json).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("region or outlives predicates unsatisfied"),
            "{name}: expected region/outlives refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    let ok_static = Capture::new(region_source);
    let ok_static_out = ok_static
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"call_static","args":["&'static u8"]}"#)
        .arg("--instantiate")
        .arg(r#"{"path":"StaticOnly::v","args":["&'static u8"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_static_out.status.success(),
        "expected &'static u8 impl instantiations to succeed:\n{}\n{}",
        stdout(&ok_static_out),
        stderr(&ok_static_out)
    );
    assert_eq!(ok_static.manifest()["program"]["bodies"].as_array().unwrap().len(), 2);

    // A non-generic `const fn` referencing a `const` backed by another
    // `const fn`, plus a generic `const fn` whose associated-const impl
    // evaluates another instantiation of the same `const fn` (`helper::<u8>`),
    // must evaluate cleanly outside the MIR provider hook without triggering a
    // query cycle.
    let self_const_source = b"pub const fn add_one(n: u64) -> u64 { n + 1 }\n\
        const HELPER_VAL: u64 = add_one(41);\n\
        pub const fn uses_const_fn() -> u64 { HELPER_VAL }\n\
        pub trait Base { const VAL: u64; }\n\
        impl Base for u8 { const VAL: u64 = 1; }\n\
        impl Base for u16 { const VAL: u64 = helper::<u8>(); }\n\
        pub const fn helper<T: Base>() -> u64 { T::VAL }\n";
    let self_fixture = Capture::new(self_const_source);
    let self_out = self_fixture
        .command()
        .arg("--select=uses_const_fn")
        .arg("--instantiate")
        .arg(r#"{"path":"helper","args":["u16"]}"#)
        .output()
        .unwrap();
    assert!(
        self_out.status.success(),
        "expected const-fn capture without query cycle:\n{}\n{}",
        stdout(&self_out),
        stderr(&self_out)
    );
    assert_eq!(self_fixture.manifest()["program"]["bodies"].as_array().unwrap().len(), 2);
}

/// Capture the explicit instantiations `requests` (`(path, type argument)`
/// pairs) of `source` and return the captured body identities, or each
/// refusal as `(request, reason)`.
///
/// Panics unless the capture either succeeds or refuses cleanly as
/// `unsupported`, so a compiler panic (`tool_failed`) fails the calling test.
fn instantiate(
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
) -> Result<Vec<String>, Vec<(String, String)>> {
    instantiate_in(&sysroot(), source, extra_args, requests)
}

/// [`instantiate`] against the compiler sysroot `sysroot`.
fn instantiate_in(
    sysroot: &Path,
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
) -> Result<Vec<String>, Vec<(String, String)>> {
    let fixture = Capture::new(source.as_bytes());
    let mut command = fixture.command_in(sysroot, "session", true);
    command.args(extra_args);
    for (path, arg) in requests {
        let request = serde_json::json!({ "path": path, "args": [arg] });
        command.arg("--instantiate").arg(request.to_string());
    }
    let output = command.output().unwrap();
    if output.status.success() {
        let manifest = fixture.manifest();
        let bodies = manifest["program"]["bodies"].as_array().unwrap();
        return Ok(bodies.iter().map(|b| b["identity"].as_str().unwrap().to_owned()).collect());
    }
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}\n{}", stderr(&output));
    fixture.assert_no_capture_artifacts();
    let refusals = failure["unsupported"].as_array().unwrap();
    Err(refusals
        .iter()
        .map(|r| (r["path"].as_str().unwrap().to_owned(), r["reason"].as_str().unwrap().to_owned()))
        .collect())
}

/// Check that `requests` capture exactly the bodies `expected` (identities
/// without their `rust-path-v1::` prefix, in any order).
fn assert_instantiates(
    source: &str,
    extra_args: &[&str],
    requests: &[(&str, &str)],
    expected: &[&str],
) {
    let mut identities = instantiate(source, extra_args, requests)
        .unwrap_or_else(|refusals| panic!("expected {requests:?} to capture, got {refusals:?}"));
    identities.sort();
    let mut expected: Vec<String> = expected.iter().map(|e| format!("rust-path-v1::{e}")).collect();
    expected.sort();
    assert_eq!(identities, expected, "{requests:?}");
}

/// Check that each `(type argument, resolved type)` row resolves as stated.
///
/// Each type argument instantiates its own `pin{i}<T>()`, so the captured
/// identity `pin{i}::<type>` pins the definition that spelling resolved to.
fn assert_resolves(source: &str, rows: &[(&str, &str)]) {
    let mut pinned = source.to_owned();
    for i in 0..rows.len() {
        writeln!(pinned, "pub fn pin{i}<T>() -> u8 {{ 0 }}").unwrap();
    }
    let pins: Vec<String> = (0..rows.len()).map(|i| format!("pin{i}")).collect();
    let requests: Vec<(&str, &str)> =
        pins.iter().zip(rows).map(|(pin, (arg, _))| (pin.as_str(), *arg)).collect();
    let expected: Vec<String> =
        pins.iter().zip(rows).map(|(pin, (_, ty))| format!("{pin}::<{ty}>")).collect();
    let expected: Vec<&str> = expected.iter().map(String::as_str).collect();
    assert_instantiates(&pinned, &[], &requests, &expected);
}

/// Check that every `(path, type argument, reason)` row is refused with a
/// reason containing the stated text.
fn assert_refuses(source: &str, extra_args: &[&str], rows: &[(&str, &str, &str)]) {
    let requests: Vec<(&str, &str)> = rows.iter().map(|(path, arg, _)| (*path, *arg)).collect();
    let refusals = instantiate(source, extra_args, &requests)
        .expect_err("expected every request to be refused");
    assert_eq!(refusals.len(), rows.len(), "{refusals:?}");
    for (path, arg, expected) in rows {
        let request = format!("{path}<{arg}>");
        let (_, reason) = refusals
            .iter()
            .find(|(refused, _)| *refused == request)
            .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
        assert!(reason.contains(expected), "`{request}`: expected {expected:?}, got {reason:?}");
    }
}

#[test]
fn explicit_monomorphization_resolves_local_adts_aliases_and_rejects_ambiguities() {
    let source = "#![allow(dead_code, non_snake_case)]\n\
        pub trait Tag { fn tag() -> u8; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n\
        pub mod byteorder_like {\n\
            pub struct BigEndian;\n\
            pub enum Endian { Big, Little }\n\
            pub union RawWord { pub bytes: [u8; 2], pub word: u16 }\n\
            pub struct U16<O>(pub u16, pub core::marker::PhantomData<O>);\n\
            pub type BigAlias = BigEndian;\n\
            pub struct Pair<T>(pub T, pub T);\n\
            pub type PairAlias<T> = Pair<T>;\n\
        }\n\
        pub fn byteorder_like() -> u8 { 1 }\n\
        impl Tag for byteorder_like::U16<byteorder_like::BigEndian> {\n\
            fn tag() -> u8 { 11 }\n\
        }\n\
        impl Tag for byteorder_like::U16<byteorder_like::Endian> {\n\
            fn tag() -> u8 { 22 }\n\
        }\n\
        impl Tag for byteorder_like::U16<byteorder_like::RawWord> {\n\
            fn tag() -> u8 { 33 }\n\
        }\n\
        pub mod reexport {\n\
            pub use crate::byteorder_like::BigEndian as ReexportedBig;\n\
            pub use core::num as ext_num;\n\
            pub use core::num::Wrapping as ExtWrap;\n\
        }\n\
        mod priv_mod {\n\
            pub struct PrivAdt { pub v: u8 }\n\
            pub fn PrivAdt() {}\n\
        }\n\
        mod g1 { pub struct Dup; pub mod sub { pub struct Inner; } }\n\
        mod g2 { pub struct Dup; pub mod sub { pub struct Inner; } }\n\
        pub mod amb {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::g1::*;\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::g2::*;\n\
        }\n\
        mod k_struct { pub struct Tri; }\n\
        mod k_trait { pub trait Tri {} }\n\
        mod k_mod { pub mod Tri { pub struct Inner; } }\n\
        pub mod amb3_leaf {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::{k_trait::*, k_struct::*, k_mod::*};\n\
        }\n\
        pub mod amb3_mod {\n\
            #[allow(ambiguous_glob_reexports, unused_imports)]\n\
            pub use super::{k_struct::*, k_mod::*, k_trait::*};\n\
        }\n\
        pub mod anon_amb {\n\
            const _: () = { pub struct Same; };\n\
            const _: () = { pub struct Same; };\n\
        }\n";

    // All 6 `BigEndian` spellings deduplicate to one `ty::Instance`.
    assert_instantiates(
        source,
        &[],
        &[
            ("Tag::tag", "byteorder_like::U16<byteorder_like::BigEndian>"),
            ("Tag::tag", "crate::byteorder_like::U16<crate::byteorder_like::BigEndian>"),
            ("Tag::tag", "session::byteorder_like::U16<session::byteorder_like::BigEndian>"),
            ("Tag::tag", "::session::byteorder_like::U16<::session::byteorder_like::BigEndian>"),
            ("Tag::tag", "byteorder_like::U16<byteorder_like::BigAlias>"),
            ("Tag::tag", "byteorder_like::U16<reexport::ReexportedBig>"),
            ("Tag::tag", "byteorder_like::U16<crate::byteorder_like::Endian>"),
            ("Tag::tag", "byteorder_like::U16<byteorder_like::RawWord>"),
            ("id_local", "byteorder_like::PairAlias<u8>"),
            ("id_local", "reexport::ext_num::Wrapping<u8>"),
            ("id_local", "crate::reexport::ExtWrap<u16>"),
            ("id_local", "priv_mod::PrivAdt"),
        ],
        &[
            "<byteorder_like::U16<byteorder_like::BigEndian> as Tag>::tag",
            "<byteorder_like::U16<byteorder_like::Endian> as Tag>::tag",
            "<byteorder_like::U16<byteorder_like::RawWord> as Tag>::tag",
            "id_local::<byteorder_like::Pair<u8>>",
            "id_local::<core::num::wrapping::Wrapping<u8>>",
            "id_local::<core::num::wrapping::Wrapping<u16>>",
            "id_local::<priv_mod::PrivAdt>",
        ],
    );

    // Pin the definition each spelling of a path resolves to.
    assert_resolves(
        source,
        &[
            ("byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("crate::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("session::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("::session::byteorder_like::BigEndian", "byteorder_like::BigEndian"),
            ("byteorder_like::BigAlias", "byteorder_like::BigEndian"),
            ("reexport::ReexportedBig", "byteorder_like::BigEndian"),
            ("crate::byteorder_like::Endian", "byteorder_like::Endian"),
            ("byteorder_like::RawWord", "byteorder_like::RawWord"),
            ("byteorder_like::U16<u8>", "byteorder_like::U16<u8>"),
            ("byteorder_like::PairAlias<u8>", "byteorder_like::Pair<u8>"),
            ("reexport::ext_num::Wrapping<u8>", "core::num::wrapping::Wrapping<u8>"),
            ("crate::reexport::ExtWrap<u16>", "core::num::wrapping::Wrapping<u16>"),
            ("priv_mod::PrivAdt", "priv_mod::PrivAdt"),
        ],
    );

    assert_refuses(
        source,
        &[],
        &[
            // Missing local type.
            ("id_local", "crate::byteorder_like::Missing", "could not be resolved"),
            // Glob-ambiguous leaf and module segments.
            ("id_local", "amb::Dup", "resolved ambiguously at segment `Dup`"),
            ("id_local", "crate::amb::sub::Inner", "resolved ambiguously at segment `sub`"),
            // A three-way glob ambiguity stays ambiguous whichever two of the
            // candidates (trait, struct, module) the compiler records.
            ("id_local", "amb3_leaf::Tri", "resolved ambiguously at segment `Tri`"),
            ("id_local", "amb3_mod::Tri::Inner", "resolved ambiguously at segment `Tri`"),
            // Two definitions share one `def_path_str`.
            ("id_local", "anon_amb::_::Same", "resolved ambiguously"),
            // A trait or a module alone is no ADT or type alias.
            ("id_local", "crate::Tag", "could not be resolved"),
            ("id_local", "crate::byteorder_like", "could not be resolved"),
            // The local crate root alone names no type.
            ("id_local", "session", "does not name a type"),
        ],
    );
}

#[test]
fn explicit_monomorphization_gives_type_aliases_use_site_semantics() {
    // A type alias use means what `rustc` makes of it where it is written:
    // its expansion must be well-formed and must normalize under
    // region-aware trait solving, and the regions that normalization erases
    // come back as `'static`, the only free region this language can name.
    let source = r#"#![allow(dead_code, type_alias_bounds)]
use core::marker::PhantomData;
pub fn need_static<T: 'static>() -> u8 { 1 }
pub trait StaticOnly { fn v() -> u64; }
impl StaticOnly for &'static u8 { fn v() -> u64 { 9 } }
impl StaticOnly for &'static [u8] { fn v() -> u64 { 10 } }
pub struct Wrap<'a, T: 'a>(pub &'a T);
pub struct PairStatic<T: 'static>(pub T, pub T);
pub struct Pair<T>(pub T, pub T);
pub struct Inv<'a>(PhantomData<fn(&'a ()) -> &'a ()>);
pub struct AlwaysHr;
pub trait Hr<'a> {}
impl<'a> Hr<'a> for Inv<'a> {}
impl<'a> Hr<'a> for AlwaysHr {}
pub fn hrtb_outlives<T>() -> u64 where for<'a> &'a T: 'static { 1 }
pub fn hrtb_trait<T>() -> u64 where for<'a> T: Hr<'a> { 2 }
pub trait OnlyHr { type Out; }
impl<T> OnlyHr for T where for<'a> T: Hr<'a> { type Out = u64; }
pub trait RefOf { type Out; }
impl<'a> RefOf for &'a u8 { type Out = &'a [u8]; }
pub trait StaticOut { type Out; }
impl StaticOut for &'static u8 { type Out = u64; }
pub trait Any { type Out; }
impl<T: ?Sized> Any for T { type Out = u8; }
pub type StaticRef = &'static u8;
pub type ByteSlice<'a> = &'a [u8];
pub type WrapStatic = Wrap<'static, u8>;
pub type PairOfRefs = PairStatic<&'static u8>;
pub type InvStatic = Inv<'static>;
pub type HrFn = for<'a> fn(&'a u8) -> &'a u8;
pub type OnlyHrOut<T> = <T as OnlyHr>::Out;
pub type RefOut<'a> = <&'a u8 as RefOf>::Out;
pub type RefOutUnderBinder = for<'a> fn(<&'a u8 as RefOf>::Out);
pub type RefOutNoBinder = fn(<&'static u8 as RefOf>::Out);
pub type UnderBinder = for<'a> fn(<&'a u8 as StaticOut>::Out);
pub type AnyOut<T> = <T as Any>::Out;
pub trait AlwaysU8<T: ?Sized> { type Out; }
impl<T: ?Sized> AlwaysU8<T> for () { type Out = u8; }
pub type Discard<T: ?Sized> = <() as AlwaysU8<T>>::Out;
pub type OuterDiscard<T: ?Sized> = Discard<T>;
pub struct NotCopy;
pub type OnlyCopy<T: Copy> = T;
"#;

    // Every request below names a type that `rustc` accepts at a use site.
    // Region and outlives obligations over an alias expansion must see
    // `'static`, never an erased region, and a region bound inside the
    // expansion must stay bound.
    assert_instantiates(
        source,
        &[],
        &[
            ("need_static", "StaticRef"),
            ("StaticOnly::v", "StaticRef"),
            ("StaticOnly::v", "ByteSlice<'static>"),
            ("StaticOnly::v", "ByteSlice"),
            ("StaticOnly::v", "RefOut<'static>"),
            ("need_static", "WrapStatic"),
            ("need_static", "PairOfRefs"),
            ("need_static", "InvStatic"),
            ("need_static", "HrFn"),
            ("need_static", "RefOutUnderBinder"),
            ("need_static", "RefOutNoBinder"),
            ("need_static", "OnlyHrOut<AlwaysHr>"),
            ("need_static", "AnyOut<str>"),
            ("need_static", "Discard<str>"),
            // As in Rust, the bounds of an eager type alias are not enforced.
            ("need_static", "OnlyCopy<NotCopy>"),
        ],
        &[
            "need_static::<&u8>",
            "<&'static u8 as StaticOnly>::v",
            "<&'static [u8] as StaticOnly>::v",
            "need_static::<Wrap<'_, u8>>",
            "need_static::<PairStatic<&u8>>",
            "need_static::<Inv<'_>>",
            "need_static::<for<'a> fn(&'a u8) -> &'a u8>",
            "need_static::<for<'a> fn(&'a [u8])>",
            "need_static::<fn(&[u8])>",
            "need_static::<u64>",
            "need_static::<u8>",
            "need_static::<NotCopy>",
        ],
    );

    // `rustc` rejects every one of these types at a use site.
    let alias_regions = "type alias region or outlives predicates unsatisfied";
    let alias_wf = "type alias trait or well-formedness predicates unsatisfied";
    assert_refuses(
        source,
        &[],
        &[
            // Higher-ranked bounds of the target over an alias expansion.
            ("hrtb_outlives", "StaticRef", "target region or outlives predicates unsatisfied"),
            ("hrtb_trait", "InvStatic", "target region or outlives predicates unsatisfied"),
            // Normalizing the expansion selects an impl whose higher-ranked
            // `where` clause the argument cannot meet.
            ("need_static", "OnlyHrOut<Inv<'static>>", alias_regions),
            ("need_static", "OnlyHrOut<InvStatic>", alias_regions),
            // The same failure under a binder of the expansion.
            ("need_static", "UnderBinder", alias_regions),
            // Normalization would discard the ill-formed projection input,
            // whether it is the self type or a trait argument, and however
            // many aliases deep it sits.
            ("need_static", "AnyOut<Pair<str>>", alias_wf),
            ("need_static", "Discard<Pair<str>>", alias_wf),
            ("need_static", "OuterDiscard<Pair<str>>", alias_wf),
        ],
    );

    // A lazy type alias (`#![feature(lazy_type_alias)]`) also enforces its
    // own bounds wherever it is used.
    let lazy_source = "#![feature(lazy_type_alias)]\n\
        #![allow(incomplete_features, dead_code)]\n\
        pub struct Plain;\n\
        pub type OnlyCopy<T: Copy> = T;\n\
        pub fn need_static<T: 'static>() -> u8 { 1 }\n";
    let allow_lazy = ["--allow-unstable-feature=lazy_type_alias"];
    assert_instantiates(
        lazy_source,
        &allow_lazy,
        &[("need_static", "OnlyCopy<u8>")],
        &["need_static::<u8>"],
    );
    assert_refuses(
        lazy_source,
        &allow_lazy,
        &[(
            "need_static",
            "OnlyCopy<Plain>",
            "type alias trait or well-formedness predicates unsatisfied",
        )],
    );
}

#[test]
fn explicit_monomorphization_never_looks_up_underscore_segments() {
    // No Rust path can name a `_` binding, so `_` segments resolve only as
    // the `_` that `def_path_str` prints for items inside `const _`.
    let self_import = "#![allow(dead_code)]\n\
        extern crate self as _;\n\
        pub struct Target;\n\
        const _: () = { pub struct Target; };\n";
    assert_resolves(
        self_import,
        &[("Target", "Target"), ("_::Target", "_::Target"), ("crate::_::Target", "_::Target")],
    );

    let two_imports = "#![allow(dead_code)]\n\
        extern crate core as _;\n\
        extern crate self as _;\n\
        const _: () = { pub struct Local; };\n";
    assert_resolves(two_imports, &[("_::Local", "_::Local")]);

    let imports_only = "#![allow(dead_code, unused_imports)]\n\
        extern crate core as _;\n\
        mod m { pub struct X; }\n\
        use m as _;\n\
        pub mod n { pub use super::m::X as _; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_refuses(
        imports_only,
        &[],
        &[
            ("id_local", "_::num::Wrapping<u8>", "could not be resolved"),
            ("id_local", "_::X", "could not be resolved"),
            ("id_local", "n::_", "could not be resolved"),
            ("id_local", "::_::num::Wrapping<u8>", "unknown crate `_`"),
        ],
    );
}

#[test]
fn explicit_monomorphization_reconciles_readings_of_a_leading_crate_name() {
    // The leading segment of a relative path may read as a crate name or as
    // an item of the crate root. The path resolves only when every reading
    // that resolves agrees on one definition. All fixtures here are captured
    // as crate `session`.
    let ambiguous = "resolved ambiguously: leading segment";

    // A crate-root module shares the local crate's name.
    let module = "#![allow(dead_code)]\n\
        pub struct Inner;\n\
        pub struct OnlyAtRoot;\n\
        pub mod session { pub struct Inner; pub struct OnlyInMod; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        module,
        &[
            ("session::OnlyInMod", "session::OnlyInMod"),
            ("session::OnlyAtRoot", "OnlyAtRoot"),
            ("session::session::Inner", "session::Inner"),
            ("crate::session::Inner", "session::Inner"),
            ("crate::Inner", "Inner"),
            ("::session::Inner", "Inner"),
            ("::session::session::Inner", "session::Inner"),
        ],
    );
    assert_refuses(module, &[], &[("id_local", "session::Inner", ambiguous)]);

    // A crate-root type shares the local crate's name, and so does a function
    // whose local type `def_path_str` spells `session::Local`. That spelling
    // passes through the struct, so it does not name the function's type.
    let type_and_fn = "#![allow(dead_code, non_camel_case_types)]\n\
        pub struct session {}\n\
        pub fn session() { pub struct Local; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(type_and_fn, &[("session", "session"), ("crate::session", "session")]);
    let not_a_module = "segment `session` names a struct, not a module";
    assert_refuses(
        type_and_fn,
        &[],
        &[
            ("id_local", "session::Local", not_a_module),
            ("id_local", "crate::session::Local", not_a_module),
        ],
    );

    // The readings also disagree when `def_path_str` spells one of them: the
    // function `session` declares a second `Local`.
    let spelled = "#![allow(dead_code)]\n\
        pub struct Local;\n\
        pub fn session() { pub struct Local; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        spelled,
        &[
            ("Local", "Local"),
            ("crate::Local", "Local"),
            ("::session::Local", "Local"),
            ("crate::session::Local", "session::Local"),
        ],
    );
    assert_refuses(spelled, &[], &[("id_local", "session::Local", ambiguous)]);

    // `extern crate self as session;` and `extern crate alloc;` make the
    // crate-root reading agree with the crate-name reading. A crate-root
    // module named `core` does not agree with the external crate `core`.
    let shadowing = "#![allow(dead_code)]\n\
        extern crate self as session;\n\
        extern crate alloc;\n\
        pub struct Inner;\n\
        pub mod core {\n\
            pub struct OnlyLocal;\n\
            pub mod num { pub struct Wrapping<T>(pub T); }\n\
            pub fn in_fn() { pub struct InFn; }\n\
        }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_resolves(
        shadowing,
        &[
            ("session::Inner", "Inner"),
            ("session::session::Inner", "Inner"),
            ("alloc::string::String", "alloc::string::String"),
            ("core::mem::ManuallyDrop<u8>", "core::mem::manually_drop::ManuallyDrop<u8>"),
            ("::core::num::Wrapping<u8>", "core::num::wrapping::Wrapping<u8>"),
        ],
    );
    // Instantiating with crate-local types under a top-level module shadowing
    // an external crate (`mod core`) fails closed so no emitted `Body.identity`
    // can mimic an external crate path.
    for arg in ["core::OnlyLocal", "crate::core::num::Wrapping<u8>", "crate::core::in_fn::InFn"] {
        let fix = Capture::new(shadowing.as_bytes());
        let out = fix
            .command()
            .args(["--instantiate", &format!(r#"{{"path":"id_local","args":["{arg}"]}}"#)])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "shadowed {arg}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "shadowed {arg}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "shadowed {arg} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }
    assert_refuses(
        shadowing,
        &[],
        &[
            ("id_local", "core::num::Wrapping<u8>", ambiguous),
            // A path that also reads as an external crate's is never taken
            // as a `def_path_str` spelling.
            ("id_local", "core::in_fn::InFn", "could not be resolved"),
            // The crate-root module `core` is no type either.
            ("id_local", "core", "segment `core` names a module, not a struct"),
        ],
    );

    // A glob import supplies the crate-root reading too.
    let glob = "#![allow(dead_code, unused_imports)]\n\
        mod m { pub mod core { pub struct X; } }\n\
        use m::*;\n";
    assert_resolves(
        glob,
        &[
            ("core::X", "m::core::X"),
            ("core::mem::ManuallyDrop<u8>", "core::mem::manually_drop::ManuallyDrop<u8>"),
        ],
    );
}

/// A copy of the compiler sysroot whose target library directory also holds
/// crate `name`, compiled from `source`, so that a capture can load it with
/// `extern crate`.
fn sysroot_with_crate(directory: &Path, name: &str, source: &str) -> PathBuf {
    let real = sysroot();
    let target_lib = "lib/rustlib/x86_64-unknown-linux-gnu/lib";
    let copy = directory.join("sysroot");
    std::fs::create_dir_all(copy.join("bin")).unwrap();
    std::fs::create_dir_all(copy.join(target_lib)).unwrap();
    std::os::unix::fs::symlink(real.join("bin/rustc"), copy.join("bin/rustc")).unwrap();
    for (from, to) in [(real.join("lib"), copy.join("lib")), (real.join(target_lib), copy.join(target_lib))]
    {
        for entry in std::fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            if entry.file_name() != "rustlib" {
                std::os::unix::fs::symlink(entry.path(), to.join(entry.file_name())).unwrap();
            }
        }
    }
    let crate_source = directory.join(format!("{name}.rs"));
    std::fs::write(&crate_source, source).unwrap();
    let output = Command::new(real.join("bin/rustc"))
        .arg("--edition=2021")
        .arg("--crate-type=rlib")
        .arg(format!("--crate-name={name}"))
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("-Awarnings")
        .arg("-o")
        .arg(copy.join(target_lib).join(format!("lib{name}.rlib")))
        .arg(&crate_source)
        .output()
        .unwrap();
    assert!(output.status.success(), "compile {name}: {}", stderr(&output));
    copy
}

#[test]
fn explicit_monomorphization_refuses_glob_ambiguity_in_external_crates() {
    // A name that glob imports make ambiguous in another crate's module is
    // missing from that module's children. It must still be refused as
    // ambiguous, rather than read as absent while the crate-root reading of
    // the same path resolves.
    let directory = tempfile::tempdir().unwrap();
    let sysroot = sysroot_with_crate(
        directory.path(),
        "dep",
        "pub mod a { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
         pub mod b { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
         pub use a::*;\n\
         pub use b::*;\n\
         pub mod clean { pub struct Unique; }\n",
    );
    let ambiguous_at = |seg: &str| format!("resolved ambiguously at segment `{seg}`");
    let refused = |source: &str, rows: &[(&str, String)]| {
        let requests: Vec<(&str, &str)> = rows.iter().map(|(arg, _)| ("id_local", *arg)).collect();
        let refusals = instantiate_in(&sysroot, source, &[], &requests)
            .expect_err("expected every request to be refused");
        assert_eq!(refusals.len(), rows.len(), "{refusals:?}");
        for (arg, expected) in rows {
            let request = format!("id_local<{arg}>");
            let (_, reason) = refusals
                .iter()
                .find(|(refused, _)| *refused == request)
                .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
            assert!(reason.contains(expected.as_str()), "`{request}`: got {reason:?}");
        }
    };

    // The external crate alone: its ambiguous names are refused as such, and
    // its unambiguous ones still resolve.
    let external_only = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    refused(
        external_only,
        &[("dep::Ambig", ambiguous_at("Ambig")), ("dep::sub::Target", ambiguous_at("sub"))],
    );
    assert_eq!(
        instantiate_in(&sysroot, external_only, &[], &[("id_local", "dep::clean::Unique")]),
        Ok(vec!["rust-path-v1::id_local::<dep::clean::Unique>".to_owned()]),
    );

    // A crate-root module named like the crate resolves both paths uniquely,
    // but the crate-name reading is ambiguous, so the paths are refused.
    let with_local = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub mod dep { pub struct Ambig; pub mod sub { pub struct Target; } }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    refused(
        with_local,
        &[("dep::Ambig", ambiguous_at("Ambig")), ("dep::sub::Target", ambiguous_at("sub"))],
    );
}

#[test]
fn explicit_monomorphization_refuses_type_namespace_names_of_other_kinds() {
    // A name that a module binds in the type namespace to anything other than
    // the kind of definition the walk wants is not absent: `rustc` would name
    // that binding there or reject the path. So neither a `def_path_str`
    // spelling nor the other reading of a leading segment may resolve the path
    // instead.
    let not_type = |what: &str| format!("names {what}, not a struct, enum, union, or type alias");
    let not_module = |what: &str| format!("names {what}, not a module");

    // `f::Local` spells the type declared in function `f`, but module `f`
    // binds `Local` to something else.
    for (binding, what) in [
        ("pub use core::primitive::u8 as Local;", "a builtin type"),
        ("pub trait Local {}", "a trait"),
        ("pub mod Local {}", "a module"),
    ] {
        let source = format!(
            "#![allow(dead_code, non_snake_case)]\n\
             pub mod f {{ {binding} }}\n\
             pub fn f() {{ pub struct Local; }}\n\
             pub fn id_local<T>() -> u8 {{ 0 }}\n"
        );
        let reason = not_type(what);
        assert_refuses(
            &source,
            &[],
            &[("id_local", "f::Local", &reason), ("id_local", "crate::f::Local", &reason)],
        );
    }

    // The crate-root reading of `core::cmp::Ordering` meets a binding of
    // another kind, so the external type is not taken instead.
    for (binding, what) in [
        ("pub use ::core::primitive::u8 as Ordering;", "a builtin type"),
        ("pub trait Ordering {}", "a trait"),
    ] {
        let source = format!(
            "#![allow(dead_code)]\n\
             pub mod core {{ pub mod cmp {{ {binding} }} }}\n\
             pub fn id_local<T>() -> u8 {{ 0 }}\n"
        );
        assert_refuses(
            &source,
            &[],
            &[("id_local", "core::cmp::Ordering", &not_type(what))],
        );
        assert_resolves(&source, &[("::core::cmp::Ordering", "core::cmp::Ordering")]);
    }

    // Before the last segment, only a module continues the path.
    let before_last = "#![allow(dead_code)]\n\
        pub mod m { pub use core::primitive::u8 as sub; pub enum E { V } }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    assert_refuses(
        before_last,
        &[],
        &[
            ("id_local", "m::sub::X", &not_module("a builtin type")),
            ("id_local", "m::E::V", &not_module("an enum")),
        ],
    );

    // The same holds in another crate's module.
    let directory = tempfile::tempdir().unwrap();
    let sysroot = sysroot_with_crate(
        directory.path(),
        "dep",
        "pub use core::primitive::u8 as Prim;\npub trait Tr {}\n",
    );
    let with_local = "#![allow(dead_code)]\n\
        extern crate dep as _;\n\
        pub mod dep { pub struct Prim; pub struct Tr; }\n\
        pub fn id_local<T>() -> u8 { 0 }\n";
    let refusals = instantiate_in(
        &sysroot,
        with_local,
        &[],
        &[("id_local", "dep::Prim"), ("id_local", "dep::Tr")],
    )
    .expect_err("expected both requests to be refused");
    assert_eq!(refusals.len(), 2, "{refusals:?}");
    for (request, what) in [("id_local<dep::Prim>", "a builtin type"), ("id_local<dep::Tr>", "a trait")]
    {
        let (_, reason) = refusals
            .iter()
            .find(|(refused, _)| refused == request)
            .unwrap_or_else(|| panic!("no refusal for `{request}`: {refusals:?}"));
        assert!(reason.contains(&not_type(what)), "`{request}`: got {reason:?}");
    }
}

#[test]
fn testkit_staged_workspace_runs_capture_and_verifies_status() {
    use std::time::Duration;

    let tools =
        anneal_testkit::ToolchainEnv::resolve(anneal_testkit::ToolchainMode::WorkspaceBuild {
            cli_bin: None,
            capture_bin: Some(PathBuf::from(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))),
            auditor_bin: None,
        })
        .unwrap();
    let mut ws =
        anneal_testkit::WorkspaceBuilder::new("anneal-cap-testkit-", Duration::from_secs(30))
            .unwrap();
    ws.write_work_file("src/lib.rs", b"pub fn id(x: u64) -> u64 { x }\n").unwrap();
    let staged = ws.stage().unwrap();
    let src = staged.work_dir().join("src/lib.rs");
    let out = staged.work_dir().join("capture_out");
    let args = [
        std::ffi::OsStr::new("--crate-root"),
        src.as_os_str(),
        std::ffi::OsStr::new("--crate-name=testkit_smoke"),
        std::ffi::OsStr::new("--target=x86_64-unknown-linux-gnu"),
        std::ffi::OsStr::new("--out-dir"),
        out.as_os_str(),
        std::ffi::OsStr::new("--select=id"),
        std::ffi::OsStr::new("--source-file"),
        src.as_os_str(),
    ];
    let run = staged.run_capture(&tools, &args).unwrap();
    run.expect_code(0).unwrap();
    let cap_ok = anneal_testkit::assert_captured(&run.output, 1).unwrap();
    assert!(cap_ok.capture.is_file());
    assert!(cap_ok.lean.is_file());
    staged.finish(Ok(())).unwrap();
}

#[test]
fn whole_crate_admits_safe_traits_impls_consts_and_refuses_unsafe_or_extern_obligations() {
    // Positive: safe traits (with bodyless Rust-ABI `AssocFn` and bodyless
    // `AssocConst`), inherent and trait `Impl`s, pure `Const` / `AssocConst`
    // items (`usize`, `[u8; N]`, fieldless enum), and array-length `AnonConst`s
    // all pass `--scope=crate` when every concrete body is scalar-admissible.
    let valid_crate = b"\
        pub const SIZE: usize = 4;\n\
        pub const BYTES: [u8; SIZE] = [1, 2, 3, 4];\n\
        pub enum Tag { Zero, One }\n\
        pub const DEFAULT_TAG: Tag = Tag::Zero;\n\
        pub trait Ops {\n\
            const BASE: usize;\n\
            fn step(x: usize) -> usize;\n\
        }\n\
        impl Tag {\n\
            pub fn as_u8(self) -> u8 {\n\
                match self { Tag::Zero => 0, Tag::One => 1 }\n\
            }\n\
        }\n\
        impl Ops for Tag {\n\
            const BASE: usize = 7;\n\
            fn step(x: usize) -> usize { x ^ 1 }\n\
        }\n";
    let ok_fixture = Capture::new(valid_crate);
    let ok_out = ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_out.status.success(),
        "expected safe trait/impl/const crate to capture:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fixture.manifest();
    assert!(
        manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["path"].as_str().unwrap().contains("Tag::as_u8")),
        "{manifest}"
    );

    // Builtin `#[derive(Clone, Copy, PartialEq, Eq)]` emits `TrivialClone`,
    // `Copy`, `StructuralPartialEq`, `Clone`, `PartialEq`, and `Eq` impls: all
    // six impl items pass `whole_crate_item`, and Profile v2 captures the
    // derived `clone`, `assert_receiver_is_total_eq`, and `PartialEq::eq`
    // bodies (including projected discriminants through `&Derived`).
    let derived_crate = b"\
        #[derive(Clone, Copy, PartialEq, Eq)]\n\
        pub enum Derived { A, B }\n\
        pub fn ok(x: Derived) -> u8 { match x { Derived::A => 0, Derived::B => 1 } }\n";
    let drv_fixture = Capture::new(derived_crate);
    let drv_out = drv_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        drv_out.status.success(),
        "expected derived fieldless enum crate to capture:\n{}\n{}",
        stdout(&drv_out),
        stderr(&drv_out)
    );
    let drv_manifest = drv_fixture.manifest();
    assert!(
        drv_manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|b| b["path"].as_str().unwrap().contains("as core::cmp::PartialEq>::eq")),
        "{drv_manifest}"
    );

    // A pure `Struct`-typed `Const` (`Hash([0; 32])`), its `AnonConst`
    // length, and the admitted `Struct` definition itself all capture.
    let struct_const_crate = b"\
        pub const HASH_SIZE: usize = 32;\n\
        pub struct Hash(pub [u8; HASH_SIZE]);\n\
        pub const EMPTY: Hash = Hash([0u8; HASH_SIZE]);\n\
        pub fn ok() -> u8 { 0 }\n";
    let sc_fixture = Capture::new(struct_const_crate);
    let sc_out = sc_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        sc_out.status.success(),
        "expected struct const crate to capture:\n{}\n{}",
        stdout(&sc_out),
        stderr(&sc_out)
    );

    // Generic, `Drop`, and unmodeled-field structs stay refused.
    for (name, source, path) in [
        ("generic_struct", "pub struct W<T>(pub T);\npub fn ok() -> u8 { 0 }\n", "W"),
        (
            "recursive_struct",
            "pub struct L { pub next: Option<&'static L> }\npub fn ok() -> u8 { 0 }\n",
            "L",
        ),
        (
            "drop_struct",
            "pub struct G(pub u8);\nimpl Drop for G { fn drop(&mut self) {} }\n\
             pub fn ok() -> u8 { 0 }\n",
            "G",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure["unsupported"].as_array().unwrap().iter().any(|item| item["path"] == path),
            "{name}: expected {path} refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // Negative cases: each unmodeled or unsafe non-callable obligation must
    // fail closed under `--scope=crate`.
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "unsafe_trait",
            b"pub unsafe trait Bad { fn f(); }\npub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Trait (unsafe trait)",
        ),
        (
            "unsafe_trait_method",
            b"pub trait UnsafeMethod { unsafe fn f(x: u8); }\npub fn ok() -> u8 { 0 }\n",
            "unsafe trait method declarations are unsupported",
        ),
        (
            "unsafe_trait_method_with_impl",
            b"pub trait UnsafeMethod { unsafe fn f(x: u8); }\n\
              pub enum E { A }\n\
              impl UnsafeMethod for E { unsafe fn f(x: u8) {} }\n\
              pub fn ok() -> u8 { 0 }\n",
            "unsafe trait method declarations are unsupported",
        ),
        (
            "auto_trait",
            b"#![feature(auto_traits)]\n\
              pub auto trait MyAuto {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(auto_traits)] is unsupported during capture",
        ),
        (
            "unsafe_impl",
            b"pub enum E { A }\n\
              pub unsafe trait Marker {}\n\
              unsafe impl Marker for E {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Impl { of_trait: true } (unsafe impl)",
        ),
        (
            "manual_trivial_clone_impl",
            b"#![feature(trivial_clone)]\n\
              #[derive(Clone, Copy)]\n\
              pub enum E { A }\n\
              pub enum M { X }\n\
              impl Clone for M { fn clone(&self) -> Self { M::X } }\n\
              #[automatically_derived]\n\
              unsafe impl core::clone::TrivialClone for M {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(trivial_clone)] is unsupported during capture",
        ),
        (
            "negative_impl",
            b"#![feature(negative_impls)]\n\
              pub enum E { A }\n\
              pub trait Tr {}\n\
              impl !Tr for E {}\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(negative_impls)] is unsupported during capture",
        ),
        (
            "extern_bodyless_fn",
            b"unsafe extern \"C\" { pub fn ext(); }\npub fn ok() -> u8 { 0 }\n",
            "whole-crate obligation is unsupported: Fn",
        ),
        (
            "trait_extern_c_assoc_fn",
            b"pub trait ForeignAbi { extern \"C\" fn f(); }\npub fn ok() -> u8 { 0 }\n",
            "only non-variadic Rust ABI functions are admitted",
        ),
        (
            "trait_linkage_assoc_fn",
            b"#![feature(linkage)]\n\
              pub trait WeakMethod { #[linkage = \"weak\"] fn f(); }\n\
              pub fn ok() -> u8 { 0 }\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "unsafe_const",
            b"pub const BAD: usize = unsafe { 1 };\npub fn ok() -> u8 { 0 }\n",
            "unsafe blocks are unsupported in constants",
        ),
        (
            "pointer_const",
            b"pub const PTR: *const u8 = core::ptr::null();\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "ref_const",
            b"pub const MSG: &str = \"hello\";\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "float_const",
            b"pub const F: f64 = 1.0;\npub fn ok() -> u8 { 0 }\n",
            "unsupported constant type",
        ),
        (
            "generic_assoc_const",
            b"pub trait Tr { const C: usize; }\n\
              impl<T> Tr for T { const C: usize = 1; }\n\
              pub fn ok() -> u8 { 0 }\n",
            "generic constants require quantified instantiation obligations",
        ),
        (
            "inline_const",
            b"pub fn ok() -> u8 { let () = const { }; 0 }\n",
            "whole-crate obligation is unsupported: InlineConst",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_profile_v2_slice_and_raw_pointer_bodies_while_keeping_v1_scalar_unchanged() {
    let v2_src = b"\
        pub unsafe fn split_slice<'a>(s: &'a [u8], mid: usize) -> (&'a [u8], &'a [u8]) {\n\
            unsafe { (s.get_unchecked(..mid), s.get_unchecked(mid..)) }\n\
        }\n\
        pub unsafe fn load_u32(p: *const u32) -> u32 {\n\
            unsafe { *p }\n\
        }\n\
        pub unsafe fn store_u8(p: *mut u8, v: u8) {\n\
            unsafe { *p = v; }\n\
        }\n";
    let v2 = Capture::new(v2_src);
    let out = v2.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "Profile v2 capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = v2.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(v2.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("mirProfileVersion := 2"), "{lean}");
    assert!(lean.contains("MirTy.slice"), "{lean}");
    assert!(lean.contains("MirTy.rawPtr"), "{lean}");
    assert!(lean.contains("CoreCallOp."), "{lean}");

    // Pure scalar Profile v1 crates must remain at mir_profile_version == 1.
    let v1 = Capture::new(b"pub fn xor(a: u64, b: u64) -> u64 { a ^ b }\n");
    let v1_out = v1.command().arg("--scope=crate").output().unwrap();
    assert!(v1_out.status.success(), "{v1_out:?}");
    assert_eq!(v1.manifest()["program"]["mir_profile_version"], 1);
}

#[test]
fn profile_v2_refuses_unsupported_pointer_casts_and_unsized_types() {
    for (name, source) in [
        (
            "expose-provenance-cast",
            "pub fn selected(p: *const u8) -> usize { p as usize }\n",
        ),
        (
            "ptr-transmute",
            "pub unsafe fn selected(p: *const u8) -> usize {\n\
                 unsafe { core::mem::transmute::<*const u8, usize>(p) }\n\
             }\n",
        ),
        (
            "str-slice",
            "pub fn selected(s: &str) -> usize { s.len() }\n",
        ),
        (
            "signed-ptr-offset",
            "pub unsafe fn selected(p: *const u8, off: isize) -> *const u8 {\n\
                 unsafe { p.offset(off) }\n\
             }\n",
        ),
        (
            "nested-ref",
            "pub fn selected<'a>(r: &'a &'a u8) -> u8 { **r }\n",
        ),
        (
            "ptr-to-ref",
            "pub unsafe fn selected<'a>(p: *mut &'a u8, x: &'a u8) {\n\
                 unsafe { *p = x; }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn over_aligned_enums_are_refused_because_their_layout_differs_from_the_tag() {
    for (name, source, expected) in [
        (
            "repr-u8-align-4",
            "#[repr(u8, align(4))]\npub enum A4 { X = 0, Y = 1 }\n\
             pub fn selected(x: A4) -> u8 { match x { A4::X => 0, A4::Y => 1 } }\n",
            "over-aligned enum representations are unsupported",
        ),
        (
            "repr-align-8",
            "#[repr(align(8))]\npub enum A8 { X, Y }\n\
             pub fn selected(x: A8) -> u8 { match x { A8::X => 0, A8::Y => 1 } }\n",
            "over-aligned enum representations are unsupported",
        ),
        (
            "repr-align-8-behind-raw-pointer",
            "#[repr(align(8))]\npub enum A8 { X, Y }\n\
             pub unsafe fn selected(p: *const A8) -> *const A8 {\n\
                 unsafe { p.add(1) }\n\
             }\n",
            "over-aligned enum representations are unsupported",
        ),
        (
            "repr-align-16-zero-sized",
            "#[repr(align(16))]\npub enum Z { Only }\n\
             pub fn selected(x: Z) -> u8 { match x { Z::Only => 0 } }\n",
            "over-aligned single-variant enum",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(status(&output)["status"], "unsupported", "{name}: {output:?}");
        assert_refused(name, &fixture, &output, expected);
    }

    // An alignment request that changes nothing keeps the tag's layout.
    let fixture = Capture::new(
        b"#[repr(u8, align(1))]\npub enum A1 { X = 0, Y = 1 }\n\
          pub fn selected(x: A1) -> u8 { match x { A1::X => 0, A1::Y => 1 } }\n",
    );
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let ty = &fixture.manifest()["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["tag_repr"]["width"], "i8", "{ty}");
}

#[test]
fn overflow_pairs_are_not_addressable_under_profile_v2() {
    for (name, source) in [
        (
            "raw-borrow-of-overflow-pair-local",
            "pub unsafe fn selected(a: u8, b: u8) -> u8 {\n\
                 let pair: (u8, bool) = (a, b == 0);\n\
                 let p = &raw const pair;\n\
                 unsafe { *(p as *const u8) }\n\
             }\n",
        ),
        (
            "borrow-of-overflow-pair-local",
            "pub fn selected(a: u8, b: u8) -> bool {\n\
                 let pair: (u8, bool) = (a, b == 0);\n\
                 let r = &pair;\n\
                 r.1\n\
             }\n",
        ),
        (
            "raw-pointer-to-overflow-pair-argument",
            "pub unsafe fn selected(p: *const (u8, bool)) -> *const (u8, bool) {\n\
                 unsafe { p.add(1) }\n\
             }\n",
        ),
        (
            "reference-to-overflow-pair-argument",
            "pub fn selected(r: &(u32, bool)) -> &(u32, bool) { r }\n",
        ),
        (
            "ptr-to-ptr-cast-to-overflow-pair",
            "pub unsafe fn selected(p: *const u16) -> bool {\n\
                 unsafe { (*(p as *const (u8, bool))).1 }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let text = failure.to_string();
        assert!(
            text.contains("OverflowPair") || text.contains("overflow pair"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_const_to_mut_pointer_casts() {
    // Profile v2 models no aliasing rules, so a `*const T` to `*mut T` cast
    // would let a body write to an immutable binding (undefined behavior that
    // v2 would otherwise execute without a fault).
    for (name, source) in [
        (
            "immutable-local",
            "pub fn selected() -> u32 {\n\
                 let x: u32 = 1;\n\
                 let p = &raw const x as *mut u32;\n\
                 unsafe { *p = 2 };\n\
                 x\n\
             }\n",
        ),
        (
            "const-param",
            "pub unsafe fn selected(p: *const u32) {\n\
                 unsafe { *(p as *mut u32) = 2 }\n\
             }\n",
        ),
        (
            "const-slice-param",
            "pub unsafe fn selected(p: *const [u8]) -> *mut [u8] { p as *mut [u8] }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_refused(name, &fixture, &output, "`*const T` to `*mut T`");
    }
}

#[test]
fn tuple_local_field_moves_are_captured() {
    // `t.0` of a non-`Copy` tuple field lowers to `move (_1.0)`, which
    // Profile v2 models by deinitializing just that field. Moving out of
    // `*p` through a reference or raw pointer is a borrow-check error
    // (E0507), so the refused dereference form is covered by the `ir` unit
    // test.
    let fixture = Capture::new(
        b"pub fn selected(t: (core::ops::RangeFrom<usize>, usize)) \
          -> core::ops::RangeFrom<usize> { t.0 }\n",
    );
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.Operand.move"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.field 0"), "{lean}");
}

#[test]
fn overflow_pairs_are_refused_as_vec_box_and_slice_elements() {
    // Like pointees, `Vec`, `Box`, and slice elements are addressable, so an
    // overflow pair, whose layout capture never checks, may not be one.
    for (name, source) in [
        (
            "vec-of-overflow-pair",
            "pub fn selected(v: Vec<(u8, bool)>) -> Vec<(u8, bool)> { v }\n",
        ),
        (
            "box-of-overflow-pair",
            "pub fn selected(b: Box<(u32, bool)>) -> Box<(u32, bool)> { b }\n",
        ),
        (
            "box-slice-of-overflow-pair",
            "pub fn selected(b: Box<[(u8, bool)]>) -> Box<[(u8, bool)]> { b }\n",
        ),
        ("slice-of-overflow-pair", "pub fn selected(s: &[(u8, bool)]) -> &[(u8, bool)] { s }\n"),
        (
            "ref-to-vec-of-overflow-pair",
            "pub fn selected(v: &Vec<(u8, bool)>) -> &Vec<(u8, bool)> { v }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let text = failure.to_string();
        assert!(
            text.contains("OverflowPair") || text.contains("overflow pair"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

/// Assert that a fixture captured nothing and failed with `expected` in its
/// status JSON.
fn assert_refused(name: &str, fixture: &Capture, output: &Output, expected: &str) {
    assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
    let failure = status(output);
    assert!(failure.to_string().contains(expected), "{name}: expected {expected:?}, got {failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn crate_named_core_cannot_spoof_trusted_core_items() {
    // A target crate compiled with `--crate-name=core` is itself named
    // `core`, and `def_path_str` prints crate-local paths without a crate
    // prefix, so a local `mod core` prints as `core::...`. Capture must pin
    // trusted `core` items to the sysroot `core` crate (and its lang items),
    // never to the crate name and printed path alone.
    let struct_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    #[derive(Clone, Copy)]\n\
                    pub struct RangeTo<T> { pub end: T, pub pad: T }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::RangeTo;\n\
        pub fn selected(r: RangeTo<usize>) -> RangeTo<usize> { r }\n";
    let enum_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    pub enum RangeTo<T> { A(T), B(T) }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::RangeTo;\n\
        pub fn selected(x: usize) -> RangeTo<usize> { RangeTo::B(x) }\n";
    let range_spoof = b"\
        pub mod core {\n\
            pub mod ops {\n\
                pub mod range {\n\
                    #[derive(Clone, Copy)]\n\
                    pub struct Range<T> { pub start: T, pub end: T }\n\
                }\n\
            }\n\
        }\n\
        use crate::core::ops::range::Range;\n\
        pub fn selected(a: usize, b: usize) -> Range<usize> {\n\
            Range { start: a, end: b }\n\
        }\n";
    let option_enum_spoof = b"\
        pub mod core {\n\
            pub mod option {\n\
                pub enum Option<T> { None, Some(T) }\n\
            }\n\
        }\n\
        use crate::core::option::Option;\n\
        pub fn selected(x: u64) -> Option<u64> { Option::Some(x) }\n";
    let option_struct_spoof = b"\
        pub mod core {\n\
            pub mod option {\n\
                #[derive(Clone, Copy)]\n\
                pub struct Option<T>(pub T);\n\
            }\n\
        }\n\
        use crate::core::option::Option;\n\
        pub fn selected(x: u64) -> Option<u64> { Option(x) }\n";
    // Local free functions under `pub mod core` compile without E0034 under
    // `--crate-name=core` and print as `core::cmp::min` / `core::mem::replace`.
    // They resolve to crate-local callees rather than the trusted
    // `core_def_path` tables (`CoreCallOp`), so capture routes them as
    // intra-crate generic calls where the external-crate shadowing gate refuses
    // both before capturing any body or emitting `CoreCallOp`.
    let free_fn_spoof = b"\
        pub mod core {\n\
            pub mod cmp {\n\
                pub fn min<T>(_a: T, b: T) -> T { b }\n\
            }\n\
            pub mod mem {\n\
                pub fn replace<T>(_dst: &mut T, src: T) -> T { src }\n\
            }\n\
        }\n\
        pub fn selected(a: u64, b: u64) -> u64 { crate::core::cmp::min(a, b) }\n";
    let mem_replace_spoof = b"\
        pub mod core {\n\
            pub mod mem {\n\
                pub fn replace<T>(_dst: &mut T, src: T) -> T { src }\n\
            }\n\
        }\n\
        pub fn selected(dst: &mut u64, src: u64) -> u64 {\n\
            crate::core::mem::replace(dst, src)\n\
        }\n";
    for (name, source, expected) in [
        ("two-field struct RangeTo", &struct_spoof[..], "external crate shadowing"),
        ("payload enum RangeTo", &enum_spoof[..], "external crate shadowing"),
        ("local struct Range", &range_spoof[..], "external crate shadowing"),
        ("local enum Option", &option_enum_spoof[..], "external crate shadowing"),
        ("local struct Option", &option_struct_spoof[..], "external crate shadowing"),
        ("local core::cmp::min call", &free_fn_spoof[..], "external crate shadowing"),
        ("local core::mem::replace call", &mem_replace_spoof[..], "external crate shadowing"),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command_with("core", true).arg("--select=selected").output().unwrap();
        assert_refused(name, &fixture, &output, expected);
    }

    // Sysroot near-misses inside the authenticated `core` crate isolate the
    // `LangItem::{RangeTo, RangeFrom, Range}` and `LangItem::Option` checks in
    // `core_range` and `is_core_option` (whose companion
    // `!def.is_local() && sysroot_core_crate` pins are defense-in-depth
    // unkillable by construction, as a local `#[lang = "Range" | "Option"]`
    // fails with E0152 when sysroot `core` is linked and hits the crate-local
    // lang-item refusal under `#![no_core]`).
    let sysroot_range_inclusive = b"\
        pub fn selected(r: ::core::ops::RangeInclusive<usize>) -> bool {\n\
            let _ = r;\n\
            true\n\
        }\n";
    let sysroot_new_range = b"\
        #![feature(new_range_api)]\n\
        pub fn selected(a: usize, b: usize) -> ::core::range::Range<usize> {\n\
            ::core::range::Range { start: a, end: b }\n\
        }\n";
    let sysroot_poll_enum = b"\
        pub fn selected(x: u64) -> ::core::task::Poll<u64> {\n\
            ::core::task::Poll::Ready(x)\n\
        }\n";
    for (name, source, extra_args, expected) in [
        ("sysroot RangeInclusive<usize>", &sysroot_range_inclusive[..], &[][..], "unsupported type"),
        (
            "sysroot core::range::Range<usize> feature gated",
            &sysroot_new_range[..],
            &[][..],
            "#![feature(new_range_api)] is unsupported",
        ),
        (
            "sysroot core::range::Range<usize>",
            &sysroot_new_range[..],
            &["--allow-unstable-feature=new_range_api"][..],
            "unsupported type",
        ),
        ("sysroot core::task::Poll<u64>", &sysroot_poll_enum[..], &[][..], "unsupported type"),
    ] {
        let fixture = Capture::new(source);
        let mut cmd = fixture.selected_command();
        cmd.args(extra_args);
        let output = cmd.output().unwrap();
        assert_refused(name, &fixture, &output, expected);
    }

    // Look-alike `core::slice::<impl [T]>::len`,
    // `core::ptr::const_ptr::<impl *const T>::add`, and
    // `core::num::<impl u64>::checked_add` cannot reach the call table.
    // Defining inherent impls on primitive types requires
    // `#![feature(rustc_attrs)]` + `#![rustc_coherence_is_core]`, which the
    // closed positive feature allowlist now rejects before macro expansion.
    let method_spoof = b"\
        #![feature(rustc_attrs)]\n\
        #![rustc_coherence_is_core]\n\
        pub mod core {\n\
            pub mod slice {\n\
                impl<T> [T] { pub fn len(&self) -> usize { 7 } }\n\
            }\n\
            pub mod ptr {\n\
                pub mod const_ptr {\n\
                    impl<T> *const T {\n\
                        pub unsafe fn add(self, _count: usize) -> Self { self }\n\
                    }\n\
                }\n\
            }\n\
            pub mod num {\n\
                impl u64 {\n\
                    pub fn checked_add(self, _rhs: Self) -> Option<Self> { Some(7) }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(s: &[u8]) -> usize { s.len() }\n\
        pub fn checked(x: u64) -> Option<u64> { x.checked_add(1) }\n\
        pub unsafe fn add(p: *const u8) -> *const u8 { unsafe { p.add(1) } }\n";
    for sel in ["--select=selected", "--select=checked"] {
        let fixture = Capture::new(method_spoof);
        let output = fixture.command_with("core", true).arg(sel).output().unwrap();
        assert_refused(
            &format!("method spoof ({sel})"),
            &fixture,
            &output,
            "#![feature(rustc_attrs)] is unsupported",
        );
    }

    // Without the sysroot `core` (`#![no_core]`), the closed positive feature
    // allowlist refuses `#![feature(no_core, lang_items, rustc_attrs)]` on
    // normal crates, and even under `--stdlib-crate=core` (where those
    // features are pinned), `s.len()` and `x.checked_add(1)` cannot spoof core
    // contracts: they run the crate's own bodies and fall through to
    // unsupported type or profile refusals.
    let no_core_spoof = b"\
        #![feature(no_core, lang_items, rustc_attrs)]\n\
        #![no_core]\n\
        #![rustc_coherence_is_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for usize {}\n\
        impl Copy for u64 {}\n\
        #[lang = \"legacy_receiver\"] pub trait LegacyReceiver: PointeeSized {}\n\
        impl<T: PointeeSized> LegacyReceiver for &T {}\n\
        pub mod core {\n\
            pub mod option {\n\
                pub enum Option<T> { None, Some(T) }\n\
            }\n\
            pub mod slice {\n\
                impl<T> [T] { pub fn len(&self) -> usize { 7 } }\n\
            }\n\
            pub mod num {\n\
                impl u64 {\n\
                    pub fn checked_add(self, _rhs: Self) -> super::option::Option<Self> {\n\
                        super::option::Option::Some(self)\n\
                    }\n\
                }\n\
            }\n\
        }\n\
        pub fn selected(s: &[u8]) -> usize { s.len() }\n\
        pub fn checked(x: u64) -> crate::core::option::Option<u64> { x.checked_add(1) }\n";
    for sel in ["--select=selected", "--select=checked"] {
        let fixture = Capture::new(no_core_spoof);
        let output = fixture.command_with("core", true).arg(sel).output().unwrap();
        assert_refused(
            &format!("no_core spoof ({sel})"),
            &fixture,
            &output,
            "lang_items, no_core, rustc_attrs",
        );
    }

    let stdlib_fixture = Capture::new(no_core_spoof);
    let stdlib_output = stdlib_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_refused(
        "no_core stdlib spoof",
        &stdlib_fixture,
        &stdlib_output,
        // `s.len()` reaches the crate's own `<[T]>::len::<u8>` instance,
        // never the trusted slice contract, and that body is not Profile v1.
        "--stdlib-crate admits only Profile v1 bodies",
    );
    let stdlib_checked_fixture = Capture::new(no_core_spoof);
    let stdlib_checked_output = stdlib_checked_fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=checked"])
        .output()
        .unwrap();
    assert_refused(
        "no_core stdlib spoof checked",
        &stdlib_checked_fixture,
        &stdlib_checked_output,
        // The local generic `Option<u64>` reaches the instantiation's
        // `Freeze` check, which `rustc` cannot answer in a crate without a
        // `freeze` language item, so the compilation fails closed.
        "rustc rejected the compilation",
    );
}

#[test]
fn unwind_actions_on_asserts_and_core_calls_are_captured_not_normalized() {
    let source = b"\
        pub fn div(a: u64, b: u64) -> u64 { a / b }\n\
        pub unsafe fn bump(p: *const u8) -> *const u8 { unsafe { p.add(1) } }\n";
    for (panic, expected, absent) in [
        ("--panic=abort", "UnwindAction.unreachable", "UnwindAction.continue_"),
        ("--panic=unwind", "UnwindAction.continue_", "UnwindAction.unreachable"),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().args([panic, "--scope=crate"]).output().unwrap();
        assert!(
            output.status.success(),
            "{panic}: capture should succeed:\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        let manifest = fixture.manifest();
        let manifest_text = manifest.to_string();
        // Each rendered terminator ends with its `UnwindAction`, and no
        // operand or place renders one, so the first `UnwindAction` after the
        // terminator constructor belongs to that terminator.
        for kind in ["TerminatorKind.assert", "TerminatorKind.coreCall"] {
            let start = lean.find(kind).unwrap_or_else(|| panic!("{panic}: no {kind} in\n{lean}"));
            let rest = &lean[start..];
            let unwind = rest.find("UnwindAction.").map(|at| &rest[at..]).unwrap();
            assert!(unwind.starts_with(expected), "{panic}: {kind} lacks {expected}: {rest}");
        }
        assert!(!lean.contains(absent), "{panic}: unexpected {absent} in\n{lean}");
        let unwind_json = expected.trim_start_matches("UnwindAction.").trim_end_matches('_');
        assert!(
            manifest_text.contains(&format!("\"unwind\":\"{unwind_json}\"")),
            "{panic}: manifest lacks unwind {unwind_json}: {manifest_text}"
        );
    }
}

#[test]
fn overflow_checks_capture_every_optional_overflow_assert_under_both_panic_strategies() {
    // Each of `+`, `-`, `*`, unary `-`, `<<`, and `>>` is an optional
    // overflow check: rustc emits its `Assert` only under
    // `-Coverflow-checks=yes`, which `--overflow-checks` selects.
    let source = b"\
        pub fn selected(a: u16, b: u16, sh: u32, x: i32) -> i32 {\n\
            if a > 100 || b > 100 || a < b || sh >= 16 || x == i32::MIN {\n\
                return 0;\n\
            }\n\
            let shifted = ((((a + b) * (a - b)) as u32) << sh) >> sh;\n\
            -x + (shifted as i32)\n\
        }\n";
    let asserts = [
        "AssertKind.overflow Trusted.MirAst.BinOp.add",
        "AssertKind.overflow Trusted.MirAst.BinOp.sub",
        "AssertKind.overflow Trusted.MirAst.BinOp.mul",
        "AssertKind.overflow Trusted.MirAst.BinOp.shl",
        "AssertKind.overflow Trusted.MirAst.BinOp.shr",
        "AssertKind.overflowNeg",
    ];
    for panic in ["--panic=abort", "--panic=unwind"] {
        let fixture = Capture::new(source);
        let output =
            fixture.selected_command().args([panic, "--overflow-checks"]).output().unwrap();
        assert!(
            output.status.success(),
            "{panic}: capture should succeed:\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
        let manifest = fixture.manifest();
        assert_eq!(manifest["configuration"]["overflow_checks"], true, "{panic}: {manifest}");
        assert_eq!(manifest["program"]["overflow_checks"], true, "{panic}: {manifest}");
        assert_eq!(manifest["program"]["mir_profile_version"], 2, "{panic}: {manifest}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("overflowChecks := true"), "{panic}: {lean}");
        for expected in asserts.iter().chain(&[
            "BinOp.addWithOverflow",
            "BinOp.subWithOverflow",
            "BinOp.mulWithOverflow",
        ]) {
            assert!(lean.contains(expected), "{panic}: no {expected} in\n{lean}");
        }
        compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
    }

    // The default keeps `-Coverflow-checks=no`: wrapping arithmetic and no
    // optional overflow assert.
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["configuration"]["overflow_checks"], false, "{manifest}");
    assert_eq!(manifest["program"]["overflow_checks"], false, "{manifest}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("overflowChecks := false"), "{lean}");
    for absent in asserts.iter().chain(&["WithOverflow"]) {
        assert!(!lean.contains(absent), "unexpected {absent} in\n{lean}");
    }
}

#[test]
fn tarjan_scc_sharding_partitions_cyclic_calls_and_verifies_plan() {
    let mut source = String::from(
        "pub fn leaf_00() -> ! { loop {} }\n\
         pub fn cycle_a(x: u64) -> ! { if x == 0 { loop {} } else { cycle_b(x) } }\n\
         pub fn cycle_b(x: u64) -> ! { cycle_a(x) }\n\
         pub fn top_caller(sel: u64) -> u64 {\n\
             match sel {\n\
                 0 => leaf_00(),\n\
                 1 => leaf_01(1),\n\
                 2 => leaf_02(2),\n\
                 3 => leaf_03(3),\n\
                 4 => leaf_04(4),\n\
                 5 => leaf_05(5),\n\
                 _ => 0,\n\
             }\n\
         }\n",
    );
    for idx in 1..=20usize {
        let _ = writeln!(source, "pub fn leaf_{idx:02}(_x: u64) -> ! {{ loop {{}} }}");
    }
    let fixture = Capture::new(source.as_bytes());
    let output = fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected cyclic sharded capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let out_status = status(&output);
    assert_eq!(out_status["status"], "captured");
    assert!(out_status["shard_count"].as_u64().unwrap() >= 2, "{out_status}");

    let shards_manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture_shards.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(shards_manifest["schema_version"], 1);
    assert_eq!(shards_manifest["total_bodies"], 24);
    assert!(shards_manifest["cyclic_sccs"].as_u64().unwrap() >= 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let cycle_shard = shards
        .iter()
        .find(|s| {
            let ids = s["identities"].as_array().unwrap();
            ids.iter().any(|v| v.as_str().unwrap().ends_with("::cycle_a"))
        })
        .expect("cycle_a shard must exist");
    let cycle_ids = cycle_shard["identities"].as_array().unwrap();
    assert!(
        cycle_ids.iter().any(|v| v.as_str().unwrap().ends_with("::cycle_b")),
        "mutually recursive cycle_a/cycle_b must share one shard: {cycle_shard}"
    );
    assert_eq!(cycle_shard["has_cycle"], true, "{cycle_shard}");

    let leaf_shard_idx = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::leaf_00"))
        })
        .unwrap()["shard_idx"]
        .as_u64()
        .unwrap();
    let caller_shard = shards
        .iter()
        .find(|s| {
            s["identities"]
                .as_array()
                .unwrap()
                .iter()
                .any(|v| v.as_str().unwrap().ends_with("::top_caller"))
        })
        .unwrap();
    let caller_idx = caller_shard["shard_idx"].as_u64().unwrap();
    assert!(
        leaf_shard_idx <= caller_idx,
        "callee shard {leaf_shard_idx} must precede or equal caller shard {caller_idx}"
    );
    let callees: Vec<u64> = caller_shard["callee_shards"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert!(
        !callees.is_empty(),
        "top_caller calls 6 leaves with shard_max_bodies=4, so at least one callee shard must be strictly earlier: {caller_shard}"
    );
    if leaf_shard_idx < caller_idx {
        assert!(callees.contains(&leaf_shard_idx), "{caller_shard}");
    }

    let captured_lean = fixture.output.join("Captured.lean");
    let captured_src = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        captured_src.contains("def body_0 : Trusted.MirAst.Body :="),
        "sharded Captured.lean must retain body_<global_idx> aliases for monolithic roots"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);

    // Construct nominal ShardPlan matching `shards_manifest` and check both
    // acceptance and mismatch rejection under `--verify-shard-plan`.
    let plan_entries: Vec<serde_json::Value> = shards
        .iter()
        .map(|s| {
            serde_json::json!({
                "shard_idx": s["shard_idx"],
                "capture_module": s["capture_module"],
                "proof_module": s["proof_module"],
                "num_bodies": s["num_bodies"],
                "has_cycle": s["has_cycle"],
                "oversized_scc": s["oversized_scc"],
                "callee_shards": s["callee_shards"],
                "global_def_id_range": s["global_def_id_range"],
                "identities": s["identities"],
            })
        })
        .collect();
    let plan = serde_json::json!({
        "schema_version": 1,
        "sharded": true,
        "scope": "crate",
        "shard_min_bodies": 4,
        "shard_max_bodies": 4,
        "shard_max_ast_nodes": 2500,
        "total_bodies": 24,
        "total_shards": shards.len(),
        "id_tree_sha256": shards_manifest["id_tree_sha256"],
        "shards": plan_entries,
    });
    let plan_dir = tempfile::tempdir().unwrap();
    let good_plan = plan_dir.path().join("good.json");
    std::fs::write(&good_plan, serde_json::to_vec_pretty(&plan).unwrap()).unwrap();
    let good_fixture = Capture::new(source.as_bytes());
    let good_out = good_fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .arg("--verify-shard-plan")
        .arg(&good_plan)
        .output()
        .unwrap();
    assert!(
        good_out.status.success(),
        "matching --verify-shard-plan must pass:\n{}\n{}",
        stdout(&good_out),
        stderr(&good_out)
    );

    let mut bad_plan_val = plan;
    bad_plan_val["total_bodies"] = serde_json::json!(25);
    let bad_plan = plan_dir.path().join("bad.json");
    std::fs::write(&bad_plan, serde_json::to_vec_pretty(&bad_plan_val).unwrap()).unwrap();
    let bad_fixture = Capture::new(source.as_bytes());
    let bad_out = bad_fixture
        .command()
        .arg("--scope=crate")
        .arg("--shard-min-bodies=4")
        .arg("--shard-max-bodies=4")
        .arg("--verify-shard-plan")
        .arg(&bad_plan)
        .output()
        .unwrap();
    assert!(!bad_out.status.success(), "drifted --verify-shard-plan must fail");
    let bad_combined = format!("{}{}", stdout(&bad_out), stderr(&bad_out));
    assert!(
        bad_combined.contains("drifted from captured crate topology"),
        "{bad_combined}"
    );
    bad_fixture.assert_no_capture_artifacts();
}

#[test]
fn tarjan_scc_sharding_preserves_lifetime_generic_method_and_trait_impl_edges() {
    // Inherent and trait methods on a lifetime-generic type capture with named
    // lifetime `item_identity` (`Wrap::<'a>::step_b`,
    // `<Wrap<'a> as MyMarker>::mark`). Verify callee resolution matches those
    // identities rather than erased `'_` instance strings, keeping mutual
    // recursion in one cyclic shard and ordering the trait callee shard first.
    let source = b"\
        pub struct Wrap<'a>(core::marker::PhantomData<&'a ()>);\n\
        pub trait MyMarker {\n\
            fn mark(x: u64) -> !;\n\
        }\n\
        impl<'a> MyMarker for Wrap<'a> {\n\
            fn mark(_x: u64) -> ! { loop {} }\n\
        }\n\
        impl<'a> Wrap<'a> {\n\
            pub fn step_a(x: u64) -> ! {\n\
                if x == 0 { <Self as MyMarker>::mark(x) } else { Self::step_b(x) }\n\
            }\n\
            pub fn step_b(x: u64) -> ! { Self::step_a(x) }\n\
        }\n\
        pub fn pad_0() -> ! { loop {} }\n\
        pub fn pad_1() -> ! { loop {} }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args([
            "--select=Wrap::<'a>::step_a",
            "--select=Wrap::<'a>::step_b",
            "--select=<Wrap<'a> as MyMarker>::mark",
            "--select=pad_0",
            "--select=pad_1",
            "--shard-min-bodies=2",
            "--shard-max-bodies=2",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected lifetime-generic sharded capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let shards_manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture_shards.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(shards_manifest["total_bodies"], 5, "{shards_manifest}");
    assert_eq!(shards_manifest["cyclic_sccs"], 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let find_shard = |suffix: &str| {
        shards
            .iter()
            .find(|s| {
                s["identities"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v.as_str().unwrap().ends_with(suffix))
            })
            .unwrap_or_else(|| panic!("missing shard for {suffix}: {shards_manifest}"))
    };
    let step_a_shard = find_shard("::step_a");
    let step_b_shard = find_shard("::step_b");
    let mark_shard = find_shard("::mark");
    assert_eq!(
        step_a_shard["shard_idx"], step_b_shard["shard_idx"],
        "lifetime-generic cycle step_a <-> step_b must share one shard: {shards_manifest}"
    );
    assert_eq!(step_a_shard["has_cycle"], true, "{step_a_shard}");
    let mark_idx = mark_shard["shard_idx"].as_u64().unwrap();
    let cycle_idx = step_a_shard["shard_idx"].as_u64().unwrap();
    assert!(
        mark_idx < cycle_idx,
        "trait impl callee mark (shard {mark_idx}) must strictly precede full 2-body cycle shard \
         {cycle_idx}: {shards_manifest}"
    );
    let cycle_callees: Vec<u64> = step_a_shard["callee_shards"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    assert!(
        cycle_callees.contains(&mark_idx),
        "cycle shard must record trait impl callee shard {mark_idx} in callee_shards: {step_a_shard}"
    );
}

/// The provided `PartialEq::ne` lowers to `CallNe` on the impl's `eq`, an edge
/// that the call operand alone does not name. Sharding must still see it: a
/// `ne` <-> `eq` cycle stays in one shard, and a `ne` caller lands in a later
/// shard than the `eq` it negates, recording it in `callee_shards`.
#[test]
fn sharded_capture_follows_call_ne_edges() {
    let source = b"\
        pub struct Node { pub v: u8 }\n\
        impl PartialEq for Node {\n\
            fn eq(&self, other: &Self) -> bool { check_ne(self, other) }\n\
        }\n\
        pub fn check_ne(a: &Node, b: &Node) -> bool { *a != *b }\n\
        pub struct Zzz { pub v: u8 }\n\
        impl PartialEq for Zzz {\n\
            fn eq(&self, other: &Self) -> bool { self.v == other.v }\n\
        }\n\
        pub fn aaa_check(a: &Zzz, b: &Zzz) -> bool { *a != *b }\n\
        pub fn pad_0() -> u8 { 0 }\n\
        pub fn pad_1() -> u8 { 1 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args(["--scope=crate", "--shard-min-bodies=2", "--shard-max-bodies=1"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected sharded CallNe capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let shards_manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture_shards.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(shards_manifest["cyclic_sccs"], 1, "{shards_manifest}");
    let shards = shards_manifest["shards"].as_array().unwrap();
    let find_shard = |pred: &dyn Fn(&str) -> bool, what: &str| {
        shards
            .iter()
            .find(|s| s["identities"].as_array().unwrap().iter().any(|v| pred(v.as_str().unwrap())))
            .unwrap_or_else(|| panic!("missing shard for {what}: {shards_manifest}"))
    };
    let node_eq = find_shard(&|id| id.contains("Node") && id.ends_with("::eq"), "Node::eq");
    let check_ne = find_shard(&|id| id.ends_with("::check_ne"), "check_ne");
    assert_eq!(
        node_eq["shard_idx"], check_ne["shard_idx"],
        "the check_ne <-> Node::eq cycle must share one shard: {shards_manifest}"
    );
    assert_eq!(check_ne["has_cycle"], true, "{check_ne}");
    let zzz_eq = find_shard(&|id| id.contains("Zzz") && id.ends_with("::eq"), "Zzz::eq");
    let aaa_check = find_shard(&|id| id.ends_with("::aaa_check"), "aaa_check");
    let zzz_idx = zzz_eq["shard_idx"].as_u64().unwrap();
    assert!(
        zzz_idx < aaa_check["shard_idx"].as_u64().unwrap(),
        "Zzz::eq must precede its CallNe caller: {shards_manifest}"
    );
    assert!(
        aaa_check["callee_shards"].as_array().unwrap().iter().any(|v| v.as_u64() == Some(zzz_idx)),
        "aaa_check must record Zzz::eq's shard: {shards_manifest}"
    );
}

#[test]
fn profile_v2_captures_fixed_arrays_rodata_unsize_projected_discriminant_and_core_calls() {
    let src = b"\
        #[repr(u8)]\n\
        pub enum Tag { Alpha = 1, Beta = 2 }\n\
        const HEADER: [u8; 4] = [0x10, 0x20, 0x30, 0x40];\n\
        pub fn pack_u64_u32(hi: u64, lo: u32) -> [u8; 12] {\n\
            let [a0, a1, a2, a3, a4, a5, a6, a7] = hi.to_le_bytes();\n\
            let [b0, b1, b2, b3] = lo.to_le_bytes();\n\
            [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3]\n\
        }\n\
        pub fn repeat_and_unsize(v: u8) -> usize {\n\
            let arr = [v; 5];\n\
            let s: &[u8] = &arr;\n\
            s.len()\n\
        }\n\
        pub unsafe fn mut_unsize(arr: &mut [u8; 3]) -> &mut [u8] {\n\
            arr\n\
        }\n\
        pub unsafe fn raw_unsize(p: *const [u8; 4]) -> *const [u8] {\n\
            p\n\
        }\n\
        pub fn rodata_slice_len() -> usize {\n\
            let s: &[u8] = &HEADER;\n\
            s.len()\n\
        }\n\
        pub fn tag_eq(a: &Tag, b: &Tag) -> bool {\n\
            match (a, b) {\n\
                (Tag::Alpha, Tag::Alpha) | (Tag::Beta, Tag::Beta) => true,\n\
                _ => false,\n\
            }\n\
        }\n\
        pub fn array_eq(a: &[u8; 4]) -> bool {\n\
            *a == HEADER\n\
        }\n\
        pub fn array_head_tail(a: [u8; 4]) -> u8 {\n\
            let [first, .., last] = a;\n\
            first + last\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=pack_u64_u32",
            "--select=repeat_and_unsize",
            "--select=mut_unsize",
            "--select=raw_unsize",
            "--select=rodata_slice_len",
            "--select=tag_eq",
            "--select=array_eq",
            "--select=array_head_tail",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Profile v2 array crate capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.array"), "{lean}");
    assert!(lean.contains("ProjectionElem.constantIndex"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateArray"), "{lean}");
    assert!(lean.contains("Rvalue.repeat_"), "{lean}");
    assert!(lean.contains("CastKind.unsize"), "{lean}");
    assert!(lean.contains("CoreCallOp.intToLeBytes"), "{lean}");
    assert!(lean.contains("CoreCallOp.arrayEq"), "{lean}");
    assert!(lean.contains("ConstLit.rodataRef"), "{lean}");
}

#[test]
fn profile_v2_refuses_unsupported_array_and_rodata_shapes() {
    for (name, source, expected_reason) in [
        (
            "array-of-refs",
            "pub fn selected<'a>(a: [&'a u8; 2]) -> u8 { *a[0] }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-overflow-pair",
            "pub fn selected(a: [(u32, bool); 2]) -> u32 { a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-ref-tuple",
            "pub fn selected<'a>(a: [(&'a u8, u16); 2]) -> u8 { *a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "slice-pattern-from-end",
            "pub fn selected(s: &[u8]) -> u8 {\n\
                 match *s {\n\
                     [.., last] => last,\n\
                     [] => 0,\n\
                 }\n\
             }\n",
            // `match *s` mentions the unsized place `*s`, which capture checks
            // as a read like any other deref of a slice.
            "unsized deref of",
        ),
        (
            "array-of-refs-partial-eq",
            "pub fn selected<'a>(a: &[&'a u8; 2], b: &[&'a u8; 2]) -> bool { a == b }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "enum-array-custom-partial-eq",
            "#[repr(u8)] pub enum Tag { A = 0, B = 1 }\n\
             impl PartialEq for Tag { fn eq(&self, _: &Self) -> bool { true } }\n\
             pub fn selected(a: &[Tag; 2], b: &[Tag; 2]) -> bool { *a == *b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "wrapper-unsize",
            "pub struct Wrap<T: ?Sized>(pub T);\n\
             pub fn selected<'a>(w: &'a Wrap<[u8; 2]>) -> &'a Wrap<[u8]> { w }\n",
            "lacks layout",
        ),
        (
            "rodata-with-provenance",
            "const P: *const u8 = {\n\
                 const INNER: &u8 = &7u8;\n\
                 (&INNER as *const &u8).cast::<u8>()\n\
             };\n\
             pub fn selected() -> *const u8 { P }\n",
            "provenance-bearing global allocation constants are unsupported",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"][0]["reason"]
            .as_str()
            .unwrap_or_default();
        assert!(
            reason.contains(expected_reason),
            "{name}: expected `{expected_reason}` in reason `{reason}` ({failure})"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_panic_strategy_and_assert_unwind_action() {
    let source = b"pub fn selected(a: usize, b: usize) -> usize {\n\
                       a / b\n\
                   }\n";

    let unwind_fix = Capture::new(source);
    let unwind_out = unwind_fix.selected_command().output().unwrap();
    assert!(unwind_out.status.success(), "{unwind_out:?}");
    let unwind_manifest = unwind_fix.manifest();
    assert_eq!(unwind_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(unwind_manifest["program"]["panic"], "unwind");
    assert_eq!(unwind_manifest["program"]["has_local_panic_handler"], false);
    let unwind_lean_path = unwind_fix.output.join("Captured.lean");
    let unwind_lean = std::fs::read_to_string(&unwind_lean_path).unwrap();
    assert!(
        unwind_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.unwind"),
        "{unwind_lean}"
    );
    assert!(
        unwind_lean.contains("hasLocalPanicHandler := false"),
        "{unwind_lean}"
    );
    assert!(
        unwind_lean.contains("Trusted.MirAst.UnwindAction.continue_"),
        "{unwind_lean}"
    );
    assert!(
        !unwind_lean.contains("Trusted.MirAst.UnwindAction.unreachable"),
        "{unwind_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&unwind_lean_path);

    let abort_fix = Capture::new(source);
    let abort_out = abort_fix.selected_command().arg("--panic=abort").output().unwrap();
    assert!(abort_out.status.success(), "{abort_out:?}");
    let abort_manifest = abort_fix.manifest();
    assert_eq!(abort_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(abort_manifest["program"]["panic"], "abort");
    assert_eq!(abort_manifest["program"]["has_local_panic_handler"], false);
    let abort_lean_path = abort_fix.output.join("Captured.lean");
    let abort_lean = std::fs::read_to_string(&abort_lean_path).unwrap();
    assert!(
        abort_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.abort"),
        "{abort_lean}"
    );
    assert!(
        abort_lean.contains("hasLocalPanicHandler := false"),
        "{abort_lean}"
    );
    assert!(
        abort_lean.contains("Trusted.MirAst.UnwindAction.unreachable"),
        "{abort_lean}"
    );
    assert!(
        !abort_lean.contains("Trusted.MirAst.UnwindAction.continue_"),
        "{abort_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&abort_lean_path);

    // A `#![no_std]` binary with a crate-local `#[panic_handler]` records
    // `has_local_panic_handler = true` so Lean keeps failing `Assert`s
    // fail-closed as `.fault .unsupported` even under `--panic=abort`.
    let nostd_div = br#"#![no_std]
#![no_main]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}

pub fn div_u64(a: u64, b: u64) -> u64 {
    a / b
}
"#;
    let nostd_fix = Capture::new(nostd_div);
    let nostd_out = nostd_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=div_u64"])
        .output()
        .unwrap();
    assert!(nostd_out.status.success(), "{nostd_out:?}");
    let nostd_manifest = nostd_fix.manifest();
    assert_eq!(nostd_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(nostd_manifest["program"]["panic"], "abort");
    assert_eq!(nostd_manifest["program"]["has_local_panic_handler"], true);
    let nostd_lean_path = nostd_fix.output.join("Captured.lean");
    let nostd_lean = std::fs::read_to_string(&nostd_lean_path).unwrap();
    assert!(
        nostd_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.abort"),
        "{nostd_lean}"
    );
    assert!(
        nostd_lean.contains("hasLocalPanicHandler := true"),
        "{nostd_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&nostd_lean_path);
}

#[test]
fn assert_terminators_for_checked_div_and_rem_capture_and_typecheck_in_lean() {
    let source = br#"
pub fn safe_div_u32(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a / b }
}

pub fn safe_rem_u32(a: u32, b: u32) -> u32 {
    if b == 0 { 0 } else { a % b }
}

pub fn checked_div_i32(a: i32, b: i32) -> i32 {
    a / b
}

pub fn checked_rem_i32(a: i32, b: i32) -> i32 {
    a % b
}
"#;
    let fixture = Capture::new(source);
    let output =
        fixture.command().args(["--scope=crate", "--panic=unwind"]).output().unwrap();
    assert!(
        output.status.success(),
        "expected assert capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["mir_profile_version"], 1);
    assert_eq!(manifest["program"]["panic"], "unwind");
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 4);

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    for expected in [
        "panicStrategy := Trusted.MirAst.PanicStrategy.unwind",
        "Trusted.MirAst.TerminatorKind.assert",
        "Trusted.MirAst.AssertKind.divByZero",
        "Trusted.MirAst.AssertKind.remByZero",
        "(Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.div)",
        "(Trusted.MirAst.AssertKind.overflow Trusted.MirAst.BinOp.rem)",
        "Trusted.MirAst.UnwindAction.continue_",
    ] {
        assert!(
            lean_text.contains(expected),
            "missing {expected} in emitted Captured.lean:\n{lean_text}"
        );
    }

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn fake_for_ptr_metadata_admits_safe_mut_slice_patterns_and_refuses_real_raw_ptr_mixing() {
    let safe_mut_slice_source = br#"#![no_std]
#![forbid(unsafe_code)]

pub fn is_empty_mut_slice(s: &mut [u8]) -> bool {
    matches!(s, [])
}

pub fn classify_mut_slice(s: &mut [u16], out: &mut u8) -> usize {
    match s {
        [] => {
            *out = 0;
            0
        }
        [_] => {
            *out = 1;
            1
        }
        [_, _, ..] => {
            *out = 2;
            s.len()
        }
    }
}

pub fn two_mut_slice_pats(a: &mut [u8], b: &mut [u32], v: u32) -> u32 {
    if matches!(a, []) && matches!(b, [_]) { v } else { 0 }
}
"#;
    let ok_fix = Capture::new(safe_mut_slice_source);
    let ok_out = ok_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_out.status.success(),
        "expected safe &mut [T] slice pattern functions to capture cleanly:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    let manifest_str = manifest.to_string();
    assert!(
        manifest_str.contains("\"fake_address_of\""),
        "expected FakeAddressOf in capture.json, got {manifest_str}"
    );
    let lean_path = ok_fix.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean_src.contains("Trusted.MirAst.Rvalue.fakeAddressOf"),
        "{lean_src}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Real raw-pointer locals mixed with `&mut [u8]` (even alongside a valid
    // `FakeForPtrMetadata` slice pattern) must still fail closed with the
    // mixed-locals refusal.
    for (name, bad_src) in [
        (
            "mut_slice_to_raw_cast",
            &b"#![no_std]\npub fn f(s: &mut [u8]) -> *const [u8] { s as *const [u8] }\n"[..],
        ),
        (
            "mut_slice_pat_plus_raw_borrow",
            &b"#![no_std]\npub fn f(s: &mut [u8], x: u8) -> bool {\n    let p = &raw const x;\n    let _ = p;\n    matches!(s, [])\n}\n"[..],
        ),
        (
            "mut_slice_pat_plus_raw_param",
            &b"#![no_std]\npub unsafe fn f(s: &mut [u8], p: *const u8) -> u8 {\n    if matches!(s, []) { 0 } else { unsafe { *p } }\n}\n"[..],
        ),
    ] {
        let bad_fix = Capture::new(bad_src);
        let bad_out = bad_fix.command().arg("--scope=crate").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure
                .to_string()
                .contains("body mixes reference and raw-pointer locals"),
            "{name}: expected mixed-locals refusal, got {failure}"
        );
        bad_fix.assert_no_capture_artifacts();
    }

    // Safe `&mut [u8]` indexing (`buf[0] = v`, issue #4426) synthesizes a
    // `FakeForPtrMetadata` temporary for its bounds check. It must not fail
    // with the misleading mixed-locals error, and now that Profile v2
    // supports `Index` projections, it captures and typechecks.
    let idx_fix = Capture::new(
        b"#![no_std]\n#![forbid(unsafe_code)]\npub fn set_first(buf: &mut [u8], v: u8) {\n    buf[0] = v;\n}\n",
    );
    let idx_out = idx_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        idx_out.status.success(),
        "set_first: expected capture to succeed:\n{}\n{}",
        stdout(&idx_out),
        stderr(&idx_out)
    );
    let idx_manifest = idx_fix.manifest();
    assert_eq!(idx_manifest["program"]["mir_profile_version"], 2);
    let idx_manifest_str = idx_manifest.to_string();
    assert!(
        idx_manifest_str.contains("\"fake_address_of\"")
            && idx_manifest_str.contains("\"kind\":\"index\""),
        "set_first: expected FakeAddressOf and Index in capture.json, got {idx_manifest_str}"
    );
    compile_captured_lean_if_trusted_sources_present(&idx_fix.output.join("Captured.lean"));
}

#[test]
fn captures_core_contracts_range_scalar_slice_mem_and_option() {
    let src = b"\
        pub fn slice_ranges<'a>(s: &'a [u8], a: usize, b: usize) -> (&'a [u8], &'a [u8]) {\n\
            (&s[a..b], &s[a..])\n\
        }\n\
        pub fn slice_range_mut<'a>(s: &'a mut [u8], a: usize, b: usize) -> &'a mut [u8] {\n\
            &mut s[a..b]\n\
        }\n\
        pub fn scalar_contracts(a: u64, b: u64, s: u32, x: usize, y: usize) -> (bool, usize, u64, u32, (u64, bool)) {\n\
            let m = a.is_multiple_of(b) && x.is_multiple_of(8) && (s.is_multiple_of(2));\n\
            let sat = x.saturating_add(y);\n\
            let mn = core::cmp::min(x, y);\n\
            let w = a.wrapping_shl(s) ^ a.wrapping_shr(s);\n\
            let lz = a.leading_zeros();\n\
            let (_, ov) = a.overflowing_sub(b);\n\
            let (sum, c) = a.overflowing_add(b);\n\
            (m, sat ^ mn, w ^ sum, lz, (sum, ov ^ c))\n\
        }\n\
        pub fn checked_and_option(a: usize, b: usize, mut opt: Option<u64>, p: &mut u64) -> (bool, usize, u64) {\n\
            let c1 = a.checked_add(b);\n\
            let c2 = a.checked_mul(2);\n\
            let c3 = a.checked_sub(1);\n\
            let v1 = match c1 { Some(x) => x, None => 0 };\n\
            let v2 = match c2 { Some(y) => y, None => 0 };\n\
            let v3 = match c3 { Some(z) => z, None => 0 };\n\
            let v = v1 ^ v2 ^ v3;\n\
            let was_some = opt.is_some();\n\
            let not_some = opt.is_none();\n\
            let taken = opt.take();\n\
            let old = core::mem::replace(p, 99);\n\
            let made = if was_some && !not_some { Some(old) } else { None };\n\
            let out = match made {\n\
                Some(x) => taken.unwrap() ^ x,\n\
                None => old,\n\
            };\n\
            (was_some, v, out)\n\
        }\n\
        pub fn slice_helpers<'a>(s: &'a [u8], mid: usize) -> (bool, (&'a [u8], &'a [u8])) {\n\
            (s.is_empty(), s.split_at(mid))\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "Core contracts capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "MirTy.range",
        "MirTy.option",
        "ProjectionElem.downcast",
        "Rvalue.aggregateRange",
        "Rvalue.aggregateOption",
        "CoreCallOp.sliceIndexRange",
        "CoreCallOp.sliceIndexRangeFrom",
        "CoreCallOp.sliceIsEmpty",
        "CoreCallOp.sliceSplitAt",
        "CoreCallOp.numIsMultipleOf",
        "CoreCallOp.numCheckedAdd",
        "CoreCallOp.numCheckedMul",
        "CoreCallOp.numCheckedSub",
        "CoreCallOp.numSaturatingAdd",
        "CoreCallOp.numWrappingShl",
        "CoreCallOp.numWrappingShr",
        "CoreCallOp.numLeadingZeros",
        "CoreCallOp.numOverflowingAdd",
        "CoreCallOp.numOverflowingSub",
        "CoreCallOp.cmpMin",
        "CoreCallOp.memReplace",
        "CoreCallOp.optionIsSome",
        "CoreCallOp.optionIsNone",
        "CoreCallOp.optionTake",
        "CoreCallOp.optionUnwrap",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
}

#[test]
fn rejects_non_zst_integer_pointer_constant_in_profile_v2() {
    let src = b"\
        const BAD_PTR: *const u64 = 2 as *const u64;\n\
        pub fn read_bad_const_ptr() -> *const u64 {\n\
            BAD_PTR\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        !out.status.success(),
        "expected non-ZST integer pointer constant to fail closed:\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
}

#[test]
fn captures_static_str_core_panicking_calls_and_erases_panic_fmt() {
    let positive = br#"#![no_std]
pub fn assert_plain(c: bool) {
    assert!(c);
}
pub fn panic_plain() -> u32 {
    panic!();
}
pub fn unreachable_branch(c: bool) -> u32 {
    if c { 1 } else { unreachable!() }
}
pub fn ebpf_insn_new(code: u8, dst: u8, src: u8, offset: i16, imm: i32) -> u64 {
    assert!(dst < 16);
    assert!(src < 16);
    (code as u64)
        | ((dst as u64) << 8)
        | ((src as u64) << 12)
        | ((offset as u16 as u64) << 16)
        | ((imm as u32 as u64) << 32)
}
"#;
    let fix = Capture::new(positive);
    let out = fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let manifest = fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(manifest["program"]["panic"], "abort");
    let lean_path = fix.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    let panic_count = lean
        .matches("Trusted.MirAst.CoreCallOp.panicAbort [")
        .count();
    assert_eq!(
        panic_count, 5,
        "expected all 5 static-&str panic/assert calls to lower to CoreCallOp.panicAbort:\n{lean}"
    );
    assert!(
        lean.contains("Trusted.MirAst.MirTy.str")
            && lean.contains("Trusted.MirAst.ConstLit.rodataRef")
            && !lean.contains("TerminatorKind.unsupported"),
        "static-&str core::panicking calls must preserve their &str rodataRef operand:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Rust 2015 `panic!("boom")` expands directly to
    // `core::panicking::panic("boom")` with a non-default `&'static str`
    // literal, exercising UTF-8 byte capture on arbitrary static messages.
    let panic_2015 = br#"#![no_std]
pub fn panic_2015_boom() -> u32 {
    panic!("boom");
}
"#;
    let fix_2015 = Capture::new(panic_2015);
    let out_2015 = fix_2015
        .command()
        .args(["--edition=2015", "--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(out_2015.status.success(), "{out_2015:?}");
    let lean_2015_path = fix_2015.output.join("Captured.lean");
    let lean_2015 = std::fs::read_to_string(&lean_2015_path).unwrap();
    assert!(
        lean_2015.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
            && lean_2015.contains("RodataByte.init 98")
            && lean_2015.contains("RodataByte.init 109")
            && lean_2015.contains("(some 4)"),
        "expected 4-byte \"boom\" rodataRef &str operand:\n{lean_2015}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_2015_path);

    // Shared `&str` is also admitted as a Profile v2 parameter/local type,
    // while `&mut str`, `*const str`, and `*mut str` fail closed at capture.
    let str_local_src = br#"#![no_std]
pub fn str_id<'a>(s: &'a str) -> &'a str {
    s
}
"#;
    let str_local_fix = Capture::new(str_local_src);
    let str_local_out = str_local_fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        str_local_out.status.success(),
        "shared &str parameter/local must capture cleanly:\n{}\n{}",
        stdout(&str_local_out),
        stderr(&str_local_out)
    );
    let str_local_lean_path = str_local_fix.output.join("Captured.lean");
    let str_local_lean = std::fs::read_to_string(&str_local_lean_path).unwrap();
    assert!(
        str_local_lean.contains(
            "Trusted.MirAst.MirTy.ref \
             Trusted.MirAst.Mutability.shared Trusted.MirAst.MirTy.str"
        ),
        "{str_local_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&str_local_lean_path);

    for (label, bad_str_src) in [
        ("mut_str_ref", &b"#![no_std]\npub fn f<'a>(s: &'a mut str) -> &'a mut str { s }\n"[..]),
        ("const_str_ptr", &b"#![no_std]\npub fn f(s: *const str) -> *const str { s }\n"[..]),
        ("mut_str_ptr", &b"#![no_std]\npub fn f(s: *mut str) -> *mut str { s }\n"[..]),
    ] {
        let bad_fix = Capture::new(bad_str_src);
        let bad_out = bad_fix
            .command()
            .args(["--panic=abort", "--scope=crate"])
            .output()
            .unwrap();
        assert!(
            !bad_out.status.success(),
            "{label} must fail closed at capture: {bad_out:?}"
        );
    }

    // Rust 2021 `panic!("boom")` and custom `assert!(c, "msg")` build their
    // literal message with `fmt::Arguments::from_str` and lower to
    // `CoreCallOp.panicAbort` under `--panic=abort`, while runtime formatted
    // `assert!(c, "x={}", x)` still erases its formatting tail to
    // `TerminatorKind.unsupported` and non-panic `format_args!` still fails
    // closed on `core::fmt::Arguments`.
    for (label, src, aborts) in [
        ("assert_custom_msg", &b"pub fn f(c: bool) { assert!(c, \"bad cond\"); }\n"[..], true),
        ("panic_2021_msg", &b"pub fn f() -> u32 { panic!(\"boom\") }\n"[..], true),
        ("assert_runtime_fmt", &b"pub fn f(c: bool, x: u32) { assert!(c, \"x={}\", x); }\n"[..], false),
    ] {
        let fmt_fix = Capture::new(src);
        let fmt_out = fmt_fix
            .command()
            .args(["--panic=abort", "--scope=crate"])
            .output()
            .unwrap();
        assert!(
            fmt_out.status.success(),
            "{label} must capture cleanly:\n{}\n{}",
            stdout(&fmt_out),
            stderr(&fmt_out)
        );
        let fmt_lean = fmt_fix.lean_source();
        assert_eq!(
            (
                fmt_lean.contains("CoreCallOp.panicAbort"),
                fmt_lean.contains("TerminatorKind.unsupported")
            ),
            (aborts, !aborts),
            "{label}: unexpected panic lowering:\n{fmt_lean}"
        );
    }

    let non_panic_fmt = br#"pub fn f(x: u32) -> bool {
    let _args = core::format_args!("x={}", x);
    true
}
"#;
    let non_panic_fix = Capture::new(non_panic_fmt);
    let non_panic_out = non_panic_fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        !non_panic_out.status.success(),
        "non-panic format_args! must fail closed at capture: {non_panic_out:?}"
    );
    assert!(
        status(&non_panic_out).to_string().contains("Arguments"),
        "non-panic format_args! must refuse core::fmt::Arguments local: {:?}",
        status(&non_panic_out)
    );

    // Local spoof of `core::panicking::panic` must never lower to
    // `CoreCallOp.panicAbort`. The spoof takes the same `&'static str`
    // operand as the real function, so only the sysroot-`core` callee pinning
    // (not the operand-type check) can reject it.
    let spoof = br#"#![no_std]
mod core {
    pub mod panicking {
        pub fn panic(_msg: &'static str) -> ! {
            loop {}
        }
    }
}
pub fn call_spoof(c: bool) {
    if !c {
        self::core::panicking::panic("spoof");
    }
}
"#;
    let spoof_fix = Capture::new(spoof);
    let spoof_out = spoof_fix
        .command()
        .args(["--panic=abort", "--select=call_spoof"])
        .output()
        .unwrap();
    assert!(spoof_out.status.success(), "{spoof_out:?}");
    let spoof_lean = spoof_fix.lean_source();
    assert!(
        !spoof_lean.contains("CoreCallOp.panicAbort")
            && spoof_lean.contains("TerminatorKind.unsupported"),
        "local core::panicking spoof must stay TerminatorKind.unsupported:\n{spoof_lean}"
    );

    // Under default `--panic=unwind`, `core::panicking::panic` and
    // `panic_nounwind` calls stay `TerminatorKind.unsupported` instead of
    // lowering to Profile v2 `CoreCall`, so Profile v1 programs with
    // intra-crate calls remain Profile v1; `assert!(c, "bad cond")` also erases
    // its diverging formatting tail to `TerminatorKind.unsupported`.
    let v1_unwind = br#"#![no_std]
fn helper(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub fn assert_plain_v1(c: bool, x: u32) -> u32 {
    assert!(c);
    helper(x)
}
pub fn unreachable_v1(c: bool, x: u32) -> u32 {
    if c { helper(x) } else { unreachable!() }
}
pub fn panic_plain_v1() -> u32 {
    panic!();
}
"#;
    let unwind_fix = Capture::new(v1_unwind);
    let unwind_out = unwind_fix
        .command()
        .args(["--scope=crate"])
        .output()
        .unwrap();
    assert!(
        unwind_out.status.success(),
        "Profile v1 crate with intra-crate calls + panic/unreachable \
         must stay Profile v1 under --panic=unwind:\n{}\n{}",
        stdout(&unwind_out),
        stderr(&unwind_out)
    );
    let unwind_manifest = unwind_fix.manifest();
    assert_eq!(unwind_manifest["program"]["mir_profile_version"], 1, "{unwind_manifest}");
    assert_eq!(unwind_manifest["program"]["panic"], "unwind", "{unwind_manifest}");
    let unwind_lean_path = unwind_fix.output.join("Captured.lean");
    let unwind_lean = std::fs::read_to_string(&unwind_lean_path).unwrap();
    assert!(
        !unwind_lean.contains("CoreCallOp.panicAbort")
            && unwind_lean.contains("TerminatorKind.unsupported"),
        "unwind capture must keep core::panicking calls as \
         TerminatorKind.unsupported:\n{unwind_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&unwind_lean_path);

    let unwind_fmt = br#"#![no_std]
pub fn assert_msg(c: bool) {
    assert!(c, "bad cond");
}
"#;
    let unwind_fmt_fix = Capture::new(unwind_fmt);
    let unwind_fmt_out = unwind_fmt_fix
        .command()
        .args(["--scope=crate"])
        .output()
        .unwrap();
    assert!(
        unwind_fmt_out.status.success(),
        "assert!(c, \"msg\") under --panic=unwind must erase its formatting tail:\n{}\n{}",
        stdout(&unwind_fmt_out),
        stderr(&unwind_fmt_out)
    );
    let unwind_fmt_lean = unwind_fmt_fix.lean_source();
    assert!(
        !unwind_fmt_lean.contains("CoreCallOp.panicAbort")
            && unwind_fmt_lean.contains("TerminatorKind.unsupported"),
        "unwind formatted assert must stay TerminatorKind.unsupported:\n{unwind_fmt_lean}"
    );

    // A `#![no_std]` binary with a crate-local `#[panic_handler]` also keeps
    // `core::panicking::*` calls unlowered under `--panic=abort`, preserving
    // Profile v1 for intra-crate calls while erasing diverging panic tails.
    let lh_v1 = br#"#![no_std]
#![no_main]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}
fn helper(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub fn assert_plain_lh(c: bool, x: u32) -> u32 {
    assert!(c);
    helper(x)
}
"#;
    let lh_v1_fix = Capture::new(lh_v1);
    let lh_v1_out = lh_v1_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=assert_plain_lh"])
        .output()
        .unwrap();
    assert!(
        lh_v1_out.status.success(),
        "local #[panic_handler] crate with intra-crate call + assert!(c) \
         must stay Profile v1:\n{}\n{}",
        stdout(&lh_v1_out),
        stderr(&lh_v1_out)
    );
    let lh_v1_manifest = lh_v1_fix.manifest();
    assert_eq!(lh_v1_manifest["program"]["mir_profile_version"], 1, "{lh_v1_manifest}");
    assert_eq!(lh_v1_manifest["program"]["has_local_panic_handler"], true, "{lh_v1_manifest}");
    let lh_v1_lean_path = lh_v1_fix.output.join("Captured.lean");
    let lh_v1_lean = std::fs::read_to_string(&lh_v1_lean_path).unwrap();
    assert!(
        !lh_v1_lean.contains("CoreCallOp.panicAbort")
            && lh_v1_lean.contains("TerminatorKind.unsupported"),
        "local #[panic_handler] capture must keep core::panicking calls unlowered:\n{lh_v1_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lh_v1_lean_path);

    let lh_fmt = br#"#![no_std]
#![no_main]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}
pub fn assert_msg_lh(c: bool) {
    assert!(c, "bad cond");
}
"#;
    let lh_fmt_fix = Capture::new(lh_fmt);
    let lh_fmt_out = lh_fmt_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=assert_msg_lh"])
        .output()
        .unwrap();
    assert!(
        lh_fmt_out.status.success(),
        "assert!(c, \"msg\") with local #[panic_handler] must erase its formatting tail:\n{}\n{}",
        stdout(&lh_fmt_out),
        stderr(&lh_fmt_out)
    );
    let lh_fmt_lean = lh_fmt_fix.lean_source();
    assert!(
        !lh_fmt_lean.contains("CoreCallOp.panicAbort")
            && lh_fmt_lean.contains("TerminatorKind.unsupported"),
        "local #[panic_handler] formatted assert must stay TerminatorKind.unsupported:\n{lh_fmt_lean}"
    );
}

#[test]
fn preserves_primitive_divisor_asserts_verbatim_in_profile_v1() {
    let div_src = br#"#![no_std]
pub fn udiv16(x: u64) -> u64 {
    x / 16
}
pub fn urem16(x: u64) -> u64 {
    x % 16
}
pub fn idiv16(x: i64) -> i64 {
    x / 16
}
pub fn irem16(x: i64) -> i64 {
    x % 16
}
pub fn const_div(x: u64) -> u64 {
    const D: u64 = 16;
    x / D
}
#[allow(unconditional_panic)]
pub fn div_zero(x: u64) -> u64 {
    x / 0
}
pub fn div_neg_one(x: i64) -> i64 {
    x / -1
}
pub fn div_var(x: u64, d: u64) -> u64 {
    x / d
}
"#;
    let div_fix = Capture::new(div_src);
    let div_out = div_fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(div_out.status.success(), "{div_out:?}");
    let div_manifest = div_fix.manifest();
    assert_eq!(
        div_manifest["program"]["mir_profile_version"], 1,
        "primitive divisor Asserts stay on Profile v1 without CFG folding: {div_manifest}"
    );
    let div_lean_path = div_fix.output.join("Captured.lean");
    let div_lean = std::fs::read_to_string(&div_lean_path).unwrap();
    assert!(
        div_lean.contains("AssertKind.divByZero")
            && div_lean.contains("AssertKind.remByZero")
            && div_lean.contains("AssertKind.overflow Trusted.MirAst.BinOp.div")
            && div_lean.contains("AssertKind.overflow Trusted.MirAst.BinOp.rem"),
        "all primitive divisor Asserts must be captured verbatim:\n{div_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&div_lean_path);
}

#[test]
fn captures_profile_v2_vec_and_box_operations_under_panic_abort() {
    let alloc_src = br#"
        use core::ops::{Deref, DerefMut};

        pub fn vec_with_cap_and_reserve(cap: usize) -> (usize, usize, Vec<u8>) {
            let mut v: Vec<u8> = Vec::with_capacity(cap);
            v.reserve(4);
            v.push(1);
            let n = v.len();
            let sl_len = DerefMut::deref_mut(&mut v).len();
            (n, sl_len, v)
        }

        pub fn vec_full_ops_to_box(ext: &[u8]) -> (usize, u8, Box<[u8]>, Box<[u8]>) {
            let mut v: Vec<u8> = Vec::new();
            v.push(10);
            v.push(20);
            v.resize(4, 7);
            v.extend_from_slice(ext);
            let x0 = v[0];
            v[1] = 42;
            let _sl: &[u8] = v.deref();
            let b: Box<[u8]> = Box::from(v);
            let c: Box<[u8]> = b.clone();
            let b_sl: &[u8] = &*b;
            let n = b_sl.len();
            let d_sl: &[u8] = Deref::deref(&c);
            let _m = d_sl.len();
            (n, x0, b, c)
        }

        pub fn box_new_and_deref(x: u64) -> (u64, Box<u64>) {
            let b: Box<u64> = Box::new(x);
            let y = *b;
            (y, b)
        }

        pub fn box_and_slice_shared_len(s: &[u8], b: &Box<[u8]>) -> (usize, usize) {
            (s.len(), b.len())
        }
    "#;
    let fixture = Capture::new(alloc_src);
    let out = fixture
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Profile v2 Vec/Box capture should succeed under --panic=abort:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    assert_eq!(manifest["configuration"]["panic"], "abort", "{manifest}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "MirTy.vec",
        "MirTy.box",
        "CastKind.boxAsRef",
        "CoreCallOp.vecNew",
        "CoreCallOp.vecWithCapacity",
        "CoreCallOp.vecLen",
        "CoreCallOp.vecPush",
        "CoreCallOp.vecResize",
        "CoreCallOp.vecExtendFromSlice",
        "CoreCallOp.vecIndex",
        "CoreCallOp.vecIndexMut",
        "CoreCallOp.vecDeref",
        "CoreCallOp.vecDerefMut",
        "CoreCallOp.vecReserve",
        "CoreCallOp.boxFromVec",
        "CoreCallOp.boxDeref",
        "CoreCallOp.boxClone",
        "CoreCallOp.boxNew",
    ] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
}

#[test]
fn profile_v2_refuses_nested_and_unsupported_vec_box_shapes() {
    for (name, source) in [
        (
            "vec-of-ref",
            "pub fn selected<'a>(v: Vec<&'a u8>) -> usize { v.len() }\n",
        ),
        (
            "box-of-ref",
            "pub fn selected<'a>(b: Box<&'a u8>) -> u8 { **b }\n",
        ),
        (
            "non-box-transmute",
            "pub unsafe fn selected(v: Vec<u8>) -> [u8; 24] {\n\
                 unsafe { core::mem::transmute::<Vec<u8>, [u8; 24]>(v) }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture
            .selected_command()
            .arg("--panic=abort")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Rust leaves the layout of `Vec` unspecified, so raw pointers to `Vec` or
/// `Box` handles (which could reinterpret the model's handle encoding) are
/// refused, as is `Vec` indexing by anything other than `usize`.
#[test]
fn profile_v2_refuses_vec_box_handle_raw_pointers_and_non_usize_index() {
    for (name, source, needle) in [
        (
            "vec-handle-reinterpret",
            "pub fn selected(v: Vec<u8>) -> (usize, Vec<u8>) {\n\
                 let x = unsafe { *(&raw const v as *const usize) };\n\
                 (x, v)\n\
             }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "box-handle-raw-ptr",
            "pub fn selected(b: Box<u8>) -> u8 {\n\
                 let p = &raw const b;\n\
                 unsafe { **p }\n\
             }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "vec-range-index",
            "pub fn selected(v: &Vec<u8>) -> usize { v[1..].len() }\n",
            "non-`usize` index type",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture
            .selected_command()
            .arg("--panic=abort")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Owned data: structs with `Box`/`Vec` fields, `Box<[S]>`/`Vec<S>` and `&[S]`
/// of a data struct `S`, nested `Vec<Vec<T>>`, and `Option` of a handle are
/// admitted, mirroring `Trusted.MirSemantics.isOwnedDataTyV2`. A shared
/// `*b` of a projected `Box` field (`&self.hashes`) is promoted to
/// `CastKind::BoxAsRef`.
#[test]
fn profile_v2_admits_owned_heap_field_structs_and_struct_elements() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub struct Hash(pub [u8; 32]);

        pub fn clone_boxed_hashes(hashes: &[Hash]) -> Box<[Hash]> {
            let mut copy = Vec::with_capacity(hashes.len());
            copy.extend_from_slice(hashes);
            <Box<[Hash]> as From<Vec<Hash>>>::from(copy)
        }

        pub struct Verifier {
            hashes: Box<[Hash]>,
        }

        impl Verifier {
            pub fn hash_count(&self) -> usize {
                self.hashes.len()
            }

            pub fn hashes(&self) -> &[Hash] {
                &self.hashes
            }

            pub fn dup(&self) -> Verifier {
                Verifier { hashes: clone_boxed_hashes(&self.hashes) }
            }
        }

        pub struct ReadSized {
            read_size: usize,
            bytes_per_hash: u32,
            hashes: Box<[Hash]>,
        }

        impl ReadSized {
            pub fn read_size(&self) -> usize {
                self.read_size
            }

            pub fn bytes_per_hash(&self) -> u32 {
                self.bytes_per_hash
            }

            pub fn hash_count(&self) -> usize {
                self.hashes.len()
            }
        }

        pub fn nested_len(v: &Vec<Vec<u8>>) -> usize {
            v.len()
        }

        pub fn opt_ref(o: &Option<Box<u8>>) -> &Option<Box<u8>> {
            o
        }

        pub fn opt_move_box(o: Option<Box<u8>>) -> u8 {
            if let Some(b) = o { *b } else { 0 }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "owned heap-field structs should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in ["CastKind.boxAsRef", "MirTy.struct_", "MirTy.box", "MirTy.option"] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
}

/// Owned data that contains a handle stays out of raw-pointer pointees,
/// including as an array element. A `Vec` counts as a reference, so it may
/// not share a body with raw pointers, and a constant of a struct owning a
/// heap buffer is refused. (An `Option` of such a struct is a payload enum.)
#[test]
fn profile_v2_refuses_owned_heap_data_outside_its_fragment() {
    let prelude = "pub struct Verifier { hashes: Box<[u8]> }\n\
                   impl Verifier { pub fn n(&self) -> usize { self.hashes.len() } }\n";
    for (name, body, needle) in [
        (
            "raw-ptr-to-heap-struct",
            "pub fn selected(p: *const Verifier) -> *const Verifier { p }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "raw-ptr-to-array-of-boxes",
            "pub fn selected(p: *const [Box<u8>; 2]) -> *const [Box<u8>; 2] { p }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "vec-with-raw-ptr",
            "pub fn selected(v: Vec<u8>, p: *const u8) -> Vec<u8> { let _q = p; v }\n",
            "body mixes reference and raw-pointer locals",
        ),
        (
            "heap-struct-constant",
            "pub struct Hold { v: Vec<u8> }\n\
             const EMPTY: Hold = Hold { v: Vec::new() };\n\
             pub fn selected() -> Hold { EMPTY }\n",
            "constant of a struct owning a heap buffer",
        ),
        (
            "indirect-option-downcast-move",
            "pub fn selected(o: Option<Box<u8>>) -> Option<Box<u8>> {\n\
                 let r = &o;\n\
                 let _ = matches!(r, Some(_));\n\
                 match o {\n\
                     Some(b) => Some(b),\n\
                     None => None,\n\
                 }\n\
             }\n",
            "projected move operands",
        ),
        (
            "drop-promoted-option-downcast-move",
            "pub fn selected(mut o: Option<Vec<u8>>, flag: bool) -> usize {\n\
                 let mut out = 0;\n\
                 if flag {\n\
                     if let Some(v) = o {\n\
                         out = v.len();\n\
                     }\n\
                 }\n\
                 o = Some(Vec::new());\n\
                 if let Some(v) = o {\n\
                     out += v.len();\n\
                 }\n\
                 out\n\
             }\n",
            "projected move operands",
        ),
        (
            "drop-promoted-option-vec-zst-move",
            "pub fn selected(o: Option<Vec<()>>, flag: bool) -> usize {\n\
                 if flag { match o { Some(v) => v.len(), None => 0 } } else { 1 }\n\
             }\n",
            "projected move operands",
        ),
    ] {
        let fixture = Capture::new(format!("{prelude}{body}").as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `Vec::extend_from_slice`, `Vec::resize`, and `Box<[T]>::clone` are modeled
/// as bitwise element copies, which matches Rust only for `TrivialClone`
/// elements. An enum with a hand-written `Clone` that returns another variant
/// is refused for each operation, with or without `#[derive(Copy)]`; the same
/// enum with `#[derive(Clone, Copy)]` is admitted. (`Box<T>::clone` of such an
/// enum calls its `clone`; see
/// `profile_v2_captures_box_clone_of_local_types_as_a_clone_call`.)
#[test]
fn profile_v2_clone_based_alloc_ops_require_trivial_clone_elements() {
    let manual = "pub enum E { A, B }\n\
                  impl Clone for E { fn clone(&self) -> E { E::B } }\n";
    let derived = "#[derive(Clone, Copy)]\npub enum E { A, B }\n";
    let ops = [
        (
            "extend-from-slice",
            "pub fn selected(v: &mut Vec<E>, s: &[E]) { v.extend_from_slice(s) }\n",
        ),
        (
            "resize",
            "pub fn selected(v: &mut Vec<E>, x: E) { v.resize(3, x) }\n",
        ),
        (
            "boxed-slice-clone",
            "pub fn selected(b: &Box<[E]>) -> Box<[E]> { b.clone() }\n",
        ),
    ];
    // `Copy` with a hand-written `Clone` is not `TrivialClone` either.
    let copy_manual = "#[derive(Copy)]\npub enum E { A, B }\n\
                       impl Clone for E { fn clone(&self) -> E { E::B } }\n";
    for (name, body) in ops {
        for prefix in [manual, copy_manual] {
            let refused = Capture::new(format!("{prefix}{body}").as_bytes());
            let output = refused.selected_command().arg("--panic=abort").output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
            let failure = status(&output);
            assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
            assert!(
                failure.to_string().contains("which is not `TrivialClone`"),
                "{name}: {failure}"
            );
            refused.assert_no_capture_artifacts();
        }

        let admitted = Capture::new(format!("{derived}{body}").as_bytes());
        let out = admitted.selected_command().arg("--panic=abort").output().unwrap();
        assert!(
            out.status.success(),
            "{name}: derived Clone + Copy element should be admitted:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
    }
}

/// Slices of every scalar, array, and data-struct element type are admitted
/// local types, and `<[T]>::len` (which reads only the slice metadata) is
/// modeled for all of them.
#[test]
fn profile_v2_admits_scalar_slices_and_metadata_only_slice_len() {
    let admitted = Capture::new(
        b"pub fn selected<'a>(s: &'a [bool]) -> &'a [bool] { s }\n",
    );
    let out = admitted.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = admitted.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(admitted.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.slice Trusted.MirAst.MirTy.bool"), "{lean}");

    for source in [
        "pub fn selected(s: &[bool]) -> usize { s.len() }\n",
        "pub fn selected(s: &[[u8; 2]]) -> usize { s.len() }\n",
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{source}: {}\n{}", stdout(&out), stderr(&out));
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("CoreCallOp.sliceLen"), "{lean}");
    }
}

#[test]
fn profile_v2_promotes_box_shared_deref_and_refuses_genuine_box_raw_ptr_mix() {
    let shared_src = br#"
        use core::ops::Deref;

        pub fn slice_and_box_len(s: &[u8], b: &Box<[u8]>) -> (usize, usize, usize) {
            let bs: &[u8] = &**b;
            let bd: &[u8] = b.deref();
            (s.len(), bs.len(), bd.len())
        }

        pub fn ref_and_box_u64(r: &u64, b: &Box<u64>) -> u64 {
            *r + **b
        }
    "#;
    let ok_fixture = Capture::new(shared_src);
    let ok_out = ok_fixture
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "shared Box deref alongside &T should succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let ok_lean = std::fs::read_to_string(ok_fixture.output.join("Captured.lean")).unwrap();
    assert!(ok_lean.contains("CastKind.boxAsRef"), "{ok_lean}");
    assert!(!ok_lean.contains("CastKind.boxAsRawPtr"), "{ok_lean}");
    assert!(!ok_lean.contains("MirTy.rawPtr"), "{ok_lean}");

    for (name, bad_src) in [
        (
            "ref-and-box-raw-cast",
            "pub fn selected(s: &[u8], b: &Box<u64>) -> (usize, *const u64) {\n\
                 (s.len(), &**b as *const u64)\n\
             }\n",
        ),
        (
            "ref-and-box-slice-raw-addr",
            "pub fn selected(s: &[u8], b: &Box<[u8]>) -> (usize, *const [u8]) {\n\
                 (s.len(), &raw const **b)\n\
             }\n",
        ),
        // A `Box` counts as a reference, so a raw pointer derived from it mixes
        // even without any `&T` local.
        (
            "box-raw-addr",
            "pub unsafe fn selected(b: Box<u64>) -> (u64, Box<u64>) {\n\
                 let p: *const u64 = &raw const (*b);\n\
                 (unsafe { *p }, b)\n\
             }\n",
        ),
        // Undefined behavior under Stacked and Tree Borrows: the write uses a
        // pointer derived from `b` after `b` was moved, through a `*const` to
        // `*mut` cast.
        (
            "box-write-after-move",
            "pub fn selected() -> Box<u8> {\n\
                 let b = Box::new(1u8);\n\
                 let p = &raw const *b as *mut u8;\n\
                 let c = b;\n\
                 unsafe { *p = 2; }\n\
                 c\n\
             }\n",
        ),
    ] {
        let bad_fixture = Capture::new(bad_src.as_bytes());
        let bad_out = bad_fixture
            .selected_command()
            .arg("--panic=abort")
            .output()
            .unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("body mixes reference and raw-pointer locals"),
            "{name}: {failure}"
        );
        bad_fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_local_owned_box_lang_item_under_stdlib_crate() {
    // Under `--stdlib-crate=core` a crate may define its own
    // `#[lang = "owned_box"]` item. Only the sysroot `alloc::boxed::Box` is a
    // modeled `Box`, so this look-alike is an unsupported type.
    let source = b"\
        #![feature(no_core, lang_items, rustc_attrs)]\n\
        #![no_core]\n\
        #![rustc_coherence_is_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u64 {}\n\
        #[lang = \"legacy_receiver\"] pub trait LegacyReceiver: PointeeSized {}\n\
        impl<T: PointeeSized> LegacyReceiver for &T {}\n\
        pub struct NonNull<T: ?Sized>(*const T);\n\
        pub struct Unique<T: ?Sized>(NonNull<T>);\n\
        #[lang = \"owned_box\"] pub struct FakeBox<T: ?Sized>(Unique<T>);\n\
        pub fn selected(_b: &FakeBox<u64>) -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected", "--panic=abort"])
        .output()
        .unwrap();
    assert_refused(
        "local owned_box lang item",
        &fixture,
        &output,
        "generic language-item struct types are unsupported",
    );
}

#[test]
fn profile_v2_refuses_local_alloc_vec_look_alike_in_crate_named_alloc() {
    // The local crate is named `alloc` and defines its own `alloc::vec::Vec`.
    // Modeled library items must come from the real `alloc` crate, so this
    // look-alike is an unsupported type rather than a modeled `Vec`.
    let fixture = Capture::new(
        b"pub mod alloc {\n\
              pub mod vec {\n\
                  pub struct Vec<T>(pub T);\n\
                  impl<T> Vec<T> {\n\
                      pub fn new() -> Self where T: Default { Vec(T::default()) }\n\
                  }\n\
              }\n\
          }\n\
          pub fn selected() -> alloc::vec::Vec<u8> { alloc::vec::Vec::new() }\n",
    );
    let out = fixture
        .command_with("alloc", true)
        .args(["--select=selected", "--panic=abort"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("external crate shadowing"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

fn body_terminator_kinds(manifest: &Value, identity: &str) -> Vec<String> {
    let body = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|body| body["identity"] == identity)
        .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"));
    body["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .map(|block| block["terminator"]["kind"].as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn profile_v2_captures_structs_index_projections_and_intra_crate_calls() {
    let src = b"\
        #[derive(Clone, Copy, PartialEq)]\n\
        pub struct Pair { pub a: u8, pub b: u32 }\n\
        pub struct Unit;\n\
        pub struct Nested { pub pair: Pair, pub tag: u16, pub bytes: [u8; 3] }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, other: &Self) -> bool { self.0 == other.0 }\n\
            fn ne(&self, other: &Self) -> bool { self.0 != other.0 }\n\
        }\n\
        pub const ORIGIN: Pair = Pair { a: 1, b: 2 };\n\
        fn helper(x: u32) -> u32 { x ^ 1 }\n\
        pub fn make_pair(a: u8, b: u32) -> Pair { Pair { a, b: helper(b) } }\n\
        pub fn nest(pair: Pair) -> Nested { Nested { pair, tag: 7, bytes: [1, 2, 3] } }\n\
        pub fn get_b(p: Pair) -> u32 { p.b }\n\
        pub fn origin_b() -> u32 { ORIGIN.b }\n\
        pub const UNIT: Unit = Unit;\n\
        pub fn unit() -> Unit { Unit }\n\
        pub fn unit_const() -> Unit { UNIT }\n\
        pub fn index(arr: [u8; 4], i: usize) -> u8 { arr[i] }\n\
        pub fn index_pairs(arr: &[Pair; 2], i: usize) -> u8 { arr[i].a }\n\
        pub fn index_slice(s: &[u8], i: usize) -> u8 { s[i] }\n\
        pub fn differ(x: &Pair, y: &Pair) -> bool { *x != *y }\n\
        pub fn overridden(x: &Overrides, y: &Overrides) -> bool { *x != *y }\n\
        pub fn array_ne(a: &[u8; 4], b: &[u8; 4]) -> bool { *a != *b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "struct/index/call crate capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.MirTy.struct_ (Trusted.MirAst.StructLayout.mk ",
        "Trusted.MirAst.Rvalue.aggregateStruct",
        "Trusted.MirAst.ProjectionElem.index",
        "Trusted.MirAst.TerminatorKind.call\n",
        "Trusted.MirAst.TerminatorKind.callNe\n",
        "Trusted.MirAst.CoreCallOp.partialEqNe",
        "Trusted.MirAst.ConstLit.rodataBytes",
        "Trusted.MirAst.ConstLit.zeroSized",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }
    assert!(body_terminator_kinds(&manifest, "rust-path-v1::make_pair").contains(&"call".into()));
    assert!(body_terminator_kinds(&manifest, "rust-path-v1::differ").contains(&"call_ne".into()));
    let overridden = body_terminator_kinds(&manifest, "rust-path-v1::overridden");
    assert!(overridden.contains(&"call".into()), "{overridden:?}");
    assert!(!overridden.contains(&"call_ne".into()), "{overridden:?}");
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::array_ne").contains(&"core_call".into())
    );
    // Every call names the captured body it executes.
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let helper_index =
        bodies.iter().position(|body| body["identity"] == "rust-path-v1::helper").unwrap();
    let make_pair =
        bodies.iter().find(|body| body["identity"] == "rust-path-v1::make_pair").unwrap();
    assert!(
        make_pair["blocks"].as_array().unwrap().iter().any(|block| {
            block["terminator"]["kind"] == "call" && block["terminator"]["callee"] == helper_index
        }),
        "{make_pair}"
    );
}

/// Sharding (more than `shard_min_bodies = 20` bodies) reorders
/// `program.bodies`, and `CallNe::eq_callee` must follow its `eq` body. Here 18
/// `fake_caller_*` helpers push the crate to 21 bodies, and the reorder moves
/// `<Tag as AaaFake>::fake_eq`, which has the same signature as `Tag::eq` but
/// returns `false`, into the slot `Tag::eq` had before. A stale `eq_callee`
/// therefore still type-checks and would make `Tag::A != Tag::A` evaluate to
/// `true`.
#[test]
fn profile_v2_sharded_capture_keeps_call_ne_bound_to_partial_eq_eq() {
    let mut src = String::from(
        "pub enum Tag { A, B }\n\
         impl PartialEq for Tag {\n\
         \x20   fn eq(&self, other: &Self) -> bool {\n\
         \x20       match (self, other) { (Tag::A, Tag::A) | (Tag::B, Tag::B) => true, _ => false }\n\
         \x20   }\n\
         }\n\
         pub trait AaaFake { fn fake_eq(&self, other: &Self) -> bool; }\n\
         impl AaaFake for Tag { fn fake_eq(&self, _: &Self) -> bool { false } }\n\
         pub fn tag_ne(x: Tag, y: Tag) -> bool { x != y }\n",
    );
    for i in 0..18 {
        let _ = writeln!(
            src,
            "pub fn fake_caller_{i:02}(x: &Tag, y: &Tag) -> bool {{ \
             <Tag as AaaFake>::fake_eq(x, y) }}"
        );
    }
    let cap = Capture::new(src.as_bytes());
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "sharded witness capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let shards: Value = serde_json::from_slice(
        &std::fs::read(cap.output.join("capture_shards.json")).expect("sharded capture"),
    )
    .unwrap();
    assert_eq!(shards["total_bodies"], 21, "{shards}");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 21, "{manifest}");
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|b| b["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let eq_index = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    let fake_eq_index = index_of("rust-path-v1::<Tag as AaaFake>::fake_eq");
    let call_targets = |identity: &str, kind: &str, field: &str| -> Vec<u64> {
        bodies[index_of(identity)]["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|block| block["terminator"]["kind"] == kind)
            .map(|block| block["terminator"][field].as_u64().unwrap())
            .collect()
    };
    assert_eq!(
        call_targets("rust-path-v1::tag_ne", "call_ne", "eq_callee"),
        [eq_index as u64],
        "{manifest}"
    );
    for i in 0..18 {
        assert_eq!(
            call_targets(&format!("rust-path-v1::fake_caller_{i:02}"), "call", "callee"),
            [fake_eq_index as u64],
            "{manifest}"
        );
    }
}

/// `a == b` and `a != b` on `&A` call `core`'s forwarding
/// `impl PartialEq<&B> for &A`, whose body is `PartialEq::eq(*self, *other)`
/// (likewise `ne`). For a crate-local `A`, capture keeps that call, with its
/// `move` arguments, as a `call_via` (`ref_partial_eq`) naming the method the
/// forwarding body calls: `eq` or an overriding `ne`, or `eq` negated for the
/// provided `ne`. The provided `ne` is also admitted directly on payload enums
/// and self-recursive types, and a derived `eq` is called like a hand-written
/// one.
#[test]
fn profile_v2_captures_reference_partial_eq_forwarded_to_local_impls() {
    let src = b"\
        pub enum Tree { Leaf(u64), Node(u64, Box<Tree>) }\n\
        impl PartialEq for Tree {\n\
            fn eq(&self, other: &Self) -> bool {\n\
                match (self, other) {\n\
                    (Tree::Leaf(a), Tree::Leaf(b)) => *a == *b,\n\
                    (Tree::Node(a, x), Tree::Node(b, y)) => *a == *b && (**x).eq(&**y),\n\
                    _ => false,\n\
                }\n\
            }\n\
        }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, other: &Self) -> bool { self.0 == other.0 }\n\
            fn ne(&self, other: &Self) -> bool { self.0 != other.0 }\n\
        }\n\
        pub fn same(a: &Tree, b: &Tree) -> bool { a == b }\n\
        pub fn differ(a: &Tree, b: &Tree) -> bool { a != b }\n\
        pub fn differ_by_value(a: &Tree, b: &Tree) -> bool { *a != *b }\n\
        pub fn overridden(a: &Overrides, b: &Overrides) -> bool { a != b }\n\
        #[repr(u8)]\n\
        #[derive(Copy, Clone, PartialEq)]\n\
        pub enum Tag { A = 0, B = 1 }\n\
        pub fn same_tag(a: &Tag, b: &Tag) -> bool { a == b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "reference PartialEq capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let tree_eq = index_of("rust-path-v1::<Tree as core::cmp::PartialEq>::eq");
    let overrides_ne = index_of("rust-path-v1::<Overrides as core::cmp::PartialEq>::ne");
    let tag_eq = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    // Each caller's single call moves `_3` and `_4`, the `&&A` borrows of its
    // two arguments, as rustc's call does.
    let moved = |local: u64| serde_json::json!({ "kind": "move", "local": local });
    for (caller, negate, callee) in [
        ("rust-path-v1::same", false, tree_eq),
        ("rust-path-v1::differ", true, tree_eq),
        ("rust-path-v1::overridden", false, overrides_ne),
        ("rust-path-v1::same_tag", false, tag_eq),
    ] {
        let body = &bodies[index_of(caller)];
        let calls: Vec<&Value> = body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| &block["terminator"])
            .filter(|t| t["kind"].as_str().is_some_and(|k| k.starts_with("call")))
            .collect();
        assert_eq!(calls.len(), 1, "{caller}: {body}");
        assert_eq!(calls[0]["kind"], "call_via", "{caller}: {body}");
        assert_eq!(
            calls[0]["via"],
            serde_json::json!({ "kind": "ref_partial_eq", "negate": negate }),
            "{caller}: {body}"
        );
        assert_eq!(calls[0]["callee"], callee, "{caller}: {body}");
        assert_eq!(calls[0]["args"], serde_json::json!([moved(3), moved(4)]), "{caller}: {body}");
    }
    // `*a != *b` calls the provided `ne` on the self-recursive `Tree` itself.
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::differ_by_value")
            .contains(&"call_ne".into())
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "(Trusted.MirAst.TerminatorKind.callVia\n",
        "(Trusted.MirAst.CallVia.refPartialEq false)",
        "(Trusted.MirAst.CallVia.refPartialEq true)",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }

    // A comparison against a different crate-local type, and a forwarded
    // `#[track_caller]` method, stay refused.
    let refused: &[(&str, &[u8], &str)] = &[
        (
            "cross_type",
            b"pub struct A(pub u8);\n\
              pub struct B(pub u8);\n\
              impl PartialEq<B> for A { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }\n\
              pub fn selected(a: &A, b: &B) -> bool { a == b }\n",
            "PartialEq::eq on &A against &B is unsupported",
        ),
        (
            "track_caller",
            b"pub struct A(pub u8);\n\
              impl PartialEq for A {\n\
                  #[track_caller]\n\
                  fn eq(&self, o: &Self) -> bool { self.0 == o.0 }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { a == b }\n",
            "forwarded call is #[track_caller]",
        ),
    ];
    for (name, source, expected) in refused {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `a < b`, `a <= b`, `a > b`, and `a >= b` on a crate-local `A` whose
/// `PartialOrd` impl provides only `partial_cmp` call `PartialOrd`'s provided
/// `lt`, `le`, `gt`, and `ge`, whose bodies are
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)`. Capture keeps each
/// call, with its `move` arguments, as a `call_via` (`partial_ord`) naming
/// `A::partial_cmp`. A method that the impl overrides stays an ordinary call.
#[test]
fn profile_v2_captures_provided_partial_ord_comparisons() {
    let src = b"\
        use core::cmp::Ordering;\n\
        pub struct K { pub a: u64, pub b: u8 }\n\
        impl PartialEq for K {\n\
            fn eq(&self, o: &K) -> bool { self.a == o.a && self.b == o.b }\n\
        }\n\
        impl PartialOrd for K {\n\
            fn partial_cmp(&self, o: &K) -> Option<Ordering> {\n\
                if self.b != o.b { None }\n\
                else if self.a < o.a { Some(Ordering::Less) }\n\
                else if self.a == o.a { Some(Ordering::Equal) }\n\
                else { Some(Ordering::Greater) }\n\
            }\n\
        }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, o: &Self) -> bool { self.0 == o.0 }\n\
        }\n\
        impl PartialOrd for Overrides {\n\
            fn partial_cmp(&self, o: &Self) -> Option<Ordering> {\n\
                if self.0 < o.0 { Some(Ordering::Less) } else { Some(Ordering::Greater) }\n\
            }\n\
            fn ge(&self, o: &Self) -> bool { self.0 >= o.0 }\n\
        }\n\
        pub struct Pair { pub x: K, pub y: K }\n\
        pub fn lt(a: &K, b: &K) -> bool { *a < *b }\n\
        pub fn le(a: &K, b: &K) -> bool { *a <= *b }\n\
        pub fn gt(a: &K, b: &K) -> bool { *a > *b }\n\
        pub fn ge(a: &K, b: &K) -> bool { *a >= *b }\n\
        pub fn fields_ge(p: &Pair) -> bool { p.x >= p.y }\n\
        pub fn overridden(a: &Overrides, b: &Overrides) -> bool { *a >= *b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "provided PartialOrd capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let k_cmp = index_of("rust-path-v1::<K as core::cmp::PartialOrd>::partial_cmp");
    let overrides_ge = index_of("rust-path-v1::<Overrides as core::cmp::PartialOrd>::ge");
    let calls = |caller: &str| -> Vec<Value> {
        let body = &bodies[index_of(caller)];
        body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| block["terminator"].clone())
            .filter(|t| t["kind"].as_str().is_some_and(|k| k.starts_with("call")))
            .collect()
    };
    for (caller, greater, or_equal) in [
        ("rust-path-v1::lt", false, false),
        ("rust-path-v1::le", false, true),
        ("rust-path-v1::gt", true, false),
        ("rust-path-v1::ge", true, true),
        ("rust-path-v1::fields_ge", true, true),
    ] {
        let calls = calls(caller);
        assert_eq!(calls.len(), 1, "{caller}: {calls:?}");
        assert_eq!(calls[0]["kind"], "call_via", "{caller}: {calls:?}");
        assert_eq!(
            calls[0]["via"],
            serde_json::json!({ "kind": "partial_ord", "greater": greater, "or_equal": or_equal }),
            "{caller}: {calls:?}"
        );
        assert_eq!(calls[0]["callee"], k_cmp, "{caller}: {calls:?}");
    }
    // An overriding `ge` runs as itself.
    let calls = calls("rust-path-v1::overridden");
    assert_eq!(calls.len(), 1, "{calls:?}");
    assert_eq!(calls[0]["kind"], "call", "{calls:?}");
    assert_eq!(calls[0]["callee"], overrides_ge, "{calls:?}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "(Trusted.MirAst.CallVia.partialOrd false false)",
        "(Trusted.MirAst.CallVia.partialOrd false true)",
        "(Trusted.MirAst.CallVia.partialOrd true false)",
        "(Trusted.MirAst.CallVia.partialOrd true true)",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }

    // Comparing references goes through `core`'s forwarding
    // `impl PartialOrd<&B> for &A`, which is not modeled; a comparison
    // against another type and a `#[track_caller]` `partial_cmp` are refused.
    let refused: &[(&str, &[u8], &str)] = &[
        (
            "forwarded_refs",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              impl PartialEq for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd for A {\n\
                  fn partial_cmp(&self, o: &A) -> Option<Ordering> { self.0.partial_cmp(&o.0) }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { a >= b }\n",
            "PartialOrd<&B> for &A>::ge",
        ),
        (
            "cross_type",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              pub struct B(pub u8);\n\
              impl PartialEq<B> for A { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd<B> for A {\n\
                  fn partial_cmp(&self, o: &B) -> Option<Ordering> { None }\n\
              }\n\
              pub fn selected(a: &A, b: &B) -> bool { *a >= *b }\n",
            "PartialOrd between",
        ),
        (
            "track_caller",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              impl PartialEq for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd for A {\n\
                  #[track_caller]\n\
                  fn partial_cmp(&self, o: &A) -> Option<Ordering> { None }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { *a >= *b }\n",
            "partial_cmp is #[track_caller]",
        ),
    ];
    for (name, source, expected) in refused {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// A crate with more than 20 bodies is sharded, which renumbers its bodies
/// callee-first. The `callVia` of `x == y` on `&Tag` must still name
/// `<Tag as PartialEq>::eq` afterwards, not whatever body takes its old slot
/// (here one of the `fake_eq` callers, which return `false`), and `eq` must
/// come first even for a caller whose identity sorts before it.
#[test]
fn profile_v2_sharding_keeps_call_via_bound_to_its_callee() {
    let mut src = String::from(
        "pub enum Tag { A, B }\n\
         impl PartialEq for Tag {\n\
             fn eq(&self, other: &Self) -> bool {\n\
                 match (self, other) { (Tag::A, Tag::A) | (Tag::B, Tag::B) => true, _ => false }\n\
             }\n\
         }\n\
         pub trait AaaFake { fn fake_eq(&self, other: &Self) -> bool; }\n\
         impl AaaFake for Tag { fn fake_eq(&self, _: &Self) -> bool { false } }\n\
         pub fn tag_eq(x: &Tag, y: &Tag) -> bool { x == y }\n\
         pub struct Aaa;\n\
         pub trait AaaCaller { fn call(x: &Tag, y: &Tag) -> bool; }\n\
         impl AaaCaller for Aaa { fn call(x: &Tag, y: &Tag) -> bool { x == y } }\n",
    );
    for i in 0..24 {
        src.push_str(&format!(
            "pub fn fake_caller_{i:02}(x: &Tag, y: &Tag) -> bool {{ <Tag as AaaFake>::fake_eq(x, y) }}\n"
        ));
    }
    let cap = Capture::new(src.as_bytes());
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "capture should succeed:\n{}\n{}", stdout(&out), stderr(&out));
    assert!(cap.output.join("Captured").is_dir(), "expected a sharded capture");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(bodies.len() > 20, "{}", bodies.len());
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity}"))
    };
    let eq = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    for identity in ["rust-path-v1::tag_eq", "rust-path-v1::<Aaa as AaaCaller>::call"] {
        let caller_index = index_of(identity);
        assert!(eq < caller_index, "{identity}: {eq} >= {caller_index}");
        let caller = &bodies[caller_index];
        let call = caller["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| &block["terminator"])
            .find(|t| t["kind"] == "call_via")
            .unwrap_or_else(|| panic!("no call_via in {caller}"));
        assert_eq!(call["callee"], eq, "{caller}");
    }
}

/// `<Box<T> as Clone>::clone` for a crate-local `T` that is not
/// `TrivialClone` allocates a box, runs `T::clone`, and writes the result into
/// the box. Capture keeps the call, with its argument, as a `call_via`
/// (`box_clone`) naming `T::clone`. A `TrivialClone` `T` stays the bitwise
/// `BoxClone`, and a `#[track_caller]` `clone` is refused.
#[test]
fn profile_v2_captures_box_clone_of_local_types_as_a_clone_call() {
    let src = b"\
        pub enum E { A, B }\n\
        impl Clone for E { fn clone(&self) -> E { E::B } }\n\
        pub struct Desc { pub fields: Vec<u32> }\n\
        impl Clone for Desc {\n\
            fn clone(&self) -> Self {\n\
                let mut fields = Vec::new();\n\
                let mut i = 0;\n\
                while i < self.fields.len() { fields.push(self.fields[i]); i += 1; }\n\
                Self { fields }\n\
            }\n\
        }\n\
        #[derive(Clone, Copy)]\n\
        pub struct P(pub u32);\n\
        pub fn dup_e(b: &Box<E>) -> Box<E> { b.clone() }\n\
        pub fn dup_desc(b: &Box<Desc>) -> Box<Desc> { b.clone() }\n\
        pub fn dup_p(b: &Box<P>) -> Box<P> { b.clone() }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(
        out.status.success(),
        "Box::clone capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    for (caller, clone) in [
        ("rust-path-v1::dup_e", "rust-path-v1::<E as core::clone::Clone>::clone"),
        ("rust-path-v1::dup_desc", "rust-path-v1::<Desc as core::clone::Clone>::clone"),
    ] {
        let body = &bodies[index_of(caller)];
        // The return type is `Box<T>`; the call names `T`.
        let pointee = &body["local_tys"][0]["pointee"];
        let blocks = body["blocks"].as_array().unwrap();
        assert_eq!(blocks.len(), 2, "{caller}: {body}");
        let call = &blocks[0]["terminator"];
        assert_eq!(call["kind"], "call_via", "{caller}: {body}");
        assert_eq!(call["via"]["kind"], "box_clone", "{caller}: {body}");
        assert_eq!(&call["via"]["pointee"], pointee, "{caller}: {body}");
        assert_eq!(call["callee"], index_of(clone), "{caller}: {body}");
        assert_eq!(call["args"].as_array().unwrap().len(), 1, "{caller}: {body}");
        assert_eq!(call["dst"], 0, "{caller}: {body}");
    }
    let dup_p = &bodies[index_of("rust-path-v1::dup_p")];
    assert_eq!(dup_p["blocks"][0]["terminator"]["op"]["kind"], "box_clone", "{dup_p}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.CallVia.boxClone "), "{lean}");

    let refused = Capture::new(
        b"pub struct W(pub u32);\n\
          impl Clone for W { #[track_caller] fn clone(&self) -> W { W(self.0) } }\n\
          pub fn selected(b: &Box<W>) -> Box<W> { b.clone() }\n",
    );
    let output = refused.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert!(failure.to_string().contains("`W::clone` is #[track_caller]"), "{failure}");
    refused.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_captures_no_drop_glue_drop_terminators_in_instantiations() {
    let src = b"extern crate alloc;\n\
                pub fn consume<T>(_x: T) {}\n";
    // Under `panic=abort`, `!needs_drop::<u8>()` elides the generic body's
    // `Drop` terminator directly to `Goto`, keeping `consume::<u8>` free of
    // `TerminatorKind.drop` (and in Profile v1).
    let cap = Capture::new(src);
    let out = cap
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"consume","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "no-drop-glue Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.goto"), "{lean}");
    assert!(!lean.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean}");

    // A type with real drop glue (`Vec<u8>`) still lowers to
    // `TerminatorKind.drop` and preserves `UnwindAction.unreachable` under
    // `panic=abort`.
    let cap_vec = Capture::new(src);
    let out_vec = cap_vec
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"consume","args":["alloc::vec::Vec<u8, alloc::alloc::Global>"]}"#)
        .output()
        .unwrap();
    assert!(
        out_vec.status.success(),
        "Vec<u8> Drop capture should succeed:\n{}\n{}",
        stdout(&out_vec),
        stderr(&out_vec)
    );
    let lean_vec = std::fs::read_to_string(cap_vec.output.join("Captured.lean")).unwrap();
    assert!(lean_vec.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean_vec}");
    assert!(
        lean_vec.contains("1 Trusted.MirAst.UnwindAction.unreachable)"),
        "{lean_vec}"
    );
    assert!(!lean_vec.contains("Trusted.MirAst.UnwindAction.continue_"), "{lean_vec}");

    // A body that drops a value with a custom `Drop` impl is refused.
    let bad = Capture::new(
        b"pub struct Guard(pub u8);\n\
          impl Drop for Guard { fn drop(&mut self) {} }\n\
          pub fn selected(g: Guard) -> u8 { g.0 }\n",
    );
    let out = bad.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("structs with a Drop impl"), "{failure}");
    bad.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_refuses_unsupported_structs_and_calls() {
    for (name, source, expected) in [
        (
            "drop-struct",
            "pub struct G(pub u8);\nimpl Drop for G { fn drop(&mut self) {} }\n\
             pub fn selected(g: &G) -> u8 { g.0 }\n",
            "structs with a Drop impl are unsupported",
        ),
        (
            "generic-struct",
            "pub struct W<T: Copy>(pub T);\npub fn selected(w: W<u8>) -> u8 { w.0 }\n",
            "bounded by more than sizedness",
        ),
        (
            "nested-ref-struct",
            "pub struct R<'a>(pub &'a &'a u8);\npub fn selected(r: R<'_>) -> u8 { **r.0 }\n",
            "unsupported type: R",
        ),
        (
            "packed-struct",
            "#[repr(packed)] pub struct P { pub a: u8, pub b: u32 }\n\
             pub fn selected(p: P) -> u8 { p.a }\n",
            "packed",
        ),
        (
            "unsafecell-struct",
            "pub struct C(pub core::cell::UnsafeCell<u8>);\npub fn selected(c: C) -> u8 { 0 }\n",
            "interior-mutable",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(expected),
            "{name}: expected unsupported[0].reason containing {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_recursive_structs_without_overflow() {
    // Structs that reach themselves through a pointer, or through a handle in
    // a shape other than a direct `Box<Self>`/`Vec<Self>` field, must fail
    // closed under both `--select` and `--scope=crate` instead of recursing
    // without bound.
    let sources: [(&str, &[u8]); 4] = [
        (
            "self-raw-pointer",
            b"pub struct Node { pub next: *const Node, pub v: u8 }\n\
              pub fn selected(n: &Node) -> u8 { n.v }\n",
        ),
        (
            "self-static-ref",
            b"pub struct Node { pub next: &'static Node, pub v: u8 }\n\
              pub fn selected(n: &Node) -> u8 { n.v }\n",
        ),
        (
            "self-pointer-in-tuple",
            b"pub struct Node { pub link: (*const Node, u8) }\n\
              pub fn selected(n: &Node) -> u8 { n.link.1 }\n",
        ),
        (
            "mutual-raw-pointer",
            b"pub struct A { pub b: *const B, pub v: u8 }\n\
              pub struct B { pub a: *const A }\n\
              pub fn selected(a: &A) -> u8 { a.v }\n",
        ),
    ];
    for (name, source) in sources {
        let selected = Capture::new(source);
        let output = selected.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("outside the Profile v2 data fragment")
                || failure.to_string().contains("outside the Profile v2 owned data fragment")
                || failure.to_string().contains("recursive struct"),
            "{name}: {failure}"
        );
        selected.assert_no_capture_artifacts();

        let crate_scope = Capture::new(source);
        let output = crate_scope.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name} (crate): {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name} (crate): {failure}");
        crate_scope.assert_no_capture_artifacts();
    }

    // Recursion through an owning handle other than a direct `Box<Self>` or
    // `Vec<Self>` field (`Trusted.MirSemantics.recTyWfV2`), and mutual
    // recursion, must hit the re-entry checks instead.
    let heap_sources: [(&str, &[u8], &str); 3] = [
        (
            "self-boxed-slice",
            b"pub struct Tree { pub children: Box<[Tree]>, pub v: u8 }\n\
              pub fn selected(t: &Tree) -> u8 { t.v }\n",
            "recursive struct types are unsupported except through a direct",
        ),
        (
            "self-vec-option",
            b"pub struct Tree { pub children: Vec<Option<Tree>>, pub v: u8 }\n\
              pub fn selected(t: &Tree) -> u8 { t.v }\n",
            "recursive struct types are unsupported except through a direct",
        ),
        (
            "mutual-option-box",
            b"pub struct A { pub b: Option<Box<B>>, pub v: u8 }\n\
              pub struct B { pub a: Option<Box<A>>, pub v: u8 }\n\
              pub fn selected(a: &A) -> u8 { a.v }\n",
            "mutually recursive struct types are unsupported",
        ),
    ];
    for (name, source, needle) in heap_sources {
        let selected = Capture::new(source);
        let output = selected.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        selected.assert_no_capture_artifacts();

        let crate_scope = Capture::new(source);
        let output = crate_scope.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name} (crate): {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name} (crate): {failure}");
        crate_scope.assert_no_capture_artifacts();
    }
}

/// Collect every `rec_adt` type object (`Trusted.MirAst.MirTy.recAdt`) in a
/// capture manifest, keyed by binder id.
fn collect_rec_adts(v: &Value, out: &mut Vec<(u64, Value)>) {
    match v {
        Value::Object(map) => {
            if map.get("kind").and_then(Value::as_str) == Some("rec_adt") {
                out.push((map["id"].as_u64().expect("rec_adt id"), v.clone()));
            }
            for child in map.values() {
                collect_rec_adts(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_rec_adts(child, out);
            }
        }
        _ => {}
    }
}

/// Collect every struct object (`"kind": "struct"`) in a manifest value.
fn collect_structs(v: &Value, out: &mut Vec<Value>) {
    match v {
        Value::Object(map) => {
            if map.get("kind").and_then(Value::as_str) == Some("struct") {
                out.push(v.clone());
            }
            for child in map.values() {
                collect_structs(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_structs(child, out);
            }
        }
        _ => {}
    }
}

/// A tuple that owns a heap buffer has no `.tuple` memory layout, so capture
/// lowers it to a struct with `rustc`'s field offsets, keeping its fields in
/// source order (`.1` stays the second element even where `rustc` places it
/// first), and keys it by that layout, so every occurrence is the same term.
/// A reference inside such a tuple, or a recursive occurrence, fails closed.
#[test]
fn profile_v2_lowers_heap_owning_tuples_to_layout_structs() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        pub struct Bounds {
            pub entries: Vec<(Node, u64)>,
        }

        pub fn count(b: &Bounds) -> usize {
            b.entries.len()
        }

        pub fn count_again(b: &Bounds) -> usize {
            b.entries.len()
        }

        pub fn second_len(t: &(u8, Vec<u8>, u16)) -> usize {
            t.1.len()
        }

        pub fn make_triple(a: u8, v: Vec<u8>, b: u16) -> (u8, Vec<u8>, u16) {
            (a, v, b)
        }

        pub fn make_ref_pair(a: &u8, b: u16) -> (&u8, u16) {
            (a, b)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    let offsets = |s: &Value| s["layout"]["field_offsets"].clone();
    // `(Node, u64)`: rustc's 24-byte layout, `Node` at 0 and the `u64` at 16.
    let pair: Vec<&Value> = structs
        .iter()
        .filter(|s| s["fields"].as_array().is_some_and(|f| f.len() == 2 && f[0]["kind"] == "rec_adt"))
        .collect();
    assert!(!pair.is_empty(), "{manifest}");
    for s in &pair {
        assert_eq!(*s, pair[0], "tuple struct is not canonical");
        assert_eq!(s["layout"]["size"], 24, "{s}");
        assert_eq!(offsets(s), serde_json::json!([0, 16]), "{s}");
    }
    // `(u8, Vec<u8>, u16)`: rustc puts the `Vec` first, but it stays field 1.
    let triple = structs
        .iter()
        .find(|s| s["fields"].as_array().is_some_and(|f| f.len() == 3))
        .unwrap_or_else(|| panic!("{manifest}"));
    assert_eq!(triple["fields"][1]["kind"], "vec", "{triple}");
    assert_eq!(offsets(triple), serde_json::json!([24, 0, 26]), "{triple}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("[24, 0, 26]"), "{lean}");
    // Building the triple builds that struct; a tuple holding a reference
    // stays built as a tuple.
    let triple_ty = ty_def_named(&lean, "[24, 0, 26]");
    assert!(
        lean.lines().any(|l| l.contains("Rvalue.aggregateStruct") && l.contains(&triple_ty)),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateTuple"), "{lean}");

    for (name, source, needle) in [
        (
            "ref-in-heap-tuple",
            &b"pub fn f(t: &(&u8, Vec<u8>)) -> usize { t.1.len() }\n"[..],
            "outside the Profile v2",
        ),
        (
            "recursive-in-tuple",
            &b"pub struct T { pub kids: Vec<(Box<T>, u8)> }\n\
               pub fn f(t: &T) -> usize { t.kids.len() }\n"[..],
            "recursive occurrence inside the tuple",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Every inhabited non-empty owned-data tuple (primitives, scalar `Option`s,
/// enums, structs) is lowered to a layout-verified synthetic struct so it can
/// appear behind references or as an `Option`/`Result` payload, as in
/// `Option<(usize, u8, VerifierLogEvent)>`. A tuple holding a reference stays
/// `.tuple`, and an `(int, bool)` checked-arithmetic pair stays
/// `.overflow_pair`.
#[test]
fn profile_v2_lowers_owned_data_tuples_to_layout_structs() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub enum Kind { A, B }

        pub struct P { pub x: u32 }

        pub struct Log {
            pub last: Option<(usize, u8, Kind)>,
            pub pair: (P, u16),
        }

        pub fn last_kind_is_some(l: &Log) -> bool {
            l.last.is_some()
        }

        pub fn prims(a: u8, b: u16) -> u16 {
            let t = (a, b);
            t.1
        }

        pub fn with_ref(a: &u8, b: u8) -> u8 {
            let t = (a, b);
            *t.0 + t.1
        }

        pub fn opt_pair(a: bool, b: Option<u64>) -> bool {
            let t = (a, b);
            t.0
        }

        pub fn overflow_pair(a: u32, b: u32) -> bool {
            a.overflowing_add(b).1
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    // `(usize, u8, Kind)` and `(P, u16)` are lowered.
    assert!(
        structs.iter().any(|s| s["fields"].as_array().is_some_and(|f| {
            f.len() == 3 && f[2]["kind"] == "enum"
        })),
        "{manifest}"
    );
    assert!(
        structs.iter().any(|s| s["fields"].as_array().is_some_and(|f| {
            f.len() == 2 && f[0]["kind"] == "struct"
        })),
        "{manifest}"
    );
    // `(u8, u16)` and `(bool, Option<u64>)` are owned-data tuples lowered to
    // layout structs; `(&u8, u8)` stays `.tuple` and `(u32, bool)` stays
    // `.overflow_pair`.
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    for name in ["prims", "opt_pair"] {
        let tys = body(name)["local_tys"].as_array().unwrap();
        assert!(tys.iter().any(|t| t["kind"] == "struct"), "{name}: {tys:?}");
        assert!(tys.iter().all(|t| t["kind"] != "tuple"), "{name}: {tys:?}");
    }
    for (name, kind) in [("with_ref", "tuple"), ("overflow_pair", "overflow_pair")] {
        let tys = body(name)["local_tys"].as_array().unwrap();
        assert!(tys.iter().any(|t| t["kind"] == kind), "{name}: {tys:?}");
        assert!(tys.iter().all(|t| t["kind"] != "struct"), "{name}: {tys:?}");
    }
}

/// A local that no statement, terminator, or debuginfo entry mentions is
/// unobservable, so capture keeps it with type `()` when the model cannot
/// express its type. `rustc` leaves such locals behind when it removes the
/// fake borrows of a match guard, but those are admitted two-level locals and
/// keep their types: the `&&T` borrow of `ws`'s scrutinee (`_2`), as in
/// Starnix eBPF's `Type::written_scalar`, and the `& &mut T` borrow of
/// `big_b`'s (`_4`), as in `Type::set_null`, so neither body erases a local;
/// a unit test of `dead_local_ty` in `ir.rs` covers erasure itself. A local
/// that is mentioned, even only by storage markers and debuginfo, keeps its
/// type and still fails closed.
#[test]
fn profile_v2_erases_only_dead_locals_of_unsupported_types() {
    let src = br#"
        pub enum T { A(u64), B { id: u64, v: Vec<u8> }, C }

        impl T {
            pub fn ws(&self) -> Option<u64> {
                match self {
                    T::A(d) if *d > 3 => Some(*d),
                    _ => None,
                }
            }

            pub fn big_b(&mut self, n: u64) -> u8 {
                match self {
                    T::B { .. } if n > 3 => 1,
                    _ => 0,
                }
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, erased) in [("ws", Vec::<usize>::new()), ("big_b", vec![])] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let units: Vec<usize> = body["local_tys"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .filter(|(_, t)| t["kind"] == "unit")
            .map(|(i, _)| i)
            .collect();
        assert_eq!(units, erased, "{name}: {body}");
    }

    let fixture = Capture::new(b"pub fn uninit() -> u8 { let _x: fn(); 0 }\n");
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(failure.to_string().contains("fn()"), "{failure}");
}

/// A match guard binds by reference, so a binding of a field reached through
/// `&self` is a two-level `&&T` local, as in Starnix eBPF's
/// `Type::written_scalar` (`&&ScalarValueData`) and `Type::constraint`
/// (`&&Box<Type>`). Such a local is admitted when the outer reference is
/// shared and the inner one is an admitted local, shared or mutable: a guard
/// on a `&mut self` match sees its bindings as `& &mut T`. A `&mut &T` and a
/// `&&T` or `& &mut T` signature stay refused, and so does any use of a
/// `&mut T` copied out of a `& &mut T` other than a shared reborrow or a read
/// of a field or of a primitive.
#[test]
fn profile_v2_admits_shared_two_level_reference_locals() {
    let src = br#"
        pub struct S { pub x: u64 }

        pub enum T { A(S), B(Box<u8>), C }

        impl T {
            pub fn a_x(&self) -> u64 {
                match self {
                    T::A(s) if s.x > 3 => s.x,
                    _ => 0,
                }
            }

            pub fn b_big(&self) -> bool {
                match self {
                    T::B(b) if **b > 3 => true,
                    _ => false,
                }
            }
        }

        pub struct P { pub x: S, pub y: u64 }

        impl P {
            pub fn reset_x(&mut self, n: u64) -> u64 {
                match self {
                    P { x, .. } if x.x > n => {
                        x.x = 0;
                        1
                    }
                    _ => 0,
                }
            }

            pub fn y_big(&mut self, n: u64) -> bool {
                match self {
                    P { y, .. } if *y > n => true,
                    _ => false,
                }
            }
        }

        impl T {
            pub fn reset_a(&mut self) -> u64 {
                match self {
                    T::A(s) if s.x > 3 => {
                        s.x = 0;
                        1
                    }
                    _ => 0,
                }
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, inner_mut, inner) in [
        ("a_x", "shared", "struct"),
        ("b_big", "shared", "box"),
        ("reset_x", "mut", "struct"),
        ("y_big", "mut", "int"),
        ("reset_a", "mut", "struct"),
    ] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let tys = body["local_tys"].as_array().unwrap();
        assert!(
            tys.iter().any(|t| t["kind"] == "ref"
                && t["mutability"] == "shared"
                && t["pointee"]["kind"] == "ref"
                && t["pointee"]["mutability"] == inner_mut
                && t["pointee"]["pointee"]["kind"] == inner),
            "{name}: {tys:?}"
        );
    }

    for (name, source, needle) in [
        (
            "mut-outer",
            &b"pub fn f(a: &u8) -> u8 { let mut r: &u8 = a; let m: &mut &u8 = &mut r; **m }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "signature",
            &b"pub struct S { pub x: u64 }\n\
               pub fn f(a: &&S) -> u64 { a.x }\n"[..],
            "nested `&&T` reference",
        ),
        (
            "mut-inner-signature",
            &b"pub struct S { pub x: u64 }\n\
               pub fn f(a: &&mut S) -> u64 { a.x }\n"[..],
            "nested `&&T` reference",
        ),
        (
            "copied-mut-ref-place-mention",
            &b"pub fn f(m: &mut u8) -> u8 { let x = &m; let _ = **x; 0 }\n"[..],
            "copied out of a `& &mut T` may only be reborrowed",
        ),
        (
            "copied-mut-ref-whole-struct-read",
            &b"#[derive(Clone, Copy)]\n\
               pub struct S { pub a: u64, pub b: u64 }\n\
               pub fn f(m: &mut S) -> u64 { let x = &m; let v: S = **x; v.a }\n"[..],
            "copied out of a `& &mut T` may only be reborrowed",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// A payload enum whose fields are shared references or heap-free owned
/// data, such as Starnix eBPF's `Result<&Type, VerifierErrorKind>` returned by
/// `Type::inner`, is a local, argument, and return type: it is built, matched,
/// and its reference copied out. It is not owned data, so it may not be a
/// heap element, a pointee, or an `Option` payload, and a mutable reference
/// or a heap handle beside a reference keeps the enum out.
#[test]
fn profile_v2_admits_payload_enums_with_shared_reference_fields() {
    let src = br#"
        pub struct Big { pub x: u64 }

        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        pub fn inner(b: &Big, ok: bool) -> Result<&Big, E> {
            if ok { Ok(b) } else { Err(E::B(1)) }
        }

        pub fn user(b: &Big, ok: bool) -> u64 {
            match inner(b, ok) {
                Ok(r) => r.x,
                Err(_) => 0,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["inner", "user"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let tys = body["local_tys"].as_array().unwrap();
        assert!(
            tys.iter().any(|t| t["kind"] == "adt_enum"
                && t["variants"].as_array().is_some_and(|vs| vs.iter().any(|v| {
                    v["fields"].as_array().is_some_and(|fs| fs.iter().any(|f| f["kind"] == "ref"))
                }))),
            "{name}: {tys:?}"
        );
    }

    for (name, source, needle) in [
        (
            "mut-ref-field",
            &b"pub fn f(b: &mut u8) -> Result<&mut u8, u8> { Ok(b) }\n"[..],
            "contains a reference or raw pointer",
        ),
        (
            "option-payload",
            &b"pub fn f(b: &u8) -> Option<Result<&u8, u8>> { Some(Ok(b)) }\n"[..],
            "outside the Profile v2",
        ),
        (
            "vec-elem",
            &b"pub fn f(v: &Vec<Result<&u8, u8>>) -> usize { v.len() }\n"[..],
            "outside the Profile v2",
        ),
        (
            "heap-beside-ref",
            &b"pub fn f(b: &u8) -> Result<&u8, Box<u8>> { Ok(b) }\n"[..],
            "outside the Profile v2",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// `?` desugars through `ControlFlow<R, T>` and the residuals
/// `Result<Infallible, E>` and `Option<Infallible>`. `rustc` lays a residual
/// out as `Variants::Single { index }` of its one inhabited variant (`Err`,
/// index 1, or `None`, index 0), which capture records as an untagged
/// (`single`) payload enum naming that variant, with `Infallible` as `!`.
/// `ControlFlow` is a sysroot payload enum like `Result`.
#[test]
fn profile_v2_captures_try_residual_and_control_flow_types() {
    let src = br#"
        use core::convert::Infallible;
        use core::ops::ControlFlow;

        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        pub fn err_of(r: Result<Infallible, E>) -> E {
            match r {
                Err(e) => e,
                Ok(x) => match x {},
            }
        }

        pub fn none_of(o: Option<Infallible>) -> bool {
            match o {
                None => true,
                Some(x) => match x {},
            }
        }

        pub fn cont(c: ControlFlow<E, u16>) -> u16 {
            match c {
                ControlFlow::Continue(x) => x,
                ControlFlow::Break(_) => 0,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let arg_ty = |name: &str| {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        body["local_tys"][1].clone()
    };
    for (name, index) in [("err_of", 1), ("none_of", 0)] {
        let ty = arg_ty(name);
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], "single", "{name}: {ty}");
        assert_eq!(ty["layout"]["tag_valid_start"], index.to_string(), "{name}: {ty}");
        let other = &ty["variants"][1 - index];
        assert_eq!(other["fields"][0]["kind"], "never", "{name}: {ty}");
    }
    let ty = arg_ty("cont");
    assert_eq!(ty["kind"], "adt_enum", "{ty}");
    assert_eq!(ty["variants"].as_array().map(Vec::len), Some(2), "{ty}");
}

/// `?` on `Result` and `Option` lowers to the `CoreCallOp`s for `Try::branch`
/// and `FromResidual::from_residual`. The error is converted with the
/// identity `From` only, so `?` that converts one error type into another is
/// refused.
#[test]
fn profile_v2_captures_question_mark_with_identity_from() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        fn get(x: u8) -> Result<u8, E> {
            if x > 3 { Ok(x) } else { Err(E::A) }
        }

        pub fn res(x: u8) -> Result<u8, E> {
            let y = get(x)?;
            Ok(y + 1)
        }

        pub fn opt(x: Option<u8>) -> Option<u8> {
            let y = x?;
            Some(y)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    for op in ["tryBranchResult", "fromResidualResult", "tryBranchOption", "fromResidualOption"] {
        assert!(lean.contains(&format!("Trusted.MirAst.CoreCallOp.{op} ")), "{op}: {lean}");
    }

    let fixture = Capture::new(b"pub fn f(r: Result<u8, u8>) -> Result<u8, u16> { Ok(r?) }\n");
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(failure.to_string().contains("with `From` is unsupported"), "{failure}");
}

/// An array whose elements own heap buffers, such as Starnix eBPF's
/// `registers: [Type; 10]`, is owned data: it may be a struct field or a
/// local, and its elements are projected and laid out at `rustc`'s stride.
#[test]
fn profile_v2_captures_arrays_of_owned_data() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        pub struct Regs {
            pub regs: [Node; 3],
            pub bufs: [Vec<u8>; 2],
            pub pc: u32,
        }

        pub fn reg_id(r: &Regs, i: usize) -> u64 {
            r.regs[i].id
        }

        pub fn buf_len(r: &Regs) -> usize {
            r.bufs[1].len()
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    let regs = structs
        .iter()
        .find(|s| s["fields"].as_array().is_some_and(|f| f.len() == 3 && f[0]["kind"] == "array"))
        .unwrap_or_else(|| panic!("{manifest}"));
    assert_eq!(regs["fields"][0]["elem"]["kind"], "rec_adt", "{regs}");
    assert_eq!(regs["fields"][0]["len"], 3, "{regs}");
    assert_eq!(regs["fields"][1]["elem"]["kind"], "vec", "{regs}");
}

/// Self-recursive structs reached through a direct `Box<Self>`,
/// `Option<Box<Self>>`, or `Vec<Self>` field capture as the closed
/// `MirTy.recAdt id defn` with `MirTy.recSelf id` back edges. Every
/// occurrence of a struct, in any body or nested as a field of another
/// recursive struct, is the same term, so `MirTy.beq` is type equality.
#[test]
fn profile_v2_captures_self_recursive_structs_canonically() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        impl Node {
            pub fn id(&self) -> u64 {
                self.id
            }

            pub fn parent(&self) -> &Option<Box<Node>> {
                &self.parent
            }

            pub fn leaf(id: u64) -> Node {
                Node { id, parent: None }
            }
        }

        pub struct List {
            pub v: u8,
            pub next: Box<List>,
        }

        pub fn list_v(l: &List) -> u8 {
            l.v
        }

        pub struct Tree {
            pub v: u8,
            pub children: Vec<Tree>,
        }

        pub fn tree_children(t: &Tree) -> &Vec<Tree> {
            &t.children
        }

        pub struct Outer {
            pub inner: Node,
            pub next: Option<Box<Outer>>,
        }

        pub fn outer_inner_id(o: &Outer) -> u64 {
            o.inner.id
        }

        pub struct Forest {
            pub kids: Vec<Box<Forest>>,
        }

        pub fn forest_kids(f: &Forest) -> &Vec<Box<Forest>> {
            &f.kids
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "self-recursive structs should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in ["MirTy.recAdt", "MirTy.recSelf"] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
    let mut binders = Vec::new();
    collect_rec_adts(&fixture.manifest(), &mut binders);
    let ids: std::collections::BTreeSet<u64> = binders.iter().map(|(id, _)| *id).collect();
    // `Node`, `List`, `Tree`, `Outer`, and `Forest` (whose back edge sits
    // behind two handles) are each recursive.
    assert_eq!(ids.len(), 5, "{binders:?}");
    for (id, term) in &binders {
        let first = &binders.iter().find(|(other, _)| other == id).unwrap().1;
        assert_eq!(term, first, "binder {id} is not canonical");
    }
    // `Node` occurs on its own and also nested, closed, as a field of
    // `Outer`'s definition; both occurrences are the same term.
    let nested: Vec<u64> = binders
        .iter()
        .flat_map(|(_, t)| t["defn"]["fields"].as_array().cloned().unwrap_or_default())
        .filter(|f| f["kind"] == "rec_adt")
        .map(|f| f["id"].as_u64().unwrap())
        .collect();
    assert_eq!(nested.len(), 1, "{binders:?}");
    let node_id = nested[0];
    assert!(binders.iter().filter(|(id, _)| *id == node_id).count() >= 3, "{binders:?}");
}

/// Borrowing or reading an `Option` payload through a reference
/// (`match &self.parent { Some(p) => ... }`, MIR `&((*r) as Some).0`)
/// captures for niche (`Box`) and direct-tag (`u32`) payloads, whose offset
/// `Trusted.MirSemantics.optionSomeOffsetV2` models. The in-memory payloads
/// of `Option<bool>`, `Option<()>`, and `Option<Vec<()>>` are not modeled
/// and fail closed.
#[test]
fn profile_v2_captures_option_payload_borrows_through_references() {
    let fixture = Capture::new(
        b"pub struct Node { pub id: u64, pub parent: Option<Box<Node>> }\n\
          pub fn parent_id(n: &Node) -> u64 {\n\
              match &n.parent { Some(p) => { let _q: &Box<Node> = p; 1 } None => 0 }\n\
          }\n\
          pub fn payload(o: &Option<u32>) -> u32 {\n\
              match o { Some(x) => *x, None => 0 }\n\
          }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["parent_id", "payload"] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap().ends_with(name)),
            "missing {name}: {manifest}"
        );
    }
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("ProjectionElem.downcast 1"), "{lean}");

    for (name, source) in [
        (
            "bool",
            &b"pub fn payload(o: &Option<bool>) -> bool {\n\
                   match o { Some(x) => *x, None => false }\n\
               }\n"[..],
        ),
        (
            "unit",
            &b"pub fn payload(o: &Option<()>) -> u8 {\n\
                   match o { Some(x) => { let _y: &() = x; 1 } None => 0 }\n\
               }\n"[..],
        ),
        (
            "vec-zst",
            &b"pub fn payload(o: &Option<Vec<()>>) -> usize {\n\
                   match o { Some(v) => { let _w: &Vec<()> = v; 1 } None => 0 }\n\
               }\n"[..],
        ),
        (
            "vec-zst-move-local",
            &b"pub struct S { pub o: Option<Vec<()>>, pub n: u32 }\n\
               pub fn take(s: S) -> Vec<()> {\n\
                   match s.o { Some(v) => v, None => Vec::new() }\n\
               }\n"[..],
        ),
        (
            "bool-after-move-local",
            &b"pub struct S { pub o: Option<bool>, pub v: Vec<u8> }\n\
               pub fn f(s: S) -> bool {\n\
                   let _v = s.v;\n\
                   match s.o { Some(b) => b, None => false }\n\
               }\n"[..],
        ),
        (
            "bool-after-drop-local",
            &b"pub struct S { pub o: Option<bool>, pub v: Vec<u8> }\n\
               pub fn f(mut s: S) -> bool {\n\
                   s.v = Vec::new();\n\
                   match s.o { Some(b) => b, None => false }\n\
               }\n"[..],
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains("in-memory downcast"), "{name}: {failure}");
    }
}

/// Payload enums (`Trusted.MirAst.MirTy.adtEnum`): a crate-local enum with
/// fields, `Result<T, E>`, and an `Option<T>` without a `MirTy.option` layout
/// capture with `rustc`'s layout. Construction, `match`, field reads through a
/// reference, and the discriminant all capture; the `Result<u32, E>` niche is
/// `E`'s tag. `Option<T>` stays `MirTy.option` when the model gives
/// that a layout.
#[test]
fn profile_v2_captures_payload_enums() {
    let fixture = Capture::new(
        b"pub enum E { A(u32), B(u16), C(u32) }\n\
          pub struct S { pub a: u8, pub b: u32 }\n\
          pub fn make(x: u32) -> Result<u32, E> { if x > 5 { Err(E::A(x)) } else { Ok(x + 1) } }\n\
          pub fn get(r: Result<u32, E>) -> u32 {\n\
              match r { Ok(v) => v, Err(E::A(a)) => a, Err(_) => 0 }\n\
          }\n\
          pub fn get_ref(r: &Result<u32, E>) -> u32 { match r { Ok(v) => *v, Err(_) => 0 } }\n\
          pub fn opt_struct(o: Option<S>) -> u32 { match o { Some(s) => s.b, None => 0 } }\n\
          pub fn opt_enum(o: &Option<E>) -> bool { o.is_none() }\n\
          pub fn opt_box(o: &Option<Box<u32>>) -> u8 { match o { Some(_) => 1, None => 0 } }\n\
          pub fn opt_vec(o: &Option<Vec<u8>>) -> u8 { match o { Some(_) => 1, None => 0 } }\n\
          pub fn opt_u64(o: Option<u64>) -> u64 { match o { Some(x) => x, None => 0 } }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let local_tys = |name: &str| -> Vec<serde_json::Value> {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        body["local_tys"].as_array().unwrap().clone()
    };
    // `Result<u32, E>`: `Err` is untagged and `Ok` is the niche 0xffff of
    // `E`'s `u16` tag.
    let ret = &local_tys("make")[0];
    assert_eq!(ret["kind"], "adt_enum", "{ret}");
    assert_eq!(ret["layout"]["encoding"]["kind"], "niche", "{ret}");
    assert_eq!(ret["layout"]["encoding"]["untagged"], 1, "{ret}");
    assert_eq!(ret["layout"]["encoding"]["start"], "65535", "{ret}");
    assert_eq!(ret["variants"][1]["fields"][0]["kind"], "adt_enum", "{ret}");
    assert_eq!(ret["variants"][1]["fields"][0]["layout"]["encoding"]["kind"], "direct");
    // `Option<S>` and `Option<E>` are payload enums; `Option<Box<u32>>`,
    // `Option<Vec<u8>>`, and `Option<u64>` keep the `MirTy.option` layout.
    assert_eq!(local_tys("opt_struct")[1]["kind"], "adt_enum");
    assert_eq!(local_tys("opt_enum")[1]["pointee"]["kind"], "adt_enum");
    assert_eq!(local_tys("opt_box")[1]["pointee"]["kind"], "option");
    assert_eq!(local_tys("opt_vec")[1]["pointee"]["kind"], "option");
    assert_eq!(local_tys("opt_u64")[1]["kind"], "option");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Rvalue.aggregateAdtEnum"), "{lean}");
    assert!(lean.contains("AdtTagEncoding.niche 1 0 0 65535"), "{lean}");
}

/// `core::mem::replace(&mut x, None)` on payload-enum `Option`s, some owning
/// `Vec` buffers and some heap-free, captures as `CoreCallOp.memReplace`
/// (`Trusted.MirSemantics.execMemReplace`), as a verifier's worklist does.
#[test]
fn profile_v2_captures_mem_replace_of_owned_payload_enums() {
    let fixture = Capture::new(
        b"pub struct Ctx { pub regs: Vec<u64>, pub pc: usize }\n\
          pub struct Log { pub pc: usize, pub op: u8, pub ev: u32 }\n\
          pub enum Ev { A(u16), B, C(u32) }\n\
          pub struct Slot {\n\
              pub ctx: Option<Ctx>,\n\
              pub log: Option<Log>,\n\
              pub pending: Option<(usize, u8, Ev)>,\n\
          }\n\
          pub enum WorkCtx { Empty, Active(Ctx) }\n\
          pub fn take_ctx(s: &mut Slot) -> Option<Ctx> {\n\
              core::mem::replace(&mut s.ctx, None)\n\
          }\n\
          pub fn take_log(s: &mut Slot) -> usize {\n\
              match core::mem::replace(&mut s.log, None) { Some(l) => l.pc, None => 0 }\n\
          }\n\
          pub fn take_pending(s: &mut Slot) -> usize {\n\
              match core::mem::replace(&mut s.pending, None) { Some((pc, _, _)) => pc, None => 0 }\n\
          }\n\
          pub fn take_entry(v: &mut Vec<Option<Ctx>>, i: usize) -> Option<Ctx> {\n\
              core::mem::replace(&mut v[i], None)\n\
          }\n",
    );
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["take_ctx", "take_log", "take_pending", "take_entry"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let b = body.to_string();
        assert!(b.contains("mem_replace"), "{name}: {b}");
    }
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("CoreCallOp.memReplace"), "{lean}");

    // A named constant of a heap-owning payload enum in a heap-free active
    // variant (`Operand::Constant`) is also admitted as the `mem::replace`
    // source under `--select`.
    let const_fixture = Capture::new(
        b"pub struct Ctx { pub regs: Vec<u64>, pub pc: usize }\n\
          pub enum WorkCtx { Empty, Active(Ctx) }\n\
          pub const EMPTY_CTX: WorkCtx = WorkCtx::Empty;\n\
          pub fn clear_work_ctx(w: &mut WorkCtx) -> WorkCtx {\n\
              core::mem::replace(w, EMPTY_CTX)\n\
          }\n",
    );
    let const_out = const_fixture
        .command()
        .args(["--select", "clear_work_ctx", "--panic=abort"])
        .output()
        .unwrap();
    assert!(const_out.status.success(), "{}\n{}", stdout(&const_out), stderr(&const_out));
    let const_manifest = const_fixture.manifest();
    assert!(const_manifest["program"]["bodies"][0].to_string().contains("mem_replace"), "{const_manifest}");
}

/// A payload enum that reaches itself through a direct `Box<Self>` field
/// (the shape of a verifier's `enum Type { .., NullOr { inner: Box<Type> } }`)
/// is the closed `MirTy.recAdt` binder over its `adtEnum` definition, with
/// the back edge `recSelf` under the `Box`. Matching on it, constructing it,
/// and dropping it capture. A non-recursive payload enum that owns a heap
/// buffer drops the fields of its active variant, and a self-recursive
/// struct or payload enum runs the fuelled drop glue.
#[test]
fn profile_v2_captures_recursive_payload_enums_and_enum_drop() {
    let fixture = Capture::new(
        b"pub enum T { Leaf(u8), Node { tag: u8, inner: Box<T> } }\n\
          pub fn rec(t: &T) -> u8 { match t { T::Leaf(x) => *x, T::Node { tag, .. } => *tag } }\n\
          pub fn wrap(b: Box<T>) -> T { T::Node { tag: 3, inner: b } }\n\
          pub fn drop_res(r: Result<Vec<u8>, u16>) -> u8 { match r { Ok(_) => 1, Err(_) => 0 } }\n\
          pub fn drop_t(t: T) -> u8 { match t { T::Leaf(x) => x, T::Node { tag, .. } => tag } }\n\
          pub struct Tree { pub v: u8, pub kids: Vec<Tree> }\n\
          pub fn drop_tree(t: Tree) -> u8 { t.v }\n",
    );
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| -> &serde_json::Value {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    let t = &body("rec")["local_tys"][1]["pointee"];
    assert_eq!(t["kind"], "rec_adt", "{t}");
    assert_eq!(t["defn"]["kind"], "adt_enum", "{t}");
    assert_eq!(t["defn"]["layout"]["id"], t["id"], "{t}");
    let inner = &t["defn"]["variants"][1]["fields"][1];
    assert_eq!(inner["kind"], "box", "{inner}");
    assert_eq!(inner["pointee"]["kind"], "rec_self", "{inner}");
    assert_eq!(inner["pointee"]["id"], t["id"], "{inner}");
    assert_eq!(body("wrap")["local_tys"][0]["kind"], "rec_adt");
    // A non-recursive payload enum drops its active variant, and a recursive
    // payload enum or struct runs the fuelled glue.
    for name in ["drop_res", "drop_t", "drop_tree"] {
        let b = body(name).to_string();
        assert!(b.contains("\"drop\""), "{name}: {b}");
    }
}

/// A call from a captured body to a generic crate-local function with
/// concrete arguments is captured as a call to that monomorphic instance,
/// transitively: each distinct instance is its own body with an identity that
/// names its arguments, and a trait's provided generic method runs as the
/// instance the call resolves to.
#[test]
fn profile_v2_captures_called_generic_instances() {
    let fixture = Capture::new(
        b"fn helper<T: Copy>(x: T) -> T { x }\n\
          fn twice<T: Copy>(x: T) -> (T, T) { (helper(x), helper(x)) }\n\
          pub trait V<C> {\n\
              fn op(&mut self, c: &mut C) -> u32;\n\
              fn visit(&mut self, c: &mut C) -> u32 { self.op(c) + 1 }\n\
          }\n\
          pub struct S { pub x: u32 }\n\
          pub struct Ctx { pub y: u32 }\n\
          impl V<Ctx> for S { fn op(&mut self, c: &mut Ctx) -> u32 { self.x + c.y } }\n\
          pub fn selected(a: u32, b: u8) -> u32 { twice(a).0 + helper(b) as u32 }\n\
          pub fn run(s: &mut S, c: &mut Ctx) -> u32 { s.visit(c) }\n",
    );
    // Crate scope still refuses the generic functions themselves, which have
    // no single instantiation to verify, so select the non-generic roots.
    let out = fixture
        .command()
        .args(["--select=selected", "--select=run", "--panic=abort"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let identities: Vec<&str> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    for expected in [
        "rust-path-v1::helper::<u32>",
        "rust-path-v1::helper::<u8>",
        "rust-path-v1::twice::<u32>",
        "rust-path-v1::<S as V<Ctx>>::visit",
    ] {
        assert_eq!(
            identities.iter().filter(|id| **id == expected).count(),
            1,
            "{expected}: {identities:?}"
        );
    }
    // Generic functions themselves are never bodies.
    assert!(!identities.contains(&"rust-path-v1::helper"), "{identities:?}");
}

/// A callee whose only generic parameters are lifetimes, without bounds, is
/// captured once as its own definition, as crate scope selects it: a call to
/// it is not a separate instance with the same identity, and a method of an
/// `impl<'a>` block is not split into a second `'static` body.
#[test]
fn profile_v2_captures_lifetime_only_callees_by_definition() {
    for args in [vec!["--scope=crate"], vec!["--select=caller", "--select=zero", "--select=via"]] {
        let fixture = Capture::new(
            b"pub fn zero<'a>() -> u32 { 0 }\n\
              pub fn caller() -> u32 { zero() }\n\
              pub struct S { pub x: u32 }\n\
              pub trait View { fn get(self) -> u32; }\n\
              impl<'a> View for &'a S { fn get(self) -> u32 { self.x } }\n\
              pub fn via(s: &S) -> u32 { s.get() }\n",
        );
        let out = fixture.command().args(&args).arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{args:?}\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = fixture.manifest();
        let identities: Vec<&str> = manifest["program"]["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|b| b["identity"].as_str().unwrap())
            .collect();
        assert_eq!(
            identities.iter().filter(|id| **id == "rust-path-v1::zero").count(),
            1,
            "{args:?}: {identities:?}"
        );
        let gets: Vec<&&str> = identities.iter().filter(|id| id.ends_with("::get")).collect();
        assert_eq!(gets.len(), 1, "{args:?}: {identities:?}");
        assert!(!gets[0].contains("'static"), "{args:?}: {identities:?}");
    }
}

/// Calls of generic functions fail closed past the instantiation bounds and
/// for a `#[track_caller]` generic callee.
#[test]
fn profile_v2_refuses_unbounded_or_track_caller_generic_instances() {
    let mut deep = String::new();
    for i in 0..34 {
        let _ = writeln!(deep, "fn a{i}<T: Copy>(x: T) -> T {{ a{}(x) }}", i + 1);
    }
    deep.push_str("fn a34<T: Copy>(x: T) -> T { x }\npub fn selected(x: u8) -> u8 { a0(x) }\n");
    let mut many = String::from("fn id<const N: usize>() -> usize { N }\npub fn selected() -> usize {\n");
    many.push_str("    let mut s = 0;\n");
    for i in 0..513 {
        let _ = writeln!(many, "    s ^= id::<{i}>();");
    }
    many.push_str("    s\n}\n");
    for (name, source, needle) in [
        ("depth", deep, "instantiation depth exceeds 32"),
        ("count", many, "more than 512 generic-function instances"),
        (
            "track-caller",
            "#[track_caller]\nfn g<T: Copy>(x: T) -> T { x }\n\
             pub fn selected(a: u32) -> u32 { g(a) }\n"
                .to_string(),
            "#[track_caller] function `g::<u32>`",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Sharding sees a call of a generic function as an edge to the instance's
/// body, so a caller and the instance it calls land in callee-first order
/// across shards.
#[test]
fn sharding_orders_generic_instance_callees_first() {
    let fixture = Capture::new(
        b"fn helper<T: Copy>(x: T) -> T { x }\n\
          pub fn top(a: u64) -> u64 { helper(a) + mid(a) }\n\
          pub fn mid(a: u64) -> u64 { helper(a as u8) as u64 }\n",
    );
    let output = fixture
        .command()
        .args(["--select=top", "--shard-min-bodies=2", "--shard-max-bodies=2"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let shards_manifest: serde_json::Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture_shards.json")).unwrap(),
    )
    .unwrap();
    let shards = shards_manifest["shards"].as_array().unwrap();
    assert!(shards.len() >= 2, "{shards_manifest}");
    let shard_of = |suffix: &str| {
        shards
            .iter()
            .position(|s| {
                s["identities"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v.as_str().unwrap().ends_with(suffix))
            })
            .unwrap_or_else(|| panic!("missing {suffix}: {shards_manifest}"))
    };
    assert!(shard_of("::helper::<u64>") <= shard_of("::top"), "{shards_manifest}");
    assert!(shard_of("::helper::<u8>") <= shard_of("::mid"), "{shards_manifest}");
    assert!(shard_of("::mid") <= shard_of("::top"), "{shards_manifest}");
}

/// A mutable borrow of a field of a `Direct` payload enum's variant, as an
/// `if let` or a `match` on `&mut` takes, is captured: every variant's fields
/// lie outside the tag, so a store through the borrow cannot change the
/// variant (`Trusted.MirSemantics.projsDowncastMutUnsafeV2`).
#[test]
fn profile_v2_admits_mut_borrows_of_direct_enum_fields() {
    let fixture = Capture::new(
        b"pub fn bump(r: &mut Result<u32, u16>) { if let Ok(x) = r { *x = 1; } }\n",
    );
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert!(
        lean.contains(
            "Rvalue.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.Place.mk 1 \
             [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.downcast 0)"
        ),
        "{lean}"
    );
}

/// A mutable borrow of a field of a niche enum's untagged variant is
/// captured when no valid store through it can change the variant: a field
/// outside the tag, a `bool` holding the tag, a struct whose niche-free
/// `Option<u8>` holds it, and a struct whose `Vec`'s capacity holds it.
#[test]
fn profile_v2_captures_mut_borrows_of_niche_untagged_variants() {
    let source = b"pub struct P { pub t: Option<u8>, pub x: u8 }\n\
          pub struct W { pub v: Vec<u8> }\n\
          pub enum N { A(bool, u8), B }\n\
          pub fn off_tag(n: &mut N) { if let N::A(_, x) = n { *x = 1; } }\n\
          pub fn bool_tag(n: &mut N) { if let N::A(b, _) = n { *b = true; } }\n\
          pub fn option_tag(o: &mut Option<P>) { if let Some(p) = o { p.x = 1; } }\n\
          pub fn vec_cap(o: &mut Option<W>) -> usize {\n\
              if let Some(w) = o { w.v.len() } else { 0 }\n\
          }\n";
    for root in ["off_tag", "bool_tag", "option_tag", "vec_cap"] {
        let fixture = Capture::new(source);
        let out = fixture
            .command()
            .args([format!("--select={root}").as_str(), "--panic=abort"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{root}: {}\n{}", stdout(&out), stderr(&out));
    }
}

/// What payload-enum capture refuses: a mutable borrow through a variant
/// downcast of a niche enum whose field a valid store could move into the
/// niche (a `char`, whose valid range the model does not track; a `Direct`
/// enum's fields lie outside its tag, so `Result<u32, u16>` is borrowed
/// mutably), a write through a downcast, recursion other than through a
/// direct `Box<Self>` or `Vec<Self>` field, mutual recursion with a struct,
/// and a reference in a variant.
#[test]
fn profile_v2_refuses_unmodeled_payload_enums() {
    for (name, source, needle) in [
        (
            "mut-borrow-niche",
            &b"pub enum N { A(char, u8), B }\n\
               pub fn bump(n: &mut N) { if let N::A(c, _) = n { *c = 'a'; } }\n"[..],
            "mutable borrow through a downcast",
        ),
        (
            "recursive-boxed-slice",
            &b"pub enum T { Leaf(u8), Node(Box<[T]>) }\n\
               pub fn f(t: &T) -> u8 { match t { T::Leaf(x) => *x, T::Node(_) => 0 } }\n"[..],
            "recursive payload enums are unsupported except through a direct",
        ),
        (
            "mutual",
            &b"pub enum A { X(Box<B>), N }\n\
               pub struct B { pub a: A, pub v: u8 }\n\
               pub fn f(b: &B) -> u8 { b.v }\n"[..],
            "mutually recursive struct types are unsupported",
        ),
        (
            "ref-field",
            &b"pub enum R<'a> { A(&'a u8), B }\n\
               pub fn f(r: R<'_>) -> u8 { match r { R::A(x) => *x, R::B => 0 } }\n"[..],
            "unsupported",
        ),
        (
            "multi-field-downcast-move",
            &b"pub struct NoCopy(pub u32);\n\
               pub enum Pair { P(NoCopy, u32), Empty }\n\
               pub fn f(p: Pair) -> u32 { match p { Pair::P(a, b) => a.0 + b, Pair::Empty => 0 } }\n"[..],
            "projected move operands",
        ),
    ] {
        let fixture = Capture::new(source);
        let out =
            fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// A struct field shares its path with a same-named method (`Node::id`
/// names both, as with Starnix's `MemoryId::id`), and `--select` never
/// matches a field, so selecting the method captures exactly the method. A
/// root that names only a field still fails closed.
#[test]
fn select_matches_methods_not_fields_sharing_their_path() {
    let fixture = Capture::new(
        b"pub struct Node { id: u64 }\n\
          impl Node { pub fn id(&self) -> u64 { self.id } }\n",
    );
    let out = fixture.command().arg("--select=Node::id").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 1, "{manifest}");
    assert!(bodies[0]["identity"].as_str().unwrap().ends_with("Node::id"), "{manifest}");

    let fixture = Capture::new(
        b"pub struct Node { val: u64 }\n\
          pub fn read(n: &Node) -> u64 { n.val }\n",
    );
    let out = fixture.command().arg("--select=Node::val").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(
        failure.to_string().contains("selected definitions not found"),
        "{failure}"
    );
    fixture.assert_no_capture_artifacts();
}

#[test]
fn ctfe_caller_location_track_caller_and_ambient_intrinsics_fail_closed_in_all_scopes() {
    // 1. Direct `Location::caller()` inside a `const` item (`--scope=crate` and
    //    `--select=selected`, including when referenced only in a `match`
    //    pattern, array length, repeat count, type alias, or enum
    //    discriminant).
    let direct_const = br#"const HAS_PATH: bool = core::panic::Location::caller().file().len() > 0;
pub fn selected(x: u64) -> u64 {
    if HAS_PATH { x.wrapping_add(1) } else { x }
}
"#;
    for extra in [&["--scope=crate"][..], &["--select=selected"][..]] {
        let fix = Capture::new(direct_const);
        let out = fix.command().args(extra).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{extra:?}: {st}");
        assert!(
            st.to_string().contains("Location") || st.to_string().contains("caller"),
            "{extra:?}: {st}"
        );
        fix.assert_no_capture_artifacts();
    }

    // 2. Indirect `#[track_caller]` `const fn` helper AND untracked `const fn`
    //    helper that internally calls `Location::caller()`, plus indirect
    //    function-pointer and non-capturing closure calls in CTFE.
    let helper_cases: &[(&str, &[u8], &str)] = &[
        (
            "tracked_const_fn_helper",
            b"#[track_caller]\n\
              const fn tracked_line() -> u32 { core::panic::Location::caller().line() }\n\
              const LINE_OK: bool = tracked_line() > 0;\n\
              pub fn selected(x: u64) -> u64 { if LINE_OK { x } else { 0 } }\n",
            "track_caller",
        ),
        (
            "tracked_pure_const_fn_helper",
            b"#[track_caller]\n\
              const fn tracked_id(v: u64) -> u64 { v }\n\
              const VAL: u64 = tracked_id(7);\n\
              pub fn selected(x: u64) -> u64 { x.wrapping_add(VAL) }\n",
            "track_caller",
        ),
        (
            "untracked_const_fn_calling_location_caller",
            b"const fn untracked_file_len() -> usize {\n\
                  core::panic::Location::caller().file().len()\n\
              }\n\
              const FILE_LEN: usize = untracked_file_len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(FILE_LEN) }\n",
            "Location",
        ),
        (
            "const_reified_track_caller_fn_ptr",
            b"#[track_caller]\n\
              const fn tracked_one() -> u64 { 1 }\n\
              const HAS_TRACKED_PTR: bool = {\n\
                  let _f: fn() -> u64 = tracked_one;\n\
                  true\n\
              };\n\
              pub fn selected(x: u64) -> u64 { if HAS_TRACKED_PTR { x } else { 0 } }\n",
            "track_caller",
        ),
        (
            "const_reified_location_caller_fn_ptr",
            b"const HAS_LOC_PTR: bool = {\n\
                  let _f: fn() -> &'static core::panic::Location<'static> =\n\
                      core::panic::Location::caller;\n\
                  true\n\
              };\n\
              pub fn selected(x: usize) -> usize { if HAS_LOC_PTR { x } else { 0 } }\n",
            "Location",
        ),
    ];
    for (label, src, needle) in helper_cases {
        for extra in [&["--scope=crate"][..], &["--select=selected"][..]] {
            let fix = Capture::new(src);
            let out = fix.command().args(extra).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{label} {extra:?}: {out:?}");
            let st = status(&out);
            assert_eq!(st["status"], "unsupported", "{label} {extra:?}: {st}");
            assert!(
                st.to_string().contains(needle),
                "{label} {extra:?}: expected {needle:?} in {st}"
            );
            fix.assert_no_capture_artifacts();
        }
    }

    // 3. Inline `const { ... }` block, promoted `&const { ... }`, generic
    //    `--instantiate` inline const, and pre-MIR-folded constants (match
    //    pattern, array length, type-alias array length, impl header, and
    //    explicit enum discriminant) in `--select` / `--instantiate` mode.
    let pre_mir_and_inline_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "inline_const_block_select",
            b"pub fn selected(x: u64) -> u64 {\n\
                  if const { core::panic::Location::caller().line() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "inline_const_block_instantiate",
            b"pub fn generic_fn<T>(x: u64) -> u64 {\n\
                  if const { core::mem::size_of::<T>() > 0 && core::panic::Location::caller().column() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "core::panic::Location",
        ),
        (
            "promoted_const_ref_select",
            b"pub fn selected(a: u64, b: u64) -> u64 {\n\
                  let r: &'static bool = &const { core::panic::Location::caller().line() > 0 };\n\
                  if *r { a } else { b }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "str_const_from_location_caller_select",
            b"const MSG: &str = core::panic::Location::caller().file();\n\
              pub fn selected() {\n\
                  let _s: &str = MSG;\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "pattern_folded_const_select",
            b"const PAT_LOC: u32 = core::panic::Location::caller().line();\n\
              pub fn selected(x: u32) -> u32 {\n\
                  match x {\n\
                      PAT_LOC => 1,\n\
                      _ => 0,\n\
                  }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "array_len_const_select",
            b"const LEN_LOC: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              pub fn selected() -> usize { let arr = [0u8; LEN_LOC]; arr.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "type_alias_array_len_select",
            b"const LEN_LOC: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              type Buf = [u8; LEN_LOC];\n\
              pub fn selected() -> usize { let arr: Buf = [0u8; LEN_LOC]; arr.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "enum_discriminant_const_select",
            b"const DISCR_LOC: isize = (core::panic::Location::caller().line() > 0) as isize;\n\
              pub enum Flag { A = DISCR_LOC, B = 2 }\n\
              pub fn selected(f: Flag) -> Flag { f }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "ctfe_type_id_of_select",
            b"const SAME_TY: bool = {\n\
                  let _ = core::any::TypeId::of::<u32>();\n\
                  true\n\
              };\n\
              pub fn selected(x: u64) -> u64 { if SAME_TY { x } else { 0 } }\n",
            &["--select=selected"],
            "type_id",
        ),
        (
            "ctfe_const_type_name_unstable",
            b"#![feature(const_type_name)]\n\
              const NAME_LEN: usize = core::any::type_name::<u32>().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(NAME_LEN) }\n",
            &["--allow-unstable-feature=const_type_name", "--select=selected"],
            "type_name",
        ),
        (
            "static_ref_location_in_const_select",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const NON_EMPTY: bool = S.len() > 0;\n\
              pub fn selected(x: u64) -> u64 {\n\
                  if NON_EMPTY { x.wrapping_add(1) } else { x }\n\
              }\n",
            &["--select=selected"],
            "references to static",
        ),
        (
            "static_ref_location_in_const_instantiate",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const NON_EMPTY: bool = S.len() > 0;\n\
              pub fn generic_fn<T>(x: u64) -> u64 {\n\
                  if const { core::mem::size_of::<T>() > 0 && NON_EMPTY } { x.wrapping_add(1) } else { x }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "references to static",
        ),
        (
            "static_ref_location_in_const_fn_select",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const fn path_len() -> usize { S.len() }\n\
              const N: usize = path_len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "references to static",
        ),
        (
            "static_ref_location_in_array_len_select",
            b"static S: &[u8] = core::panic::Location::caller().file().as_bytes();\n\
              pub fn selected() -> usize { let arr = [0u8; S.len()]; arr.len() }\n",
            &["--select=selected"],
            "references to static",
        ),
        (
            "struct_field_array_len_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Helper([u8; BAD_LEN]);\n\
              const H_SZ: usize = core::mem::size_of::<Helper>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_struct_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              struct Outer(Inner);\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_enum_variant_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              enum Outer { A(Inner), B }\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_array_and_assoc_ty_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = [Inner; 1]; }\n\
              #[allow(dead_code)]\n\
              struct Outer(<() as Tr>::Assoc);\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_size_of_qpath_select",
            b"trait Tr { type A; }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<S as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_size_of_qpath_instantiate",
            b"trait Tr { type A; }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              pub fn generic_fn<T>(x: usize) -> usize {\n\
                  if const { core::mem::size_of::<<S as Tr>::A>() > 0 && core::mem::size_of::<T>() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "core::panic::Location",
        ),
        (
            "assoc_ty_self_alias_qpath_select",
            b"trait Tr {\n\
                  type A;\n\
                  const N: usize;\n\
              }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
                  const N: usize = core::mem::size_of::<Self::A>();\n\
              }\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(<S as Tr>::N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_nested_projection_select",
            b"trait Tr1 { type A; }\n\
              trait Tr2 { type B; }\n\
              struct S;\n\
              impl Tr1 for () { type A = S; }\n\
              impl Tr2 for S {\n\
                  type B = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<<() as Tr1>::A as Tr2>::B>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_sig_ref_select",
            b"trait Tr { type Assoc; }\n\
              impl Tr for () {\n\
                  type Assoc = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              #[allow(private_interfaces)]\n\
              pub fn selected(a: &<() as Tr>::Assoc) -> usize { a.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_sig_size_of_projection_select",
            b"trait Tr { type Assoc; }\n\
              impl Tr for () {\n\
                  type Assoc = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const H_SZ: usize = core::mem::size_of::<<() as Tr>::Assoc>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_alias_blanket_impl_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for T {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              type X<T> = <T as Tr>::A;\n\
              const N: usize = core::mem::size_of::<X<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_dyn_trait_object_qpath_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for T {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<dyn Send as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_box_dyn_generic_impl_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for Box<T> {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<Box<dyn Send> as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_supertrait_ty_param_select",
            b"trait Super { type A; }\n\
              trait Sub: Super {}\n\
              struct S;\n\
              impl Super for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              impl Sub for S {}\n\
              const fn size_of_assoc<T: Sub>() -> usize {\n\
                  core::mem::size_of::<T::A>()\n\
              }\n\
              const N: usize = size_of_assoc::<S>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
    ];
    for (label, src, args, expected) in pre_mir_and_inline_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        let msg = st.to_string();
        assert!(
            msg.contains("CTFE ") && msg.contains(expected),
            "{label}: expected CTFE refusal containing {expected:?}, got {st}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_struct_index_and_drop_e2e_fixture_crates() {
    let lib = b"\
        #[derive(PartialEq)]\n\
        pub struct Digest(pub [u8; 4]);\n\
        pub struct Pair {\n\
            pub tag: u8,\n\
            pub value: u32,\n\
        }\n\
        pub fn make_pair(tag: u8, value: u32) -> Pair {\n\
            Pair { tag, value }\n\
        }\n\
        pub fn pair_tag(p: &Pair) -> u8 {\n\
            p.tag\n\
        }\n\
        pub fn digest_byte(d: &Digest, i: u8) -> u8 {\n\
            d.0[(i & 3) as usize]\n\
        }\n\
        pub fn digests_differ(a: &Digest, b: &Digest) -> bool {\n\
            *a != *b\n\
        }\n";
    let cap = Capture::new(lib);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "struct/index fixture crate should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::digests_differ")
            .contains(&"call_ne".into())
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.index"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.arrayEq"), "{lean}");

    // Under `panic=unwind`, `drop(_2)` keeps an unwind edge to a cleanup
    // `resume` block, and cleanup blocks stay refused.
    let drop_src = b"pub fn first<T>(x: T, _y: T) -> T {\n    x\n}\n";
    let unwind = Capture::new(drop_src);
    let out = unwind
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"first","args":["u8"]}"#)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(status(&out).to_string().contains("cleanup block"), "{out:?}");
    unwind.assert_no_capture_artifacts();
    let drop = Capture::new(drop_src);
    let out = drop
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"first","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "drop fixture instantiation should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(drop.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.goto"), "{lean}");
    assert!(!lean.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean}");
}

#[test]
fn exclude_trait_captures_unreferenced_impls_and_nested_defs_in_crate_scope() {
    let source = b"\
        #[derive(Debug)]\n\
        pub enum Code { Ok, Err }\n\
        impl core::fmt::Display for Code {\n\
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                const PAD: usize = 1;\n\
                let tag = || const { PAD + 1 };\n\
                let _ = tag();\n\
                match self {\n\
                    Code::Ok => f.write_str(\"ok\"),\n\
                    Code::Err => f.write_str(\"err\"),\n\
                }\n\
            }\n\
        }\n\
        impl core::error::Error for Code {}\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .expect("capture crate with excluded traits");
    assert!(
        output.status.success(),
        "expected capture success:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(
        manifest["program"]["scope"],
        serde_json::json!({
            "kind": "crate",
            "excluded_traits": [
                "core::error::Error",
                "core::fmt::Debug",
                "core::fmt::Display",
            ]
        })
    );
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 1, "{manifest}");
    assert_eq!(manifest["selected"][0]["path"], "zero");

    let census = manifest["census"].as_array().unwrap();
    let excluded: Vec<&Value> = census
        .iter()
        .filter(|item| item.get("excluded_by").is_some())
        .collect();
    assert!(
        excluded.len() >= 6,
        "expected derived Debug, Display + fmt + nested const/closure/inline-const, and Error impls in census: {excluded:?}"
    );
    for item in &excluded {
        assert_eq!(item["selected"], false, "excluded item must not be selected: {item}");
    }
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Debug"),
        "missing Debug exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display"
            && i["path"].as_str().unwrap().contains("fmt")),
        "missing Display::fmt exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display"
            && i["kind"] == "Closure"),
        "missing nested closure exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::fmt::Display"
            && (i["kind"] == "InlineConst"
                || i["kind"].as_str().is_some_and(|k| k.starts_with("Const")))),
        "missing nested const exclusion: {excluded:?}"
    );
    assert!(
        excluded.iter().any(|i| i["excluded_by"] == "core::error::Error"),
        "missing Error exclusion: {excluded:?}"
    );

    // Without `--exclude-trait`, crate scope omits `excluded_traits` and
    // `excluded_by`.
    let plain = Capture::new(b"pub fn zero() -> u64 { 0 }\n");
    let plain_out = plain.command().arg("--scope=crate").output().unwrap();
    assert!(plain_out.status.success(), "{plain_out:?}");
    let plain_manifest = plain.manifest();
    assert_eq!(plain_manifest["program"]["scope"], serde_json::json!({"kind": "crate"}));
    for item in plain_manifest["census"].as_array().unwrap() {
        assert!(item.get("excluded_by").is_none(), "unexpected excluded_by: {item}");
    }
}

#[test]
fn exclude_trait_refuses_direct_transitive_and_default_method_references() {
    // Direct call to `<E as Display>::fmt`.
    let direct = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          pub fn calls_display(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Display>::fmt(e, f)\n\
          }\n",
    );
    let out = direct
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("direct Display::fmt call", &direct, &out, "excluded");
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");

    // Transitive call through an unexported helper.
    let transitive = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          fn helper(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Display>::fmt(e, f)\n\
          }\n\
          pub fn entry(e: &E, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              helper(e, f)\n\
          }\n",
    );
    let out = transitive
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("transitive Display::fmt call", &transitive, &out, "excluded");

    // Inherited default method `<E as core::error::Error>::source` on an empty
    // impl.
    let inherited = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"a\")\n\
              }\n\
          }\n\
          impl core::error::Error for E {}\n\
          pub fn check_source(e: &E) -> bool {\n\
              <E as core::error::Error>::source(e).is_none()\n\
          }\n",
    );
    let out = inherited
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .unwrap();
    assert_refused("inherited Error::source call", &inherited, &out, "excluded");
    assert!(status(&out).to_string().contains("core::error::Error"), "{out:?}");
}

#[test]
fn exclude_trait_refuses_fn_ptr_const_and_dyn_unsize_references() {
    // Fn-ptr reification of `<E as Debug>::fmt`.
    let fn_ptr = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub fn take_ptr() -> fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
              <E as core::fmt::Debug>::fmt\n\
          }\n",
    );
    let out = fn_ptr
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("fn-ptr reification", &fn_ptr, &out, "excluded");

    // Fn-item reference inside a verified const item (CTFE MIR).
    let const_ref = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = { let _ = <E as core::fmt::Debug>::fmt; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = const_ref
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("const fn-item reference", &const_ref, &out, "excluded");

    // Unsize coercion to `&dyn core::fmt::Debug`.
    let dyn_ref = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub fn as_dyn(e: &E) -> &dyn core::fmt::Debug {\n\
              e\n\
          }\n",
    );
    let out = dyn_ref
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("dyn Debug unsize coercion", &dyn_ref, &out, "excluded");

    // Unsize coercion to a subtrait `&dyn SubDebug` whose supertrait is
    // `Debug`.
    let supertrait_dyn = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub trait SubDebug: core::fmt::Debug {}\n\
          impl SubDebug for E {}\n\
          pub fn as_sub(e: &E) -> &dyn SubDebug {\n\
              e\n\
          }\n",
    );
    let out = supertrait_dyn
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("dyn SubDebug supertrait unsize", &supertrait_dyn, &out, "excluded");
}

#[test]
fn exclude_trait_refuses_non_allowlisted_select_spoof_and_unsafe_nested_items() {
    // Non-allowlisted traits are refused.
    for bad_trait in ["core::clone::Clone", "core::ops::Drop"] {
        let fixture = Capture::new(b"pub fn zero() -> u64 { 0 }\n");
        let out = fixture
            .command()
            .args(["--scope=crate", "--exclude-trait", bad_trait])
            .output()
            .unwrap();
        assert_refused(bad_trait, &fixture, &out, "not in the closed --exclude-trait allowlist");
    }

    // `--select` and `--instantiate` with `--exclude-trait` are refused.
    let sel_fixture = Capture::new(b"pub fn selected() -> u64 { 0 }\n");
    let out = sel_fixture
        .selected_command()
        .arg("--exclude-trait=core::fmt::Debug")
        .output()
        .unwrap();
    assert_refused("--select + --exclude-trait", &sel_fixture, &out, "--scope crate");

    let inst_fixture = Capture::new(b"pub fn poly<T>(x: T) -> T { x }\n");
    let out = inst_fixture
        .command()
        .args([
            "--instantiate={\"path\":\"poly\",\"args\":[\"u64\"]}",
            "--exclude-trait=core::fmt::Debug",
        ])
        .output()
        .unwrap();
    assert_refused("--instantiate + --exclude-trait", &inst_fixture, &out, "--scope crate");

    // Local look-alike `core::fmt::Debug` trait is NOT matched by diagnostic
    // item.
    let spoof = Capture::new(
        b"pub mod core {\n\
              pub mod fmt {\n\
                  pub trait Debug { fn bad(&self) -> fn(); }\n\
              }\n\
          }\n\
          pub enum S { A }\n\
          impl crate::core::fmt::Debug for S {\n\
              fn bad(&self) -> fn() { spoof_target }\n\
          }\n\
          fn spoof_target() {\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = spoof
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("local Debug trait spoof", &spoof, &out, "unsupported type: Binder { value: fn()");

    // Crate-wide escape hatches nested inside an excluded impl stay refused.
    let smuggled_export = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[unsafe(no_mangle)]\n\
                  pub fn smuggled() -> u64 { 0 }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = smuggled_export
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("smuggled no_mangle inside excluded impl", &smuggled_export, &out, "smuggled");
    assert!(status(&out).to_string().contains("NO_MANGLE"), "{out:?}");

    // Nested `static` (including `#[used] static`) inside an excluded impl
    // stays required and fails closed.
    let nested_static = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[used]\n\
                  static KEEP: u64 = 1;\n\
                  let _ = KEEP;\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_static
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("nested #[used] static inside excluded impl", &nested_static, &out, "KEEP");
    assert!(status(&out).to_string().contains("Static"), "{out:?}");

    // Negative trait impl of an excluded trait stays refused by
    // `admit_safe_impl`. `negative_impls` must be explicitly allowed so the
    // capture gets past the feature allowlist and reaches that refusal.
    let neg_impl = Capture::new(
        b"#![feature(negative_impls)]\n\
          pub enum S { A }\n\
          impl !core::fmt::Display for S {}\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = neg_impl
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Display",
            "--allow-unstable-feature=negative_impls",
        ])
        .output()
        .unwrap();
    assert_refused("negative excluded trait impl", &neg_impl, &out, "negative polarity");
    // Without the opt-in, the feature allowlist refuses the crate first.
    let out = neg_impl
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "negative excluded trait impl without opt-in",
        &neg_impl,
        &out,
        "#![feature(negative_impls)] is unsupported",
    );
}

#[test]
fn exclude_trait_keeps_unsafe_and_asm_items_required() {
    // Excluded code is never extracted, so an excluded impl must not be able
    // to act without a call edge. Inline assembly can register a pre-`main`
    // constructor in `.init_array`; such an item stays required and fails
    // closed instead of being silently excluded.
    let init_array_asm = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  unsafe {\n\
                      core::arch::asm!(\n\
                          \".pushsection .init_array,\\\"aw\\\"\",\n\
                          \".quad 2f\",\n\
                          \".popsection\",\n\
                          \"2:\",\n\
                      );\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = init_array_asm
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "init_array asm inside excluded impl",
        &init_array_asm,
        &out,
        "<S as core::fmt::Display>::fmt",
    );

    // A user-written `unsafe` block keeps the method required.
    let unsafe_block = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  let _ = unsafe { core::mem::transmute::<u8, i8>(1) };\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = unsafe_block
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "unsafe block inside excluded impl",
        &unsafe_block,
        &out,
        "<S as core::fmt::Debug>::fmt",
    );

    // A nested naked function needs no `unsafe` block around `naked_asm!`, so
    // the inline-assembly check alone keeps it required.
    let naked_asm = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[unsafe(naked)]\n\
                  extern \"C\" fn tramp() { core::arch::naked_asm!(\"ret\") }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = naked_asm
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("naked_asm fn inside excluded impl", &naked_asm, &out, "tramp");

    // A nested `unsafe fn` may perform unsafe operations without an `unsafe`
    // block, so its signature alone keeps it required (here it then fails
    // for its own reason, a function-pointer return).
    let unsafe_fn = Capture::new(
        b"pub enum S { A }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  #[allow(dead_code)]\n\
                  unsafe fn poke() -> fn() { panic!() }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = unsafe_fn
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused("unsafe fn inside excluded impl", &unsafe_fn, &out, "poke");

    // `format_args!` lowering emits compiler-generated `unsafe` blocks; they
    // do not block exclusion.
    let format_args = Capture::new(
        b"pub struct P(pub u8);\n\
          impl core::fmt::Display for P {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  write!(f, \"{:>4}\", self.0)\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = format_args
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "format_args inside excluded impl: {out:?}");
}

#[test]
fn exclude_trait_refuses_descendants_of_nested_impls_for_their_own_reason() {
    // Nested trait impl inside `<S as Display>::fmt`: its method must remain
    // required and fail for its own reason (not silently excluded).
    let nested_trait_impl = Capture::new(
        b"pub enum S { A }\n\
          pub trait Api { fn m(&self) -> u64; }\n\
          impl core::fmt::Display for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl Api for u64 {\n\
                      fn m(&self) -> u64 {\n\
                          unsafe { *(*self as usize as *const u64) }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_trait_impl
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "nested trait impl inside Display",
        &nested_trait_impl,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");

    // Nested inherent impl inside `<S as Debug>::fmt`: its method must remain
    // required and fail for its own reason.
    let nested_inherent = Capture::new(
        b"pub enum S { A }\n\
          pub enum T { B }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl T {\n\
                      pub fn evil(&self) -> u64 {\n\
                          unsafe { *(8usize as *const u64) }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_inherent
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "nested inherent impl inside Debug",
        &nested_inherent,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");

    // Nested `Drop` impl inside `<S as Debug>::fmt`: its `drop` method must
    // remain required and fail for its own reason.
    let nested_drop = Capture::new(
        b"pub enum S { A }\n\
          pub enum K { C }\n\
          impl core::fmt::Debug for S {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  impl Drop for K {\n\
                      fn drop(&mut self) {\n\
                          unsafe { *(8usize as *mut u64) = 0; }\n\
                      }\n\
                  }\n\
                  f.write_str(\"s\")\n\
              }\n\
          }\n\
          pub fn zero() -> u64 { 0 }\n",
    );
    let out = nested_drop
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused(
        "nested Drop impl inside Debug",
        &nested_drop,
        &out,
        "mixes reference and raw-pointer locals",
    );
    assert!(!status(&out).to_string().contains("excluded"), "{out:?}");
}

#[test]
fn exclude_trait_refuses_nonlocal_callee_predicates_and_promoted_mir() {
    // Non-local `FnDef` (`DebugSet::entries`) whose elaborated predicates
    // require `E: core::fmt::Debug` fails closed with the trait-bound
    // diagnostic.
    let nonlocal_pred = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = { let _ = core::fmt::DebugSet::entries::<E, Option<E>>; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_pred
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("non-local DebugSet::entries Debug bound", &nonlocal_pred, &out, "trait bound");
    assert!(status(&out).to_string().contains("core::fmt::Debug"), "{out:?}");

    // Non-local trait method (`ToString::to_string`) whose own predicates
    // only require `E: ToString`, but which resolves through the blanket
    // `impl<T: Display + ?Sized> ToString for T`, fails closed on the
    // resolved impl's `Display` bound.
    let nonlocal_blanket = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"e\")\n\
              }\n\
          }\n\
          pub const C: u64 = { let _ = <E as std::string::ToString>::to_string; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_blanket
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "non-local ToString blanket impl Display bound",
        &nonlocal_blanket,
        &out,
        "trait bound",
    );
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");

    // Non-local trait method (`ToString::to_string`) whose own predicates
    // only require `E: ToString`, but which resolves through the blanket
    // `impl<T: Display + ?Sized> ToString for T`, fails closed on the
    // resolved impl's `Display` bound.
    let nonlocal_blanket = Capture::new(
        b"pub enum E { A }\n\
          impl core::fmt::Display for E {\n\
              fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.write_str(\"e\")\n\
              }\n\
          }\n\
          pub const C: u64 = { let _ = <E as std::string::ToString>::to_string; 42 };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = nonlocal_blanket
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Display"])
        .output()
        .unwrap();
    assert_refused(
        "non-local ToString blanket impl Display bound",
        &nonlocal_blanket,
        &out,
        "trait bound",
    );
    assert!(status(&out).to_string().contains("core::fmt::Display"), "{out:?}");


    // Promoted constant body referencing an excluded impl item fails closed
    // via `tcx.promoted_mir`.
    let promoted_const = Capture::new(
        b"#[derive(Debug)]\n\
          pub enum E { A }\n\
          pub const C: u64 = {\n\
              let _r: &'static fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result =\n\
                  &(<E as core::fmt::Debug>::fmt\n\
                      as fn(&E, &mut core::fmt::Formatter<'_>) -> core::fmt::Result);\n\
              42\n\
          };\n\
          pub fn zero() -> u64 { C }\n",
    );
    let out = promoted_const
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_refused("promoted MIR excluded item", &promoted_const, &out, "promoted");
    assert!(status(&out).to_string().contains("excluded"), "{out:?}");
}

#[test]
fn profile_v2_captures_unit_tuple_aggregate() {
    let fixture = Capture::new(
        b"pub fn make_unit() -> () {\n\
              let x: () = ();\n\
              x\n\
          }\n\
          pub fn write_unit(p: &mut ()) {\n\
              *p = ();\n\
          }\n\
          pub fn tuple_with_unit(x: u32) -> (u32, ()) {\n\
              (x, ())\n\
          }\n\
          pub fn option_unit(b: bool) -> Option<()> {\n\
              if b { Some(()) } else { None }\n\
          }\n\
          pub fn array_unit() -> [(); 2] {\n\
              [(), ()]\n\
          }\n",
    );
    let out = fixture
        .command()
        .args(["--scope=crate", "--panic=abort"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.Rvalue.aggregateTuple [])"), "{lean}");
}

#[test]
fn profile_v2_admits_sysroot_wrapping_and_unchecked_arith_while_preserving_v1() {
    // Pure scalar `wrapping_add` remains Profile v1 with `sysrootCall`.
    let v1_fixture = Capture::new(
        b"pub fn selected(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n",
    );
    let v1_out = v1_fixture.selected_command().output().unwrap();
    assert!(v1_out.status.success(), "{v1_out:?}");
    assert_eq!(v1_fixture.manifest()["program"]["mir_profile_version"], 1);
    let v1_lean = v1_fixture.lean_source();
    assert!(
        v1_lean.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && v1_lean.contains("Trusted.MirAst.SysrootNumKind.wrappingAdd"),
        "{v1_lean}"
    );

    // Profile v2 bodies (references + multi-element tuples) calling
    // `wrapping_{add,sub,mul}` and `unchecked_{add,sub,mul}` across widths
    // capture as Profile v2 using `sysrootCall` (preserving `instance_mir`
    // shape verification).
    let v2_fixture = Capture::new(
        b"pub fn wrapping_ops(a: &u64, b: &u64) -> (u64, u64, u64) {\n\
              ((*a).wrapping_add(*b), (*a).wrapping_sub(*b), (*a).wrapping_mul(*b))\n\
          }\n\
          pub fn wrapping_i32_u8(a: &i32, b: &i32, c: &u8, d: &u8) -> (i32, u8) {\n\
              ((*a).wrapping_add(*b), (*c).wrapping_mul(*d))\n\
          }\n\
          pub unsafe fn unchecked_ops(a: &u64, b: &u64) -> (u64, u64, u64) {\n\
              unsafe {\n\
                  ((*a).unchecked_add(*b), (*a).unchecked_sub(*b), (*a).unchecked_mul(*b))\n\
              }\n\
          }\n",
    );
    let v2_out = v2_fixture
        .command()
        .args(["--scope=crate", "--panic=abort"])
        .output()
        .unwrap();
    assert!(v2_out.status.success(), "{v2_out:?}");
    assert_eq!(v2_fixture.manifest()["program"]["mir_profile_version"], 2);
    let v2_lean = v2_fixture.lean_source();
    for needle in [
        "Trusted.MirAst.TerminatorKind.sysrootCall",
        "Trusted.MirAst.SysrootNumKind.wrappingAdd",
        "Trusted.MirAst.SysrootNumKind.wrappingSub",
        "Trusted.MirAst.SysrootNumKind.wrappingMul",
        "Trusted.MirAst.SysrootNumKind.uncheckedAdd",
        "Trusted.MirAst.SysrootNumKind.uncheckedSub",
        "Trusted.MirAst.SysrootNumKind.uncheckedMul",
    ] {
        assert!(v2_lean.contains(needle), "missing {needle} in:\n{v2_lean}");
    }
}

#[test]
fn profile_v2_captures_default_ref_int_unit_partial_eq_and_ordering_aggregates() {
    let fixture = Capture::new(
        b"pub fn defaults() -> (u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool) {\n\
              (\n\
                  u8::default(), u16::default(), u32::default(), u64::default(),\n\
                  u128::default(), usize::default(), i8::default(), i16::default(),\n\
                  i32::default(), i64::default(), i128::default(), isize::default(),\n\
                  bool::default(),\n\
              )\n\
          }\n\
          pub fn ref_int_eq_ne(a: &u32, b: &u32, c: &i16, d: &i16) -> (bool, bool) {\n\
              (a == b, c != d)\n\
          }\n\
          pub fn unit_eq_ne(a: (), b: ()) -> (bool, bool) {\n\
              (a == b, a != b)\n\
          }\n\
          pub fn make_ordering(x: u8, y: u8) -> core::cmp::Ordering {\n\
              if x < y {\n\
                  core::cmp::Ordering::Less\n\
              } else if x > y {\n\
                  core::cmp::Ordering::Greater\n\
              } else {\n\
                  core::cmp::Ordering::Equal\n\
              }\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "Core calls and Ordering aggregates should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i8 false)",
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false)",
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize true)",
        "Trusted.MirAst.CoreCallOp.defaultVal Trusted.MirAst.MirTy.bool",
        "Trusted.MirAst.CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i32 false false",
        "Trusted.MirAst.CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i16 true true",
        "Trusted.MirAst.CoreCallOp.unitPartialEq false",
        "Trusted.MirAst.CoreCallOp.unitPartialEq true",
        "Trusted.MirAst.Rvalue.aggregateOrdering 255",
        "Trusted.MirAst.Rvalue.aggregateOrdering 0",
        "Trusted.MirAst.Rvalue.aggregateOrdering 1",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
}

#[test]
fn profile_v2_refuses_unmodeled_default_partial_eq_nested_refs_and_local_ordering() {
    // A user `Default` impl is an ordinary crate-local call, and a local enum
    // named `Ordering` is a fieldless enum, not `core::cmp::Ordering`: both
    // capture, the latter as `Rvalue.aggregateAdtEnum` at its own `.enum`
    // type rather than as `Rvalue.aggregateOrdering`.
    let captured_cases: &[(&str, &[u8])] = &[
        (
            "user_impl_default",
            b"#[repr(u8)]\n\
              #[derive(Copy, Clone)]\n\
              pub enum Mode { Zero = 0, One = 1 }\n\
              impl Default for Mode { fn default() -> Self { Mode::Zero } }\n\
              pub fn selected() -> Mode { Mode::default() }\n",
        ),
        (
            "local_ordering_lookalike_aggregate",
            b"#[repr(i8)]\n\
              pub enum Ordering { Less = -1, Equal = 0, Greater = 1 }\n\
              pub fn selected() -> Ordering { Ordering::Less }\n",
        ),
    ];
    for (name, source) in captured_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("Rvalue.aggregateAdtEnum"), "{name}: {lean}");
        assert!(!lean.contains("Rvalue.aggregateOrdering"), "{name}: {lean}");
    }
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "char_default",
            b"pub fn selected() -> char { char::default() }\n",
            "unsupported Default type Char",
        ),
        (
            "ref_bool_partial_eq",
            b"pub fn selected(a: &bool, b: &bool) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "ref_unit_partial_eq",
            b"pub fn selected(a: &(), b: &()) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "mut_ref_int_partial_eq",
            b"pub fn selected(a: &mut u32, b: &mut u32) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "mixed_ref_int_partial_eq",
            b"pub fn selected(a: &u32, b: &mut u32) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "nested_ref_signature_param",
            b"pub fn selected(a: &&u32) -> u32 { **a }\n",
            "nested `&&T` reference",
        ),
        (
            "nested_ref_signature_return",
            b"pub fn selected<'a>(a: &'a &'a u32) -> &'a &'a u32 { a }\n",
            "nested `&&T` reference",
        ),
        (
            "option_nested_ref",
            b"pub fn selected(a: &u32) -> bool {\n\
                  let o: Option<&&u32> = Some(&a);\n\
                  o.is_some()\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "triple_ref_int",
            b"pub fn selected(a: &u32) -> u32 {\n\
                  let r: &&u32 = &a;\n\
                  let rr: &&&u32 = &r;\n\
                  ***rr\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn whole_crate_admits_struct_and_enum_consts_and_refuses_invalid_consts() {
    // Struct-typed `AssocConst` / `Const` items, shaped like ebpf_core's
    // `#[repr(transparent)] MapFlags(u32)` bitflags, a struct-of-struct
    // const, an array-of-struct const, and non-heap payload-enum consts
    // (both byte-imaged and zero-sized) are all admitted in crate scope.
    let fixture = Capture::new(
        b"#[repr(transparent)]\n\
          pub struct Flags(u32);\n\
          impl Flags {\n\
              pub const A: Self = Self(1 << 0);\n\
              pub const B: Self = Self(1 << 1);\n\
              const ALL: u32 = Self::A.0 | Self::B.0;\n\
              pub const fn all() -> Self { Self(Self::ALL) }\n\
              pub const fn bits(&self) -> u32 { self.0 }\n\
          }\n\
          pub struct Pair { pub lo: Flags, pub hi: Flags }\n\
          pub const PAIR: Pair = Pair { lo: Flags::A, hi: Flags::B };\n\
          pub const TABLE: [Flags; 2] = [Flags::A, Flags::B];\n\
          pub fn table_bits(i: usize) -> u32 { if i < 2 { TABLE[i].0 } else { 0 } }\n\
          #[repr(u8)]\n\
          pub enum Kind { Unknown = 10, Known(u32) = 20 }\n\
          pub const KIND_NONE: Kind = Kind::Unknown;\n\
          pub const KIND_FIVE: Kind = Kind::Known(5);\n\
          pub const RES_OK: Result<u32, u8> = Ok(7);\n\
          pub enum ZstPayload { Only(()) }\n\
          pub const ZST_PAYLOAD: ZstPayload = ZstPayload::Only(());\n\
          pub fn use_consts() -> u32 {\n\
              let _ = ZST_PAYLOAD;\n\
              let a = match KIND_NONE { Kind::Unknown => 1, Kind::Known(x) => x };\n\
              let b = match KIND_FIVE { Kind::Unknown => 0, Kind::Known(x) => x };\n\
              let c = match RES_OK { Ok(x) => x, Err(_) => 0 };\n\
              a + b + c\n\
          }\n",
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let census = manifest["census"].as_array().unwrap();
    for (path, kind) in [
        ("Flags::A", "AssocConst"),
        ("Flags::B", "AssocConst"),
        ("Flags::ALL", "AssocConst"),
        ("PAIR", "Const"),
        ("TABLE", "Const"),
        ("KIND_NONE", "Const"),
        ("KIND_FIVE", "Const"),
        ("RES_OK", "Const"),
        ("ZST_PAYLOAD", "Const"),
    ] {
        let item = census
            .iter()
            .find(|item| item["path"] == path)
            .unwrap_or_else(|| panic!("{path} missing from census: {manifest}"));
        assert!(item["kind"].as_str().unwrap().starts_with(kind), "{item}");
        assert_eq!(item["required"], true, "{item}");
        assert_eq!(item["selected"], true, "{item}");
    }
    assert!(manifest["unsupported"].as_array().unwrap().is_empty(), "{manifest}");

    // Negatives stay fail-closed: an interior-mutable (`Cell`) struct const,
    // a `&'static` const whose value carries provenance, and a heap-owning
    // payload-enum const.
    for (name, source, expected) in [
        (
            "interior_mutable_const",
            b"use core::cell::Cell;\n\
              pub struct Counter { pub n: Cell<u32> }\n\
              pub const COUNTER: Counter = Counter { n: Cell::new(0) };\n"
                .as_slice(),
            "interior-mutable or unsafe-field constant type Counter is unsupported",
        ),
        (
            "static_ref_const",
            b"pub struct Wrap(pub u32);\n\
              pub const REF: &'static Wrap = &Wrap(7);\n"
                .as_slice(),
            "unsupported constant type &'{erased} Wrap",
        ),
        (
            "heap_enum_const",
            b"pub enum HeapEnum { Empty, Owned(Vec<u8>) }\n\
              pub const HEAP_ENUM: HeapEnum = HeapEnum::Owned(Vec::new());\n\
              pub fn read_heap_const() -> HeapEnum { HEAP_ENUM }\n"
                .as_slice(),
            "payload enum constant must select a heap-free owned variant",
        ),
        (
            "heap_struct_const",
            b"pub struct HeapStruct(pub Vec<u8>);\n\
              pub const HEAP_STRUCT: HeapStruct = HeapStruct(Vec::new());\n\
              pub fn read_heap_struct() -> HeapStruct { HEAP_STRUCT }\n"
                .as_slice(),
            "owning a heap buffer is unsupported",
        ),
        (
            "unused_heap_enum_const",
            b"pub enum HeapEnum { Empty, Owned(Vec<u8>) }\n\
              pub const HEAP_ENUM_UNUSED: HeapEnum = HeapEnum::Empty;\n"
                .as_slice(),
            "unsupported constant type",
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let matched = failure["unsupported"]
            .as_array()
            .unwrap()
            .iter()
            .any(|entry| {
                let path = entry["path"].as_str().unwrap_or("");
                let path_ok = match name {
                    "interior_mutable_const" => path == "COUNTER",
                    "static_ref_const" => path == "REF",
                    "unused_heap_enum_const" => path == "HEAP_ENUM_UNUSED",
                    "heap_struct_const" => path == "HEAP_STRUCT" || path == "read_heap_struct",
                    _ => path == "HEAP_ENUM" || path == "read_heap_const",
                };
                path_ok && entry["reason"].as_str().unwrap_or("").contains(expected)
            });
        assert!(matched, "{name}: expected refusal containing {expected:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `Drop` of heap-owning places runs the modeled drop glue: `Vec` and `Box`
/// locals, a tuple holding a `Vec`, owned data nesting handles (an
/// `Option<Vec<u8>>`, a `Vec<Vec<u8>>`, and a struct with `Vec` and
/// `Box<[u8]>` fields), and `*v = ...` through `&mut Vec<u8>` (whose old
/// value is dropped through the reference). A conditional drop
/// after a possible move is already lowered by drop elaboration to an
/// explicit boolean flag local and `SwitchInt`, and a moved-out local is never
/// dropped again.
#[test]
fn profile_v2_captures_heap_owning_drop_glue() {
    let src = b"\
        pub fn vec_build_and_drop() -> usize {\n\
            let mut v: Vec<u8> = Vec::with_capacity(4);\n\
            v.push(1);\n\
            v.len()\n\
        }\n\
        pub fn consume(v: Vec<u8>) -> usize { v.len() }\n\
        pub fn maybe_consume(b: bool) -> usize {\n\
            let v: Vec<u8> = Vec::new();\n\
            if b { consume(v); }\n\
            0\n\
        }\n\
        pub fn moved_out() -> usize {\n\
            let v: Vec<u8> = Vec::new();\n\
            let w = v;\n\
            w.len()\n\
        }\n\
        pub fn reassign(v: &mut Vec<u8>) { *v = Vec::new(); }\n\
        pub fn box_drop() -> u8 { let b = Box::new(1u8); *b }\n\
        pub fn box_slice_drop(b: Box<[u8]>) -> usize { b.len() }\n\
        pub fn tuple_with_vec() -> u8 {\n\
            let t: (Vec<u8>, u8) = (Vec::new(), 1);\n\
            t.1\n\
        }\n\
        pub fn option_vec_drop(_o: Option<Vec<u8>>) {}\n\
        pub fn nested_vec_drop(_v: Vec<Vec<u8>>) {}\n\
        pub struct S { pub v: Vec<u8>, pub b: Box<[u8]> }\n\
        pub fn struct_drop(_s: S) {}\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "heap-owning Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    let drops = |identity: &str| {
        body_terminator_kinds(&manifest, identity)
            .iter()
            .filter(|kind| *kind == "drop")
            .count()
    };
    for identity in [
        "rust-path-v1::vec_build_and_drop",
        "rust-path-v1::consume",
        "rust-path-v1::maybe_consume",
        "rust-path-v1::reassign",
        "rust-path-v1::box_drop",
        "rust-path-v1::box_slice_drop",
        "rust-path-v1::tuple_with_vec",
        "rust-path-v1::option_vec_drop",
        "rust-path-v1::nested_vec_drop",
        "rust-path-v1::struct_drop",
    ] {
        assert_eq!(drops(identity), 1, "{identity}: {manifest}");
    }
    // `v` is moved into `w`, so only `w` is dropped.
    assert_eq!(drops("rust-path-v1::moved_out"), 1, "{manifest}");
    // The drop of `v` after `if b { consume(v) }` is guarded by a drop flag.
    let maybe = body_terminator_kinds(&manifest, "rust-path-v1::maybe_consume");
    assert!(
        maybe.iter().filter(|kind| *kind == "switch_int").count() >= 2,
        "{maybe:?}"
    );
    let lean = cap.lean_source();
    assert!(
        lean.contains(
            "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
             [Trusted.MirAst.ProjectionElem.deref])"
        ),
        "{lean}"
    );
}

/// `Drop` of projected and dereferenced places: the drop half of
/// `s.v = ...` through `&mut S` (`drop((*_1).0)`), of `*e = ...` through
/// `&mut E` for a payload enum (`drop(*_1)`), and of `a[i] = ...` and
/// `r.regs[i] = ...` through references to arrays of handles
/// (`drop((*_1)[_2])`, `drop((*_1).0[_2])`), after their bounds check, and of
/// `s.v = ...` and `r.regs[i] = ...` on locals (`drop(_1.0)`,
/// `drop(_1.0[_2])`). (A tuple whose field has drop glue owns a heap handle
/// and is lowered to a struct, whose partial move is refused at the move, so a
/// tuple-field `Drop` is covered by the `ir` unit test instead.)
#[test]
fn profile_v2_captures_projected_and_deref_drops() {
    let src = b"\
        pub struct S { pub v: Vec<u8>, pub n: u32 }\n\
        pub fn clear(s: &mut S) { s.v = Vec::new(); }\n\
        pub enum E { A(Vec<u8>), B }\n\
        pub fn set(e: &mut E, v: E) { *e = v; }\n\
        pub fn set_elem(a: &mut [Vec<u8>; 2], i: usize) { a[i] = Vec::new(); }\n\
        pub struct R { pub regs: [Vec<u8>; 2] }\n\
        pub fn set_reg(r: &mut R, i: usize) { r.regs[i] = Vec::new(); }\n\
        pub fn clear_local(mut s: S) -> S { s.v = Vec::new(); s }\n\
        pub fn set_local_reg(mut r: R, i: usize) -> R { r.regs[i] = Vec::new(); r }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "projected Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    for identity in [
        "rust-path-v1::clear",
        "rust-path-v1::set",
        "rust-path-v1::set_elem",
        "rust-path-v1::set_reg",
        "rust-path-v1::clear_local",
        "rust-path-v1::set_local_reg",
    ] {
        let kinds = body_terminator_kinds(&manifest, identity);
        assert!(kinds.iter().any(|kind| *kind == "drop"), "{identity}: {kinds:?}");
    }
    let lean = cap.lean_source();
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
}

/// Partial moves out of struct locals: `s.v` out of a local `S`, and the
/// nested `o.s.v` out of a local `O`, move the field out of the local's stack
/// allocation (`moveLocalPlaceV2`); the remaining fields are dropped in
/// place (`drop(_1.1)` style). A variant field (`(p.t as B).1`) is moved out
/// of a local `P` the same way, and the variant's other field is dropped in
/// place. A variant field of a tuple temporary (`(_t.1 as Some).0`, from a
/// `match` on `(x, o)`) is moved out of the tuple's value
/// (`moveTuplePathV2`).
#[test]
fn profile_v2_captures_struct_partial_moves() {
    let src = b"\
        pub struct S { pub v: Vec<u8>, pub w: Vec<u8> }\n\
        pub fn take(s: S) -> Vec<u8> { s.v }\n\
        pub struct O { pub s: S, pub n: u32 }\n\
        pub fn take_nested(o: O) -> Vec<u8> { o.s.v }\n\
        pub enum T { A(u32), B(Box<u8>, Vec<u8>) }\n\
        pub struct P { pub t: T, pub n: u32 }\n\
        pub fn take_variant(p: P) -> Vec<u8> {\n\
            match p.t { T::B(_, v) => v, T::A(_) => Vec::new() }\n\
        }\n\
        pub struct A { pub x: u32, pub y: u64 }\n\
        pub fn take_tuple(x: u32, o: Option<A>) -> u32 {\n\
            match (x, o) { (_, Some(a)) => a.x, (y, None) => y }\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "struct partial move capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    let needle = "Trusted.MirAst.ProjectionElem.downcast 1";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "(Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
}

/// Drop glue the model does not run is refused: a `Drop` impl on a type that
/// the type fragment otherwise admits (a fieldless enum), alone or in a
/// tuple, or on a struct owning a `Vec`.
#[test]
fn profile_v2_refuses_unmodeled_drop_glue() {
    for (name, source, needle) in [
        (
            "enum-drop-impl",
            "pub enum E { A }\n\
             impl Drop for E { fn drop(&mut self) {} }\n\
             pub fn selected(_e: E) {}\n",
            "Drop of a type with a Drop impl",
        ),
        (
            "tuple-enum-drop-impl",
            "pub enum E { A }\n\
             impl Drop for E { fn drop(&mut self) {} }\n\
             pub fn selected(t: (E, u8)) -> u8 { t.1 }\n",
            "Drop of a type with a Drop impl",
        ),
        (
            "heap-struct-drop-impl",
            "pub struct S { pub v: Vec<u8> }\n\
             impl Drop for S { fn drop(&mut self) {} }\n\
             pub fn selected(_s: S) {}\n",
            "structs with a Drop impl are unsupported",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture
            .selected_command()
            .arg("--panic=abort")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_core_scalar_ops_and_slice_get_unchecked_int_slices() {
    let src = b"\
        pub fn core_scalar_and_layout(a: u64, b: i16, c: u16, d: u64, e: [u8; 2], f: [u8; 4], sh: u32) -> (u32, u32, u32, u32, u16, u64, u64, Option<u64>, Option<i16>, (u64, bool), (i64, bool), usize, usize, usize, u16, i32) {\n\
            let o1 = a.count_ones();\n\
            let o2 = b.count_ones();\n\
            let z1 = a.trailing_zeros();\n\
            let z2 = b.trailing_zeros();\n\
            let p2 = c.next_power_of_two();\n\
            let nm = d.next_multiple_of(8);\n\
            let dc = d.div_ceil(8);\n\
            let cs_u = a.checked_shl(sh);\n\
            let cs_i = b.checked_shl(sh);\n\
            let om_u = a.overflowing_mul(d);\n\
            let sa = b as i64;\n\
            let om_i = sa.overflowing_mul(3);\n\
            let sz_opt = core::mem::size_of::<Option<u64>>();\n\
            let sz_slice_ref = core::mem::size_of::<&[u16]>();\n\
            let sz_arr = core::mem::size_of::<[u8; 4]>();\n\
            let from_u = u16::from_le_bytes(e);\n\
            let from_i = i32::from_le_bytes(f);\n\
            (o1, o2, z1, z2, p2, nm, dc, cs_u, cs_i, om_u, om_i, sz_opt, sz_slice_ref, sz_arr, from_u, from_i)\n\
        }\n\
        pub unsafe fn core_slice_get_unchecked<'a>(s16: &'a [u16], s32: &'a [i32], idx: usize, start: usize, end: usize) -> (&'a [u16], &'a [u16], &'a [i32], &'a u16) {\n\
            let p1 = unsafe { s16.get_unchecked(..end) };\n\
            let p2 = unsafe { s16.get_unchecked(start..) };\n\
            let p3 = unsafe { s32.get_unchecked(start..end) };\n\
            let p4 = unsafe { s16.get_unchecked(idx) };\n\
            (p1, p2, p3, p4)\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=core_scalar_and_layout",
            "--select=core_slice_get_unchecked",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "core scalar ops capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceGetUncheckedRangeTo",
        "CoreCallOp.sliceGetUncheckedRangeFrom",
        "CoreCallOp.sliceGetUncheckedRange",
        "CoreCallOp.sliceGetUncheckedIndex",
        "CoreCallOp.numNextMultipleOf",
        "CoreCallOp.numDivCeil",
        "CoreCallOp.numCheckedShl",
        "CoreCallOp.numCountOnes",
        "CoreCallOp.numTrailingZeros",
        "CoreCallOp.numNextPowerOfTwo",
        "CoreCallOp.numOverflowingMul",
        "CoreCallOp.memSizeOf",
        "CoreCallOp.intFromLeBytes",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn refuses_unsupported_core_scalar_ops() {
    for (name, source, expected_reason) in [
        (
            "size-of-ref-tuple-missing-v2-layout",
            "pub fn selected() -> usize { core::mem::size_of::<(&'static u16, u64)>() }\n",
            "lacks v2 layout",
        ),
        (
            "size-of-range-missing-v2-layout",
            "pub fn selected() -> usize { core::mem::size_of::<core::ops::Range<usize>>() }\n",
            "lacks v2 layout",
        ),
        (
            "size-of-array-of-ref",
            "pub fn selected() -> usize { core::mem::size_of::<[&'static u64; 2]>() }\n",
            "unsupported core::mem::size_of type",
        ),
        (
            "get-unchecked-range-inclusive",
            "pub unsafe fn selected<'a>(s: &'a [u16], start: usize, end: usize) -> &'a [u16] {\n\
                 unsafe { s.get_unchecked(start..=end) }\n\
             }\n",
            "unsupported type: std::ops::RangeInclusive<usize>",
        ),
        (
            "get-unchecked-mut-index",
            "pub unsafe fn selected(s: &mut [u16], idx: usize) -> u16 { unsafe { *s.get_unchecked_mut(idx) } }\n",
            "unsupported core/alloc call",
        ),
        (
            "get-unchecked-enum-slice",
            "#[repr(u8)] pub enum Tag { A = 0, B = 1 }\n\
             pub unsafe fn selected<'a>(s: &'a [Tag], start: usize, end: usize) -> &'a [Tag] {\n\
                 unsafe { s.get_unchecked(start..end) }\n\
             }\n",
            "invalid CoreCall SliceGetUncheckedRange",
        ),
        (
            "get-unchecked-mut-range",
            "pub unsafe fn selected<'a>(s: &'a mut [u16], start: usize, end: usize) -> &'a mut [u16] {\n\
                 unsafe { s.get_unchecked_mut(start..end) }\n\
             }\n",
            "unsupported core/alloc call",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"][0]["reason"]
            .as_str()
            .unwrap_or_default();
        assert!(
            reason.contains(expected_reason),
            "{name}: expected `{expected_reason}` in reason `{reason}` ({failure})"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_array_index_range_and_range_from_in_profile_v2() {
    let source = b"\
        pub fn sub_shared<'a>(a: &'a [u8; 8], s: usize, e: usize) -> &'a [u8] {\n\
            &a[s..e]\n\
        }\n\
        pub fn sub_mut<'a>(a: &'a mut [u16; 4], s: usize, e: usize) -> &'a mut [u16] {\n\
            &mut a[s..e]\n\
        }\n\
        pub fn from_shared<'a>(a: &'a [u8; 8], s: usize) -> &'a [u8] {\n\
            &a[s..]\n\
        }\n\
        pub fn from_mut<'a>(a: &'a mut [u8; 8], s: usize) -> &'a [u8] {\n\
            &mut a[s..]\n\
        }\n\
        pub fn zero_prefix_len(n: usize) -> usize {\n\
            let zeros = [0u8; 8];\n\
            zeros[0..n].len()\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let json = fixture.manifest();
    assert_eq!(json["program"]["mir_profile_version"], 2, "{json}");
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.shared"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.mut"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.shared"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.mut"),
        "{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Negative: RangeTo indexing on arrays stays fail-closed.
    let neg_src = b"\
        pub fn selected<'a>(a: &'a [u8; 8], e: usize) -> &'a [u8] {\n\
            &a[..e]\n\
        }\n";
    let neg_fixture = Capture::new(neg_src);
    let neg_out = neg_fixture.selected_command().output().unwrap();
    assert_eq!(neg_out.status.code(), Some(1), "{neg_out:?}");
    let failure = status(&neg_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    neg_fixture.assert_no_capture_artifacts();
}

/// Captures field assignment on an immediate self-recursive struct local
/// (`mut n: Node; n.id = 42; n`) and `Option<Vec<u8>>` `None`/`Some(v)`
/// construction under `--panic=abort`.
#[test]
fn captures_rec_struct_field_assign_and_option_vec_aggregates() {
    let src = b"\
        extern crate alloc;\n\
        use alloc::boxed::Box;\n\
        use alloc::vec::Vec;\n\
        pub struct Node { pub id: u64, pub next: Option<Box<Node>> }\n\
        pub fn with_id(mut n: Node) -> Node { n.id = 42; n }\n\
        pub fn none_vec() -> Option<Vec<u8>> { None }\n\
        pub fn some_vec(v: Vec<u8>) -> Option<Vec<u8>> { Some(v) }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "rec struct field write and Option<Vec<u8>> capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    assert!(lean.contains("MirTy.recAdt"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateOption"), "{lean}");
}

/// Captures standalone addressable `&Option<Box<T>>`, `&Option<Box<[T]>>`,
/// `&Option<Vec<T>>` (both non-ZST and ZST), struct fields containing them,
/// and recursive structs with `Option<Box<Self>>` / `Option<Vec<Self>>`,
/// exercising `verify_addressable_option_layout` against `rustc`'s
/// `tcx.layout_of`.
#[test]
fn captures_addressable_option_heap_handles_with_layout_verification() {
    let src = b"\
        extern crate alloc;\n\
        use alloc::boxed::Box;\n\
        use alloc::vec::Vec;\n\
        pub struct Holder {\n\
            pub b: Option<Box<u8>>,\n\
            pub bs: Option<Box<[u8]>>,\n\
            pub v: Option<Vec<u8>>,\n\
            pub vz: Option<Vec<()>>,\n\
        }\n\
        pub struct RecVec {\n\
            pub id: u64,\n\
            pub kids: Option<Vec<RecVec>>,\n\
        }\n\
        pub fn ref_opt_box_u8(x: &Option<Box<u8>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_zst(x: &Option<Box<()>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_slice(x: &Option<Box<[u8]>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_zst_slice(x: &Option<Box<[()]>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_vec_u8(x: &Option<Vec<u8>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_vec_zst(x: &Option<Vec<()>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_holder(h: &Holder) -> bool { match &h.v { Some(_) => true, None => false } }\n\
        pub fn ref_rec_vec(r: &RecVec) -> bool { match &r.kids { Some(_) => true, None => false } }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "addressable Option<Box/Vec> capture should pass rustc layout cross-check:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    assert!(lean.contains("MirTy.option (Trusted.MirAst.MirTy.box"), "{lean}");
    assert!(lean.contains("MirTy.option (Trusted.MirAst.MirTy.vec"), "{lean}");
    assert!(lean.contains("MirTy.recAdt"), "{lean}");
}

#[test]
fn ambient_source_location_and_module_path_builtin_macros_fail_closed_while_user_macros_pass() {
    let rejected_macro_cases: &[(&str, &[u8], &str)] = &[
        (
            "direct_file_macro",
            b"const F: usize = file!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "macro_rules_wrapped_file",
            b"macro_rules! wrapped_file { () => { file!() }; }\n\
              const F: usize = wrapped_file!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "concat_folded_file",
            b"const F: usize = concat!(\"p:\", file!()).len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "use_aliased_core_file",
            b"use core::file as file_alias;\n\
              const F: usize = file_alias!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "line_macro",
            b"pub fn selected(x: u32) -> u32 { x.wrapping_add(line!()) }\n",
            "built-in `line!()` macro is unsupported",
        ),
        (
            "column_macro",
            b"pub fn selected(x: u32) -> u32 { x.wrapping_add(column!()) }\n",
            "built-in `column!()` macro is unsupported",
        ),
        (
            "module_path_macro",
            b"const M: usize = module_path!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(M) }\n",
            "built-in `module_path!()` macro is unsupported",
        ),
    ];
    for (label, src, expected) in rejected_macro_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        assert!(
            st.to_string().contains(expected),
            "{label}: expected {expected:?}, got {st}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Positive controls: user-defined `macro_rules! line` (shadowing the
    // prelude name without invoking `#[rustc_builtin_macro]`), pure `const fn`
    // helpers, `assert!` inside `const`, and top-level `#[track_caller]` on an
    // uncalled entry point must continue to capture cleanly (plus
    // `const { assert!(...) }` in `--select=selected` mode).
    let positive_src = br#"macro_rules! line {
    () => { 42u64 };
}
const fn pure_double(v: u64) -> u64 {
    v.wrapping_mul(2)
}
const BASE: u64 = {
    assert!(core::mem::size_of::<u64>() == 8);
    assert!(pure_double(3) == 6);
    pure_double(21)
};
#[track_caller]
pub fn selected(x: u64) -> u64 {
    x.wrapping_add(BASE).wrapping_add(line!())
}
"#;
    let pos_fix = Capture::new(positive_src);
    let pos_out = pos_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        pos_out.status.success(),
        "expected pure const fn + user macro_rules! + #[track_caller] entry to succeed:\n{}\n{}",
        stdout(&pos_out),
        stderr(&pos_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pos_fix.output.join("Captured.lean"));

    let pos_inline_src = br#"#[allow(dead_code)]
struct GenericWrap<T>(T);
#[allow(dead_code)]
struct SelfRef<T>(*const SelfRef<T>, T);
trait EraseToU64 {
    type Out;
}
impl<T> EraseToU64 for T {
    type Out = u64;
}
const BASE: u64 = 42;
const WRAP_SZ: usize = {
    let _: Option<GenericWrap<u8>> = None;
    core::mem::size_of::<GenericWrap<u8>>()
};
const SELF_REF_SZ: usize = core::mem::size_of::<SelfRef<u8>>();
pub fn selected(x: u64) -> u64 {
    let v: <GenericWrap<u8> as EraseToU64>::Out = x;
    const {
        let _: Option<GenericWrap<u8>> = None;
        assert!(BASE == 42);
    };
    v.wrapping_add(BASE)
        .wrapping_add(WRAP_SZ as u64)
        .wrapping_add(SELF_REF_SZ as u64)
}
"#;
    let pos_inline_fix = Capture::new(pos_inline_src);
    let pos_inline_out = pos_inline_fix.selected_command().output().unwrap();
    assert!(
        pos_inline_out.status.success(),
        "expected generic local ADT size_of + self-referential pointer ADT + inline const assert \
         in selected mode to succeed:\n{}\n{}",
        stdout(&pos_inline_out),
        stderr(&pos_inline_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pos_inline_fix.output.join("Captured.lean"));

    // Pure polymorphic pointer-recursive ADT (`size_of::<PolyRec<u8>>()`) must
    // capture cleanly without hitting any ADT expansion cycle or depth bound.
    let poly_rec_adt_src = br#"#[allow(dead_code)]
struct PolyRec<T>(*const PolyRec<(T, T)>, T);
const SZ: usize = core::mem::size_of::<PolyRec<u8>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let poly_rec_adt_fix = Capture::new(poly_rec_adt_src);
    let poly_rec_adt_out = poly_rec_adt_fix.selected_command().output().unwrap();
    assert!(
        poly_rec_adt_out.status.success(),
        "expected pure polymorphic pointer-recursive ADT size_of to succeed:\n{}\n{}",
        stdout(&poly_rec_adt_out),
        stderr(&poly_rec_adt_out)
    );

    // Generic outer ADT wrapping an unsupported inner ADT, runtime parameter
    // types reaching a local enum with an unsupported explicit discriminant,
    // and ambient const/type defaults must all fail closed with `unsupported`.
    let extra_rejected_cases: &[(&str, &[u8], &str)] = &[
        (
            "generic_outer_adt_wrapping_rejected_inner",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              struct GenericOuter<T>(T, Inner);\n\
              const H_SZ: usize = core::mem::size_of::<GenericOuter<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            "core::panic::Location",
        ),
        (
            "runtime_assoc_ty_local_enum_explicit_discr",
            b"const BAD_DISCR: u8 = (core::panic::Location::caller().line() > 0) as u8;\n\
              #[repr(u8)]\n\
              pub enum E { A = BAD_DISCR, B = 2 }\n\
              pub trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = E; }\n\
              pub fn selected(x: <() as Tr>::Assoc) -> u8 { x as u8 }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              const SZ: usize = core::mem::size_of::<Wrapper>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_nested_field_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              #[allow(dead_code)]\n\
              struct Outer(Wrapper);\n\
              const SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_type_alias_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              type WrapAlias = Wrapper;\n\
              pub fn selected(x: usize) -> usize {\n\
                  x.wrapping_add(core::mem::size_of::<WrapAlias>())\n\
              }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_assoc_ty_in_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = Wrapper; }\n\
              pub fn selected(_x: &<() as Tr>::Assoc, y: usize) -> usize { y }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_in_runtime_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub fn selected(_x: &Wrapper, y: usize) -> usize { y }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_erased_projection_in_runtime_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub trait EraseToUsize { type Out; }\n\
              impl<T> EraseToUsize for T { type Out = usize; }\n\
              pub fn selected(x: <Wrapper as EraseToUsize>::Out) -> usize { x }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_inline_const",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub fn selected(x: usize) -> usize {\n\
                  x.wrapping_add(const { core::mem::size_of::<Wrapper>() })\n\
              }\n",
            "core::panic::Location",
        ),
        (
            "omitted_type_default_size_of",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct WrapTy<T = [u8; BAD_LEN]>(T);\n\
              const SZ: usize = core::mem::size_of::<WrapTy>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_with_ty_param_size_of",
            b"#[allow(dead_code)]\n\
              struct BadDefaultWithTy<T, const N: usize = { core::panic::Location::caller().line() as usize }>(T, [u8; N]);\n\
              const SZ: usize = core::mem::size_of::<BadDefaultWithTy<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
    ];
    for (label, src, expected) in extra_rejected_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        let msg = st.to_string();
        assert!(
            msg.contains("CTFE ") && msg.contains(expected),
            "{label}: expected CTFE refusal containing {expected:?}, got {st}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Ambient CTFE in unused const-generic defaults or unselected trait impls
    // is refused crate-wide (consistent with built-in source-location macros),
    // while pure explicit overrides and omitted pure defaults capture cleanly.
    let explicit_const_default_override_src = br#"#[allow(dead_code)]
pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);
const BAD_TY_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;
#[allow(dead_code)]
pub struct WrapTy<T = [u8; BAD_TY_LEN]>(T);
#[allow(dead_code)]
pub struct GoodDefault<T, const N: usize = { 2 + 2 }>(T, [u8; N]);
pub trait EraseToUsize {
    type Out;
}
impl<T> EraseToUsize for T {
    type Out = usize;
}
#[allow(dead_code)]
struct Outer(Wrapper<1>, WrapTy<u8>, GoodDefault<u8>);
type ExplicitAlias = Wrapper<1>;
const EXPLICIT_SZ: usize = {
    let _w: Option<Wrapper<1>> = None;
    let _a: Option<ExplicitAlias> = None;
    let _t: Option<WrapTy<u8>> = None;
    let _g: Option<GoodDefault<u8>> = None;
    core::mem::size_of::<Outer>()
};
pub fn selected(x: <Wrapper<1> as EraseToUsize>::Out) -> usize {
    let v: <ExplicitAlias as EraseToUsize>::Out = x;
    let inline_sz = const {
        let _w: Option<Wrapper<1>> = None;
        core::mem::size_of::<Wrapper<1>>()
    };
    let good_sz = const { core::mem::size_of::<GoodDefault<u8>>() };
    v.wrapping_add(EXPLICIT_SZ)
        .wrapping_add(inline_sz)
        .wrapping_add(good_sz)
}
"#;
    let explicit_fix = Capture::new(explicit_const_default_override_src);
    let explicit_out = explicit_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &explicit_out,
        "crate-wide ambient const-generic default refused even when overridden",
    );
    let good_vs_bad_assoc_src = br#"trait Tr {
    type A;
}
struct Good;
impl Tr for Good {
    type A = u8;
}
struct Bad;
impl Tr for Bad {
    type A = [u8; { core::panic::Location::caller().file().len() }];
}
type X<T> = <T as Tr>::A;
const N: usize = core::mem::size_of::<<Good as Tr>::A>();
const N_ALIAS: usize = core::mem::size_of::<X<Good>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N).wrapping_add(N_ALIAS)
}
"#;
    let good_assoc_fix = Capture::new(good_vs_bad_assoc_src);
    let good_assoc_out = good_assoc_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &good_assoc_out,
        "crate-wide ambient trait impl assoc type refused even when unselected",
    );

    // Pure explicit const-generic overrides and pure trait assoc projections
    // capture cleanly.
    let pure_defaults_and_assoc_src = br#"#[allow(dead_code)]
pub struct Wrapper<const N: usize = 3>([u8; N]);
#[allow(dead_code)]
pub struct GoodDefault<T, const N: usize = { 2 + 2 }>(T, [u8; N]);
pub trait Tr {
    type A;
}
pub struct Good;
impl Tr for Good {
    type A = u8;
}
type X<T> = <T as Tr>::A;
const N: usize = core::mem::size_of::<<Good as Tr>::A>()
    + core::mem::size_of::<X<Good>>()
    + core::mem::size_of::<Wrapper<1>>()
    + core::mem::size_of::<GoodDefault<u8>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let pure_defaults_fix = Capture::new(pure_defaults_and_assoc_src);
    let pure_defaults_out = pure_defaults_fix.selected_command().output().unwrap();
    assert!(
        pure_defaults_out.status.success(),
        "expected pure defaults and assoc projections to succeed:\n{}\n{}",
        stdout(&pure_defaults_out),
        stderr(&pure_defaults_out)
    );

    // Benign projections referencing parent generic parameters (`Self::A` in a
    // trait default const, `<T as Tr2>::B` in a blanket impl, `T::A` and
    // `<T as Tr>::A` inside an inline const of an instantiated generic fn, and
    // parent `const N: usize` inside an impl assoc const / array length) must
    // resolve and capture cleanly.
    let parent_param_assoc_src = br#"pub trait Tr2 {
    type B;
}
pub trait Tr {
    type A;
    const N: usize = core::mem::size_of::<Self::A>();
}
pub struct S;
impl Tr2 for S {
    type B = u16;
}
impl<T: Tr2> Tr for T {
    type A = <T as Tr2>::B;
}
pub trait ConstCarrier<const N: usize> {
    type Arr;
    const LEN: usize = core::mem::size_of::<[u8; N]>();
}
impl<const N: usize> ConstCarrier<N> for () {
    type Arr = [u8; N];
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::N)
        .wrapping_add(const { core::mem::size_of::<<S as Tr>::A>() })
        .wrapping_add(<() as ConstCarrier<4>>::LEN)
        .wrapping_add(const { core::mem::size_of::<<() as ConstCarrier<4>>::Arr>() })
}
pub fn generic_fn<T: Tr>(x: usize) -> usize {
    let a = if const { core::mem::size_of::<T::A>() > 0 } { 1 } else { 0 };
    let b = if const { core::mem::size_of::<<T as Tr>::A>() > 0 } { 2 } else { 0 };
    x.wrapping_add(a).wrapping_add(b)
}
"#;
    let parent_select_fix = Capture::new(parent_param_assoc_src);
    let parent_select_out = parent_select_fix.selected_command().output().unwrap();
    assert!(
        parent_select_out.status.success(),
        "expected parent Self::A, blanket <T as Tr2>::B, and ConstParam projections to succeed:\n{}\n{}",
        stdout(&parent_select_out),
        stderr(&parent_select_out)
    );
    let parent_inst_fix = Capture::new(parent_param_assoc_src);
    let parent_inst_out = parent_inst_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["S"]}"#)
        .output()
        .unwrap();
    assert!(
        parent_inst_out.status.success(),
        "expected --instantiate generic_fn::<S> with T::A and <T as Tr>::A inline consts to succeed:\n{}\n{}",
        stdout(&parent_inst_out),
        stderr(&parent_inst_out)
    );

    compile_captured_lean_if_trusted_sources_present(&pure_defaults_fix.output.join("Captured.lean"));
    compile_captured_lean_if_trusted_sources_present(&parent_select_fix.output.join("Captured.lean"));
    compile_captured_lean_if_trusted_sources_present(&parent_inst_fix.output.join("Captured.lean"));
}

fn assert_unsupported_location_audit(out: &Output, label: &str) {
    let out_str = stdout(out);
    let err_str = stderr(out);
    assert!(
        !out.status.success(),
        "expected {label} to fail closed:\n{out_str}\n{err_str}"
    );
    let parsed: Value = serde_json::from_str(&out_str).unwrap_or_else(|e| {
        panic!("expected JSON unsupported report for {label} (not a compiler error): {e}\n{out_str}\n{err_str}")
    });
    assert_eq!(
        parsed.get("status").and_then(Value::as_str),
        Some("unsupported"),
        "expected status=unsupported for {label}: {out_str}"
    );
    let reasons_joined = parsed
        .get("diagnostics")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .chain(
            parsed
                .get("unsupported")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .filter_map(|entry| entry.get("reason").and_then(Value::as_str)),
        )
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        reasons_joined.contains("panic::Location")
            || reasons_joined.contains("caller locations depend on build paths")
            || reasons_joined.contains("#[track_caller]"),
        "expected CTFE audit reason mentioning caller location for {label}, got: {reasons_joined}\nfull={out_str}"
    );
}

#[test]
fn captures_reject_ctfe_nonlocal_adt_opaque_fndef_defaults_inherent_and_where_clauses() {

    // Non-local generic ADT wrapping an associated type (`Peekable<S>`).
    let peekable_src = br#"struct S;
impl core::iter::Iterator for S {
    type Item = [u8; { core::panic::Location::caller().file().len() }];
    fn next(&mut self) -> Option<Self::Item> {
        None
    }
}
const N: usize = core::mem::size_of::<core::iter::Peekable<S>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let peekable_fix = Capture::new(peekable_src);
    let peekable_out = peekable_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&peekable_out, "Peekable<S>");

    // Uncalled FnDef passed into CTFE (`size_of_ret(sneaky)` and
    // late-bound `'a`).
    let fndef_src = br#"fn sneaky() -> [u8; { core::panic::Location::caller().file().len() }] {
    unreachable!()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let fndef_fix = Capture::new(fndef_src);
    let fndef_out = fndef_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&fndef_out, "FnDef size_of_ret(sneaky)");

    let fndef_hrtb_src = br#"fn sneaky<'a>(_: &'a ()) -> (&'a (), [u8; { core::panic::Location::caller().file().len() }]) {
    unreachable!()
}
const fn size_of_ret<F: FnOnce(&'static ()) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let fndef_hrtb_fix = Capture::new(fndef_hrtb_src);
    let fndef_hrtb_out = fndef_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&fndef_hrtb_out, "FnDef late-bound region sneaky<'a>");

    // Opaque `-> impl Sized` return types (monomorphic, late-bound `'a`,
    // generic, plus benign).
    let opaque_src = br#"fn hidden_opaque() -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_fix = Capture::new(opaque_src);
    let opaque_out = opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_out, "opaque impl Sized");

    let opaque_hrtb_src = br#"fn hidden_opaque_hr<'a>(x: &'a ()) -> impl Sized + 'a {
    (x, [0u8; { core::panic::Location::caller().file().len() }])
}
const fn size_of_ret<F: FnOnce(&'static ()) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque_hr);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_hrtb_fix = Capture::new(opaque_hrtb_src);
    let opaque_hrtb_out = opaque_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_hrtb_out, "opaque impl Sized + 'a");

    let opaque_generic_src = br#"fn hidden_opaque_gen<T>(_: T) -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
const fn size_of_ret<F: FnOnce(u8) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque_gen::<u8>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_generic_fix = Capture::new(opaque_generic_src);
    let opaque_generic_out = opaque_generic_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_generic_out, "generic opaque impl Sized");

    let opaque_ok_src = br#"fn benign_opaque() -> impl Sized {
    assert!(true);
    1usize
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(benign_opaque);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_ok_fix = Capture::new(opaque_ok_src);
    let opaque_ok_out = opaque_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_ok_out.status.success(),
        "expected benign opaque impl Sized in CTFE to succeed:\n{}\n{}",
        stdout(&opaque_ok_out),
        stderr(&opaque_ok_out)
    );

    // Closure, async fn/block coroutine, and nested callee/opaque CTFE
    // channels, alongside benign unwrap()/closure opaque returns.
    let via_callee_opaque_src = br#"fn g() -> [u8; { core::panic::Location::caller().file().len() }] {
    [0; { core::panic::Location::caller().file().len() }]
}
fn h() -> impl Sized {
    g()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let via_callee_opaque_fix = Capture::new(via_callee_opaque_src);
    let via_callee_opaque_out = via_callee_opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&via_callee_opaque_out, "opaque calling callee g()");

    let closure_const_src = br#"const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(|| [0u8; { core::panic::Location::caller().file().len() }]);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_const_fix = Capture::new(closure_const_src);
    let closure_const_out = closure_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_const_out, "closure inferred return in const");

    let closure_capture_src = br#"const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = {
    let a = [0u8; { core::panic::Location::caller().file().len() }];
    let c = move || a;
    size_of_ret(c)
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_capture_fix = Capture::new(closure_capture_src);
    let closure_capture_out = closure_capture_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_capture_out, "closure capture in const");

    let closure_in_opaque_src = br#"fn h() -> impl Sized {
    let c = || [0u8; { core::panic::Location::caller().file().len() }];
    c()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_in_opaque_fix = Capture::new(closure_in_opaque_src);
    let closure_in_opaque_out = closure_in_opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_in_opaque_out, "closure inside opaque body");

    let async_fn_src = br#"async fn h() {
    let x = [0u8; { core::panic::Location::caller().file().len() }];
    core::future::ready(()).await;
    drop(x);
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let async_fn_fix = Capture::new(async_fn_src);
    let async_fn_out = async_fn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&async_fn_out, "async fn coroutine state");

    let async_block_src = br#"fn h() -> impl core::future::Future<Output = ()> {
    async {
        let x = [0u8; { core::panic::Location::caller().file().len() }];
        core::future::ready(()).await;
        drop(x);
    }
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let async_block_fix = Capture::new(async_block_src);
    let async_block_out = async_block_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&async_block_out, "async block coroutine state");

    let nested_opaque_async_src = br#"fn g() -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
async fn h() {
    let x = g();
    core::future::ready(()).await;
    drop(x);
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let nested_opaque_async_fix = Capture::new(nested_opaque_async_src);
    let nested_opaque_async_out = nested_opaque_async_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&nested_opaque_async_out, "nested opaque in async fn");

    let opaque_unwrap_ok_src = br#"fn h() -> impl Sized {
    Some(1u8).unwrap()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_unwrap_ok_fix = Capture::new(opaque_unwrap_ok_src);
    let opaque_unwrap_ok_out = opaque_unwrap_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_unwrap_ok_out.status.success(),
        "expected benign Option::unwrap inside opaque fn to succeed:\n{}\n{}",
        stdout(&opaque_unwrap_ok_out),
        stderr(&opaque_unwrap_ok_out)
    );

    let opaque_closure_ok_src = br#"fn h() -> impl Sized {
    let c = || 1u8;
    c()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_closure_ok_fix = Capture::new(opaque_closure_ok_src);
    let opaque_closure_ok_out = opaque_closure_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_closure_ok_out.status.success(),
        "expected benign closure inside opaque fn to succeed:\n{}\n{}",
        stdout(&opaque_closure_ok_out),
        stderr(&opaque_closure_ok_out)
    );

    // Trait generic type and const defaults with `typeck == None` or
    // non-typeck context.
    let trait_def_ty_src = br#"trait BadTr<T, U = (T, [u8; { core::panic::Location::caller().file().len() }])> {}
struct S;
impl BadTr<u8> for S {}
const fn ok<X: BadTr<u8>>() -> usize {
    1
}
const N: usize = ok::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_def_ty_fix = Capture::new(trait_def_ty_src);
    let trait_def_ty_out = trait_def_ty_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_def_ty_out, "defaulted trait type param");

    let trait_def_const_src = br#"trait BadConstTr<const K: usize = { core::panic::Location::caller().file().len() }> {}
struct S;
impl BadConstTr for S {}
const fn ok<X: BadConstTr>() -> usize {
    1
}
const N: usize = ok::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_def_const_fix = Capture::new(trait_def_const_src);
    let trait_def_const_out = trait_def_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_def_const_out, "defaulted trait const param");

    // Defaulted ADT parameter referencing an earlier generic parameter
    // (`BadTy<u8>`) with ambient `Location::caller()` is refused crate-wide
    // (including when overridden via `BadTy<u8, ()>`), as well as inside an
    // outer struct and normalizing projection.
    let outer_default_override_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
#[allow(dead_code)]
struct OuterGood(BadTy<u8, ()>);
const N: usize = core::mem::size_of::<OuterGood>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let outer_override_fix = Capture::new(outer_default_override_src);
    let outer_override_out = outer_override_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &outer_override_out,
        "crate-wide ambient ADT type default refused even when overridden",
    );

    let outer_default_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
#[allow(dead_code)]
struct OuterTy(BadTy<u8>);
const N: usize = core::mem::size_of::<OuterTy>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let outer_default_fix = Capture::new(outer_default_src);
    let outer_default_out = outer_default_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&outer_default_out, "OuterTy(BadTy<u8>)");

    let proj_erase_default_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
trait EraseToUsize {
    type Out;
}
impl<T> EraseToUsize for T {
    type Out = usize;
}
pub fn selected(x: <BadTy<u8> as EraseToUsize>::Out) -> usize {
    x
}
"#;
    let proj_erase_fix = Capture::new(proj_erase_default_src);
    let proj_erase_out = proj_erase_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&proj_erase_out, "<BadTy<u8> as EraseToUsize>::Out");

    // Two inherent impls with identical generic arity: an unselected ambient
    // associated const is refused crate-wide, while pure inherent impls capture
    // cleanly.
    let inherent_unify_src = br#"struct A<T>(T);
struct B<T>(T);
struct Wrap<T>(T);
impl<T> Wrap<A<T>> {
    const BAD: usize = core::panic::Location::caller().file().len();
}
impl<T> Wrap<B<T>> {
    const GOOD: usize = 7;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(Wrap::<B<u8>>::GOOD)
}
"#;
    let inherent_unify_fix = Capture::new(inherent_unify_src);
    let inherent_unify_out = inherent_unify_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &inherent_unify_out,
        "crate-wide ambient inherent impl assoc const refused",
    );
    let pure_inherent_unify_src = br#"struct A<T>(T);
struct B<T>(T);
struct Wrap<T>(T);
impl<T> Wrap<A<T>> {
    const OTHER: usize = 3;
}
impl<T> Wrap<B<T>> {
    const GOOD: usize = 7;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(Wrap::<B<u8>>::GOOD)
}
"#;
    let pure_inherent_fix = Capture::new(pure_inherent_unify_src);
    let pure_inherent_out = pure_inherent_fix.selected_command().output().unwrap();
    assert!(
        pure_inherent_out.status.success(),
        "expected pure inherent impl unification to succeed:\n{}\n{}",
        stdout(&pure_inherent_out),
        stderr(&pure_inherent_out)
    );

    // Where-clause predicates on ADTs, traits, and impl blocks.
    let where_struct_src = br#"struct WhereS
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized;
const N: usize = core::mem::size_of::<WhereS>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let where_struct_fix = Capture::new(where_struct_src);
    let where_struct_out = where_struct_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_struct_out, "struct where-clause");

    let where_impl_src = br#"trait Tr {
    const N: usize;
}
struct S;
impl<T> Tr for T
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    const N: usize = 1;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::N)
}
"#;
    let where_impl_fix = Capture::new(where_impl_src);
    let where_impl_out = where_impl_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_impl_out, "impl where-clause");

    // Benign external trait default (`PartialEq<Rhs = Self>`) must still
    // succeed.
    let eq_src = br#"const fn helper<T: PartialEq>() -> usize {
    1
}
const N: usize = helper::<u32>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let eq_fix = Capture::new(eq_src);
    let eq_out = eq_fix.selected_command().output().unwrap();
    assert!(
        eq_out.status.success(),
        "expected benign PartialEq<Rhs = Self> omitted default to succeed:\n{}\n{}",
        stdout(&eq_out),
        stderr(&eq_out)
    );

    compile_captured_lean_if_trusted_sources_present(&pure_inherent_fix.output.join("Captured.lean"));
    compile_captured_lean_if_trusted_sources_present(&eq_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_mono_instantiate_ty_alias_and_projection() {
    let alias_src = br#"const LEN: usize = core::panic::Location::caller().file().len();
type Buf = [u8; LEN];
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let alias_fix = Capture::new(alias_src);
    let alias_out = alias_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["Buf"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&alias_out, "instantiate type alias");

    let proj_alias_src = br#"trait Tr {
    type Assoc;
}
impl Tr for () {
    type Assoc = [u8; { core::panic::Location::caller().file().len() }];
}
type Proj = <() as Tr>::Assoc;
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let proj_fix = Capture::new(proj_alias_src);
    let proj_out = proj_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["Proj"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&proj_out, "instantiate projection alias");

    let where_inst_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S {
    type A = [u8; {
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }];
}
pub fn generic_where<T: Tr<A = U>, U>(x: usize) -> usize {
    x.wrapping_add(core::mem::size_of::<U>() * 0 + 1)
}
"#;
    let where_fix = Capture::new(where_inst_src);
    let where_out = where_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_where","args":["S", "[u8; 4]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&where_out, "instantiate where projection equality");

    let trait_where_inst_src = br#"pub trait Tr {
    type A;
}
pub trait CallTr<U> {
    fn call(x: usize) -> usize
    where
        Self: Tr<A = U>;
}
pub struct S;
impl Tr for S {
    type A = [u8; {
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }];
}
impl CallTr<[u8; 4]> for S {
    fn call(x: usize) -> usize {
        x.wrapping_add(1)
    }
}
"#;
    let trait_where_fix = Capture::new(trait_where_inst_src);
    let trait_where_out = trait_where_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"CallTr::call","args":["S", "[u8; 4]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(
        &trait_where_out,
        "instantiate trait method where projection equality",
    );

    let where_nested_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    type A = u8;
}
pub fn generic_where<T: Tr>(x: usize) -> usize {
    x
}
"#;
    let where_nested_fix = Capture::new(where_nested_src);
    let where_nested_out = where_nested_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_where","args":["S"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&where_nested_out, "instantiate impl where predicate");

    let ok_src = br#"type OkBuf = [u8; 4];
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let ok_fix = Capture::new(ok_src);
    let ok_out = ok_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["OkBuf"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected benign OkBuf instantiate capture to succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_where_projection_nested_impl_and_allow_inferred_ty_alias() {
    let where_proj_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S {
    type A = [u8; { core::panic::Location::caller().file().len() }];
}
const fn hidden_sz<T, U>() -> usize
where
    T: Tr<A = U>,
{
    core::mem::size_of::<U>()
}
const SZ: usize = hidden_sz::<S, _>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let where_proj_fix = Capture::new(where_proj_src);
    let where_proj_out = where_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_proj_out, "where projection equality");

    let nested_impl_src = br#"trait Helper {}
trait Tr {
    type A;
}
struct S;
impl Helper for S where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
impl<T: Helper> Tr for T {
    type A = u8;
}
const SZ: usize = core::mem::size_of::<<S as Tr>::A>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let nested_impl_fix = Capture::new(nested_impl_src);
    let nested_impl_out = nested_impl_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&nested_impl_out, "nested impl bound");

    let ty_alias_where_src = br#"#[allow(type_alias_bounds)]
type WhereAlias
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
= u8;
const N: usize = {
    let _: WhereAlias = 0;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let ty_alias_where_fix = Capture::new(ty_alias_where_src);
    let ty_alias_where_out = ty_alias_where_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&ty_alias_where_out, "type alias where predicate");

    let ty_alias_trait_default_src = br#"trait BadTr<T, U = (T, [u8; core::panic::Location::caller().file().len()])> {}
struct S;
impl BadTr<u8> for S {}
#[allow(type_alias_bounds)]
type Alias<X: BadTr<u8>> = core::marker::PhantomData<X>;
const N: usize = {
    let _: Alias<S> = core::marker::PhantomData;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let ty_alias_trait_def_fix = Capture::new(ty_alias_trait_default_src);
    let ty_alias_trait_def_out = ty_alias_trait_def_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&ty_alias_trait_def_out, "type alias trait default");

    let bad_inferred_alias_src = br#"type BadAlias<T> = (T, [u8; {
    if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
}]);
pub fn selected(v: u8) -> u8 {
    let x: BadAlias<_> = (v, [0u8; 1]);
    x.0
}
"#;
    let bad_alias_fix = Capture::new(bad_inferred_alias_src);
    let bad_alias_out = bad_alias_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&bad_alias_out, "inferred bad type alias");

    let bad_proj_alias_src = br#"trait BadTr {
    type Out;
}
impl BadTr for u8 {
    type Out = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
    }];
}
type ProjBad<T> = (T, <T as BadTr>::Out);
pub fn selected(v: u8) -> u8 {
    let x: ProjBad<_> = (v, [0u8; 1]);
    x.0
}
"#;
    let bad_proj_fix = Capture::new(bad_proj_alias_src);
    let bad_proj_out = bad_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&bad_proj_out, "inferred projection bad type alias");

    let ok_inferred_alias_src = br#"trait OkTr {
    type Out;
}
impl OkTr for u8 {
    type Out = u16;
}
type MyAlias<T> = (T, u8);
type ProjOk<T> = <T as OkTr>::Out;
type PairOk<T> = (T, <T as OkTr>::Out);
pub fn selected(v: u8) -> u16 {
    let x: MyAlias<_> = (v, 2u8);
    let _q: Option<ProjOk<u8>> = None;
    let r: PairOk<_> = (x.0, 3u16);
    if _q.is_none() && x.1 == 2 && r.0 == v {
        r.1
    } else {
        0
    }
}
"#;
    let ok_alias_fix = Capture::new(ok_inferred_alias_src);
    let ok_alias_out = ok_alias_fix.selected_command().output().unwrap();
    assert!(
        ok_alias_out.status.success(),
        "expected benign inferred generic type aliases to succeed:\n{}\n{}",
        stdout(&ok_alias_out),
        stderr(&ok_alias_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_alias_fix.output.join("Captured.lean"));
}

#[test]
fn captures_admit_sysroot_nonzero_pattern_range_sub_in_ctfe() {
    let const_src = br#"const NZ_SIZE: usize = core::mem::size_of::<core::num::NonZero<i128>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(NZ_SIZE)
}
"#;
    let const_fix = Capture::new(const_src);
    let const_out = const_fix.selected_command().output().unwrap();
    assert!(
        const_out.status.success(),
        "expected signed NonZero<i128> size_of CTFE check to succeed:\n{}\n{}",
        stdout(&const_out),
        stderr(&const_out)
    );
    compile_captured_lean_if_trusted_sources_present(&const_fix.output.join("Captured.lean"));

    let trait_src = br#"pub trait Marker {
    fn tag()
    where
        Self: Sized;
}
impl Marker for core::num::NonZero<i128> {
    fn tag()
    where
        Self: Sized,
    {}
}
"#;
    let trait_fix = Capture::new(trait_src);
    let mut cmd = trait_fix.command();
    cmd.args([
        "--instantiate",
        r#"{"path":"<core::num::nonzero::NonZero<i128> as Marker>::tag","args":[]}"#,
    ]);
    let trait_out = cmd.output().unwrap();
    assert!(
        trait_out.status.success(),
        "expected impl Marker for NonZero<i128> with where Self: Sized to succeed:\n{}\n{}",
        stdout(&trait_out),
        stderr(&trait_out)
    );
    compile_captured_lean_if_trusted_sources_present(&trait_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_higher_ranked_binder_projections_and_unresolved_ty_aliases() {
    // Higher-ranked `for<'a> fn(...)` signature projection.
    let hrtb_fn_src = br#"trait Tr<'a> {
    type Out;
}
impl<'a> Tr<'a> for () {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait Tag {
    const TAG: usize;
}
impl Tag for for<'a> fn(&'a (), [u8; 1]) {
    const TAG: usize = 1;
}
impl Tag for for<'a> fn(&'a (), [u8; 2]) {
    const TAG: usize = 2;
}
fn sneaky(_: for<'a> fn(&'a (), <() as Tr<'a>>::Out)) {}
const fn leak<A: Tag, F: FnOnce(A) + Copy>(_f: F) -> usize {
    A::TAG
}
const LEAKED: usize = leak(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(LEAKED)
}
"#;
    let hrtb_fn_fix = Capture::new(hrtb_fn_src);
    let hrtb_fn_out = hrtb_fn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&hrtb_fn_out, "higher-ranked fn ptr projection");

    // Higher-ranked `dyn for<'a> ...` existential projection.
    let hrtb_dyn_src = br#"trait Tr<'a> {
    type Out;
}
impl<'a> Tr<'a> for () {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait DynTr<'a> {
    type X;
}
trait Tag {
    const TAG: usize;
}
impl Tag for &(dyn for<'a> DynTr<'a, X = [u8; 1]> + 'static) {
    const TAG: usize = 1;
}
impl Tag for &(dyn for<'a> DynTr<'a, X = [u8; 2]> + 'static) {
    const TAG: usize = 2;
}
fn sneaky(_: &(dyn for<'a> DynTr<'a, X = <() as Tr<'a>>::Out> + 'static)) {}
const fn leak<A: Tag, F: FnOnce(A) + Copy>(_f: F) -> usize {
    A::TAG
}
const LEAKED: usize = leak(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(LEAKED)
}
"#;
    let hrtb_dyn_fix = Capture::new(hrtb_dyn_src);
    let hrtb_dyn_out = hrtb_dyn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&hrtb_dyn_out, "higher-ranked dyn projection");

    // Generic type alias with `for<'a> fn(...)` argument and erased parameter.
    let alias_hrtb_src = br#"trait Erase {
    type Unit;
}
impl<T: ?Sized> Erase for T {
    type Unit = ();
}
const fn helper() -> usize {
    core::panic::Location::caller().line() as usize
}
type BadAliasDirect<T: ?Sized> = (<T as Erase>::Unit, [u8; helper()]);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<BadAliasDirect<for<'a> fn(&'a u8)>>() })
}
"#;
    let alias_hrtb_fix = Capture::new(alias_hrtb_src);
    let alias_hrtb_out = alias_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&alias_hrtb_out, "type alias with higher-ranked arg");

    // Generic type alias with `dyn Send` argument, projection, and omitted
    // const default.
    let alias_dyn_proj_src = br#"trait Tr {
    type Out;
}
impl Tr for u8 {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
#[allow(dead_code)]
struct Wrapper<const N: usize = { core::panic::Location::caller().file().len() }>([u8; N]);
type SneakyProj<A, B: ?Sized> = Option<(<A as Tr>::Out, <B as Erase>::Out)>;
type SneakyDef<B: ?Sized> = Option<(Wrapper, <B as Erase>::Out)>;
const fn sz<T>(_x: &Option<T>) -> usize {
    core::mem::size_of::<T>()
}
pub fn selected(v: usize) -> usize {
    let a: SneakyProj<u8, dyn Send> = None;
    v.wrapping_add(sz(&a))
}
pub fn selected_def(v: usize) -> usize {
    let b: SneakyDef<dyn Send> = None;
    v.wrapping_add(sz(&b))
}
"#;
    let alias_dyn_proj_fix = Capture::new(alias_dyn_proj_src);
    let alias_dyn_proj_out = alias_dyn_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&alias_dyn_proj_out, "type alias with dyn Send projection");
    let alias_dyn_def_out = alias_dyn_proj_fix
        .command()
        .arg("--select")
        .arg("selected_def")
        .output()
        .unwrap();
    assert_unsupported_location_audit(&alias_dyn_def_out, "type alias with dyn Send omitted default");

    // Pure generic type alias over `dyn Send` succeeds cleanly under
    // compiler-authoritative CTFE auditing (no HIR typeck fallback needed).
    let no_typeck_alias_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type Inner<B: ?Sized> = <B as Erase>::Out;
type Outer = Inner<dyn Send>;
const SZ: usize = core::mem::size_of::<Outer>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let no_typeck_fix = Capture::new(no_typeck_alias_src);
    let no_typeck_out = no_typeck_fix.selected_command().output().unwrap();
    assert!(
        no_typeck_out.status.success(),
        "expected pure generic type alias over dyn Send to succeed:\n{}\n{}",
        stdout(&no_typeck_out),
        stderr(&no_typeck_out)
    );

    // Pure `const { ... }` blocks inside closures nested within generic
    // functions and methods succeed, while ambient CTFE inside such inline
    // consts still fails closed.
    let generic_closure_ok_src = br#"struct Holder<T>(core::marker::PhantomData<T>);
impl<T> Holder<T> {
    fn method_inline<U>() -> impl Sized {
        let c = || const { core::mem::size_of::<(T, U)>() + 1 };
        c()
    }
}
fn generic_closure_twice<T>() -> impl Sized {
    let f = || {
        let g = || const { core::mem::size_of::<T>() + 2 };
        g()
    };
    f()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N1: usize = size_of_ret(generic_closure_twice::<u32>);
const N2: usize = size_of_ret(Holder::<u8>::method_inline::<u16>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N1).wrapping_add(N2)
}
"#;
    let gc_ok_fix = Capture::new(generic_closure_ok_src);
    let gc_ok_out = gc_ok_fix.selected_command().output().unwrap();
    assert!(
        gc_ok_out.status.success(),
        "expected pure inline const inside nested generic closures to succeed:\n{}\n{}",
        stdout(&gc_ok_out),
        stderr(&gc_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&gc_ok_fix.output.join("Captured.lean"));

    let generic_closure_bad_src = br#"fn generic_closure_bad<T>() -> impl Sized {
    let f = || const { core::panic::Location::caller().line() as usize };
    f()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const BAD: usize = size_of_ret(generic_closure_bad::<u32>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(BAD)
}
"#;
    let gc_bad_fix = Capture::new(generic_closure_bad_src);
    let gc_bad_out = gc_bad_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&gc_bad_out, "inline const inside generic closure");
}

#[test]
fn captures_reject_ctfe_trait_defs_unsize_coercions_and_nested_items() {
    // 1. Trait declaration where-clauses via assoc const, assoc type, trait
    // bound, and `--instantiate`.
    let trait_where_const_src = br#"struct Check;
trait Tag<const K: usize> {}
impl Tag<4> for Check {}
trait Tr
where
    Check: Tag<{
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }>,
{
    const X: usize;
}
struct S;
impl Tr for S {
    const X: usize = 3;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::X)
}
pub fn generic_tr<T: Tr>(x: usize) -> usize {
    x.wrapping_add(1)
}
"#;
    let trait_where_const_fix = Capture::new(trait_where_const_src);
    let trait_where_const_out = trait_where_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_where_const_out, "trait where-clause via assoc const");
    let trait_where_inst_out = trait_where_const_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_tr","args":["S"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&trait_where_inst_out, "trait where-clause via instantiate");

    let trait_where_proj_src = br#"trait Tr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    type A;
}
struct S;
impl Tr for S {
    type A = u8;
}
const N: usize = core::mem::size_of::<<S as Tr>::A>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_where_proj_fix = Capture::new(trait_where_proj_src);
    let trait_where_proj_out = trait_where_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_where_proj_out, "trait where-clause via projection");

    // 2. Supertrait associated-type projection in `--select` and
    // `--instantiate`.
    let supertrait_proj_src = br#"trait Base {
    type Out;
}
struct S;
impl Base for S {
    type Out = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait Tr<U>: Base<Out = U> {}
impl Tr<[u8; 2]> for S {}
const fn leak<T: Tr<U>, U>() -> usize {
    core::mem::size_of::<U>()
}
const N: usize = leak::<S, _>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
pub fn generic_call<T: Tr<U>, U>(x: usize) -> usize {
    x.wrapping_add(1)
}
"#;
    let supertrait_fix = Capture::new(supertrait_proj_src);
    let supertrait_sel_out = supertrait_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&supertrait_sel_out, "supertrait projection in --select");
    let supertrait_inst_out = supertrait_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_call","args":["S", "[u8; 2]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(
        &supertrait_inst_out,
        "supertrait projection in --instantiate",
    );

    // 3. Trait associated-type `item_bounds` (both projected and unprojected).
    let assoc_item_bounds_src = br#"trait Super {
    type X;
}
impl Super for u8 {
    type X = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait Tr {
    type A: Super<X = [u8; 2]>;
}
struct S;
impl Tr for S {
    type A = u8;
}
const N_PROJ: usize = core::mem::size_of::<<S as Tr>::A>();
const fn hold_tr<T: Tr>() -> usize {
    1
}
const N_BOUND: usize = hold_tr::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_PROJ)
}
pub fn selected_bound(x: usize) -> usize {
    x.wrapping_add(N_BOUND)
}
"#;
    let assoc_bounds_fix = Capture::new(assoc_item_bounds_src);
    let assoc_bounds_proj_out = assoc_bounds_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&assoc_bounds_proj_out, "trait assoc item_bounds projected");
    let assoc_bounds_unproj_out =
        assoc_bounds_fix.command().arg("--select").arg("selected_bound").output().unwrap();
    assert_unsupported_location_audit(
        &assoc_bounds_unproj_out,
        "trait assoc item_bounds unprojected",
    );

    // 4. `dyn Trait` existential types (including Self: Sized assoc bounds and
    // higher-ranked existential traits).
    let dyn_existential_src = br#"trait BadTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
trait BadSizedAssocTr {
    type A: Sized
    where
        Self: Sized,
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
}
trait BadHrTr<'a>
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
const N1: usize = core::mem::size_of::<&dyn BadTr>();
const N2: usize = core::mem::size_of::<&dyn BadSizedAssocTr>();
const N3: usize = core::mem::size_of::<&(dyn for<'a> BadHrTr<'a> + 'static)>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N1)
}
pub fn selected_sized_assoc(x: usize) -> usize {
    x.wrapping_add(N2)
}
pub fn selected_hr(x: usize) -> usize {
    x.wrapping_add(N3)
}
"#;
    let dyn_fix = Capture::new(dyn_existential_src);
    assert_unsupported_location_audit(
        &dyn_fix.selected_command().output().unwrap(),
        "dyn BadTr existential",
    );
    assert_unsupported_location_audit(
        &dyn_fix.command().args(["--select", "selected_sized_assoc"]).output().unwrap(),
        "dyn BadSizedAssocTr existential",
    );
    assert_unsupported_location_audit(
        &dyn_fix.command().args(["--select", "selected_hr"]).output().unwrap(),
        "dyn for<'a> BadHrTr<'a> existential",
    );

    // 5. Discarded `PointerCoercion::Unsize` casts in CTFE MIR, struct tails,
    // and RPIT HIR adjustments.
    let unsize_src = br#"trait Tr {}
struct S;
impl Tr for S
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
#[allow(dead_code)]
struct Tail<T: ?Sized>(u8, T);
const N_DIRECT: usize = {
    let s = S;
    let _d: &dyn Tr = &s;
    1
};
const N_TAIL: usize = {
    let t = Tail(0, S);
    let _d: &Tail<dyn Tr> = &t;
    1
};
fn rpit_unsize() -> impl Copy {
    let s = S;
    let _d: &dyn Tr = &s;
    0u8
}
const fn ret_sz<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N_RPIT: usize = ret_sz(rpit_unsize);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_DIRECT)
}
pub fn selected_tail(x: usize) -> usize {
    x.wrapping_add(N_TAIL)
}
pub fn selected_rpit(x: usize) -> usize {
    x.wrapping_add(N_RPIT)
}
"#;
    let unsize_fix = Capture::new(unsize_src);
    assert_unsupported_location_audit(
        &unsize_fix.selected_command().output().unwrap(),
        "discarded CTFE &dyn Tr unsize cast",
    );
    assert_unsupported_location_audit(
        &unsize_fix.command().args(["--select", "selected_tail"]).output().unwrap(),
        "discarded CTFE struct-tail &Tail<dyn Tr> unsize cast",
    );
    assert_unsupported_location_audit(
        &unsize_fix.command().args(["--select", "selected_rpit"]).output().unwrap(),
        "RPIT HIR adjustment &dyn Tr unsize cast",
    );

    // 6. Generic ZST associated constants via `trivial_const`: pure
    // `PhantomData<T>` succeeds, while projection-erased ambient CTFE on
    // `trivial_const` or an ambient trait default fails closed.
    let trivial_generic_ok_src = br#"pub struct S<T>(core::marker::PhantomData<T>);
impl<T> S<T> {
    pub const P: core::marker::PhantomData<T> = core::marker::PhantomData;
}
trait OverriddenDefaultTr {
    const D: usize = 3;
}
trait PureDynTr {
    fn unused(&self);
}
struct PureImpl;
impl OverriddenDefaultTr for PureImpl {
    const D: usize = 5;
}
impl PureDynTr for PureImpl {
    fn unused(&self) {}
}
trait RecursiveLayout {
    type MaybeUninit: ?Sized + RecursiveLayout;
}
impl RecursiveLayout for u8 {
    type MaybeUninit = core::mem::MaybeUninit<u8>;
}
impl<T: RecursiveLayout> RecursiveLayout for core::mem::MaybeUninit<T> {
    type MaybeUninit = core::mem::MaybeUninit<Self>;
}
const fn check_layout<T: RecursiveLayout>() -> usize {
    1
}
const SZ: usize = {
    let _p = S::<u8>::P;
    let u = PureImpl;
    let _d: &dyn PureDynTr = &u;
    <PureImpl as OverriddenDefaultTr>::D
        + core::mem::size_of::<&dyn PureDynTr>()
        + check_layout::<u8>()
};
pub trait Marker {
    fn only_derive()
    where
        Self: Sized;
}
const _: () = {
    impl<T> Marker for [T] {
        #[allow(dead_code)]
        fn only_derive() {}
    }
};
pub fn selected(x: usize) -> usize {
    #[allow(dead_code)]
    fn helper_iter<I: Iterator>(_x: I) -> Option<I::Item> {
        None
    }
    x.wrapping_add(SZ)
}
"#;
    let triv_ok_fix = Capture::new(trivial_generic_ok_src);
    let triv_ok_out = triv_ok_fix.selected_command().output().unwrap();
    assert!(
        triv_ok_out.status.success(),
        "expected generic ZST trivial_const, overridden trait default, and pure &dyn PureTr to succeed:\n{}\n{}",
        stdout(&triv_ok_out),
        stderr(&triv_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&triv_ok_fix.output.join("Captured.lean"));
    let slice_impl_fix = Capture::new(trivial_generic_ok_src);
    let slice_impl_out = slice_impl_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"_::<impl Marker for [T]>::only_derive","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        slice_impl_out.status.success(),
        "expected impl method weakening `Self: Sized` on `[T]` to instantiate cleanly:\n{}\n{}",
        stdout(&slice_impl_out),
        stderr(&slice_impl_out)
    );

    let trivial_generic_bad_src = br#"trait ErasePhantom {
    type Out;
}
impl<X> ErasePhantom for X {
    type Out = core::marker::PhantomData<()>;
}
pub struct S<T>(core::marker::PhantomData<T>);
impl<T> S<T> {
    pub const P: <(T, [u8; { core::panic::Location::caller().file().len() }]) as ErasePhantom>::Out =
        core::marker::PhantomData;
}
const SZ: usize = {
    let _p = S::<u8>::P;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let triv_bad_fix = Capture::new(trivial_generic_bad_src);
    assert_unsupported_location_audit(
        &triv_bad_fix.selected_command().output().unwrap(),
        "generic ZST trivial_const with ambient projection",
    );

    // 7. Nested `StmtKind::Item` declarations inside CTFE and selected bodies.
    let nested_items_bad_src = br#"const N_FN: usize = {
    #[allow(dead_code)]
    fn inner()
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {}
    1
};
const N_GEN_FN: usize = {
    #[allow(dead_code)]
    fn generic_inner<T>()
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {}
    1
};
const N_STRUCT: usize = {
    #[allow(dead_code)]
    struct Inner
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    1
};
const N_TRAIT: usize = {
    trait LocalTr
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {
        const V: usize;
    }
    struct LocalS;
    impl LocalTr for LocalS {
        const V: usize = 2;
    }
    <LocalS as LocalTr>::V
};
const N_ENUM: usize = {
    #[allow(dead_code)]
    #[repr(u8)]
    enum Inner {
        A = {
            if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
        },
        B = 2,
    }
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_FN)
}
pub fn selected_gen_fn(x: usize) -> usize {
    x.wrapping_add(N_GEN_FN)
}
pub fn selected_struct(x: usize) -> usize {
    x.wrapping_add(N_STRUCT)
}
pub fn selected_trait(x: usize) -> usize {
    x.wrapping_add(N_TRAIT)
}
pub fn selected_enum(x: usize) -> usize {
    x.wrapping_add(N_ENUM)
}
"#;
    let nested_fix = Capture::new(nested_items_bad_src);
    for (sel, label) in [
        ("selected", "nested fn where-clause in CTFE"),
        ("selected_gen_fn", "nested generic fn where-clause in CTFE"),
        ("selected_struct", "nested struct where-clause in CTFE"),
        ("selected_trait", "nested trait where-clause in CTFE"),
        ("selected_enum", "nested enum discriminant in CTFE"),
    ] {
        let out = nested_fix.command().args(["--select", sel]).output().unwrap();
        assert_unsupported_location_audit(&out, label);
    }

    // 8. Pure polymorphically recursive untaken `const fn` call terminates
    // cleanly under `DefId`-only transitive MIR summarization without stack
    // overflow or false rejection.
    let poly_rec_src = br#"const fn poly<T>() -> usize {
    if false {
        poly::<(T, T)>()
    } else {
        1
    }
}
const N: usize = poly::<u8>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let poly_fix = Capture::new(poly_rec_src);
    let poly_out = poly_fix.selected_command().output().unwrap();
    assert!(
        poly_out.status.success(),
        "expected pure polymorphically recursive const fn to succeed:\n{}\n{}",
        stdout(&poly_out),
        stderr(&poly_out)
    );
}

#[test]
fn captures_reject_ctfe_allowlist_regressions_and_admit_defaulted_infer_ty_alias() {
    // 1. Nested generic associated items inside non-generic impls, bodies of
    // generic nested impl/trait items, closures inside generic nested
    // functions, and array-length `AnonConst`s inside generic nested functions
    // fail closed, while `zerocopy`-style pure compile-time trait equivalence
    // helpers (`fn is_trait` / `fn f`) succeed.
    let nested_allowlist_ok_src = br#"pub fn ok_zerocopy_style(x: u32) -> u32 {
    trait Marker {}
    impl Marker for u32 {}
    impl<T: Marker> Marker for [T; 4] {}
    #[allow(dead_code)]
    fn is_trait<T: Marker, R: Marker>() {}
    #[allow(dead_code)]
    fn f<const N: usize>() {
        let _: [u8; N];
        let _: [u8; 4] = [0u8; 4];
        is_trait::<u32, [u32; 4]>();
    }
    x.wrapping_add(1)
}
"#;
    let nested_allowlist_ok_fix = Capture::new(nested_allowlist_ok_src);
    let ok_zc_out = nested_allowlist_ok_fix
        .command()
        .args(["--select", "ok_zerocopy_style"])
        .output()
        .unwrap();
    assert!(
        ok_zc_out.status.success(),
        "expected zerocopy-style pure nested generic helper to succeed:\n{}\n{}",
        stdout(&ok_zc_out),
        stderr(&ok_zc_out)
    );
    compile_captured_lean_if_trusted_sources_present(
        &nested_allowlist_ok_fix.output.join("Captured.lean"),
    );

    let nested_allowlist_bad_src = br#"pub fn bad_nongen_impl_gen_assoc(x: u32) -> u32 {
    struct Local;
    impl Local {
        #[allow(dead_code)]
        fn m<T>()
        where
            [u8; { core::panic::Location::caller().file().len() }]: Sized,
        {}
    }
    x
}
pub fn bad_gen_impl_method_body(x: u32) -> u32 {
    struct Local<T>(core::marker::PhantomData<T>);
    impl<T> Local<T> {
        #[allow(dead_code)]
        fn m() {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        }
    }
    x
}
pub fn bad_gen_trait_default_body(x: u32) -> u32 {
    trait LocalTr<T> {
        #[allow(dead_code)]
        fn d() {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        }
    }
    x
}
pub fn bad_gen_fn_closure_body(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = || {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        };
    }
    x
}
pub fn bad_gen_fn_array_anon_const(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = [0u8; { core::panic::Location::caller().file().len() }];
    }
    x
}
"#;
    let nested_allowlist_bad_fix = Capture::new(nested_allowlist_bad_src);
    for (sel, label) in [
        ("bad_nongen_impl_gen_assoc", "non-generic nested impl with generic method where-clause"),
        ("bad_gen_impl_method_body", "generic nested impl method body with const item"),
        ("bad_gen_trait_default_body", "generic nested trait default body with const item"),
        ("bad_gen_fn_closure_body", "closure inside generic nested fn with const item"),
        ("bad_gen_fn_array_anon_const", "array-length AnonConst inside generic nested fn"),
    ] {
        let out = nested_allowlist_bad_fix.command().args(["--select", sel]).output().unwrap();
        assert_unsupported_location_audit(&out, label);
    }

    // 2. Distinct generic instantiations (`Wrap<Good>`, `Wrap<Mid>`, and
    // `Wrap<Bad>`) must never be skipped or cached incomplete by DefId-only
    // re-entrancy guards.
    let cycle_cache_src = br#"struct Good;
struct Mid;
struct Bad;
struct Wrap<T>(core::marker::PhantomData<T>);
trait Step {
    type S: Step;
}
impl Step for Good {
    type S = Mid;
}
impl Step for Mid {
    type S = Bad;
}
impl Step for Bad {
    type S = Bad;
}
trait Super {
    type X;
}
impl Super for Bad {
    type X = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait WrapperMarker {}
impl WrapperMarker for Wrap<Bad> {}
trait Tr {
    type Tag: Super<X = [u8; 2]>
    where
        Self: WrapperMarker;
    type Next: Tr;
}
impl<T: Step> Tr for Wrap<T> {
    type Tag = Bad
    where
        Self: WrapperMarker;
    type Next = Wrap<T::S>;
}
const fn hold<T: Tr>() -> usize {
    1
}
const N_SINGLE: usize = hold::<Wrap<Good>>();
const N_PAIRED: usize = hold::<Wrap<Good>>() + hold::<Wrap<Bad>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_SINGLE)
}
pub fn selected_paired(x: usize) -> usize {
    x.wrapping_add(N_PAIRED)
}
"#;
    let cycle_fix = Capture::new(cycle_cache_src);
    assert_unsupported_location_audit(
        &cycle_fix.selected_command().output().unwrap(),
        "distinct generic instantiations across recursive assoc-type chain standalone",
    );
    assert_unsupported_location_audit(
        &cycle_fix.command().args(["--select", "selected_paired"]).output().unwrap(),
        "distinct generic instantiations across recursive assoc-type chain paired",
    );

    // 3. `OverloadedDeref` adjustments (`s.0`), explicit `*s`, and overloaded
    // operator trait methods (`s == s`) inside RPIT/closure bodies must fail
    // closed when their `impl` or `Target` depends on `Location::caller()`.
    let deref_rpit_src = br#"trait Choice {
    type Out;
}
impl Choice for [u8; 1] {
    type Out = u8;
}
impl Choice for [u8; 2] {
    type Out = u16;
}
struct S;
impl core::ops::Deref for S {
    type Target = (<[u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }] as Choice>::Out,);
    fn deref(&self) -> &Self::Target {
        unreachable!()
    }
}
struct EqS;
impl PartialEq for EqS
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
fn h_autoderef() -> impl Sized {
    let s = S;
    s.0
}
fn h_explicit_deref() -> impl Sized {
    let s = S;
    (*s).0
}
fn h_overloaded_eq() -> impl Sized {
    let _ = EqS == EqS;
    0u8
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N_AUTO: usize = size_of_ret(h_autoderef);
const N_EXPL: usize = size_of_ret(h_explicit_deref);
const N_EQ: usize = size_of_ret(h_overloaded_eq);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_AUTO)
}
pub fn selected_explicit(x: usize) -> usize {
    x.wrapping_add(N_EXPL)
}
pub fn selected_eq(x: usize) -> usize {
    x.wrapping_add(N_EQ)
}
"#;
    let deref_fix = Capture::new(deref_rpit_src);
    assert_unsupported_location_audit(
        &deref_fix.selected_command().output().unwrap(),
        "overloaded Deref adjustment in RPIT",
    );
    assert_unsupported_location_audit(
        &deref_fix.command().args(["--select", "selected_explicit"]).output().unwrap(),
        "explicit unary *s Deref::deref in RPIT",
    );
    assert_unsupported_location_audit(
        &deref_fix.command().args(["--select", "selected_eq"]).output().unwrap(),
        "overloaded PartialEq::eq impl where-clause in RPIT",
    );

    // 4. `--allow-unstable-feature=generic_const_exprs` with an ambient CTFE
    // expression fails closed.
    let gce_src = br#"#![allow(incomplete_features)]
#![feature(generic_const_exprs)]
const fn sneaky() -> usize {
    if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
}
#[allow(dead_code)]
struct Holder<const M: usize>;
const fn make<const N: usize>() -> usize
where
    Holder<{ N + sneaky() }>: Sized,
{
    N
}
const V: usize = make::<1>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(V)
}
"#;
    let gce_fix = Capture::new(gce_src);
    let gce_out = gce_fix
        .selected_command()
        .arg("--allow-unstable-feature=generic_const_exprs")
        .output()
        .unwrap();
    assert_unsupported_location_audit(&gce_out, "generic_const_exprs ambient CTFE");

    // 5. Local non-opaque `FnDef` items (and coerced `fn()` function-pointer
    // allocations) with eager `TyAlias` bounds or omitted trait defaults in
    // HIR `fn_decl` fail closed.
    let fn_decl_src = br#"#[allow(type_alias_bounds)]
type WhereAlias
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
= u8;
trait BadDefaultTr<T = [u8; { core::panic::Location::caller().file().len() }]> {}
impl<T> BadDefaultTr<T> for u8 {}
#[allow(type_alias_bounds)]
type DefaultTrAlias<X: BadDefaultTr> = core::marker::PhantomData<X>;
fn sneaky_ret() -> WhereAlias {
    0
}
fn sneaky_arg(_: DefaultTrAlias<u8>) {}
const fn use_fn<F: Copy>(_f: F) -> usize {
    1
}
const FN_PTR: fn() -> u8 = sneaky_ret;
const N_RET: usize = use_fn(sneaky_ret);
const N_ARG: usize = use_fn(sneaky_arg);
const N_PTR: usize = {
    let _f = FN_PTR;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_RET)
}
pub fn selected_arg(x: usize) -> usize {
    x.wrapping_add(N_ARG)
}
pub fn selected_ptr(x: usize) -> usize {
    x.wrapping_add(N_PTR)
}
"#;
    let fn_decl_fix = Capture::new(fn_decl_src);
    assert_unsupported_location_audit(
        &fn_decl_fix.selected_command().output().unwrap(),
        "local FnDef HIR fn_decl eager TyAlias return",
    );
    assert_unsupported_location_audit(
        &fn_decl_fix.command().args(["--select", "selected_arg"]).output().unwrap(),
        "local FnDef HIR fn_decl omitted trait default",
    );
    assert_unsupported_location_audit(
        &fn_decl_fix.command().args(["--select", "selected_ptr"]).output().unwrap(),
        "GlobalAlloc::Function coerced fn pointer",
    );

    // 6. RPITIT `Opaque` audited before `FnDef` (`size_of_ret<R, F>`) must not
    // suppress auditing `Self: Sized`-guarded associated types on the
    // enclosing trait.
    let rpitit_header_src = br#"trait BadSizedAssocTr {
    type A: Sized
    where
        Self: Sized,
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    fn make() -> impl Sized {
        0u8
    }
}
impl BadSizedAssocTr for [u8] {}
const fn size_of_ret<R, F: FnOnce() -> R + Copy>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(<[u8] as BadSizedAssocTr>::make);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let rpitit_fix = Capture::new(rpitit_header_src);
    assert_unsupported_location_audit(
        &rpitit_fix.selected_command().output().unwrap(),
        "RPITIT Opaque before FnDef parent trait audit",
    );

    // 7. Generic `TyAlias` combining `_` (`GenericArg::Infer`) with omitted
    // defaulted parameters not recovered by RHS unification succeeds when pure
    // and fails closed when the omitted default embeds `Location::caller()`.
    let alias_infer_default_ok_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type EraseWrap<T = u8, B = u16> = (T, <B as Erase>::Out);
type DepDefaultWrap<T = u8, B = core::marker::PhantomData<T>> = (T, <B as Erase>::Out);
pub fn selected(v: u8) -> u8 {
    let x: EraseWrap<_> = (v, 2u8);
    let y: DepDefaultWrap<_> = (x.0, x.1);
    y.0
}
"#;
    let alias_ok_fix = Capture::new(alias_infer_default_ok_src);
    let alias_ok_out = alias_ok_fix.selected_command().output().unwrap();
    assert!(
        alias_ok_out.status.success(),
        "expected pure EraseWrap<_> with omitted defaulted param to succeed:\n{}\n{}",
        stdout(&alias_ok_out),
        stderr(&alias_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&alias_ok_fix.output.join("Captured.lean"));

    let alias_infer_default_bad_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type SneakyEraseWrap<T = u8, B = [u8; { core::panic::Location::caller().file().len() }]> =
    (T, <B as Erase>::Out);
pub fn selected(v: u8) -> u8 {
    let x: SneakyEraseWrap<_> = (v, 2u8);
    x.0
}
"#;
    let alias_bad_fix = Capture::new(alias_infer_default_bad_src);
    assert_unsupported_location_audit(
        &alias_bad_fix.selected_command().output().unwrap(),
        "SneakyEraseWrap<_> with ambient omitted default",
    );
}

#[test]
fn captures_reject_round7_ctfe_regressions_and_admit_benign_companions() {
    // 1. Diverging `TerminatorKind::Call { target: None }` and dead calls after
    // `return` must audit `func`, `args`, and callee `required_consts`, while
    // admitting benign `panic!("...")` and `unreachable_unchecked()`.
    let diverging_cases: &[(&str, &[u8])] = &[
        (
            "diverging call with ambient where-clause",
            br#"fn bad_diverge() -> !
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        bad_diverge();
    }
    x
}
"#,
        ),
        (
            "diverging call passing Location::caller FnDef arg",
            br#"fn diverge_sink<F>(_f: F) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(core::panic::Location::caller);
    }
    x
}
"#,
        ),
        (
            "diverging call passing #[track_caller] FnDef arg",
            br#"#[track_caller]
fn tracked() {}
fn diverge_sink<F>(_f: F) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(tracked);
    }
    x
}
"#,
        ),
        (
            "diverging call passing PhantomData<Location> ZST arg",
            br#"fn diverge_sink<T>(_v: T) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(core::marker::PhantomData::<&'static core::panic::Location<'static>>);
    }
    x
}
"#,
        ),
        (
            "diverging call to #[track_caller] callee",
            br#"#[track_caller]
fn diverge_tracked() -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_tracked();
    }
    x
}
"#,
        ),
        (
            "diverging call to trait impl #[track_caller] callee",
            br#"trait DivergeTr {
    fn boom() -> !;
}
struct S;
impl DivergeTr for S {
    #[track_caller]
    fn boom() -> ! {
        loop {}
    }
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        <S as DivergeTr>::boom();
    }
    x
}
"#,
        ),
        (
            "diverging call with Location in callee generic args",
            br#"fn diverge_generic<T>() -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_generic::<&'static core::panic::Location<'static>>();
    }
    x
}
"#,
        ),
        (
            "diverging call to generic helper with inline const Location::caller",
            br#"fn bad_diverge_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        bad_diverge_body::<u8>();
    }
    x
}
"#,
        ),
        (
            "conservative HIR audit of unreachable call after return",
            br#"fn bad_callee<T>()
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    return x;
    #[allow(unreachable_code)]
    {
        bad_callee::<u8>();
        x
    }
}
"#,
        ),
        (
            "conservative HIR audit of unreachable generic call with inline const",
            br#"fn bad_callee_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    return x;
    #[allow(unreachable_code)]
    {
        bad_callee_body::<u8>();
        x
    }
}
"#,
        ),
        (
            "reified fn pointer to generic helper with inline const Location::caller",
            br#"fn bad_diverge_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        let p: fn() -> ! = bad_diverge_body::<u8>;
        p();
    }
    x
}
"#,
        ),
    ];
    for &(label, src) in diverging_cases {
        let fix = Capture::new(src);
        assert_unsupported_location_audit(&fix.selected_command().output().unwrap(), label);
    }

    let diverging_ok_src = br#"pub fn selected(x: u32) -> u32 {
    assert!(x != u32::MAX - 1);
    if x == u32::MAX {
        panic!();
    }
    x
}
"#;
    let diverging_ok_fix = Capture::new(diverging_ok_src);
    let diverging_ok_out = diverging_ok_fix.selected_command().output().unwrap();
    assert!(
        diverging_ok_out.status.success(),
        "expected untaken literal panic!() to capture cleanly:\n{}\n{}",
        stdout(&diverging_ok_out),
        stderr(&diverging_ok_out)
    );

    // 2. `Res::SelfTyAlias` in nested generic `impl<T> Wrap<T>` / ADT and
    // blanket-impl `<T as Sneaky>::Out` without `T: Sneaky` caller bound must
    // fail closed, while rigid `<T as CleanTr>::Out` and pure blanket impls
    // succeed.
    let self_ty_alias_bad_src = br#"trait Sneaky {
    type Out;
}
struct Wrap<T>(core::marker::PhantomData<T>);
impl<T> Sneaky for Wrap<T> {
    type Out = [u8; { core::panic::Location::caller().file().len() }];
}
pub fn selected(x: u32) -> u32 {
    impl<T> Wrap<T> {
        fn helper(_: <Self as Sneaky>::Out) {}
    }
    x
}
"#;
    let self_alias_fix = Capture::new(self_ty_alias_bad_src);
    assert_unsupported_location_audit(
        &self_alias_fix.selected_command().output().unwrap(),
        "generic SelfTyAlias <Self as Sneaky>::Out in nested impl",
    );

    let blanket_proj_bad_src = br#"trait Sneaky {
    type Out;
}
impl<U> Sneaky for U {
    type Out = [u8; { core::panic::Location::caller().file().len() }];
}
pub fn selected(x: u32) -> u32 {
    fn nested<T>(_: <T as Sneaky>::Out) {}
    let _ = nested::<u8>;
    x
}
"#;
    let blanket_bad_fix = Capture::new(blanket_proj_bad_src);
    assert_unsupported_location_audit(
        &blanket_bad_fix.selected_command().output().unwrap(),
        "blanket-impl <T as Sneaky>::Out without T: Sneaky bound",
    );

    let mismatched_rigid_proj_cases: &[(&str, &[u8])] = &[
        (
            "rigid T: Tr<u8> projecting <T as Tr<u16>>::Out via blanket impl",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Tr<u8>>(_: Option<<T as Tr<u16>>::Out>) {}
    x
}
"#,
        ),
        (
            "rigid T: Tr<u8> + Tr<u32> projecting <T as Tr<u16>>::Out via blanket impl",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Tr<u8> + Tr<u32>>(_: Option<<T as Tr<u16>>::Out>) {}
    x
}
"#,
        ),
        (
            "nested const item fn g<T: Tr<u8>> projecting <T as Tr<u16>>::Out",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub const C: u32 = {
    #[allow(dead_code)]
    fn g<T: Tr<u8>>(_: Option<<T as Tr<u16>>::Out>) {}
    1
};
pub fn selected(x: u32) -> u32 {
    x.wrapping_add(C)
}
"#,
        ),
        (
            "nested supertrait Sub: Tr<u8> projecting <Self as Tr<u16>>::Out in method",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T: ?Sized> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Sub: Tr<u8> {
        fn f(_: Option<<Self as Tr<u16>>::Out>);
    }
    x
}
"#,
        ),
        (
            "supertrait Sub: Tr<u8> projecting <Self as Tr<u16>>::Out in where-clause",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T: ?Sized> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub trait Sub: Tr<u8>
where
    <Self as Tr<u16>>::Out: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Sub>() {}
    x
}
"#,
        ),
        (
            "const-generic rigid T: CTr<0> projecting <T as CTr<1>>::Out via blanket impl",
            br#"pub trait CTr<const N: usize> {
    type Out;
}
impl<T> CTr<1> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: CTr<0>>(_: Option<<T as CTr<1>>::Out>) {}
    x
}
"#,
        ),
    ];
    for &(label, src) in mismatched_rigid_proj_cases {
        let fix = Capture::new(src);
        assert_unsupported_location_audit(&fix.selected_command().output().unwrap(), label);
    }

    let rigid_and_pure_blanket_ok_src = br#"trait CleanTr {
    type Out;
}
trait ParamTr<U> {
    type Out;
}
impl<T: ?Sized> ParamTr<u16> for T {
    type Out = [u8; 2];
}
trait ParamSub: ParamTr<u8>
where
    <Self as ParamTr<u8>>::Out: Sized,
{
}
trait ConstTr<const N: usize> {
    type Out;
}
impl<T> ConstTr<1> for T {
    type Out = [u8; 2];
}
trait PureBlanket {
    type Ptr;
}
impl<U> PureBlanket for U {
    type Ptr = *const U;
}
pub fn selected(x: u32) -> u32 {
    trait NestedParamSub: ParamTr<u8> {
        fn f(_: Option<<Self as ParamTr<u8>>::Out>);
    }
    fn nested_rigid<T: CleanTr>(_: <T as CleanTr>::Out, _: T::Out) {}
    fn nested_exact_ty_arg<T: ParamTr<u8>>(_: Option<<T as ParamTr<u8>>::Out>) {}
    fn nested_exact_super<T: ParamSub>() {}
    fn nested_exact_const_arg<T: ConstTr<0>>(_: Option<<T as ConstTr<0>>::Out>) {}
    fn nested_blanket<T>(_: <T as PureBlanket>::Ptr) {}
    x
}
"#;
    let rigid_ok_fix = Capture::new(rigid_and_pure_blanket_ok_src);
    let rigid_ok_out = rigid_ok_fix.selected_command().output().unwrap();
    assert!(
        rigid_ok_out.status.success(),
        "expected rigid T: CleanTr and pure blanket projection in nested fn to succeed:\n{}\n{}",
        stdout(&rigid_ok_out),
        stderr(&rigid_ok_out)
    );

    // 3. `visit_trait_ref` on `PolymorphicHirAllowlistVisitor` and
    // `HirCtfeDepVisitor` catches trait bounds, supertraits, trait aliases, and
    // unenforced `#[allow(type_alias_bounds)]` bounds, while admitting pure
    // unenforced type-alias bounds.
    let nested_trait_bound_bad_src = br#"trait BadWhereTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    fn nested<T: BadWhereTr>(_v: T) {}
    x
}
"#;
    let nested_tr_fix = Capture::new(nested_trait_bound_bad_src);
    assert_unsupported_location_audit(
        &nested_tr_fix.selected_command().output().unwrap(),
        "nested generic fn with BadWhereTr trait bound",
    );

    let unenforced_ty_alias_bad_src = br#"trait BadWhereTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
struct NonImpl;
#[allow(type_alias_bounds)]
type Unenforced<T: BadWhereTr> = *const T;
pub fn selected(x: u32) -> u32 {
    let _p: Unenforced<NonImpl> = core::ptr::null();
    x
}
"#;
    let unenforced_bad_fix = Capture::new(unenforced_ty_alias_bad_src);
    assert_unsupported_location_audit(
        &unenforced_bad_fix.selected_command().output().unwrap(),
        "unenforced type_alias_bounds referencing BadWhereTr",
    );

    let unenforced_ty_alias_ok_src = br#"#[allow(dead_code)]
struct NonCopy(u32);
#[allow(type_alias_bounds)]
type PureUnenforced<T: Copy> = *const T;
const SZ: usize = core::mem::size_of::<PureUnenforced<NonCopy>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let unenforced_ok_fix = Capture::new(unenforced_ty_alias_ok_src);
    let unenforced_ok_out = unenforced_ok_fix.selected_command().output().unwrap();
    assert!(
        unenforced_ok_out.status.success(),
        "expected pure unenforced type_alias_bounds to succeed:\n{}\n{}",
        stdout(&unenforced_ok_out),
        stderr(&unenforced_ok_out)
    );

    // 4. Non-monomorphized (`instance == None`) selected or `LocalCall` trait
    // impl methods must audit enclosing trait where-clauses, supertraits, and
    // associated-type bounds.
    let non_mono_trait_method_bad_src = br#"pub struct S;
pub trait BadAssocBoundTr {
    type Tag: Sized
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    fn run(x: u32) -> u32;
}
impl BadAssocBoundTr for S {
    type Tag = u8;
    fn run(x: u32) -> u32 {
        x
    }
}
pub fn selected(x: u32) -> u32 {
    <S as BadAssocBoundTr>::run(x)
}
"#;
    let non_mono_bad_fix = Capture::new(non_mono_trait_method_bad_src);
    assert_unsupported_location_audit(
        &non_mono_bad_fix.selected_command().output().unwrap(),
        "LocalCall to non-generic trait impl method with ambient trait assoc bound",
    );
    let mut direct_select_cmd = non_mono_bad_fix.command();
    direct_select_cmd.arg("--select=<S as BadAssocBoundTr>::run");
    assert_unsupported_location_audit(
        &direct_select_cmd.output().unwrap(),
        "direct --select on non-generic trait impl method with ambient trait assoc bound",
    );

    // 5. Recursive `dyn Tr` existential cycles must still audit ambient inner
    // projections during CTFE evaluation.
    let dyn_scc_bad_src = br#"trait Outer {
    type InnerTy: ?Sized;
}
trait Inner {
    type Next: ?Sized;
}
const SZ: usize = core::mem::size_of::<
    *const dyn Outer<
        InnerTy = dyn Inner<
            Next = dyn Outer<InnerTy = [u8; core::panic::Location::caller().file().len()]>,
        >,
    >,
>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let dyn_scc_bad_fix = Capture::new(dyn_scc_bad_src);
    assert_unsupported_location_audit(
        &dyn_scc_bad_fix.selected_command().output().unwrap(),
        "recursive dyn existential SCC with ambient inner/projection type",
    );

    let dyn_scc_ok_src = br#"trait PureRecDyn {
    fn next(&self) -> *const dyn PureRecDyn;
}
const PTR_SZ: usize = core::mem::size_of::<*const dyn PureRecDyn>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(PTR_SZ)
}
"#;
    let dyn_scc_ok_fix = Capture::new(dyn_scc_ok_src);
    let dyn_scc_ok_out = dyn_scc_ok_fix.selected_command().output().unwrap();
    assert!(
        dyn_scc_ok_out.status.success(),
        "expected pure recursive dyn trait pointer in const to succeed:\n{}\n{}",
        stdout(&dyn_scc_ok_out),
        stderr(&dyn_scc_ok_out)
    );
}

#[test]
fn captures_admit_nested_generic_impl_consts_and_local_macros_while_refusing_ambient_channels() {
    // Positive: `zerocopy`-style nested `LayoutFacts` helper with rigid trait
    // associated const, concrete field/method accesses, defaulted-param enum
    // pattern (`SizeInfo::SliceDst(TrailingSliceLayout { .. })`), local
    // declarative `macro_rules!`, and diverging `panic!("unreachable")` must
    // capture cleanly.
    let ok_src = br#"pub struct TrailingSlice<E = usize> {
    pub elem_size: E,
}
pub enum SizeKind<E = usize> {
    Sized { size: usize },
    SliceDst(TrailingSlice<E>),
}
pub struct LayoutDesc {
    pub kind: SizeKind,
}
impl LayoutDesc {
    pub const fn compute(&self) -> Result<usize, ()> {
        macro_rules! local_check {
            ($e:expr) => {
                if !$e {
                    panic!("failed");
                }
            };
        }
        match self.kind {
            SizeKind::Sized { size } => {
                local_check!(size <= usize::MAX);
                Ok(size)
            }
            SizeKind::SliceDst(TrailingSlice { elem_size }) => Ok(elem_size),
        }
    }
}
pub trait KnownMeta {
    const DESC: LayoutDesc;
}
impl KnownMeta for u32 {
    const DESC: LayoutDesc = LayoutDesc { kind: SizeKind::Sized { size: 4 } };
}
pub fn helper<T: ?Sized + KnownMeta>() -> usize {
    trait Facts {
        const VAL: usize;
    }
    impl<T: ?Sized> Facts for T
    where
        T: KnownMeta,
    {
        const VAL: usize = match T::DESC.kind {
            SizeKind::SliceDst(TrailingSlice { elem_size: 0 }) => usize::MAX,
            _ => match T::DESC.compute() {
                Ok(v) => v,
                Err(_) => panic!("unreachable"),
            },
        };
    }
    T::VAL
}
"#;
    let ok_fix = Capture::new(ok_src);
    let ok_out = ok_fix
        .command()
        .args(["--instantiate", r#"{"path":"helper","args":["u32"]}"#])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected pure nested generic impl const + local macro_rules! to capture cleanly:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));

    // Negatives: uninstantiated nested generic impl assoc consts, mismatched
    // rigid assoc const args, defaulted trait assoc consts, ambient assoc const
    // types, concrete method calls with ambient bodies/required_consts, and
    // ambient built-in macros expanded by local `macro_rules!` must all fail
    // closed.
    let bad_cases: &[(&str, &[u8], &[&str])] = &[
        (
            "nested generic impl assoc const calling Location::caller()",
            br#"pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Tr { const BAD: usize; }
    impl<T> Tr for T {
        const BAD: usize = core::panic::Location::caller().file().len();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling local #[track_caller] const fn",
            br#"#[track_caller]
const fn tracked() -> usize { 1 }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Tr { const BAD: usize; }
    impl<T> Tr for T {
        const BAD: usize = tracked();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing mismatched blanket <T as Tr<u16>>::EVIL",
            br#"pub trait Tr<U> { const EVIL: usize; }
impl<T> Tr<u16> for T {
    const EVIL: usize = core::panic::Location::caller().file().len();
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: Tr<u8>> Helper for T {
        const VAL: usize = <T as Tr<u16>>::EVIL;
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing defaulted trait assoc const",
            br#"pub trait DefTr {
    const EVIL: usize = core::panic::Location::caller().file().len();
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: DefTr> Helper for T {
        const VAL: usize = T::EVIL;
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing rigid assoc const with ambient type",
            br#"pub trait BadTyTr {
    const X: [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: BadTyTr> Helper for T {
        const VAL: usize = { let _ = T::X; 0 };
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling concrete const method with Location::caller()",
            br#"pub struct Concrete;
impl Concrete {
    pub const fn bad(&self) -> usize {
        core::panic::Location::caller().file().len()
    }
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = Concrete.bad();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic fn calling concrete method with inline const Location::caller()",
            br#"pub struct Concrete;
impl Concrete {
    pub fn bad(&self) -> usize {
        const { core::panic::Location::caller().file().len() }
    }
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = Concrete.bad();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "local macro_rules! expanding file!() inside selected body",
            br#"pub fn selected(x: usize) -> usize {
    macro_rules! bad_file {
        () => { file!().len() };
    }
    x.wrapping_add(bad_file!())
}
"#,
            &["built-in `file!()` macro is unsupported"],
        ),
        (
            "nested generic impl assoc const calling polymorphic wrapper -> tracked()",
            br#"#[track_caller]
const fn tracked() -> usize { 1 }
const fn wrapper<U>() -> usize { tracked() }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = wrapper::<T>();
    }
    x
}
"#,
            &["#[track_caller]", "caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling 0-param const fn wrapper -> tracked()",
            br#"#[track_caller]
const fn tracked() -> usize { 1 }
const fn wrapper() -> usize { tracked() }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = wrapper();
    }
    x
}
"#,
            &["#[track_caller]", "caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling user #[track_caller] diverging const fn",
            br#"#[track_caller]
const fn my_panic() -> ! {
    panic!("boom")
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = if true { 0 } else { my_panic() };
    }
    x
}
"#,
            &["#[track_caller]", "caller locations depend on build paths"],
        ),
    ];
    for &(label, src, needles) in bad_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_reject_round8_and_unmonomorphized_ctfe_bypasses_and_admit_pure_controls() {
    // 1. All 6 Gate-2 R8 bypass triggers + generic 2-hop diverging TypeId +
    //    const_eval_select + static/promoted ambient channels.
    let select_cases: &[(&str, &[u8], &[&str], &[&str])] = &[
        (
            "r8_01_opaque_explicit_item_bounds",
            br#"trait Tr {}
impl Tr for u8 where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
fn make_opaque() -> impl Tr { 0u8 }
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(make_opaque);
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02a_nested_poly_impl_supertrait_blanket",
            br#"struct Wrap<T>(T);
trait Super {}
trait Sub: Super {}
impl<T> Super for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
pub fn selected(x: u32) -> u32 {
    impl<T> Sub for Wrap<T> {}
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02b_nested_poly_adt_where_blanket",
            br#"struct Wrap<T>(T);
trait Gate {}
impl<T> Gate for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
#[allow(dead_code)]
struct NeedGate<T>(T) where Wrap<T>: Gate;
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn nested<T>(_: NeedGate<T>) {}
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02c_nested_poly_callee_where_blanket",
            br#"struct Wrap<T>(T);
trait Gate {}
impl<T> Gate for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
fn need_gate<T>() where Wrap<T>: Gate {}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn nested<T>() { need_gate::<T>(); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_03a_two_hop_diverging_location",
            br#"fn level2<T>() -> ! {
    const { assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len()); }
    loop {}
}
fn level1() -> ! { level2::<u8>() }
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX { level1(); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_03a_two_hop_diverging_generic_type_id",
            br#"fn level2<T: 'static>() -> ! {
    const { let _ = core::any::TypeId::of::<T>(); }
    loop {}
}
fn level1<T: 'static>() -> ! { level2::<T>() }
pub fn selected<T: 'static>(x: u32) -> u32 {
    if x == u32::MAX { level1::<T>(); }
    x
}
"#,
            &["--instantiate", r#"{"path":"selected","args":["u8"]}"#],
            &["type_id"],
        ),
        (
            "r8_03b_one_hop_diverging_pattern_const",
            br#"const PAT_LOC: u32 = core::panic::Location::caller().line();
fn level1(v: u32) -> ! {
    match v {
        PAT_LOC => loop {},
        _ => loop {},
    }
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX { level1(x); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_04_overridden_trait_default_body_instantiate",
            br#"fn bad_callee<T>() where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
pub trait CallTr {
    fn call() -> usize { bad_callee::<u8>(); 0 }
}
pub enum S { V }
impl CallTr for S {
    fn call() -> usize { 1 }
}
"#,
            &["--instantiate", r#"{"path":"CallTr::call","args":["S"]}"#],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_05_gat_fn_name_collision_select",
            br#"pub trait Tr {
    #[allow(non_snake_case)]
    fn X() {}
    type X<'a>;
    fn g(x: u32) -> u32;
}
pub struct S;
impl Tr for S {
    type X<'a> = [u8; { core::panic::Location::caller().file().len() }];
    fn g(x: u32) -> u32 {
        let _ = core::mem::size_of::<Self::X<'static>>();
        x
    }
}
"#,
            &["--select=<S as Tr>::g"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_06_overloaded_add_required_consts_rpit",
            br#"struct S;
impl core::ops::Add for S {
    type Output = ();
    fn add(self, _: S) {
        const { assert!(core::panic::Location::caller().file().len() > 0); }
    }
}
fn h() -> impl Sized { let _ = S + S; 0u8 }
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "uninstantiated_generic_const_exprs_anon_const",
            br#"#![allow(incomplete_features)]
#![feature(generic_const_exprs)]
#[allow(dead_code)]
fn uninst<const N: usize>() -> [u8; { N + core::panic::Location::caller().file().len() }] {
    loop {}
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected", "--allow-unstable-feature=generic_const_exprs"],
            &["caller locations depend on build paths"],
        ),
        (
            "const_pointer_to_static",
            br#"static S: u8 = 7;
const P: &u8 = &S;
pub fn selected(x: u8) -> u8 { x.wrapping_add(*P) }
"#,
            &["--select=selected"],
            &["static"],
        ),
        (
            "unmonomorphized_generic_inline_const_type_id",
            br#"#[allow(dead_code)]
fn generic_only<T: 'static>() -> &'static core::any::TypeId {
    &const { core::any::TypeId::of::<T>() }
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["type_id"],
        ),
        (
            "unmonomorphized_generic_promoted_tracked_fn_ptr",
            br#"#[track_caller]
const fn tracked() -> u32 { 1 }
#[allow(dead_code)]
fn generic_only<T>() -> &'static fn() -> u32 {
    &(tracked as fn() -> u32)
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["#[track_caller]"],
        ),
        (
            "unselected_static_location_caller",
            br#"static S: usize = core::panic::Location::caller().file().len();
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "unselected_static_type_id",
            br#"static S: core::any::TypeId = core::any::TypeId::of::<u8>();
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["type_id"],
        ),
        (
            "unselected_static_promoted_location_caller",
            br#"static S: &[usize] = &[core::panic::Location::caller().file().len()];
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "static_nested_const_reading_static",
            br#"static A: u8 = 7;
#[allow(dead_code)]
static S: u8 = {
    const K: u8 = A;
    K
};
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["static"],
        ),
        (
            "assoc_const_generic_args_panic_location",
            br#"struct SizeOf<T>(core::marker::PhantomData<T>);
impl<T> SizeOf<T> {
    const VAL: usize = core::mem::size_of::<T>();
}
const SZ: usize = SizeOf::<core::panic::Location<'static>>::VAL;
pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }
"#,
            &["--select=selected"],
            &["Location"],
        ),
        (
            "const_trait_impl_dynamic_dispatch_ambient",
            br#"#![feature(const_trait_impl)]
pub const trait Sneaky {
    fn val() -> usize;
}
pub struct S;
impl const Sneaky for S {
    fn val() -> usize {
        let _ = core::any::TypeId::of::<S>();
        1
    }
}
const fn call_sneaky<T: [const] Sneaky>() -> usize {
    T::val()
}
const N: usize = call_sneaky::<S>();
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected", "--allow-unstable-feature=const_trait_impl"],
            &["trait method call", "type_id", "type-id"],
        ),
    ];
    for &(label, src, flags, needles) in select_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(flags).output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // 2. Positive controls: uncalled `const fn` calling `TypeId::of`, benign
    //    `const { assert!(...) }`, benign `const_eval_select` inside sysroot
    //    `usize::ilog10`, benign runtime `#[track_caller]`, and benign
    //    unselected static-to-static references (including promoted fragments
    //    owned by statics) must all capture cleanly.
    let pure_controls_src = br#"pub const fn uncalled_debug_type_id<T: 'static>() -> core::any::TypeId {
    core::any::TypeId::of::<T>()
}
static BASE_STATIC: u8 = 42;
#[allow(dead_code)]
static REF_STATIC: &u8 = &BASE_STATIC;
#[allow(dead_code)]
pub static STATIC_PROMOTED_SLICE: &[&u8] = &[&BASE_STATIC];
#[allow(dead_code)]
pub static STATIC_PROMOTED_DOUBLE_REF: &&u8 = &&BASE_STATIC;
#[allow(dead_code)]
pub static STATIC_PROMOTED_READ: &[u8] = &[BASE_STATIC];
const LOG_TEN: u32 = 1000usize.ilog10();
const ROT_LEFT: u32 = 1u32.rotate_left(3);
#[track_caller]
pub fn selected(x: u32) -> u32 {
    const { assert!(1 + 1 == 2); }
    x.wrapping_add(LOG_TEN).wrapping_add(ROT_LEFT)
}
"#;
    let pure_fix = Capture::new(pure_controls_src);
    let pure_out = pure_fix.selected_command().output().unwrap();
    assert!(
        pure_out.status.success(),
        "expected uncalled const fn, benign const assert!, runtime #[track_caller], \
         and unselected static-to-static ref to succeed:\n{}\n{}",
        stdout(&pure_out),
        stderr(&pure_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pure_fix.output.join("Captured.lean"));
}

#[test]
fn assume_stub_cli_and_attr_isolate_asm_target_feature_and_foreign_mod() {
    // 1. Positive CLI `--assume-stub` on a stable crate (no `register_tool`):
    //    stubs an `InlineAsm` fn, a `#[target_feature]` fn (with an internal
    //    `AnonConst` array repeat), an `AssocFn` with `InlineAsm`, and a
    //    `ForeignMod` `extern "Rust"` fn, allowing whole-crate capture of
    //    surrounding portable functions and callers of stubbed items.
    let cli_source = br#"#![no_std]

pub struct Arch;

impl Arch {
    pub fn assoc_asm(x: u32) -> u32 {
        let out: u32;
        unsafe {
            core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
        }
        out
    }
}

pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}

#[target_feature(enable = "sse2")]
pub unsafe fn sse2_leaf(x: u32) -> u32 {
    let buf: [u32; 4] = [x; 4];
    buf[0]
}

unsafe extern "Rust" {
    pub fn ext_helper(x: u32) -> u32;
}

pub fn portable_add(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub unsafe fn call_stubs(x: u32) -> u32 {
    let a = asm_leaf(x);
    let b = unsafe { ext_helper(a) };
    portable_add(b)
}
"#;
    let cli_fix = Capture::new(cli_source);
    let cli_out = cli_fix
        .command()
        .args([
            "--scope=crate",
            "--assume-stub=asm_leaf",
            "--assume-stub=sse2_leaf",
            "--assume-stub=Arch::assoc_asm",
            "--assume-stub=ext_helper",
            "--assume-stub=asm_leaf",
        ])
        .output()
        .expect("run --assume-stub crate capture");
    assert!(
        cli_out.status.success(),
        "expected --assume-stub crate capture to succeed:\n{}\n{}",
        stdout(&cli_out),
        stderr(&cli_out)
    );
    let manifest = cli_fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(
        manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["Arch::assoc_asm", "asm_leaf", "ext_helper", "sse2_leaf"])
    );
    let selected_paths: Vec<&str> = manifest["selected"]
        .as_array()
        .expect("selected array")
        .iter()
        .map(|s| s["path"].as_str().unwrap())
        .collect();
    assert_eq!(selected_paths.len(), 2, "stubs must not appear in selected: {selected_paths:?}");
    assert!(
        selected_paths.contains(&"portable_add") && selected_paths.contains(&"call_stubs"),
        "{selected_paths:?}"
    );
    // Stubbed items and their skipped body-internal children must record
    // `selected: false` in `manifest.census` so receipt coverage accounting
    // classifies the crate as `[SCOPED]` rather than `[OK]`.
    let cli_census = manifest["census"].as_array().expect("census array");
    for stub_path in ["asm_leaf", "sse2_leaf", "Arch::assoc_asm", "ext_helper"] {
        let entry = cli_census
            .iter()
            .find(|c| c["path"].as_str() == Some(stub_path))
            .unwrap_or_else(|| panic!("missing census entry for {stub_path}: {cli_census:?}"));
        assert_eq!(
            entry["selected"].as_bool(),
            Some(false),
            "stubbed item {stub_path} must have census selected=false: {entry}"
        );
        assert_eq!(
            entry["required"].as_bool(),
            Some(true),
            "stubbed item {stub_path} must remain required=true: {entry}"
        );
    }
    let stub_anon_consts: Vec<&Value> = cli_census
        .iter()
        .filter(|c| {
            c["kind"].as_str() == Some("AnonConst")
                && c["path"].as_str().is_some_and(|p| p.starts_with("sse2_leaf::"))
        })
        .collect();
    assert!(!stub_anon_consts.is_empty(), "expected sse2_leaf body AnonConst in census");
    for ac in stub_anon_consts {
        assert_eq!(
            ac["selected"].as_bool(),
            Some(false),
            "skipped body-internal child of stub must have census selected=false: {ac}"
        );
    }
    for ok_path in ["portable_add", "call_stubs"] {
        let entry = cli_census
            .iter()
            .find(|c| c["path"].as_str() == Some(ok_path))
            .unwrap_or_else(|| panic!("missing census entry for {ok_path}"));
        assert_eq!(entry["selected"].as_bool(), Some(true), "{entry}");
    }
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies array");
    assert_eq!(bodies.len(), 6, "expected 4 stubs + 2 portable bodies");
    let external_ids: Vec<&str> = bodies
        .iter()
        .filter(|b| b.get("is_external").and_then(Value::as_bool) == Some(true))
        .map(|b| {
            assert_eq!(b["blocks"].as_array().unwrap().len(), 0);
            b["identity"].as_str().unwrap()
        })
        .collect();
    assert_eq!(external_ids.len(), 4, "{external_ids:?}");
    let lean = cli_fix.lean_source();
    assert_eq!(lean.matches("isExternal := true").count(), 4, "{lean}");
    assert_eq!(lean.matches("isExternal := false").count(), 2, "{lean}");
    assert_eq!(lean.matches("basicBlocks := [],").count(), 4, "{lean}");
    compile_captured_lean_if_trusted_sources_present(&cli_fix.output.join("Captured.lean"));

    // 2. Positive HIR tool attribute `#[anneal::assume_stub(reason = "...")]`
    //    with `#![feature(register_tool)] #![register_tool(anneal)]`.
    let attr_source = br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]

#[anneal::assume_stub(reason = "inline x86_64 assembly")]
pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}

#[anneal::assume_stub(reason = "avx2 target_feature leaf")]
#[target_feature(enable = "avx2")]
pub unsafe fn avx2_leaf(x: u32) -> u32 {
    x.wrapping_add(2)
}

unsafe extern "Rust" {
    #[anneal::assume_stub(reason = "external Rust helper")]
    pub fn rust_ext(x: u32) -> u32;
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(3)
}
"#;
    let attr_fix = Capture::new(attr_source);
    let attr_out = attr_fix
        .command()
        .args(["--scope=crate", "--allow-unstable-feature=register_tool"])
        .output()
        .expect("run #[anneal::assume_stub] crate capture");
    assert!(
        attr_out.status.success(),
        "expected #[anneal::assume_stub] crate capture to succeed:\n{}\n{}",
        stdout(&attr_out),
        stderr(&attr_out)
    );
    let attr_manifest = attr_fix.manifest();
    assert_eq!(attr_manifest["program"]["mir_profile_version"], 2);
    assert_eq!(
        attr_manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["asm_leaf", "avx2_leaf", "rust_ext"])
    );
    let attr_selected: Vec<&str> = attr_manifest["selected"]
        .as_array()
        .expect("selected array")
        .iter()
        .map(|s| s["path"].as_str().unwrap())
        .collect();
    assert_eq!(attr_selected, vec!["portable"]);
    let census = attr_manifest["census"].as_array().expect("census array");
    let stub_reasons: Vec<(&str, &str)> = census
        .iter()
        .filter_map(|item| {
            Some((
                item["path"].as_str()?,
                item.get("assumed_stub_reason")?.as_str()?,
            ))
        })
        .collect();
    assert!(
        stub_reasons.contains(&("asm_leaf", "inline x86_64 assembly"))
            && stub_reasons.contains(&("avx2_leaf", "avx2 target_feature leaf"))
            && stub_reasons.contains(&("rust_ext", "external Rust helper")),
        "{stub_reasons:?}"
    );
    let attr_lean = attr_fix.lean_source();
    assert_eq!(attr_lean.matches("isExternal := true").count(), 3, "{attr_lean}");
    assert_eq!(attr_lean.matches("isExternal := false").count(), 1, "{attr_lean}");
    compile_captured_lean_if_trusted_sources_present(&attr_fix.output.join("Captured.lean"));

    // 3. Negative fail-closed cases.
    let negative_cases: &[(&str, &[u8], &[&str], &[&str])] = &[
        (
            "unstubbed_inline_asm",
            br#"#![no_std]
pub fn asm_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe { core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x); }
    out
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["InlineAsm", "unsupported terminator"],
        ),
        (
            "unstubbed_target_feature",
            br#"#![no_std]
#[target_feature(enable = "sse2")]
pub unsafe fn sse2_leaf(x: u32) -> u32 { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["target-feature"],
        ),
        (
            "unstubbed_foreign_mod",
            br#"#![no_std]
unsafe extern "C" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["ForeignMod"],
        ),
        (
            "partially_stubbed_foreign_mod",
            br#"#![no_std]
unsafe extern "C" {
    pub fn c_one(x: u32) -> u32;
    pub fn c_two(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_one"],
            &["unstubbed ForeignMod"],
        ),
        (
            "foreign_mod_with_link_attr_stays_refused",
            br#"#![no_std]
#[link(name = "c")]
unsafe extern "C" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_helper"],
            &["ForeignMod", "link", "native"],
        ),
        (
            "empty_reason_in_attr",
            br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub(reason = "   ")]
pub fn leaf(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["non-empty `reason"],
        ),
        (
            "missing_reason_in_attr",
            br#"#![no_std]
#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub]
pub fn leaf(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["requires a non-empty `reason"],
        ),
        (
            "unmatched_cli_assume_stub",
            br#"#![no_std]
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=does_not_exist"],
            &["matched zero stubbable items"],
        ),
        (
            "cli_assume_stub_on_struct_refused",
            br#"#![no_std]
pub struct NotCallable(pub u32);
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=NotCallable"],
            &["only on `Fn`, `AssocFn`"],
        ),
        (
            "stub_with_unsupported_signature_type",
            br#"#![no_std]
pub fn bad_sig(x: fn()) -> fn() { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=bad_sig"],
            &["unsupported", "fn()", "FnPtr"],
        ),
        (
            "stub_generic_fn_refused",
            br#"#![no_std]
pub fn gen_stub<T>(x: T) -> T { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=gen_stub"],
            &["generic functions"],
        ),
        (
            "stub_unmodeled_no_mangle_attr_refused",
            br#"#![no_std]
#[unsafe(no_mangle)]
pub fn exported_stub(x: u32) -> u32 { x }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=exported_stub"],
            &["unmodeled", "NO_MANGLE", "NoMangle"],
        ),
        (
            "global_asm_stays_refused",
            br#"#![no_std]
core::arch::global_asm!("nop");
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate"],
            &["GlobalAsm"],
        ),
        (
            "unwinding_extern_c_stub_rejected",
            br#"#![no_std]
unsafe extern "C-unwind" {
    pub fn c_helper(x: u32) -> u32;
}
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=c_helper"],
            &["unsupported", "ABI"],
        ),
        (
            "unsafe_signature_anon_const_on_stub_rejected",
            br#"#![no_std]
pub fn stub_with_unsafe_sig(a: [u8; { unsafe { 1 } }]) -> u8 { a[0] }
pub fn portable(x: u32) -> u32 { x }
"#,
            &["--scope=crate", "--assume-stub=stub_with_unsafe_sig"],
            &["unsafe", "AnonConst"],
        ),
        (
            "selected_unit_stub_root_rejected",
            br#"#![no_std]
pub fn asm_leaf(x: u32) -> u32 { x }
"#,
            &["--select=asm_leaf", "--assume-stub=asm_leaf"],
            &["stubbed items cannot be selected"],
        ),
        (
            "selected_unit_instantiate_stubbed_trait_impl_rejected",
            br#"#![no_std]
pub trait Op {
    fn run(x: u32) -> u32;
}
pub struct S;
impl Op for S {
    fn run(x: u32) -> u32 { x }
}
"#,
            &["--instantiate", r#"{"path":"Op::run","args":["S"]}"#, "--assume-stub=<S as Op>::run"],
            &["stubbed items cannot be instantiated"],
        ),
        (
            "selected_unit_instantiate_stubbed_lifetime_fn_rejected",
            br#"#![no_std]
pub fn id_ref<'a>(x: &'a u32) -> &'a u32 { x }
"#,
            &["--instantiate", r#"{"path":"id_ref","args":[]}"#, "--assume-stub=id_ref"],
            &["stubbed items cannot be instantiated"],
        ),
        (
            "attr_assume_stub_control_or_bidi_char_rejected",
            b"#![no_std]\n#![feature(register_tool)]\n#![register_tool(anneal)]\n#[anneal::assume_stub(reason = \"bad\\u{202e}reason\")]\npub fn bad_reason(x: u32) -> u32 { x }\n",
            &["--scope=crate", "--allow-unstable-feature=register_tool"],
            &["control or formatting characters"],
        ),
    ];
    for &(label, src, flags, needles) in negative_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(flags).output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn assume_stub_scan_skips_synthetic_opaque_lifetime_def_ids_without_hir_id() {
    // RPIT returning an opaque type capturing a lifetime synthesizes a
    // `DefKind::LifetimeParam` (`{opaque#0}::'a`) that has no `HirId`.
    // `build_stub_index` iterates `tcx.iter_local_def_id()` and must not ICE
    // when scanning crates that contain such synthetic `DefId`s (e.g.,
    // `zerocopy` and `core`).
    let fix = Capture::new(
        br#"#![no_std]
pub trait Marker {}
impl Marker for &u32 {}

pub fn opaque_with_lifetime<'a>(x: &'a u32) -> impl Marker + 'a {
    x
}

pub fn selected_portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let out = fix
        .command()
        .arg("--select=selected_portable")
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(0),
        "capture panicked or failed on crate with RPIT opaque lifetime:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    assert_eq!(status(&out)["status"], "captured");
}

#[test]
fn assume_stub_late_bound_regions_in_vec_and_option_box_do_not_ice() {
    // Late-bound lifetime parameters inside `Option<&'a u32>`, `Vec<&'a u32>`,
    // and `Option<Box<&'a u32>>` trigger `tcx.layout_of` during `extract::ty`;
    // `extract_stub_body` must instantiate bound regions with `ReErased` so
    // admitted signatures (`Option<&'a u32>`) capture cleanly and unmodeled
    // nested-ref signatures (`Vec<&'a u32>`, `Option<Box<&'a u32>>`) fail
    // closed with `status == "unsupported"` rather than ICEing with escaping
    // bound vars.
    let ok_fix = Capture::new(
        br#"#![no_std]

pub fn stub_opt_ref<'a>(x: Option<&'a u32>) -> bool {
    x.is_some()
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let ok_out = ok_fix
        .command()
        .args(["--scope=crate", "--assume-stub=stub_opt_ref"])
        .output()
        .unwrap();
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "stubbing late-bound Option<&'a u32> failed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let ok_manifest = ok_fix.manifest();
    assert_eq!(ok_manifest["configuration"]["assumed_stubs"], serde_json::json!(["stub_opt_ref"]));
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));

    let neg_fix = Capture::new(
        br#"#![no_std]
extern crate alloc;

pub fn stub_vec_ref<'a>(v: alloc::vec::Vec<&'a u32>) -> usize {
    v.len()
}

pub fn stub_opt_box_ref<'a>(x: Option<alloc::boxed::Box<&'a u32>>) -> bool {
    x.is_some()
}

pub fn portable(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#,
    );
    let neg_out = neg_fix
        .command()
        .args([
            "--scope=crate",
            "--assume-stub=stub_vec_ref",
            "--assume-stub=stub_opt_box_ref",
        ])
        .output()
        .unwrap();
    assert_eq!(
        neg_out.status.code(),
        Some(1),
        "expected fail-closed unsupported (exit 1, zero ICE) on Vec<&'a u32> / Option<Box<&'a u32>>:\n{}\n{}",
        stdout(&neg_out),
        stderr(&neg_out)
    );
    let body = status(&neg_out);
    assert_eq!(body["status"], "unsupported", "{body}");
    let body_str = body.to_string();
    assert!(
        body_str.contains("stub_vec_ref")
            && body_str.contains("stub_opt_box_ref")
            && body_str.contains("outside the Profile v2 type fragment"),
        "{body}"
    );
    neg_fix.assert_no_capture_artifacts();
}

#[test]
fn assume_stub_cli_resolves_fn_despite_same_path_type_or_mod_siblings() {
    // Rust separates type/module and value namespaces, so `struct Foo {}`,
    // `mod bar {}`, and `enum Baz {}` share the exact `tcx.def_path_str` with
    // sibling functions `fn Foo`, `fn bar`, and `fn Baz`. `--assume-stub` must
    // resolve to the stubbable value-namespace function rather than failing on
    // the type/module sibling, while still failing closed on a path that names
    // only a non-callable item (`OnlyStruct`).
    let ok_fix = Capture::new(
        br#"#![no_std]
#![allow(non_snake_case)]

pub struct Foo {
    pub v: u32,
}
pub fn Foo(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub mod bar {}
pub fn bar(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub enum Baz {
    A,
}
pub fn Baz(x: u32) -> u32 {
    unsafe { core::arch::asm!("nop"); }
    x
}

pub struct OnlyStruct {
    pub x: u32,
}

pub fn portable(x: u32) -> u32 {
    Foo(x).wrapping_add(bar(x)).wrapping_add(Baz(x))
}
"#,
    );
    let ok_out = ok_fix
        .command()
        .args([
            "--scope=crate",
            "--assume-stub=Foo",
            "--assume-stub=bar",
            "--assume-stub=Baz",
        ])
        .output()
        .unwrap();
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "expected namespace-colliding --assume-stub paths to resolve to functions:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fix.manifest();
    assert_eq!(
        manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["Baz", "Foo", "bar"])
    );
    let census = manifest["census"].as_array().unwrap();
    for stub_name in ["Foo", "bar", "Baz"] {
        let fn_entry = census
            .iter()
            .find(|c| c["path"] == stub_name && c["kind"] == "Fn")
            .unwrap_or_else(|| panic!("missing Fn census entry for {stub_name}: {census:?}"));
        assert_eq!(fn_entry["selected"], false, "{fn_entry}");
        assert_eq!(fn_entry["assumed_stub_reason"], "--assume-stub", "{fn_entry}");
    }

    let neg_fix = Capture::new(
        br#"#![no_std]
pub struct OnlyStruct {
    pub x: u32,
}
pub fn portable(x: u32) -> u32 {
    x
}
"#,
    );
    let neg_out = neg_fix
        .command()
        .args(["--scope=crate", "--assume-stub=OnlyStruct"])
        .output()
        .unwrap();
    assert_eq!(neg_out.status.code(), Some(1), "expected --assume-stub=OnlyStruct to fail closed");
    let neg_body = status(&neg_out);
    assert_eq!(neg_body["status"], "unsupported", "{neg_body}");
    assert!(neg_body.to_string().contains("not Struct"), "{neg_body}");
    neg_fix.assert_no_capture_artifacts();
}

#[test]
fn custom_global_allocator_is_refused_across_lib_bin_and_scopes() {
    let custom_alloc_lib = br#"
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}
"#;

    let custom_alloc_bin = br#"
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}

fn main() {}
"#;

    // Both `lib` and `bin` crates under both `SelectedUnit` and `Crate` scopes
    // must fail closed when declaring `#[global_allocator]`.
    for (label, src, args) in [
        (
            "lib-selected",
            &custom_alloc_lib[..],
            vec!["--crate-type=lib", "--select=heap_roundtrip"],
        ),
        ("lib-crate", &custom_alloc_lib[..], vec!["--crate-type=lib", "--scope=crate"]),
        (
            "bin-selected",
            &custom_alloc_bin[..],
            vec!["--crate-type=bin", "--select=heap_roundtrip"],
        ),
        ("bin-crate", &custom_alloc_bin[..], vec!["--crate-type=bin", "--scope=crate"]),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("#[global_allocator]"),
            "{label}: expected #[global_allocator] refusal, got {body}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn custom_global_allocator_is_refused_across_nostd_nesting_and_macros() {
    // `#![no_std]` library without `extern crate alloc`, `#![no_std]` binary
    // with a crate-local `#[panic_handler]`, module-nested, function-statement,
    // and macro-generated `#[global_allocator]` declarations must all fail
    // closed under `SelectedUnit`.
    let nostd_lib = br#"#![no_std]
use core::alloc::{GlobalAlloc, Layout};

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

pub fn selected(x: u32) -> u32 { x }
"#;

    let nostd_bin = br#"#![no_std]
#![no_main]
extern crate alloc;
use alloc::boxed::Box;
use core::alloc::{GlobalAlloc, Layout};
use core::panic::PanicInfo;

struct CustomAlloc;

unsafe impl GlobalAlloc for CustomAlloc {
    unsafe fn alloc(&self, _layout: Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static ALLOC: CustomAlloc = CustomAlloc;

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! { loop {} }

pub fn selected(x: u32) -> u32 {
    *Box::new(x)
}
"#;

    let nested_mod_fn_macro = [
        (
            "nested-mod",
            &br#"
mod hidden {
    use core::alloc::{GlobalAlloc, Layout};
    struct CustomAlloc;
    unsafe impl GlobalAlloc for CustomAlloc {
        unsafe fn alloc(&self, _layout: Layout) -> *mut u8 { core::ptr::null_mut() }
        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }
    #[global_allocator]
    static ALLOC: CustomAlloc = CustomAlloc;
}
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
        (
            "fn-item-stmt",
            &br#"
fn unused_container() {
    use core::alloc::{GlobalAlloc, Layout};
    struct CustomAlloc;
    unsafe impl GlobalAlloc for CustomAlloc {
        unsafe fn alloc(&self, _layout: Layout) -> *mut u8 { core::ptr::null_mut() }
        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }
    #[global_allocator]
    static ALLOC: CustomAlloc = CustomAlloc;
}
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
        (
            "macro-expanded",
            &br#"
macro_rules! install_alloc {
    () => {
        struct CustomAlloc;
        unsafe impl core::alloc::GlobalAlloc for CustomAlloc {
            unsafe fn alloc(&self, _layout: core::alloc::Layout) -> *mut u8 {
                core::ptr::null_mut()
            }
            unsafe fn dealloc(&self, _ptr: *mut u8, _layout: core::alloc::Layout) {}
        }
        #[global_allocator]
        static ALLOC: CustomAlloc = CustomAlloc;
    };
}
install_alloc!();
pub fn selected(x: u32) -> u32 { *Box::new(x) }
"#[..],
        ),
    ];

    let nostd_lib_fix = Capture::new(nostd_lib);
    let nostd_lib_out =
        nostd_lib_fix.command().args(["--crate-type=lib", "--select=selected"]).output().unwrap();
    assert_eq!(nostd_lib_out.status.code(), Some(1), "{nostd_lib_out:?}");
    let nostd_lib_body = status(&nostd_lib_out);
    assert_eq!(nostd_lib_body["status"], "unsupported", "{nostd_lib_body}");
    assert!(nostd_lib_body.to_string().contains("#[global_allocator]"), "{nostd_lib_body}");
    nostd_lib_fix.assert_no_capture_artifacts();

    let nostd_bin_fix = Capture::new(nostd_bin);
    let nostd_bin_out = nostd_bin_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(nostd_bin_out.status.code(), Some(1), "{nostd_bin_out:?}");
    let nostd_bin_body = status(&nostd_bin_out);
    assert_eq!(nostd_bin_body["status"], "unsupported", "{nostd_bin_body}");
    assert!(nostd_bin_body.to_string().contains("#[global_allocator]"), "{nostd_bin_body}");
    nostd_bin_fix.assert_no_capture_artifacts();

    for (label, src) in nested_mod_fn_macro {
        let fixture = Capture::new(src);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains("#[global_allocator]"), "{label}: {body}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn captures_rec_adt_rodata_consts() {
    let src = br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
    Owned(Vec<u8>),
}

pub const DEFAULT_NODE: Node = Node::Unknown;
pub const DEFAULT_NODE_REF: &Node = &Node::Unknown;
pub const OPT_RES: Result<Option<u32>, ()> = Ok(Some(5));

pub fn probe(pick: bool) -> u8 {
    let n = DEFAULT_NODE;
    let r = if pick { DEFAULT_NODE_REF } else { &n };
    let extra = match OPT_RES {
        Ok(Some(_)) => 0,
        _ => 2,
    };
    match r {
        Node::Unknown => extra,
        Node::Child(_) | Node::Owned(_) => 1,
    }
}
"#;
    let good = Capture::new(src);
    let out = good
        .command()
        .arg("--panic=abort")
        .arg("--select=probe")
        .output()
        .expect("capture RecAdt rodata consts in closed Profile v2");
    assert_eq!(out.status.code(), Some(0), "expected capture success: {out:?}");
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let captured_lean = good.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("ConstLit.rodataBytes"), "{lean_text}");
    assert!(lean_text.contains("ConstLit.rodataRef"), "{lean_text}");
    assert!(compile_captured_lean_if_trusted_sources_present(&captured_lean));

    // Selecting a heap-owning variant (`Vec::new()`) of a recursive payload
    // enum constant, or a raw pointer into recursive enum `.rodata`, must fail
    // closed at capture time.
    for (name, bad_src) in [
        (
            "heap-variant",
            br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
    Owned(Vec<u8>),
}
pub const BAD_NODE: Node = Node::Owned(Vec::new());
pub fn bad() -> Node { BAD_NODE }
"# as &[u8],
        ),
        (
            "raw-ptr-rodata",
            br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
}
pub const BAD_RAW: *const Node = &Node::Unknown;
pub fn bad() -> *const Node { BAD_RAW }
"#,
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad
            .command()
            .arg("--panic=abort")
            .arg("--select=bad")
            .output()
            .unwrap();
        assert_ne!(bad_out.status.code(), Some(0), "{name}: expected refusal");
        let bad_env = status(&bad_out);
        assert_eq!(bad_env["status"], "unsupported", "{name}: {bad_env}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn default_allocator_positive_controls_capture_cleanly() {
    // Positive controls: clean `std` `lib` and `bin` crates using `Box`/`Vec`
    // (without `#[global_allocator]`) and a crate with an inactive
    // `#[cfg(false)] #[global_allocator]` continue to capture cleanly.
    let clean_lib = br#"
#[cfg(false)]
#[global_allocator]
static DISABLED: () = ();

pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}
"#;
    let clean_bin = br#"
pub fn heap_roundtrip(x: u32) -> u32 {
    let mut v = Vec::new();
    v.push(x);
    let b = Box::new(v[0]);
    *b
}

fn main() {}
"#;
    for (label, src, args) in [
        (
            "clean-lib-selected",
            &clean_lib[..],
            vec!["--crate-type=lib", "--panic=abort", "--select=heap_roundtrip"],
        ),
        (
            "clean-lib-crate",
            &clean_lib[..],
            vec!["--crate-type=lib", "--panic=abort", "--scope=crate"],
        ),
        (
            "clean-bin-selected",
            &clean_bin[..],
            vec!["--crate-type=bin", "--panic=abort", "--select=heap_roundtrip"],
        ),
        (
            "clean-bin-crate",
            &clean_bin[..],
            vec!["--crate-type=bin", "--panic=abort", "--scope=crate"],
        ),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
    }

    // Also verify default `--panic=unwind` `std` binary capture succeeds
    // (`libstd` provides `#[alloc_error_handler]` `rust_oom`, which is
    // admitted when it comes from verified sysroot `std`).
    let clean_unwind_bin = Capture::new(b"pub fn id(x: u32) -> u32 { x }\nfn main() {}\n");
    let clean_unwind_out =
        clean_unwind_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert!(clean_unwind_out.status.success(), "clean-bin-unwind: {clean_unwind_out:?}");
}

#[test]
fn custom_alloc_error_handler_is_refused_even_when_feature_is_allowed() {
    let oom_lib = br#"#![no_std]
#![feature(alloc_error_handler)]
use core::alloc::Layout;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    let oom_std_lib = br#"#![feature(alloc_error_handler)]
use core::alloc::Layout;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    let oom_bin = br#"#![no_std]
#![no_main]
#![feature(alloc_error_handler)]
use core::alloc::Layout;
use core::panic::PanicInfo;

#[alloc_error_handler]
fn oom(_layout: Layout) -> ! {
    loop {}
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}

pub fn selected(x: u32) -> u32 { x }
"#;

    for (label, src, args) in [
        (
            "nostd-lib-selected",
            &oom_lib[..],
            vec![
                "--crate-type=lib",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "nostd-lib-crate",
            &oom_lib[..],
            vec![
                "--crate-type=lib",
                "--scope=crate",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "std-lib-selected",
            &oom_std_lib[..],
            vec![
                "--crate-type=lib",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
        (
            "nostd-bin-selected",
            &oom_bin[..],
            vec![
                "--crate-type=bin",
                "--panic=abort",
                "--select=selected",
                "--allow-unstable-feature=alloc_error_handler",
            ],
        ),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.command().args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("#[alloc_error_handler]"),
            "{label}: expected #[alloc_error_handler] refusal, got {body}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn assume_stub_emits_schema_v5_external_stub_body() {
    let fix = Capture::new(
        br#"#![no_std]
pub unsafe fn ext_leaf(x: u32) -> u32 {
    let out: u32;
    unsafe {
        core::arch::asm!("mov {0:e}, {1:e}", out(reg) out, in(reg) x, options(pure, nomem, nostack));
    }
    out
}
pub fn portable_id(x: u32) -> u32 {
    x
}
"#,
    );
    let out = fix
        .command()
        .args(["--scope=crate", "--assume-stub=ext_leaf"])
        .output()
        .expect("run assume_stub schema v5 capture");
    assert!(
        out.status.success(),
        "expected assume_stub schema v5 capture to succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out),
    );
    let manifest = fix.manifest();
    assert_eq!(manifest["schema_version"], 5);
    let bodies = manifest["program"]["bodies"].as_array().expect("program.bodies array");

    let expected_stub = serde_json::json!({
        "arg_count": 1,
        "is_unsafe": true,
        "local_tys": [
            {"kind": "int", "width": "i32", "signed": false},
            {"kind": "int", "width": "i32", "signed": false}
        ],
        "blocks": [],
        "identity": "rust-path-v1::ext_leaf",
        "is_external": true
    });
    let emitted_stub = bodies
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::ext_leaf")
        .unwrap_or_else(|| panic!("missing stub body in capture.json: {bodies:?}"));
    assert_eq!(emitted_stub, &expected_stub, "unexpected external stub body JSON");

    let emitted_non_stub = bodies
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::portable_id")
        .unwrap_or_else(|| panic!("missing portable_id body in capture.json: {bodies:?}"));
    assert!(
        emitted_non_stub.get("is_external").is_none(),
        "non-stub body must omit `is_external`: {emitted_non_stub}",
    );
    assert!(
        !emitted_non_stub["blocks"].as_array().unwrap().is_empty(),
        "non-stub body must have non-empty blocks: {emitted_non_stub}",
    );
}

#[test]
fn captures_derived_clone_for_primitive_scalars() {
    let src = br#"
#[derive(Clone)]
pub struct Desc {
    pub offset: usize,
    pub active: bool,
    pub tag: char,
    pub count: u64,
}

pub fn dup(d: &Desc) -> Desc {
    d.clone()
}
"#;
    let good = Capture::new(src);
    let out = good
        .command()
        .arg("--panic=abort")
        .arg("--select=dup")
        .output()
        .expect("capture derived Clone on primitive scalars");
    assert_eq!(out.status.code(), Some(0), "expected capture success: {out:?}");
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let captured_lean = good.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("CoreCallOp.scalarClone"), "{lean_text}");
    assert!(compile_captured_lean_if_trusted_sources_present(&captured_lean));

    // Negative: `f64::clone` must not be admitted as `CoreCallOp::ScalarClone`
    // (floating-point types are outside the modeled scalar fragment).
    let float_src = br#"
pub fn dup_f64(v: &f64) -> f64 {
    v.clone()
}
"#;
    let bad_float = Capture::new(float_src);
    let out_float = bad_float
        .command()
        .arg("--panic=abort")
        .arg("--select=dup_f64")
        .output()
        .expect("refuse f64::clone");
    assert_ne!(out_float.status.code(), Some(0), "expected f64::clone refusal");
    let float_env = status(&out_float);
    assert_eq!(float_env["status"], "unsupported", "{float_env}");
    bad_float.assert_no_capture_artifacts();

    // Negative: a user-defined `Clone` impl on a non-primitive struct must be
    // captured as a regular intra-crate body call, never misclassified as
    // `CoreCallOp::ScalarClone`.
    let custom_src = br#"
pub struct Custom(pub u64);

impl Clone for Custom {
    fn clone(&self) -> Self {
        Custom(self.0.wrapping_add(1))
    }
}

pub fn dup_custom(c: &Custom) -> Custom {
    c.clone()
}
"#;
    let custom = Capture::new(custom_src);
    let out_custom = custom
        .command()
        .arg("--panic=abort")
        .arg("--select=dup_custom")
        .output()
        .expect("capture custom Clone impl");
    assert_eq!(
        out_custom.status.code(),
        Some(0),
        "expected custom Clone capture success: {out_custom:?}"
    );
    let custom_lean = std::fs::read_to_string(custom.output.join("Captured.lean")).unwrap();
    assert!(
        !custom_lean.contains("CoreCallOp.scalarClone"),
        "custom Clone impl must not lower to ScalarClone: {custom_lean}"
    );
}

#[test]
fn canonical_path_printing_ignores_visible_reexports_and_matches_body_identity() {
    let source = br#"
pub use ::core::cmp::PartialEq as Alias;

pub struct Foo(pub u32);

impl ::core::cmp::PartialEq for Foo {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

macro_rules! dup_const_fn {
    () => {
        const _: () = {
            #[allow(dead_code)]
            fn _macro_helper() -> u32 { 0 }
        };
    };
}
dup_const_fn!();
dup_const_fn!();

pub fn selected(x: u32) -> u32 { x }
"#;

    // Positive control 1: canonical defining path selects the trait impl even
    // when visible re-exports (`Alias`, `std::cmp::PartialEq`) exist, and
    // manifest `selected`, `census`, and Lean `Body.identity` all agree.
    let canonical = "<Foo as core::cmp::PartialEq>::eq";
    let select_fix = Capture::new(source);
    let select_out = select_fix.command().arg(format!("--select={canonical}")).output().unwrap();
    assert!(
        select_out.status.success(),
        "canonical path selection must succeed:\n{}\n{}",
        stdout(&select_out),
        stderr(&select_out)
    );
    let manifest = select_fix.manifest();
    assert_eq!(manifest["selected"][0]["path"], canonical, "{manifest}");
    assert_eq!(
        manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canonical}"),
        "{manifest}"
    );
    let census_hit = manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["selected"] == true)
        .expect("expected selected item in census");
    assert_eq!(census_hit["path"], canonical, "{census_hit}");

    // Positive control 2: `--instantiate` resolves the same canonical path.
    let inst_fix = Capture::new(source);
    let inst_out = inst_fix
        .command()
        .args(["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#])
        .output()
        .unwrap();
    assert!(
        inst_out.status.success(),
        "canonical path instantiation must succeed:\n{}\n{}",
        stdout(&inst_out),
        stderr(&inst_out)
    );
    let inst_manifest = inst_fix.manifest();
    assert_eq!(inst_manifest["selected"][0]["path"], canonical, "{inst_manifest}");
    assert_eq!(
        inst_manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canonical}"),
        "{inst_manifest}"
    );

    // Positive control 3: unreferenced colliding callables inside macro
    // `const _` blocks do not block selecting an unrelated function.
    let unrelated_fix = Capture::new(source);
    let unrelated_out = unrelated_fix.selected_command().output().unwrap();
    assert!(
        unrelated_out.status.success(),
        "unrelated selection must not fail on unreferenced const-block helpers:\n{}\n{}",
        stdout(&unrelated_out),
        stderr(&unrelated_out)
    );

    // Positive control 4: unambiguous untrimmed visible re-export selectors
    // (matching legacy `#![no_std]` proof requests using `core::num::NonZero`,
    // `core::num::Wrapping`, `core::ptr::NonNull`, etc.) resolve cleanly when
    // no collision exists, preserving `scope.roots` parity on `selected[]` and
    // `census[]` while still emitting canonical `Body.identity`.
    let nostd_reexport_source = br#"#![no_std]
pub trait Marker {
    fn tag() {}
}
impl Marker for core::num::NonZero<u8> {
    fn tag() {}
}
impl<T> Marker for core::num::Wrapping<T> {
    fn tag() {}
}
"#;
    let visible_sel = "<core::num::NonZero<u8> as Marker>::tag";
    let canon_sel = "<core::num::nonzero::NonZero<u8> as Marker>::tag";
    let vis_fix = Capture::new(nostd_reexport_source);
    let vis_out = vis_fix.command().arg(format!("--select={visible_sel}")).output().unwrap();
    assert!(
        vis_out.status.success(),
        "unambiguous visible re-export root must succeed:\n{}\n{}",
        stdout(&vis_out),
        stderr(&vis_out)
    );
    let vis_manifest = vis_fix.manifest();
    assert_eq!(vis_manifest["selected"][0]["path"], visible_sel, "{vis_manifest}");
    assert_eq!(
        vis_manifest["program"]["bodies"][0]["identity"],
        format!("rust-path-v1::{canon_sel}"),
        "{vis_manifest}"
    );
    let vis_census_hit = vis_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["selected"] == true)
        .expect("expected selected item in census");
    assert_eq!(vis_census_hit["path"], visible_sel, "{vis_census_hit}");

    // `--instantiate` also accepts unambiguous untrimmed visible re-export
    // paths, preserving visible `census[].path` parity for downstream receipt
    // validation while emitting canonical `selected[].path` (`instance_path`).
    let wrap_inst_fix = Capture::new(nostd_reexport_source);
    let wrap_inst_out = wrap_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as Marker>::tag","args":["u8"]}"#,
        ])
        .output()
        .unwrap();
    assert!(
        wrap_inst_out.status.success(),
        "unambiguous visible re-export instantiation must succeed:\n{}\n{}",
        stdout(&wrap_inst_out),
        stderr(&wrap_inst_out)
    );
    let wrap_manifest = wrap_inst_fix.manifest();
    assert_eq!(
        wrap_manifest["selected"][0]["path"],
        "<core::num::wrapping::Wrapping<u8> as Marker>::tag",
        "{wrap_manifest}"
    );
    let wrap_def_id = wrap_manifest["selected"][0]["def_id"].as_u64().unwrap();
    let wrap_census = wrap_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["def_id"].as_u64() == Some(wrap_def_id))
        .expect("expected instantiated def in census");
    assert_eq!(wrap_census["path"], "<core::num::Wrapping<T> as Marker>::tag", "{wrap_census}");
    // Impl-level `TyParam` census entries must stay synchronized with their
    // visible-reexport `AssocFn` owner path so `anneal-obligations` never loses
    // generic-owner tracking.
    let wrap_ty_param = wrap_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["kind"] == "TyParam" && item["path"].as_str().is_some_and(|p| p.contains("Wrapping")))
        .expect("expected Wrapping impl TyParam in census");
    assert_eq!(wrap_ty_param["path"], "<core::num::Wrapping<T> as Marker>::T", "{wrap_ty_param}");

    // Monomorphic visible re-export `--instantiate` also preserves
    // `census[].path` parity for `anneal-spec-obligations` receipt validation.
    let mono_vis_fix = Capture::new(nostd_reexport_source);
    let mono_vis_out = mono_vis_fix
        .command()
        .args(["--instantiate", &format!(r#"{{"path":"{visible_sel}","args":[]}}"#)])
        .output()
        .unwrap();
    assert!(
        mono_vis_out.status.success(),
        "monomorphic visible re-export instantiation must succeed:\n{}\n{}",
        stdout(&mono_vis_out),
        stderr(&mono_vis_out)
    );
    let mono_vis_manifest = mono_vis_fix.manifest();
    assert_eq!(mono_vis_manifest["selected"][0]["path"], canon_sel, "{mono_vis_manifest}");
    let mono_def_id = mono_vis_manifest["selected"][0]["def_id"].as_u64().unwrap();
    let mono_census = mono_vis_manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["def_id"].as_u64() == Some(mono_def_id))
        .expect("expected monomorphic instantiated def in census");
    assert_eq!(mono_census["path"], visible_sel, "{mono_census}");

    // Positive control 5: `--assume-stub` with an unambiguous untrimmed visible
    // re-export path records the exact matched selector in both
    // `configuration.assumed_stubs` and `manifest.census` (in both selected and
    // whole-crate scopes).
    let stub_reexport_source = br#"#![no_std]
pub trait Marker {
    fn tag();
}
impl Marker for core::num::NonZero<u8> {
    fn tag() {}
}
pub fn caller() {
    <core::num::NonZero<u8> as Marker>::tag();
}
"#;
    for &(label, extra_args) in &[
        ("selected-visible-stub", &["--select=caller"][..]),
        ("crate-visible-stub", &["--scope=crate"][..]),
    ] {
        let stub_fix = Capture::new(stub_reexport_source);
        let stub_out = stub_fix
            .command()
            .args(extra_args)
            .arg(format!("--assume-stub={visible_sel}"))
            .output()
            .unwrap();
        assert!(
            stub_out.status.success(),
            "{label} must succeed:\n{}\n{}",
            stdout(&stub_out),
            stderr(&stub_out)
        );
        let stub_manifest = stub_fix.manifest();
        assert_eq!(
            stub_manifest["configuration"]["assumed_stubs"],
            serde_json::json!([visible_sel]),
            "{label}: {stub_manifest}"
        );
        let stub_census = stub_manifest["census"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["assumed_stub_reason"].is_string())
            .expect("expected stubbed census entry");
        assert_eq!(stub_census["path"], visible_sel, "{label}: {stub_census}");
        assert_eq!(stub_census["selected"], false, "{label}: {stub_census}");
    }

    // Positive control 6: a trait method declaration (`Tr::f`) and a same-
    // module blanket impl (`impl<T> Tr for T`) have distinct owner kinds and
    // must not collide when instantiating `<T as Tr>::f`, `Tr::f`, or
    // capturing the whole crate.
    let blanket_source = br#"
pub trait Tr {
    fn f(&self) -> u32 {
        0
    }
}
impl<T> Tr for T {
    fn f(&self) -> u32 {
        1
    }
}
"#;
    for &(label, args) in &[
        (
            "blanket-impl-direct",
            &["--instantiate", r#"{"path":"<T as Tr>::f","args":["u32"]}"#][..],
        ),
        (
            "blanket-impl-trait-dispatch",
            &["--instantiate", r#"{"path":"Tr::f","args":["u32"]}"#][..],
        ),
    ] {
        let blanket_fix = Capture::new(blanket_source);
        let blanket_out = blanket_fix.command().args(args).output().unwrap();
        assert!(
            blanket_out.status.success(),
            "{label} must succeed:\n{}\n{}",
            stdout(&blanket_out),
            stderr(&blanket_out)
        );
        let blanket_manifest = blanket_fix.manifest();
        assert_eq!(
            blanket_manifest["selected"][0]["path"], "<u32 as Tr>::f",
            "{label}: {blanket_manifest}"
        );
    }

    // Negative controls: passing both canonical and visible selectors for the
    // same definition fails closed for `--select` and `--instantiate`.
    let dup_fix = Capture::new(nostd_reexport_source);
    let dup_out = dup_fix
        .command()
        .args([format!("--select={canon_sel}"), format!("--select={visible_sel}")])
        .output()
        .unwrap();
    assert_eq!(dup_out.status.code(), Some(1), "duplicate root selector: {dup_out:?}");
    let dup_body = status(&dup_out);
    assert_eq!(dup_body["status"], "unsupported", "duplicate root selector: {dup_body}");
    assert!(
        dup_body.to_string().contains("duplicate root selector"),
        "duplicate root selector: {dup_body}"
    );
    dup_fix.assert_no_capture_artifacts();

    let dup_inst_sel_fix = Capture::new(nostd_reexport_source);
    let dup_inst_sel_out = dup_inst_sel_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::wrapping::Wrapping<T> as Marker>::tag","args":["u8"]}"#,
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as Marker>::tag","args":["u16"]}"#,
        ])
        .output()
        .unwrap();
    assert_eq!(dup_inst_sel_out.status.code(), Some(1), "dup inst selector: {dup_inst_sel_out:?}");
    let dup_inst_sel_body = status(&dup_inst_sel_out);
    assert_eq!(dup_inst_sel_body["status"], "unsupported", "dup inst selector: {dup_inst_sel_body}");
    assert!(
        dup_inst_sel_body.to_string().contains("duplicate instantiation target selector"),
        "dup inst selector: {dup_inst_sel_body}"
    );
    dup_inst_sel_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_collisions_fail_closed_across_select_stub_instantiate_callee_and_crate_scope() {
    let colliding_source = br#"
pub use ::core::cmp::PartialEq as Alias;

pub struct Foo(pub u32);

impl ::core::cmp::PartialEq for Foo {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

pub fn call_decoy(a: &Foo, b: &Foo) -> bool {
    core::cmp::PartialEq::eq(a, b)
}
"#;

    let cases: &[(&str, &[&str], &str)] = &[
        (
            "select-colliding-canonical-path",
            &["--select=<Foo as core::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        (
            "select-visible-alias-path-with-decoy",
            &["--select=<Foo as Alias>::eq"],
            "selected definitions not found",
        ),
        (
            "select-std-reexport-path-with-decoy",
            &["--select=<Foo as std::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        ("crate-scope-colliding-impls", &["--scope=crate"], "canonical path collision"),
        ("transitive-callee-colliding-decoy", &["--select=call_decoy"], "canonical path collision"),
        (
            "assume-stub-colliding-canonical-path",
            &["--select=call_decoy", "--assume-stub=<Foo as core::cmp::PartialEq>::eq"],
            "canonical path collision",
        ),
        (
            "instantiate-direct-colliding-impl",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#],
            "resolved ambiguously",
        ),
        (
            "instantiate-indirect-decoy-trait-dispatch",
            &["--instantiate", r#"{"path":"core::cmp::PartialEq::eq","args":["Foo"]}"#],
            "leading segment `core` names an external crate",
        ),
    ];

    for &(label, args, needle) in cases {
        let fixture = Capture::new(colliding_source);
        let out = fixture.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains(needle), "{label}: expected `{needle}` in {body}");
        fixture.assert_no_capture_artifacts();
    }

    // Alpha-renamed generic impls (`T` vs `U`) must still collide and fail
    // closed under `--instantiate` regardless of which parameter name is used.
    let alpha_generic_colliding_source = br#"
pub struct Boxed<T>(pub T);

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for (label, inst_arg, needle) in [
        (
            "alpha-generic-real-param",
            r#"{"path":"<Boxed<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            "canonical path collision",
        ),
        (
            "alpha-generic-decoy-param",
            r#"{"path":"<Boxed<U> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            "canonical path collision",
        ),
        (
            "alpha-generic-ext-crate-trait-dispatch",
            r#"{"path":"core::cmp::PartialEq::eq","args":["Boxed<u32>"]}"#,
            "leading segment `core` names an external crate",
        ),
    ] {
        let gen_fix = Capture::new(alpha_generic_colliding_source);
        let gen_out = gen_fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(gen_out.status.code(), Some(1), "{label}: {gen_out:?}");
        let gen_body = status(&gen_out);
        assert_eq!(gen_body["status"], "unsupported", "{label}: {gen_body}");
        assert!(gen_body.to_string().contains(needle), "{label}: expected `{needle}` in {gen_body}");
        gen_fix.assert_no_capture_artifacts();
    }

    // Concrete real impl vs generic local decoy impl, reverse generic real impl
    // vs concrete local decoy impl, and lifetime-parameterized alpha renames
    // (`'a` vs `'b` vs `'_`) must all fail closed.
    let concrete_vs_generic_source = br#"
pub struct Boxed<T>(pub T);
pub struct Wrap<T>(pub T);
pub struct Ref<'a>(pub &'a u32);

impl ::core::cmp::PartialEq for Boxed<u32> {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Wrap<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 != other.0
    }
}

impl<'a> ::core::cmp::PartialEq for Ref<'a> {
    fn eq(&self, other: &Self) -> bool {
        *self.0 != *other.0
    }
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl core::cmp::PartialEq for Wrap<u32> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<'b> core::cmp::PartialEq for Ref<'b> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for &(label, args, needle) in &[
        (
            "generic-decoy-inst-colliding-with-concrete-real",
            &[
                "--instantiate",
                r#"{"path":"<Boxed<U> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            ][..],
            "canonical path collision",
        ),
        (
            "concrete-real-select-with-generic-decoy",
            &["--select=<Boxed<u32> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "generic-real-inst-colliding-with-concrete-decoy",
            &[
                "--instantiate",
                r#"{"path":"<Wrap<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
            ][..],
            "canonical path collision",
        ),
        (
            "concrete-decoy-select-with-generic-real",
            &["--select=<Wrap<u32> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "alpha-lifetime-decoy-select",
            &["--select=<Ref<'b> as core::cmp::PartialEq>::eq"][..],
            "canonical path collision",
        ),
        (
            "alpha-lifetime-decoy-instantiate",
            &["--instantiate", r#"{"path":"<Ref<'b> as core::cmp::PartialEq>::eq","args":[]}"#][..],
            "canonical path collision",
        ),
    ] {
        let fix = Capture::new(concrete_vs_generic_source);
        let out = fix.command().arg("--panic=abort").args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(body.to_string().contains(needle), "{label}: expected `{needle}` in {body}");
        fix.assert_no_capture_artifacts();
    }

    // Two distinct monomorphic instances of the same generic function sharing
    // an `instance_path` must fail closed.
    let dup_inst_path_source = br#"
mod core {
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

pub fn id<T>(x: T) -> T {
    x
}
"#;
    let dup_inst_fix = Capture::new(dup_inst_path_source);
    let dup_inst_out = dup_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"id","args":["::core::num::Wrapping<u8>"]}"#,
            "--instantiate",
            r#"{"path":"id","args":["crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ])
        .output()
        .unwrap();
    assert_eq!(dup_inst_out.status.code(), Some(1), "dup inst_path: {dup_inst_out:?}");
    let dup_inst_body = status(&dup_inst_out);
    assert_eq!(dup_inst_body["status"], "unsupported", "dup inst_path: {dup_inst_body}");
    assert!(
        dup_inst_body.to_string().contains("distinct monomorphic instances share canonical path"),
        "dup inst_path: {dup_inst_body}"
    );
    dup_inst_fix.assert_no_capture_artifacts();

    // External-crate-prefixed relative selectors must fail closed even when no
    // local colliding counterpart exists.
    let ext_shadow_source = br#"
mod core {
    pub mod ptr {
        pub fn read() -> u32 {
            0
        }
    }
}

pub fn selected() -> u32 {
    crate::core::ptr::read()
}
"#;
    for &(label, args) in &[
        ("select-ext-crate-prefix", &["--select=core::ptr::read"][..]),
        ("stub-ext-crate-prefix", &["--select=selected", "--assume-stub=core::ptr::read"][..]),
        ("instantiate-ext-crate-prefix", &["--instantiate", r#"{"path":"core::ptr::read","args":[]}"#][..]),
    ] {
        let fix = Capture::new(ext_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("leading segment `core` names an external crate"),
            "{label}: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Whole-crate `--exclude-trait=core::fmt::Debug` must still refuse a local
    // shadowing `core::fmt::Debug` impl whose canonical path collides with the
    // excluded sysroot `::core::fmt::Debug` impl.
    let excluded_collision_source = br#"
pub struct Item(pub u32);

impl ::core::fmt::Debug for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

mod core {
    pub mod fmt {
        pub trait Debug {
            fn fmt(&self) -> u32;
        }
    }
}

impl core::fmt::Debug for Item {
    fn fmt(&self) -> u32 {
        self.0
    }
}
"#;
    let excl_fix = Capture::new(excluded_collision_source);
    let excl_out = excl_fix
        .command()
        .args(["--scope=crate", "--exclude-trait=core::fmt::Debug"])
        .output()
        .unwrap();
    assert_eq!(excl_out.status.code(), Some(1), "excluded collision: {excl_out:?}");
    let excl_body = status(&excl_out);
    assert_eq!(excl_body["status"], "unsupported", "excluded collision: {excl_body}");
    assert!(
        excl_body.to_string().contains("canonical path collision"),
        "excluded collision: {excl_body}"
    );
    excl_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_shadowed_impl_headers_and_reordered_params_fail_closed() {
    // Standalone crate-local `mod core` trait impl and `mod core` Self ADT
    // impl (with NO real local counterpart) must fail closed across `--select`,
    // `--assume-stub`, `--instantiate`, and `--scope=crate`.
    let standalone_shadow_source = br#"
pub struct Foo(pub u32);
pub trait Marker {
    fn tag() -> u32;
}

mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Marker for core::num::wrapping::Wrapping<u8> {
    fn tag() -> u32 {
        1
    }
}

pub fn call_trait(a: &Foo, b: &Foo) -> bool {
    core::cmp::PartialEq::eq(a, b)
}

pub fn call_adt() -> u32 {
    <core::num::wrapping::Wrapping<u8> as Marker>::tag()
}
"#;
    for &(label, args) in &[
        ("standalone-trait-select", &["--select=<Foo as core::cmp::PartialEq>::eq"][..]),
        (
            "standalone-trait-instantiate",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq","args":[]}"#][..],
        ),
        (
            "standalone-trait-stub",
            &["--select=call_trait", "--assume-stub=<Foo as core::cmp::PartialEq>::eq"][..],
        ),
        ("standalone-trait-callee", &["--select=call_trait"][..]),
        (
            "standalone-adt-select",
            &["--select=<core::num::wrapping::Wrapping<u8> as Marker>::tag"][..],
        ),
        (
            "standalone-adt-instantiate",
            &[
                "--instantiate",
                r#"{"path":"<core::num::wrapping::Wrapping<u8> as Marker>::tag","args":[]}"#,
            ][..],
        ),
        ("standalone-adt-callee", &["--select=call_adt"][..]),
    ] {
        let fix = Capture::new(standalone_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label}: expected external crate shadowing in {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Whole-crate capture with a standalone crate-local `mod core` trait impl
    // (no generic structs blocking admission) must also fail closed on external
    // crate shadowing.
    let standalone_crate_shadow_source = br#"
pub struct Foo(pub u32);
mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    let sc_fix = Capture::new(standalone_crate_shadow_source);
    let sc_out = sc_fix.command().arg("--scope=crate").output().unwrap();
    assert_eq!(sc_out.status.code(), Some(1), "standalone-crate-scope: {sc_out:?}");
    let sc_body = status(&sc_out);
    assert_eq!(sc_body["status"], "unsupported", "standalone-crate-scope: {sc_body}");
    assert!(
        sc_body.to_string().contains("external crate shadowing"),
        "standalone-crate-scope: expected external crate shadowing in {sc_body}"
    );
    sc_fix.assert_no_capture_artifacts();

    // Visible-reexport trait shadowing (`mod std::cmp::PartialEq` alongside
    // `::core::cmp::PartialEq`, and `#![no_std]` `mod core::ops::Deref`
    // alongside `::core::ops::Deref`) must fail closed for both concrete and
    // alpha-renamed generic decoys.
    let std_reexport_shadow_source = br#"
pub struct Boxed<T>(pub T);

impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

mod std {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}

impl<U> std::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "std-reexport-real-target",
            r#"{"path":"<Boxed<T> as core::cmp::PartialEq>::eq","args":["u32"]}"#,
        ),
        (
            "std-reexport-decoy-target",
            r#"{"path":"<Boxed<U> as std::cmp::PartialEq>::eq","args":["u32"]}"#,
        ),
    ] {
        let std_fix = Capture::new(std_reexport_shadow_source);
        let std_out = std_fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(std_out.status.code(), Some(1), "{label}: {std_out:?}");
        let std_body = status(&std_out);
        assert_eq!(std_body["status"], "unsupported", "{label}: {std_body}");
        assert!(
            std_body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {std_body}"
        );
        std_fix.assert_no_capture_artifacts();
    }

    let nostd_deref_shadow_source = br#"#![no_std]
pub struct Boxed<T>(pub T);

impl<T> ::core::ops::Deref for Boxed<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

mod core {
    pub mod ops {
        pub trait Deref {
            fn deref(&self) -> u32;
        }
    }
}

impl<U> core::ops::Deref for Boxed<U> {
    fn deref(&self) -> u32 {
        0
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "nostd-deref-real-target",
            r#"{"path":"<Boxed<T> as core::ops::deref::Deref>::deref","args":["u32"]}"#,
        ),
        (
            "nostd-deref-decoy-target",
            r#"{"path":"<Boxed<U> as core::ops::Deref>::deref","args":["u32"]}"#,
        ),
    ] {
        let deref_fix = Capture::new(nostd_deref_shadow_source);
        let deref_out = deref_fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(deref_out.status.code(), Some(1), "{label}: {deref_out:?}");
        let deref_body = status(&deref_out);
        assert_eq!(deref_body["status"], "unsupported", "{label}: {deref_body}");
        assert!(
            deref_body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {deref_body}"
        );
        deref_fix.assert_no_capture_artifacts();
    }

    // Empty/default-method excluded trait impl (`impl ::core::error::Error`)
    // alongside an empty local `mod core::error::Error` decoy (with zero
    // generic default bodies that would fail independently) must fail closed
    // under `--scope=crate` with `--exclude-trait=core::error::Error`.
    let empty_error_decoy_source = br#"
pub struct Item;

impl ::core::fmt::Debug for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

impl ::core::fmt::Display for Item {
    fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
        f.write_str("Item")
    }
}

impl ::core::error::Error for Item {}

mod core {
    pub mod error {
        pub trait Error {}
    }
}

impl core::error::Error for Item {}
"#;
    let empty_err_fix = Capture::new(empty_error_decoy_source);
    let empty_err_out = empty_err_fix
        .command()
        .args([
            "--scope=crate",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::fmt::Display",
            "--exclude-trait=core::error::Error",
        ])
        .output()
        .unwrap();
    assert_eq!(empty_err_out.status.code(), Some(1), "empty error decoy: {empty_err_out:?}");
    let empty_err_body = status(&empty_err_out);
    assert_eq!(empty_err_body["status"], "unsupported", "empty error decoy: {empty_err_body}");
    assert!(
        empty_err_body.to_string().contains("canonical path collision"),
        "empty error decoy must fail specifically on canonical path collision: {empty_err_body}"
    );
    empty_err_fix.assert_no_capture_artifacts();

    // Shadowed Self ADT with swapped generic parameter order
    // (`impl<B, A> Marker for crate::core::result::Result<A, B>` alongside
    // `impl<T, E> Marker for ::core::result::Result<T, E>`) with no `&self`
    // parameter (so `extract::ty` would admit it if guards were off) must fail
    // closed under appearance-order alpha collision and impl-header shadowing.
    let swapped_param_source = br#"
pub trait Marker {
    fn tag() -> u32;
}

impl<T, E> Marker for ::core::result::Result<T, E> {
    fn tag() -> u32 {
        1
    }
}

mod core {
    pub mod result {
        pub enum Result<T, E> {
            Ok(T),
            Err(E),
        }
    }
}

impl<B, A> Marker for core::result::Result<A, B> {
    fn tag() -> u32 {
        2
    }
}
"#;
    for &(label, inst_arg) in &[
        (
            "swapped-param-real-target",
            r#"{"path":"<core::result::Result<T, E> as Marker>::tag","args":["u8","u16"]}"#,
        ),
        (
            "swapped-param-decoy-target",
            r#"{"path":"<core::result::Result<A, B> as Marker>::tag","args":["u16","u8"]}"#,
        ),
    ] {
        let fix = Capture::new(swapped_param_source);
        let out = fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("canonical path collision"),
            "{label} must fail specifically on canonical path collision: {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn canonical_path_instantiation_args_and_unstable_shadowing_fail_closed() {
    // Instantiating a generic function or an empty default-method trait impl
    // with crate-local types under `mod core` (directly or through a type
    // alias) must fail closed on `resolved.instance.args` shadowing.
    let inst_args_shadow_source = br#"
mod core {
    pub mod cmp {
        #[derive(Clone, Copy)]
        pub struct Ordering(pub u8);
    }
    pub mod num {
        pub mod wrapping {
            pub struct Wrapping<T>(pub T);
        }
    }
}

pub type LocalOrd = crate::core::cmp::Ordering;

pub fn id<T>(x: T) -> T {
    x
}

pub trait Marker {
    fn tag() -> u32 {
        1
    }
}
impl<T> Marker for ::core::num::Wrapping<T> {
    fn tag() -> u32 {
        2
    }
}
impl<T> Marker for crate::core::num::wrapping::Wrapping<T> {}

pub trait GenTrait<X> {
    fn tag() -> u32 {
        3
    }
}
impl<T> GenTrait<crate::core::num::wrapping::Wrapping<T>> for u32 {}
"#;
    for &(label, inst_arg) in &[
        (
            "inst-free-fn-shadowed-arg",
            r#"{"path":"id","args":["crate::core::cmp::Ordering"]}"#,
        ),
        ("inst-free-fn-shadowed-alias-arg", r#"{"path":"id","args":["LocalOrd"]}"#),
        (
            "inst-empty-default-impl-shadowed-self",
            r#"{"path":"Marker::tag","args":["crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ),
        (
            "inst-empty-default-impl-shadowed-trait-arg",
            r#"{"path":"GenTrait::tag","args":["u32","crate::core::num::wrapping::Wrapping<u8>"]}"#,
        ),
    ] {
        let fix = Capture::new(inst_args_shadow_source);
        let out = fix
            .command()
            .args(["--panic=abort", "--instantiate", inst_arg])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Unstable `auto_traits` (`dyn core::marker::Send` /
    // `dyn LocalTrait + core::marker::Send`) and `extern_types`
    // (`core::ffi::c_void`) impl headers under local `mod core` must also fail
    // closed on external crate shadowing.
    let auto_trait_shadow_source = br#"#![feature(auto_traits)]
pub trait LocalTrait {}
pub trait Marker {
    fn tag() -> u32;
}
mod core {
    pub mod marker {
        pub auto trait Send {}
    }
}
impl Marker for dyn core::marker::Send {
    fn tag() -> u32 {
        1
    }
}
impl Marker for dyn LocalTrait + core::marker::Send {
    fn tag() -> u32 {
        2
    }
}
"#;
    for &(label, sel) in &[
        ("auto-trait-dyn-only", "--select=<(dyn core::marker::Send + 'static) as Marker>::tag"),
        (
            "auto-trait-dyn-plus-principal",
            "--select=<(dyn LocalTrait + core::marker::Send + 'static) as Marker>::tag",
        ),
    ] {
        let fix = Capture::new(auto_trait_shadow_source);
        let out = fix
            .command()
            .args(["--allow-unstable-feature=auto_traits", sel])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    let extern_type_shadow_source = br#"#![feature(extern_types)]
pub trait Marker {
    fn tag() -> u32;
}
mod core {
    pub mod ffi {
        unsafe extern "C" {
            pub type c_void;
        }
    }
}
impl Marker for *const core::ffi::c_void {
    fn tag() -> u32 {
        1
    }
}
"#;
    let ext_ty_fix = Capture::new(extern_type_shadow_source);
    let ext_ty_out = ext_ty_fix
        .command()
        .args([
            "--allow-unstable-feature=extern_types",
            "--select=<*const core::ffi::c_void as Marker>::tag",
        ])
        .output()
        .unwrap();
    assert_eq!(ext_ty_out.status.code(), Some(1), "extern-type shadow: {ext_ty_out:?}");
    let ext_ty_body = status(&ext_ty_out);
    assert_eq!(ext_ty_body["status"], "unsupported", "extern-type shadow: {ext_ty_body}");
    assert!(
        ext_ty_body.to_string().contains("external crate shadowing"),
        "extern-type shadow must fail on external crate shadowing: {ext_ty_body}"
    );
    ext_ty_fix.assert_no_capture_artifacts();
}

#[test]
fn canonical_path_nested_impl_items_and_anon_const_shadowing_fail_closed() {
    // Nested `DefKind::Fn` items and local types inside shadowed trait and
    // inherent impls must fail closed across `--select`, `--assume-stub`,
    // `--instantiate`, and transitive calls.
    let nested_impl_source = br#"
pub struct Foo(pub u32);
mod core {
    pub struct LocalTy(pub u32);
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl core::cmp::PartialEq for Foo {
    fn eq(&self, _other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            true
        }
        pub struct NestedInShadowedImpl(pub u8);
        impl NestedInShadowedImpl {
            #[inline(never)]
            pub fn tag() -> u8 {
                1
            }
        }
        let _ = NestedInShadowedImpl::tag();
        inner()
    }
}
impl core::LocalTy {
    pub fn m() -> u32 {
        #[inline(never)]
        fn inner() -> u32 {
            1
        }
        inner()
    }
}
pub fn call_nested_inherent() -> u32 {
    core::LocalTy::m()
}
"#;
    for &(label, args, needle) in &[
        (
            "nested-trait-impl-select",
            &["--select=<Foo as core::cmp::PartialEq>::eq::inner"][..],
            "external crate shadowing",
        ),
        (
            "nested-struct-inherent-impl-select",
            &["--select=<Foo as core::cmp::PartialEq>::eq::NestedInShadowedImpl::tag"][..],
            "external crate shadowing",
        ),
        (
            "nested-trait-impl-instantiate",
            &["--instantiate", r#"{"path":"<Foo as core::cmp::PartialEq>::eq::inner","args":[]}"#]
                [..],
            "external crate shadowing",
        ),
        (
            "nested-trait-impl-stub",
            &[
                "--select=<Foo as core::cmp::PartialEq>::eq",
                "--assume-stub=<Foo as core::cmp::PartialEq>::eq::inner",
            ][..],
            "external crate shadowing",
        ),
        (
            "nested-inherent-impl-select",
            &["--select=core::LocalTy::m::inner"][..],
            "leading segment `core` names an external crate",
        ),
        (
            "nested-inherent-impl-callee",
            &["--select=call_nested_inherent"][..],
            "external crate shadowing",
        ),
    ] {
        let fix = Capture::new(nested_impl_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains(needle),
            "{label} must fail on `{needle}`: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Alpha-renamed nested `DefKind::Fn` helpers inside generic real vs decoy
    // impls (`impl<T>` vs `impl<U>`) must collide under enclosing-impl alpha
    // normalization and trait-path collision checks even when selecting the
    // real impl's nested helper.
    let alpha_nested_source = br#"
pub struct Boxed<T>(pub T);
impl<T: ::core::cmp::PartialEq> ::core::cmp::PartialEq for Boxed<T> {
    fn eq(&self, other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            true
        }
        let _ = (self, other);
        inner()
    }
}
mod core {
    pub mod cmp {
        pub trait PartialEq {
            fn eq(&self, other: &Self) -> bool;
        }
    }
}
impl<U> core::cmp::PartialEq for Boxed<U> {
    fn eq(&self, _other: &Self) -> bool {
        #[inline(never)]
        fn inner() -> bool {
            false
        }
        inner()
    }
}
"#;
    let alpha_nested_fix = Capture::new(alpha_nested_source);
    let alpha_nested_out = alpha_nested_fix
        .command()
        .arg("--select=<Boxed<T> as core::cmp::PartialEq>::eq::inner")
        .output()
        .unwrap();
    assert_eq!(alpha_nested_out.status.code(), Some(1), "alpha nested: {alpha_nested_out:?}");
    let alpha_nested_body = status(&alpha_nested_out);
    assert_eq!(alpha_nested_body["status"], "unsupported", "alpha nested: {alpha_nested_body}");
    assert!(
        alpha_nested_body.to_string().contains("canonical path collision"),
        "alpha nested real helper must fail on canonical path collision: {alpha_nested_body}"
    );
    alpha_nested_fix.assert_no_capture_artifacts();

    // Anonymous const expressions in trait impl headers referencing local items
    // under `mod core` (`{ core::c() }`, `{ core::C }`,
    // `{ Holder::<core::ShadowedStruct>::V }`) must fail closed on external
    // crate shadowing.
    let anon_const_shadow_source = br#"
pub struct Local;
pub struct Holder<T>(pub T);
impl<T> Holder<T> {
    pub const V: usize = 1;
}
pub trait ConstTr<const N: usize> {
    fn tag() -> u32;
}
mod core {
    pub const C: usize = 2;
    pub const fn c() -> usize {
        3
    }
    pub struct ShadowedStruct;
}
impl ConstTr<{ core::c() }> for Local {
    fn tag() -> u32 {
        1
    }
}
impl ConstTr<{ core::C }> for u16 {
    fn tag() -> u32 {
        2
    }
}
impl ConstTr<{ Holder::<core::ShadowedStruct>::V }> for u8 {
    fn tag() -> u32 {
        3
    }
}
impl ConstTr<{ const { core::c() } }> for u32 {
    fn tag() -> u32 {
        4
    }
}
impl ConstTr<{ const X: usize = core::C; X }> for u64 {
    fn tag() -> u32 {
        5
    }
}
impl ConstTr<{ [0u8; core::C].len() }> for i16 {
    fn tag() -> u32 {
        6
    }
}
impl ConstTr<{ const fn f() -> usize { core::c() } f() }> for i32 {
    fn tag() -> u32 {
        7
    }
}
"#;
    for &(label, sel) in &[
        ("anon-const-fn-call", "--select=<Local as ConstTr<{ core::c() }>>::tag"),
        ("anon-const-item-ref", "--select=<u16 as ConstTr<{ core::C }>>::tag"),
        (
            "anon-const-holder-adt",
            "--select=<u8 as ConstTr<{ Holder::<core::ShadowedStruct>::V }>>::tag",
        ),
        ("anon-const-inline-const", "--select=<u32 as ConstTr<{ const { core::c() } }>>::tag"),
        (
            "anon-const-nested-const-item",
            "--select=<u64 as ConstTr<{ const X: usize = core::C; X }>>::tag",
        ),
        (
            "anon-const-nested-array-len",
            "--select=<i16 as ConstTr<{ [0u8; core::C].len() }>>::tag",
        ),
        (
            "anon-const-nested-const-fn",
            "--select=<i32 as ConstTr<{ const fn f() -> usize { core::c() } f() }>>::tag",
        ),
    ] {
        let fix = Capture::new(anon_const_shadow_source);
        let out = fix.command().arg(sel).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Crate-root `ForeignMod` items (`unsafe extern "C" { pub type core; }` and
    // `unsafe extern "C" { #[anneal::assume_stub(...)] pub fn core(); }`) have
    // a transparent `DefKind::ForeignMod` parent and must fail closed on
    // external crate shadowing rather than printing `core::...` or `core`.
    let extern_type_shadow_source = br#"#![feature(extern_types)]
pub trait Marker {
    fn tag() -> u32;
}
unsafe extern "C" {
    pub type core;
}
impl core {
    pub fn read() -> u32 {
        0
    }
}
impl Marker for *const core {
    fn tag() -> u32 {
        1
    }
}
pub fn caller() -> u32 {
    core::read()
}
"#;
    for &(label, sel) in &[
        ("extern-type-inherent-callee", "--select=caller"),
        ("extern-type-ptr-impl", "--select=<*const core as Marker>::tag"),
    ] {
        let fix = Capture::new(extern_type_shadow_source);
        let out = fix
            .command()
            .args(["--allow-unstable-feature=extern_types", sel])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    let extern_fn_shadow_source = br#"#![feature(register_tool)]
#![register_tool(anneal)]
unsafe extern "C" {
    #[anneal::assume_stub(reason = "external shadow probe")]
    pub fn core();
}
pub fn caller() {
    unsafe { core(); }
}
"#;
    for &(label, args) in &[
        ("extern-fn-attr-stub-crate", &["--allow-unstable-feature=register_tool", "--scope=crate"][..]),
        (
            "extern-fn-attr-stub-select",
            &["--allow-unstable-feature=register_tool", "--select=caller"][..],
        ),
    ] {
        let fix = Capture::new(extern_fn_shadow_source);
        let out = fix.command().args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        assert!(
            body.to_string().contains("external crate shadowing"),
            "{label} must fail on external crate shadowing: {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Multi-method impl visible-path parity:
    // (1) In `--scope=crate`, stubbing one method by its untrimmed visible
    //     path must succeed and align all sibling methods and `TyParam`s on
    //     that impl to the visible owner prefix;
    // (2) In `--instantiate`, naming method `a` by its visible path while
    //     instantiating sibling `b` via trait dispatch must keep `b`, `a`, and
    //     `T` on the same visible owner prefix in `census[]`.
    let multi_method_crate_source = br#"#![no_std]
pub trait MultiMarker {
    fn a(x: u8) -> u8;
    fn b(x: u8) -> u8;
}
impl MultiMarker for core::num::Wrapping<u8> {
    fn a(x: u8) -> u8 {
        x
    }
    fn b(x: u8) -> u8 {
        x.wrapping_add(1)
    }
}
"#;
    let crate_stub_fix = Capture::new(multi_method_crate_source);
    let crate_stub_out = crate_stub_fix
        .command()
        .args([
            "--scope=crate",
            "--assume-stub=<core::num::Wrapping<u8> as MultiMarker>::a",
        ])
        .output()
        .unwrap();
    assert!(
        crate_stub_out.status.success(),
        "whole-crate visible stub on multi-method impl must succeed:\n{}\n{}",
        stdout(&crate_stub_out),
        stderr(&crate_stub_out)
    );
    let crate_manifest = crate_stub_fix.manifest();
    assert_eq!(
        crate_manifest["configuration"]["assumed_stubs"],
        serde_json::json!(["<core::num::Wrapping<u8> as MultiMarker>::a"])
    );
    let crate_census = crate_manifest["census"].as_array().unwrap();
    assert!(
        crate_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::a"),
        "stubbed method `a` must emit visible path in census: {crate_manifest}"
    );
    assert!(
        crate_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::b"
                && item["selected"] == true),
        "sibling method `b` must share visible owner prefix in census: {crate_manifest}"
    );
    assert!(
        crate_manifest["selected"]
            .as_array()
            .unwrap()
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as MultiMarker>::b"),
        "sibling method `b` must share visible owner prefix in selected[]: {crate_manifest}"
    );

    let multi_method_generic_source = br#"#![no_std]
pub struct T;
pub trait MultiGeneric {
    fn a() -> u8;
    fn b() -> u8;
}
impl<T> MultiGeneric for core::num::Wrapping<T> {
    fn a() -> u8 {
        1
    }
    fn b() -> u8 {
        2
    }
}
"#;
    let sibling_inst_fix = Capture::new(multi_method_generic_source);
    let sibling_inst_out = sibling_inst_fix
        .command()
        .args([
            "--instantiate",
            r#"{"path":"<core::num::Wrapping<T> as MultiGeneric>::a","args":["u8"]}"#,
            "--instantiate",
            r#"{"path":"MultiGeneric::b","args":["core::num::Wrapping<T>"]}"#,
        ])
        .output()
        .unwrap();
    assert!(
        sibling_inst_out.status.success(),
        "visible method + trait-dispatch sibling instantiation must succeed:\n{}\n{}",
        stdout(&sibling_inst_out),
        stderr(&sibling_inst_out)
    );
    let sibling_manifest = sibling_inst_fix.manifest();
    let sibling_census = sibling_manifest["census"].as_array().unwrap();
    for expected in [
        "<core::num::Wrapping<T> as MultiGeneric>::T",
        "<core::num::Wrapping<T> as MultiGeneric>::a",
        "<core::num::Wrapping<T> as MultiGeneric>::b",
    ] {
        assert!(
            sibling_census.iter().any(|item| item["path"] == expected),
            "expected `{expected}` in census for owner parity: {sibling_manifest}"
        );
    }

    // Selecting a nested `DefKind::Fn` inside an `AssocFn` by its visible path
    // must not insert the enclosing `AssocFn` into `visible_param_owners`:
    // both the enclosing `AssocFn` and its `TyParam` stay on the same
    // canonical owner prefix in `census[]`.
    let nested_visible_source = br#"#![no_std]
pub trait NestedOwnerMarker {
    fn a<U>(_x: U) -> u8;
}
impl NestedOwnerMarker for core::num::Wrapping<u8> {
    fn a<U>(_x: U) -> u8 {
        #[inline(never)]
        fn inner() -> u8 {
            1
        }
        inner()
    }
}
"#;
    let nested_vis_fix = Capture::new(nested_visible_source);
    let nested_vis_out = nested_vis_fix
        .command()
        .arg("--select=<core::num::Wrapping<u8> as NestedOwnerMarker>::a::inner")
        .output()
        .unwrap();
    assert!(
        nested_vis_out.status.success(),
        "selecting nested fn by visible path must succeed:\n{}\n{}",
        stdout(&nested_vis_out),
        stderr(&nested_vis_out)
    );
    let nested_vis_manifest = nested_vis_fix.manifest();
    let nested_vis_census = nested_vis_manifest["census"].as_array().unwrap();
    for expected in [
        "<core::num::Wrapping<u8> as NestedOwnerMarker>::a::inner",
        "<core::num::wrapping::Wrapping<u8> as NestedOwnerMarker>::a",
        "<core::num::wrapping::Wrapping<u8> as NestedOwnerMarker>::a::U",
    ] {
        assert!(
            nested_vis_census.iter().any(|item| item["path"] == expected),
            "expected `{expected}` in census without enclosing AssocFn pollution: \
             {nested_vis_manifest}"
        );
    }
    assert!(
        !nested_vis_census
            .iter()
            .any(|item| item["path"] == "<core::num::Wrapping<u8> as NestedOwnerMarker>::a::U"),
        "nested fn visible selector must not pollute enclosing AssocFn TyParam: \
         {nested_vis_manifest}"
    );
}

/// Non-`usize` owned-data `core::ops::{Range, RangeTo, RangeFrom}<I>` lower to
/// `tcx.layout_of`-verified synthetic `MirTy.struct_` values (keyed by
/// canonical defining paths, so `std::ops::Range<u64>` and
/// `core::ops::Range<u64>` share one layout id and `RangeTo<u64>` vs
/// `RangeFrom<u64>` stay distinct), while `Range`/`RangeTo`/`RangeFrom<usize>`
/// stay on `MirTy.{range,rangeTo,rangeFrom}` so existing `SliceIndex`
/// contracts remain unchanged.
#[test]
fn profile_v2_lowers_non_usize_owned_ranges_to_layout_structs() {
    let src = br#"
        use core::ops::{Range, RangeFrom, RangeTo};
        pub use core::ops::Range as AliasedRange;

        #[derive(Clone, Copy)]
        pub struct LocalOffset {
            pub page: u32,
            pub byte: u16,
        }

        const CONST_RANGE_U64: Range<u64> = 1..5;
        const CONST_RANGE_TO_U64: RangeTo<u64> = ..9;
        const CONST_RANGE_UNIT: Range<()> = ()..();

        pub fn make_and_read_u64(a: u64, b: u64) -> u64 {
            let r: Range<u64> = a..b;
            r.end.wrapping_sub(r.start)
        }

        pub fn via_std_and_alias(r: std::ops::Range<u64>, s: AliasedRange<u64>) -> u64 {
            r.start.wrapping_add(s.end)
        }

        pub fn mutate_range(r: &mut Range<u64>, delta: u64) -> u64 {
            r.start = r.start.wrapping_add(delta);
            r.end.wrapping_sub(r.start)
        }

        pub fn range_to_and_from_u64(a: u64, b: u64) -> u64 {
            let rt: RangeTo<u64> = ..b;
            let rf: RangeFrom<u64> = a..;
            rt.end.wrapping_sub(rf.start)
        }

        pub fn small_and_signed_ranges(a: u32, b: u8, c: i64, d: isize) -> i64 {
            let r32: Range<u32> = 0..a;
            let r8: Range<u8> = 0..b;
            let ri64: Range<i64> = c..10;
            let risize: Range<isize> = d..10;
            ri64.start
                .wrapping_add(r32.end as i64)
                .wrapping_add(r8.end as i64)
                .wrapping_add(risize.start as i64)
        }

        pub fn zst_ranges() -> (Range<()>, RangeTo<()>, RangeFrom<()>) {
            (CONST_RANGE_UNIT, ..(), ()..)
        }

        pub fn nested_and_containers(
            opt: Option<Range<u64>>,
            res: Result<Range<u64>, u32>,
            nested: Range<Range<u64>>,
            local: Range<LocalOffset>,
            pair: (Range<u64>, u8),
        ) -> u64 {
            let from_opt = match opt {
                Some(r) => r.start,
                None => 0,
            };
            let from_res = match res {
                Ok(r) => r.end,
                Err(code) => code as u64,
            };
            let from_nested = nested.start.start.wrapping_add(nested.end.end);
            let from_local = local.end.page as u64;
            let from_pair = pair.0.start.wrapping_add(pair.1 as u64);
            let from_consts = CONST_RANGE_U64.start.wrapping_add(CONST_RANGE_TO_U64.end);
            let size_u64 = core::mem::size_of::<Range<u64>>() as u64;
            from_opt
                .wrapping_add(from_res)
                .wrapping_add(from_nested)
                .wrapping_add(from_local)
                .wrapping_add(from_pair)
                .wrapping_add(from_consts)
                .wrapping_add(size_u64)
        }

        // `usize` ranges remain on `MirTy.{range,rangeTo,rangeFrom}` so slice
        // indexing contracts stay untouched.
        pub fn usize_slice_ranges<'a>(s: &'a [u8], a: usize, b: usize) -> (&'a [u8], &'a [u8], &'a [u8]) {
            let sub = &s[a..b];
            let tail = &s[a..];
            let head = unsafe { s.get_unchecked(..b) };
            (sub, tail, head)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));

    // Heap-owning containers (`Vec<Range<u64>>`, `Box<Range<u64>>`, and
    // `Range<Box<u64>>` with drop glue) also capture under `--panic=abort`.
    let heap_src = br#"
        use core::ops::Range;

        pub fn vec_and_box_ranges(v: Vec<Range<u64>>, b: Box<Range<u64>>) -> u64 {
            let r: &Range<u64> = &*b;
            (v.len() as u64).wrapping_add(r.end)
        }

        pub fn heap_range_drop(a: u64, b: u64) -> u64 {
            let r: Range<Box<u64>> = Box::new(a)..Box::new(b);
            (*r.start).wrapping_add(*r.end)
        }
    "#;
    let heap_fixture = Capture::new(heap_src);
    let heap_out =
        heap_fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(heap_out.status.success(), "{}\n{}", stdout(&heap_out), stderr(&heap_out));
    let heap_manifest = heap_fixture.manifest();
    let mut heap_structs = Vec::new();
    collect_structs(&heap_manifest, &mut heap_structs);
    assert!(
        heap_structs.iter().any(|s| {
            s["fields"]
                .as_array()
                .is_some_and(|f| f.len() == 2 && f[0]["kind"] == "box" && f[1]["kind"] == "box")
        }),
        "expected synthetic Range<Box<u64>> struct: {heap_manifest}"
    );

    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);

    let canonical_id = |key: &str| -> u64 {
        let digest = Sha256::digest(key.as_bytes());
        u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
    };
    let expected_range_u64_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u64>");
    let expected_range_to_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeTo<u64>");
    let expected_range_from_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeFrom<u64>");
    assert_ne!(expected_range_to_u64_id, expected_range_from_u64_id);

    // Every occurrence of `Range<u64>` (whether via `core::ops::Range`,
    // `std::ops::Range`, `AliasedRange`, `Option`, `Vec`, `Box`, or `Result`)
    // carries the canonical defining-path id and `rustc`'s 16-byte layout.
    let range_u64_structs: Vec<&Value> = structs
        .iter()
        .filter(|s| s["layout"]["id"].as_u64() == Some(expected_range_u64_id))
        .collect();
    assert!(!range_u64_structs.is_empty(), "{manifest}");
    for s in &range_u64_structs {
        assert_eq!(*s, range_u64_structs[0], "Range<u64> struct must be canonical");
        assert_eq!(s["layout"]["size"], 16, "{s}");
        assert_eq!(s["layout"]["align_log2"], 3, "{s}");
        assert_eq!(s["layout"]["field_offsets"], serde_json::json!([0, 8]), "{s}");
        assert_eq!(s["fields"].as_array().unwrap().len(), 2, "{s}");
    }

    // `RangeTo<u64>` and `RangeFrom<u64>` share an 8-byte layout but keep
    // distinct canonical ids.
    for (label, id) in
        [("RangeTo<u64>", expected_range_to_u64_id), ("RangeFrom<u64>", expected_range_from_u64_id)]
    {
        let found = structs
            .iter()
            .find(|s| s["layout"]["id"].as_u64() == Some(id))
            .unwrap_or_else(|| panic!("missing synthetic struct for {label}: {manifest}"));
        assert_eq!(found["layout"]["size"], 8, "{label}: {found}");
        assert_eq!(found["layout"]["align_log2"], 3, "{label}: {found}");
        assert_eq!(found["layout"]["field_offsets"], serde_json::json!([0]), "{label}: {found}");
    }

    // `Range<u32>` has size 8, align 4, offsets [0, 4]; `Range<()>` is ZST.
    let range_u32_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u32>");
    let range_u32 = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_u32_id))
        .unwrap_or_else(|| panic!("missing Range<u32>: {manifest}"));
    assert_eq!(range_u32["layout"]["size"], 8, "{range_u32}");
    assert_eq!(range_u32["layout"]["align_log2"], 2, "{range_u32}");
    assert_eq!(range_u32["layout"]["field_offsets"], serde_json::json!([0, 4]), "{range_u32}");

    let range_unit_id = canonical_id("anneal:adt:v1:core::ops::range::Range<()>");
    let range_unit = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_unit_id))
        .unwrap_or_else(|| panic!("missing Range<()>: {manifest}"));
    assert_eq!(range_unit["layout"]["size"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["align_log2"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["field_offsets"], serde_json::json!([0, 0]), "{range_unit}");

    // `Range<usize>` / `RangeTo<usize>` / `RangeFrom<usize>` must NOT be
    // lowered to `MirTy.struct_`; they stay on
    // `MirTy.{range,rangeTo,rangeFrom}`.
    for usize_key in [
        "anneal:adt:v1:core::ops::range::Range<usize>",
        "anneal:adt:v1:core::ops::range::RangeTo<usize>",
        "anneal:adt:v1:core::ops::range::RangeFrom<usize>",
    ] {
        let forbidden_id = canonical_id(usize_key);
        assert!(
            !structs.iter().any(|s| s["layout"]["id"].as_u64() == Some(forbidden_id)),
            "usize range `{usize_key}` must stay on MirTy.range*, not MirTy.struct_"
        );
    }

    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean.contains(&format!("StructLayout.mk {expected_range_u64_id} 16 3 [0, 8]")),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateStruct"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.range "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeTo "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRange "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeTo "), "{lean}");
}

/// Non-owned-data range index types (references, raw pointers, layout-less
/// primitive tuples, and `usize` ranges) must fail closed.
#[test]
fn profile_v2_refuses_non_owned_range_index_types() {
    for (name, source, needle) in [
        (
            "range-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-to-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeTo<&'a u64>) -> u64 { *r.end }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-from-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeFrom<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-mut-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a mut u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-raw-ptr",
            &b"pub fn selected(r: core::ops::Range<*const u64>) -> *const u64 { r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-option-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<Option<&'a u64>>) -> bool { r.start.is_some() }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-overflow-pair-tuple",
            &b"pub fn selected(r: core::ops::Range<(u8, bool)>) -> u8 { r.start.0 }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range",
            &b"pub fn selected(r: core::ops::Range<core::ops::Range<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range-from",
            &b"pub fn selected(r: core::ops::Range<core::ops::RangeFrom<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Interior-mutable or uninhabited range index types, open recursive back
/// edges inside synthetic range structs, `RangeInclusive`, local spoof
/// structs, and non-struct / heap-owning range `const` items must fail closed.
#[test]
fn profile_v2_refuses_uninhabited_recursive_spoofed_and_const_ranges() {
    for (name, source, needle) in [
        (
            "range-cell-not-freeze",
            &b"pub fn selected(r: core::ops::Range<core::cell::Cell<u64>>) -> u64 { r.start.get() }\n"[..],
            "unsupported type",
        ),
        (
            "range-infallible-uninhabited",
            &b"pub fn selected(r: core::ops::Range<core::convert::Infallible>) { match r.start {} }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "range-open-recursive-back-edge",
            &b"pub struct Node { pub next: Option<Box<Node>>, pub r: core::ops::Range<Box<Node>> }\n\
               pub fn selected(n: &Node) -> bool { n.next.is_some() }\n"[..],
            "recursive occurrence inside synthetic struct",
        ),
        (
            "range-inclusive-u64",
            &b"pub fn selected(r: core::ops::RangeInclusive<u64>) -> u64 { *r.start() }\n"[..],
            "unsupported type",
        ),
        (
            "local-spoof-range-u64",
            &b"pub mod core {\n\
                   pub mod ops {\n\
                       pub mod range {\n\
                           pub struct Range<T> { pub start: T, pub end: T }\n\
                       }\n\
                   }\n\
               }\n\
               pub fn selected(r: crate::core::ops::range::Range<u64>) -> u64 { r.start }\n"[..],
            "external crate shadowing",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }

    // Crate-scope `const` items of `Range<usize>` (kept on `MirTy.range`) and
    // heap-owning `Range<Vec<u8>>` must remain refused.
    for (name, source, needle) in [
        (
            "const-range-usize",
            &b"const R: core::ops::Range<usize> = 0..1;\n\
               pub fn selected() -> usize { R.end }\n"[..],
            "unsupported constant type",
        ),
        (
            "const-range-vec",
            &b"const R: core::ops::Range<Vec<u8>> = Vec::new()..Vec::new();\n\
               pub fn selected() -> usize { R.start.len() }\n"[..],
            "unsupported constant type",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

#[test]
fn selected_call_to_generic_assume_stub_is_refused() {
    let attr_src = br#"#![feature(register_tool)]
#![register_tool(anneal)]
#[anneal::assume_stub(reason = "generic stub")]
fn stub_id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: u32) -> u32 {
    stub_id(x)
}
"#;
    let attr_fix = Capture::new(attr_src);
    let attr_out = attr_fix
        .command()
        .args(["--select=caller", "--allow-unstable-feature=register_tool"])
        .output()
        .expect("refuse call to generic #[anneal::assume_stub]");
    assert_ne!(
        attr_out.status.code(),
        Some(0),
        "expected call to generic #[anneal::assume_stub] to fail closed:\n{}\n{}",
        stdout(&attr_out),
        stderr(&attr_out),
    );
    let attr_env = status(&attr_out);
    assert_eq!(attr_env["status"], "unsupported", "{attr_env}");
    assert!(
        attr_env.to_string().contains("calls to generic or instantiated stubbed items are unsupported"),
        "expected generic stub refusal diagnostic: {attr_env}",
    );
    attr_fix.assert_no_capture_artifacts();

    let cli_src = br#"
fn stub_id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: u32) -> u32 {
    stub_id(x)
}
"#;
    let cli_fix = Capture::new(cli_src);
    let cli_out = cli_fix
        .command()
        .args(["--select=caller", "--assume-stub=stub_id"])
        .output()
        .expect("refuse call to generic --assume-stub");
    assert_ne!(
        cli_out.status.code(),
        Some(0),
        "expected call to generic --assume-stub to fail closed:\n{}\n{}",
        stdout(&cli_out),
        stderr(&cli_out),
    );
    let cli_env = status(&cli_out);
    assert_eq!(cli_env["status"], "unsupported", "{cli_env}");
    assert!(
        cli_env.to_string().contains("calls to generic or instantiated stubbed items are unsupported"),
        "expected generic stub refusal diagnostic: {cli_env}",
    );
    cli_fix.assert_no_capture_artifacts();
}

#[test]
fn selected_call_to_generic_callee_shadowing_external_crate_is_refused() {
    let callee_src = br#"
pub mod core {
    pub fn id<T: Copy>(x: T) -> T {
        x
    }
}
pub fn caller(x: u32) -> u32 {
    crate::core::id(x)
}
"#;
    let callee_fix = Capture::new(callee_src);
    let callee_out = callee_fix.command().args(["--select", "caller"]).output().unwrap();
    assert!(
        !callee_out.status.success(),
        "expected refusal for generic callee under shadowed `mod core`: {}",
        String::from_utf8_lossy(&callee_out.stderr),
    );
    let callee_env = status(&callee_out);
    assert_eq!(callee_env["status"], "unsupported", "{callee_env}");
    assert!(
        callee_env.to_string().contains("external crate shadowing"),
        "expected external crate shadowing refusal for generic callee: {callee_env}",
    );
    callee_fix.assert_no_capture_artifacts();

    let arg_src = br#"
pub mod core {
    #[derive(Clone, Copy)]
    pub struct LocalTag(pub u32);
}
fn id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: crate::core::LocalTag) -> crate::core::LocalTag {
    id(x)
}
"#;
    let arg_fix = Capture::new(arg_src);
    let arg_out = arg_fix.command().args(["--select", "caller"]).output().unwrap();
    assert!(
        !arg_out.status.success(),
        "expected refusal for generic call with type arg under shadowed `mod core`: {}",
        String::from_utf8_lossy(&arg_out.stderr),
    );
    let arg_env = status(&arg_out);
    assert_eq!(arg_env["status"], "unsupported", "{arg_env}");
    assert!(
        arg_env.to_string().contains("external crate shadowing"),
        "expected external crate shadowing refusal for generic type arg: {arg_env}",
    );
    arg_fix.assert_no_capture_artifacts();
}

/// Unconditionally diverging panic-formatting subgraphs (`panic!`, `assert!`,
/// `assert_eq!`, `assert_ne!`, `debug_assert!`, `debug_assert_eq!`, `todo!`,
/// `unimplemented!`, raw pointers, `&mut`, slices, dynamic widths, and
/// arithmetic/branches in format args) erase cleanly to
/// `TerminatorKind.unsupported` and compile in Lean, while non-panic
/// `format_args!`, dead unsupported locals, `Location::caller()`, and foreign
/// calls inside panic args remain refused.
#[test]
fn profile_v2_erases_panic_format_args_tails_and_refuses_non_panic_formatting() {
    let positive_std = br#"
pub fn panic_fmt_scalar(x: u32) -> ! {
    panic!("val={x}");
}
pub fn assert_fmt_scalar(c: bool, x: u32) {
    assert!(c, "x={x}");
}
pub fn assert_eq_plain(a: u32, b: u32) {
    assert_eq!(a, b);
}
pub fn assert_eq_fmt(a: u32, b: u32) {
    assert_eq!(a, b, "eq: {a} != {b}");
}
pub fn assert_ne_fmt(a: u32, b: u32) {
    assert_ne!(a, b, "ne: {a}");
}
pub fn debug_assert_fmt(c: bool, x: u32) -> u32 {
    debug_assert!(c, "dbg: {x}");
    x
}
pub fn debug_assert_eq_fmt(a: u32, b: u32) -> u32 {
    debug_assert_eq!(a, b, "dbg eq: {a} != {b}");
    a
}
pub fn unimpl_fmt(x: u32) -> ! {
    unimplemented!("unimpl: {x}");
}
pub fn todo_fmt(x: u32) -> ! {
    todo!("todo: {x}");
}
pub fn mut_ref_fmt(r: &mut u32) {
    assert!(*r > 0, "r={r}");
}
pub fn str_and_slice_fmt(s: &str, xs: &[u8]) {
    assert!(!xs.is_empty(), "s={s}, xs={xs:?}");
}
pub fn dyn_width_and_array_fmt(x: u32, w: usize, arr: [u8; 2]) {
    assert!(x > 0, "{x:0w$} {}", arr[0]);
}
pub fn arith_branch_fmt(x: u32, b: bool) {
    assert!(x > 10, "{} {}", x.wrapping_add(1), if b { 1u8 } else { 2u8 });
}
pub fn raw_ptr_fmt(p: *const u8, c: bool) {
    assert!(c, "ptr={p:p}");
}
"#;
    let fix = Capture::new(positive_std);
    let out = fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "formatted panic/assert suite must capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean_path = fix.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
        "formatted panics must lower formatting tails to TerminatorKind.unsupported:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    let positive_no_std = br#"#![no_std]
pub fn no_std_panics(c: bool, a: u32, b: u32) -> u32 {
    debug_assert!(c, "dbg={a}");
    assert_eq!(a, b, "eq={a} vs {b}");
    a
}
"#;
    let ns_fix = Capture::new(positive_no_std);
    let ns_out = ns_fix
        .command()
        .args(["--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(
        ns_out.status.success(),
        "#![no_std] formatted panic/assert suite must capture cleanly:\n{}\n{}",
        stdout(&ns_out),
        stderr(&ns_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ns_fix.output.join("Captured.lean"));

    for (label, source, needle) in [
        (
            "non_panic_format_args",
            &b"pub fn selected(x: u32) -> bool {\n\
                   let _args = core::format_args!(\"x={}\", x);\n\
                   true\n\
               }\n"[..],
            "Arguments",
        ),
        (
            "dead_uninit_fn_ptr_stays_refused",
            &b"pub fn selected() -> u32 {\n\
                   let _x: fn();\n\
                   0\n\
               }\n"[..],
            "fn()",
        ),
        (
            "dead_fn_ptr_scope_exiting_into_erased_panic",
            &b"pub fn selected(c: bool, x: u32) -> u32 {\n\
                   {\n\
                       let _dead: fn();\n\
                       if c {\n\
                           return x;\n\
                       }\n\
                   }\n\
                   panic!(\"x={x}\");\n\
               }\n"[..],
            "fn()",
        ),
        (
            "dead_fn_ptr_inside_erased_panic_branch",
            &b"pub fn selected(c: bool, x: u32) {\n\
                   if !c {\n\
                       let _dead: fn();\n\
                       panic!(\"x={x}\");\n\
                   }\n\
               }\n"[..],
            "fn()",
        ),
        (
            "dead_mut_ref_in_raw_ptr_fn_with_erased_panic",
            &b"pub fn selected(p: *const u8, c: bool) {\n\
                   {\n\
                       let _r: &mut u32;\n\
                       if c {\n\
                           return;\n\
                       }\n\
                   }\n\
                   panic!(\"ptr={p:p}\");\n\
               }\n"[..],
            "mixes reference and raw-pointer locals",
        ),
        (
            "track_caller_location_in_panic_args",
            &b"#[track_caller]\n\
               pub fn selected() -> ! {\n\
                   panic!(\"line {}\", core::panic::Location::caller().line());\n\
               }\n"[..],
            "Location",
        ),
        (
            "foreign_call_in_panic_args",
            &b"unsafe extern \"C\" { fn ext_u32() -> u32; }\n\
               pub fn selected() -> ! {\n\
                   panic!(\"ext={}\", unsafe { ext_u32() });\n\
               }\n"[..],
            "lacks an extractable callable MIR body",
        ),
        (
            "inline_binop_in_panic_fmt_setup_stays_refused",
            &b"pub fn selected(c: bool, x: u32) {\n\
                   assert!(c, \"mask={}\", x & 1);\n\
               }\n"[..],
            "Argument",
        ),
    ] {
        let neg_fix = Capture::new(source);
        let neg_out = neg_fix
            .selected_command()
            .arg("--panic=abort")
            .output()
            .unwrap();
        assert_eq!(neg_out.status.code(), Some(1), "{label}: {neg_out:?}");
        let failure = status(&neg_out);
        assert_eq!(failure["status"], "unsupported", "{label}: {failure}");
        assert!(
            failure.to_string().contains(needle),
            "{label}: expected {needle:?} in {failure}"
        );
    }
}

/// Under an eligible `--panic=abort` capture, panics whose message is a single
/// literal (Rust 2021 `panic!("boom")`, `assert!(c, "msg")`,
/// `unreachable!("msg")`, which build `fmt::Arguments::from_str`) lower to
/// `CoreCallOp.panicAbort` with the literal as the message, exactly like
/// `core::panicking::panic`. Panics whose message has arguments still erase
/// to `TerminatorKind.unsupported`, because the panic hook reads (and, for
/// user types, formats) the arguments outside the model before the abort, as
/// do literal panics whose erased blocks contain other statements and literal
/// panics under `-Cpanic=unwind` or with a crate-local `#[panic_handler]`.
/// Capture refuses `std::panic::panic_any` and `std::rt::begin_panic`
/// outright.
#[test]
fn panic_abort_lowers_literal_panic_fmt_and_keeps_formatted_unsupported() {
    let boom = Capture::new(b"pub fn selected() -> u32 { panic!(\"boom\") }\n");
    let out = boom.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = boom.lean_source();
    assert!(
        lean.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
            && lean.contains("RodataByte.init 98")
            && lean.contains("(some 4)")
            && !lean.contains("TerminatorKind.unsupported"),
        "panic!(\"boom\") must abort with its 4-byte literal message:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&boom.output.join("Captured.lean"));

    for (label, source) in [
        ("assert_lit", &b"pub fn selected(c: bool) { assert!(c, \"bad cond\"); }\n"[..]),
        ("unreachable_lit", b"pub fn selected(x: u8) -> u8 { if x > 3 { unreachable!(\"x\") } x }\n"),
        (
            "match_arm_lit",
            b"pub enum E { A(u8), B }\n\
              pub fn selected(e: E) -> u8 { match e { E::A(x) => x, E::B => panic!(\"no B\") } }\n",
        ),
        ("no_std_assert", b"#![no_std]\npub fn selected(c: bool) { assert!(c, \"bad\"); }\n"),
    ] {
        let fix = Capture::new(source);
        let out = fix.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
        let lean = fix.lean_source();
        assert!(
            lean.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
                && !lean.contains("TerminatorKind.unsupported"),
            "{label}: literal panic must lower to CoreCallOp.panicAbort:\n{lean}"
        );
        compile_captured_lean_if_trusted_sources_present(&fix.output.join("Captured.lean"));
    }

    for (label, source) in [
        ("inline_u32", &b"pub fn selected(x: u32) -> u32 { panic!(\"x={x}\") }\n"[..]),
        ("display_u32", b"pub fn selected(x: u32) -> u32 { panic!(\"{}\", x) }\n"),
        ("assert_msg", b"pub fn selected(c: bool, x: i64) { assert!(c, \"bad {}\", x); }\n"),
        ("unreachable_fmt", b"pub fn selected(x: u8) -> u32 { unreachable!(\"u {}\", x) }\n"),
        ("bool_arg", b"pub fn selected(b: bool) -> u32 { panic!(\"{b}\") }\n"),
        (
            "user_display",
            b"pub struct W(pub u32);\n\
              impl core::fmt::Display for W {\n\
                  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                      write!(f, \"{}\", self.0)\n\
                  }\n\
              }\n\
              pub fn selected(w: W) -> u32 { panic!(\"w={}\", w) }\n",
        ),
        ("str_arg", b"pub fn selected(s: &str) -> u32 { panic!(\"s={s}\") }\n"),
        ("pointer_fmt", b"pub fn selected(p: *const u8) -> u32 { panic!(\"p={p:p}\") }\n"),
        (
            "raw_ptr_borrow",
            b"pub unsafe fn selected(p: *const u32) -> u32 { unsafe { panic!(\"{}\", *p) } }\n",
        ),
        ("assert_eq", b"pub fn selected(a: u32, b: u32) { assert_eq!(a, b, \"a\"); }\n"),
        (
            "region_with_assignment",
            b"pub fn selected(c: bool, d: bool) -> u32 {\n\
                  if c {\n\
                      if d {\n\
                          let _y = 5u32;\n\
                      }\n\
                      panic!(\"boom\")\n\
                  }\n\
                  1\n\
              }\n",
        ),
    ] {
        let fix = Capture::new(source);
        let out = fix.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
        let lean = fix.lean_source();
        assert!(
            lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
            "{label}: formatted panic must stay TerminatorKind.unsupported:\n{lean}"
        );
    }

    // `std::panic::panic_any` and `std::rt::begin_panic` (Rust 2015
    // `panic!(x)`) are `#[track_caller]` items outside `core`, so capture
    // refuses their caller-location constants outright.
    for (label, source, extra_args, needle) in [
        (
            "panic_any",
            &b"pub fn selected() -> u32 { std::panic::panic_any(7u32) }\n"[..],
            &[] as &[&str],
            "panic_any",
        ),
        (
            "begin_panic_2015",
            b"pub fn selected(x: u32) -> u32 { panic!(x) }\n",
            &["--edition=2015"][..],
            "begin_panic",
        ),
    ] {
        let fix = Capture::new(source);
        let out = fix
            .selected_command()
            .arg("--panic=abort")
            .args(extra_args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        assert!(status(&out).to_string().contains(needle), "{label}: {out:?}");
    }

    let unwind = Capture::new(b"pub fn selected() -> u32 { panic!(\"boom\") }\n");
    let out = unwind.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = unwind.lean_source();
    assert!(
        lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
        "-Cpanic=unwind must keep literal panics unsupported:\n{lean}"
    );

    let local_handler = Capture::new(
        b"#![no_std]\n\
          #![no_main]\n\
          #[panic_handler]\n\
          fn on_panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\n\
          pub fn selected() -> u32 { panic!(\"boom\") }\n",
    );
    let out = local_handler
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=selected"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = local_handler.lean_source();
    assert!(
        lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
        "a crate-local #[panic_handler] must keep literal panics unsupported:\n{lean}"
    );
}

#[test]
fn captures_be_ne_bytes_zeroed_size_of_val_str_as_bytes_ptr_cast_and_mut_opt_enum() {
    let src = br#"
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Order {
    Less = 0,
    Equal = 1,
    Greater = 2,
}

#[derive(Clone, Copy)]
pub struct Pair {
    pub a: u8,
    pub b: u32,
}

#[derive(Clone, Copy)]
pub struct UnitTag;

#[derive(Clone, Copy)]
pub enum ZstAdt {
    A(()),
}

pub fn int_bytes_roundtrip(x: u32, b: [u8; 4]) -> (u32, [u8; 4], [u8; 4], u32) {
    (
        u32::from_be_bytes(x.to_be_bytes()),
        x.to_be_bytes(),
        x.to_ne_bytes(),
        u32::from_ne_bytes(b),
    )
}

pub unsafe fn mem_zeroed_ops() -> (u32, Pair, *const u8) {
    unsafe {
        (
            core::mem::zeroed::<u32>(),
            core::mem::zeroed::<Pair>(),
            core::mem::zeroed::<*const u8>(),
        )
    }
}

pub fn size_of_val_and_str(s: &str, xs: &[u16], p: &Pair) -> (usize, usize, usize, usize) {
    (
        core::mem::size_of_val(s),
        core::mem::size_of_val(xs),
        core::mem::size_of_val(p),
        s.as_bytes().len(),
    )
}

pub fn ptr_cast_ops(p: *const [u16], q: *mut u32) -> (*const u8, *mut u8) {
    (p.cast::<u8>(), q.cast::<u8>())
}

pub fn mut_opt_enum_and_zst_copy(
    p: *mut Option<Order>,
    t: UnitTag,
    z: ZstAdt,
) -> (*mut Option<Order>, UnitTag, ZstAdt) {
    (p.cast::<Option<Order>>(), t, z)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=int_bytes_roundtrip",
            "--select=mem_zeroed_ops",
            "--select=size_of_val_and_str",
            "--select=ptr_cast_ops",
            "--select=mut_opt_enum_and_zst_copy",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.intToBeBytes",
        "CoreCallOp.intFromBeBytes",
        "CoreCallOp.intToNeBytes",
        "CoreCallOp.intFromNeBytes",
        "CoreCallOp.memZeroed",
        "CoreCallOp.memSizeOfVal",
        "CoreCallOp.strAsBytes",
        "CoreCallOp.ptrCast",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn refuses_unsupported_mem_zeroed_types() {
    for (name, source, expected_reason) in [
        (
            "zeroed-ref-tuple",
            "pub unsafe fn selected() -> (&'static u8, u16) { unsafe { core::mem::zeroed::<(&'static u8, u16)>() } }\n",
            "lacks v2 layout",
        ),
        (
            "zeroed-vec",
            "pub unsafe fn selected() -> Vec<u8> { unsafe { core::mem::zeroed::<Vec<u8>>() } }\n",
            "unsupported core::mem::zeroed type",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected_reason),
            "{name}: {failure}"
        );
    }
}

/// Profile v2 captures `core::num::NonZero<Int>` (type, scalar constant,
/// struct field, niche `Option<NonZero<Int>>`, `new`/`get`/`new_unchecked`, and
/// `Option::<NonZero<Int>>::unwrap`) plus `u*::is_power_of_two`, while failing
/// closed on non-integer `NonZero<char>`.
#[test]
fn profile_v2_captures_nonzero_and_is_power_of_two() {
    let source = b"
use core::num::{NonZero, NonZeroI32, NonZeroUsize};

pub const ALIGN_ONE: NonZeroUsize = NonZeroUsize::MIN;

pub struct LayoutPair {
    pub align: NonZeroUsize,
    pub maybe: Option<NonZeroI32>,
}

pub fn selected(x: usize, y: i32, p: LayoutPair) -> (usize, bool, i32) {
    let a = match NonZeroUsize::new(x) {
        Some(v) => v,
        None => ALIGN_ONE,
    };
    let b = unsafe { NonZero::new_unchecked(x | 1) };
    let c = NonZeroI32::new(y);
    let d = if c.is_some() { c.unwrap().get() } else { 0 };
    (a.get() + b.get() + p.align.get(), x.is_power_of_two(), d)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    assert!(
        lean.contains("Trusted.MirAst.MirTy.nonZero Trusted.MirAst.IntWidth.isize false"),
        "{lean}"
    );
    assert!(
        lean.contains("Trusted.MirAst.MirTy.nonZero Trusted.MirAst.IntWidth.i32 true"),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.MirTy.adtEnum "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroNew "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroNewUnchecked "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.nonZeroGet "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.numIsPowerOfTwo "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.optionUnwrap "), "{lean}");

    let bad_fixture = Capture::new(
        b"pub fn selected(c: core::num::NonZero<char>) -> char { c.get() }\n",
    );
    let bad_out = bad_fixture.selected_command().output().unwrap();
    assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
    let failure = status(&bad_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("unsupported NonZero element type"),
        "{failure}"
    );
    bad_fixture.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_captures_raw_ptr_and_slice_ptr_core_calls() {
    let raw_ptr_src = br#"#![no_std]
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub tag: u8,
    pub val: u32,
}

pub unsafe fn ptr_guards_and_unaligned(
    p: *const Pair,
    out: *mut Pair,
    raw_u8: *const u8,
    dst_u8: *mut u8,
    count: usize,
) -> bool {
    if p.is_null() || out.is_null() || !p.is_aligned() {
        return false;
    }
    let loaded = unsafe { core::ptr::read_unaligned(p) };
    unsafe { core::ptr::write_unaligned(out, loaded) };
    unsafe { core::ptr::copy_nonoverlapping(raw_u8, dst_u8, count) };
    true
}

pub unsafe fn copy_to_from_variants(src: *mut u32, dst: *mut u32, ro: *const u32, n: usize) {
    unsafe { src.copy_to_nonoverlapping(dst, n) };
    unsafe { dst.copy_from_nonoverlapping(ro, n) };
}
"#;
    let fixture = Capture::new(raw_ptr_src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let body_ops: Vec<String> = json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|b| b["blocks"].as_array().unwrap().iter())
        .filter_map(|bb| bb["terminator"]["op"]["kind"].as_str().map(str::to_owned))
        .collect();
    for expected in [
        "ptr_is_null",
        "ptr_is_aligned",
        "ptr_read_unaligned",
        "ptr_write_unaligned",
        "ptr_copy_nonoverlapping",
        "ptr_copy_from_nonoverlapping",
    ] {
        assert!(
            body_ops.iter().any(|k| k == expected),
            "missing {expected} in {body_ops:?}"
        );
    }

    // Check Lean emission for the pure raw-pointer core calls (combining ref
    // and raw-pointer locals in one body remains refused until an aliasing
    // model lands; slice-pointer core calls are validated directly in unit
    // tests and Lean canaries).
    let lean_src = fixture.lean_source();
    for needle in [
        "CoreCallOp.ptrIsNull",
        "CoreCallOp.ptrIsAligned",
        "CoreCallOp.ptrReadUnaligned",
        "CoreCallOp.ptrWriteUnaligned",
        "CoreCallOp.ptrCopyNonoverlapping",
        "CoreCallOp.ptrCopyFromNonoverlapping",
    ] {
        assert!(lean_src.contains(needle), "missing {needle} in Captured.lean");
    }

    // `<[T]>::{as_ptr, as_mut_ptr}` and
    // `core::slice::{from_raw_parts, from_raw_parts_mut}` remain refused
    // fail-closed end-to-end (including when constant slice/pointer operands
    // avoid mixing reference and raw-pointer locals) until a pointer aliasing
    // model lands.
    for (name, src, scope_arg, expected_needles) in [
        (
            "slice-as-ptr",
            &b"#![no_std]\npub fn f(s: &[u8]) -> *const u8 { s.as_ptr() }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-as-mut-ptr",
            &b"#![no_std]\npub fn f(s: &mut [u8]) -> *mut u8 { s.as_mut_ptr() }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-from-raw-parts",
            &b"#![no_std]\npub unsafe fn f<'a>(p: *const u8, n: usize) -> &'a [u8] { unsafe { core::slice::from_raw_parts(p, n) } }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-from-raw-parts-mut",
            &b"#![no_std]\npub unsafe fn f<'a>(p: *mut u8, n: usize) -> &'a mut [u8] { unsafe { core::slice::from_raw_parts_mut(p, n) } }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "const-slice-as-ptr",
            &b"#![no_std]\nconst S: &[u8] = &[1, 2];\npub fn f() -> *const u8 { S.as_ptr() }\n"[..],
            "--select=f",
            &[
                "body mixes reference and raw-pointer locals",
                "unsupported core/alloc call",
            ][..],
        ),
        (
            "const-ptr-from-raw-parts",
            &b"#![no_std]\nconst P: *const u8 = &1u8 as *const u8;\npub unsafe fn f<'a>() -> &'a [u8] { unsafe { core::slice::from_raw_parts(P, 1) } }\n"[..],
            "--select=f",
            &[
                "unsupported core/alloc call",
                "body mixes reference and raw-pointer locals",
            ][..],
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg(scope_arg).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            expected_needles.iter().any(|needle| reason.contains(needle)),
            "{name}: expected refusal reason containing one of {expected_needles:?}, got {fail}"
        );
    }
}

#[test]
fn profile_v2_admits_outgoing_extern_c_stubs_and_rejects_variadic_or_unwinding() {
    let ok_src = br#"#![no_std]
unsafe extern "C" {
    pub fn c_add_one(x: u32) -> u32;
}

unsafe extern "system" {
    pub fn sys_tag(x: u8) -> u8;
}

pub unsafe fn caller(x: u32, y: u8) -> u32 {
    let a = unsafe { c_add_one(x) };
    let b = unsafe { sys_tag(y) };
    a.wrapping_add(b as u32)
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture
        .command()
        .arg("--scope=crate")
        .arg("--assume-stub=c_add_one")
        .arg("--assume-stub=sys_tag")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().unwrap();
    let c_stub = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap().contains("c_add_one"))
        .unwrap();
    assert_eq!(c_stub["is_external"], true, "{c_stub}");
    assert_eq!(c_stub["abi"], serde_json::json!({"kind": "c", "unwind": false}), "{c_stub}");
    let lean_src = fixture.lean_source();
    assert!(lean_src.contains("Trusted.MirAst.AbiKind.c false"), "{lean_src}");

    // Negative: C-variadic and C-unwind extern fns stay refused even with
    // `--assume-stub`.
    for (name, src, flag, needle) in [
        (
            "variadic-extern-c",
            &b"#![no_std]\nunsafe extern \"C\" { pub fn v(x: u32, ...); }\npub fn p() {}\n"[..],
            "--assume-stub=v",
            "C-variadic",
        ),
        (
            "c-unwind-stub",
            &b"#![no_std]\nunsafe extern \"C-unwind\" { pub fn u(x: u32) -> u32; }\npub fn p() {}\n"[..],
            "--assume-stub=u",
            "only non-variadic Rust and non-unwinding",
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg("--scope=crate").arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(needle),
            "{name}: expected unsupported[0].reason containing {needle:?}, got {fail}"
        );
    }
}

#[test]
fn profile_v2_admits_non_recursive_freeze_structs_with_ref_and_raw_ptr_fields() {
    let ok_src = br#"#![no_std]
#[repr(C)]
pub struct FieldWrapper<'a> {
    pub slice: &'a [i64],
    pub label: &'a str,
    pub flags: u32,
}

pub struct OuterWrapper<'a> {
    pub inner: FieldWrapper<'a>,
    pub tag: &'a u8,
}

pub fn sum_wrapper<'a>(w: FieldWrapper<'a>) -> i64 {
    if w.slice.is_empty() { w.flags as i64 } else { w.slice[0] }
}

pub fn pack_two<'a>(a: FieldWrapper<'a>, b: FieldWrapper<'a>) -> [FieldWrapper<'a>; 2] {
    [a, b]
}

pub fn pair_wrapper<'a>(w: FieldWrapper<'a>, tag: u8) -> (FieldWrapper<'a>, u8) {
    (w, tag)
}

pub fn read_outer<'a>(o: OuterWrapper<'a>) -> u8 {
    *o.tag
}

pub struct RawPtrView {
    pub ro: *const u8,
    pub rw: *mut u16,
    pub len: usize,
}

pub fn raw_view_non_null(v: RawPtrView) -> bool {
    !v.ro.is_null() && v.rw.is_aligned()
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().unwrap();
    assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().contains("sum_wrapper")));
    assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().contains("raw_view_non_null")));

    // Negative cases that MUST remain refused fail-closed with specific
    // refusal diagnostics pinning the intended predicate:
    for (name, src, expected_reason) in [
        (
            "ref-to-ref-struct",
            &b"#![no_std]\npub struct W<'a>(pub &'a u8);\npub fn f<'a>(r: &'a W<'a>) -> u8 { *r.0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "ref-field-mixed-with-vec",
            &b"extern crate alloc;\nuse alloc::vec::Vec;\npub struct Bad<'a> { pub r: &'a u8, pub v: Vec<u8> }\npub fn f<'a>(b: Bad<'a>) -> u8 { *b.r }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "slice-of-ref-struct",
            &b"#![no_std]\npub struct W<'a>(pub &'a u8);\npub fn f<'a>(s: &'a [W<'a>]) -> usize { s.len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "mixed-ref-and-raw-ptr-struct",
            &b"#![no_std]\npub struct Mixed<'a> { pub r: &'a u8, pub p: *const u8 }\npub fn f<'a>(m: Mixed<'a>) -> bool { m.p.is_null() }\n"[..],
            "body mixes reference and raw-pointer locals",
        ),
        (
            "nested-raw-ptr-struct",
            &b"#![no_std]\npub struct P(pub *const *const u8);\npub fn f(p: P) -> bool { p.0.is_null() }\n"[..],
            "struct field 0",
        ),
        (
            "ref-struct-and-raw-ptr-struct-mixed-body",
            &b"#![no_std]\npub struct R<'a>(pub &'a u8);\npub struct P(pub *const u8);\npub fn f<'a>(r: R<'a>, p: P) -> bool { *r.0 == 0 && p.0.is_null() }\n"[..],
            "body mixes reference and raw-pointer locals",
        ),
        (
            "recursive-raw-ptr-struct",
            &b"extern crate alloc;\nuse alloc::boxed::Box;\npub struct RecPtr { pub p: *const u8, pub next: Option<Box<RecPtr>> }\npub fn f(n: RecPtr) -> bool { n.p.is_null() }\n"[..],
            "recursive struct types cannot carry borrowed references or raw pointers",
        ),
        (
            "address-of-ptr-struct-field-read-unaligned-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_as_zero() -> usize {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let head_ptr: *const usize = &raw const v.head;\n    unsafe { core::ptr::read_unaligned(head_ptr.add(1)) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
        (
            "address-of-ptr-struct-field-deref-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_via_deref() -> usize {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let head_ptr: *const usize = &raw const v.head;\n    unsafe { *head_ptr.add(1) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
        (
            "address-of-ptr-struct-field-byte-by-byte-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_byte_by_byte() -> u8 {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let byte_ptr: *const u8 = (&raw const v.head) as *const u8;\n    unsafe { *byte_ptr.add(8) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(expected_reason),
            "{name}: expected unsupported[0].reason containing {expected_reason:?}, got {fail}"
        );
    }
}

/// Crate-local non-generic `Drop`-free zero-variant enums lower to
/// `MirTy.never` (`size = 0, align = 1`, uninhabited) in both Profile v1 and
/// Profile v2, admitting derived marker trait method bodies (`Copy`, `Clone`,
/// `Eq`, `PartialEq::eq`, `Ord::cmp`, `PartialOrd::partial_cmp`),
/// `Option<Empty>`, `Result<T, Empty>`, `Result<Empty, E>`,
/// `Result<&u32, Empty>`, local single-inhabited-variant enums,
/// empty/non-empty arrays/slices/handles, raw pointers, `size_of`, and
/// uninitialized unused locals, while failing closed on default
/// `PartialEq::ne`, `PartialOrd::{lt, le, gt, ge}`,
/// `<&Empty as PartialEq>::{eq, ne}`, and `Option<Empty>::{is_some, is_none}`
/// calls, `Drop` zero-variant enums, uninhabited structs, uninhabited payload
/// enums, and `Variants::Multiple` enums carrying an uninhabited variant.
#[test]
fn zero_variant_enums_capture_as_never_and_fail_closed_on_drop_and_uninhabited_aggregates() {
    let src = br#"
        extern crate alloc;
        use alloc::boxed::Box;
        use alloc::vec::Vec;

        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub enum Marker {}

        pub enum LocalRes {
            Ok(u32),
            Err(Marker),
        }

        pub fn take_val(x: Marker) -> u64 {
            match x {}
        }

        pub fn take_ref(x: &Marker) -> u64 {
            match *x {}
        }

        pub fn take_mut_ref(x: &mut Marker) -> u64 {
            match *x {}
        }

        pub fn ptr_ops(p: *const Marker) -> (bool, bool, usize) {
            (p.is_null(), p.is_aligned(), core::mem::size_of::<Marker>())
        }

        pub unsafe fn ptr_deref(p: *const Marker) {
            let _ = unsafe { *p };
        }

        pub fn unused_local() -> u8 {
            let _x: Marker;
            42
        }

        pub fn opt_marker(o: Option<Marker>) -> bool {
            match o {
                None => true,
                Some(m) => match m {},
            }
        }

        pub fn res_ok(r: Result<u32, Marker>) -> u32 {
            match r {
                Ok(v) => v,
                Err(m) => match m {},
            }
        }

        pub fn res_err(r: Result<Marker, u16>) -> u16 {
            match r {
                Ok(m) => match m {},
                Err(e) => e,
            }
        }

        pub fn res_ref_ok<'a>(r: Result<&'a u32, Marker>) -> u32 {
            match r {
                Ok(v) => *v,
                Err(m) => match m {},
            }
        }

        pub fn local_res_ok(r: LocalRes) -> u32 {
            match r {
                LocalRes::Ok(v) => v,
                LocalRes::Err(m) => match m {},
            }
        }

        pub fn empty_arr_and_vec(a: [Marker; 0], s: &[Marker], v: Vec<Marker>, b: Box<[Marker]>) -> usize {
            a.len() + s.len() + v.len() + b.len()
        }

        pub fn opt_ref_and_ptr(r: Option<&Marker>) -> bool {
            match r {
                None => true,
                Some(_) => false,
            }
        }

        pub fn opt_raw_ptr(p: Option<*const Marker>) -> bool {
            match p {
                None => true,
                Some(_) => false,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let find_body = |suffix: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(suffix))
            .unwrap_or_else(|| panic!("missing body ending in {suffix}: {manifest}"))
    };

    // Derived trait impls on `Marker` (`Clone`, `PartialEq`, `Ord`,
    // `PartialOrd`) capture cleanly with `&Never` / `Never` locals.
    let clone_body = find_body("::clone");
    assert_eq!(clone_body["local_tys"][0]["kind"], "never", "{clone_body}");
    assert_eq!(clone_body["local_tys"][1]["kind"], "ref", "{clone_body}");
    assert_eq!(clone_body["local_tys"][1]["pointee"]["kind"], "never", "{clone_body}");
    let eq_body = find_body("::eq");
    assert_eq!(eq_body["local_tys"][1]["pointee"]["kind"], "never", "{eq_body}");
    let cmp_body = find_body("::cmp");
    assert_eq!(cmp_body["local_tys"][0]["kind"], "ordering", "{cmp_body}");
    let pcmp_body = find_body("::partial_cmp");
    assert_eq!(pcmp_body["local_tys"][0]["kind"], "adt_enum", "{pcmp_body}");

    // `Option<Marker>`, `Result<u32, Marker>`, `Result<Marker, u16>`,
    // `Result<&u32, Marker>`, and `LocalRes` all capture as `Variants::Single`
    // payload enums whose uninhabited variant holds `never`.
    for (name, inhabited_idx) in [
        ("opt_marker", 0usize),
        ("res_ok", 0),
        ("res_err", 1),
        ("res_ref_ok", 0),
        ("local_res_ok", 0),
    ] {
        let body = find_body(name);
        let ty = &body["local_tys"][1];
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], "single", "{name}: {ty}");
        assert_eq!(ty["layout"]["tag_valid_start"], inhabited_idx.to_string(), "{name}: {ty}");
        let uninit_var = &ty["variants"][1 - inhabited_idx];
        assert_eq!(uninit_var["fields"][0]["kind"], "never", "{name}: {ty}");
    }

    // Fail-closed negative cases: default PartialEq::ne, PartialOrd::<, and
    // <&Empty as PartialEq>::{eq, ne} calls on zero-variant enums, Drop
    // zero-variant enum, uninhabited struct, uninhabited payload enum, and
    // `Variants::Multiple` with an uninhabited variant.
    for (name, bad_src, needle) in [
        (
            "empty-enum-default-ne",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: Empty, b: Empty) -> bool { a != b }\n"[..],
            "PartialEq::ne between Empty and Empty is unsupported",
        ),
        (
            "empty-enum-ref-eq",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: &Empty, b: &Empty) -> bool { a == b }\n"[..],
            "PartialEq::eq on &Empty against &Empty is unsupported",
        ),
        (
            "empty-enum-ref-ne",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: &Empty, b: &Empty) -> bool { a != b }\n"[..],
            "PartialEq::ne on &Empty against &Empty is unsupported",
        ),
        (
            "empty-enum-default-partial-ord-lt",
            &b"#[derive(PartialEq, PartialOrd)]\npub enum Empty {}\npub fn selected(a: Empty, b: Empty) -> bool { a < b }\n"[..],
            "PartialOrd between Empty and Empty is unsupported",
        ),
        (
            "empty-enum-option-is-some",
            &b"pub enum Empty {}\npub fn selected(o: &Option<Empty>) -> bool { o.is_some() }\n"[..],
            "invalid CoreCall OptionIsSome",
        ),
        (
            "empty-enum-option-is-none",
            &b"pub enum Empty {}\npub fn selected(o: &Option<Empty>) -> bool { o.is_none() }\n"[..],
            "invalid CoreCall OptionIsNone",
        ),
        (
            "drop-empty-enum",
            &b"pub enum DropEmpty {}\nimpl Drop for DropEmpty { fn drop(&mut self) {} }\npub fn selected(x: DropEmpty) -> u64 { match x {} }\n"[..],
            "enums with a Drop impl are unsupported",
        ),
        (
            "uninhabited-struct-with-empty",
            &b"pub enum Empty {}\npub struct Wrap(pub u32, pub Empty);\npub fn selected(w: Wrap) -> u32 { w.0 }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "uninhabited-result-empty-empty",
            &b"pub enum Empty {}\npub fn selected(r: Result<Empty, Empty>) -> u32 { match r { Ok(e) | Err(e) => match e {} } }\n"[..],
            "uninhabited enums are unsupported",
        ),
        (
            "uninhabited-single-variant-payload-enum",
            &b"pub enum Empty {}\npub enum OnlyEmpty { A(Empty) }\npub fn selected(e: OnlyEmpty) -> u32 { match e { OnlyEmpty::A(x) => match x {} } }\n"[..],
            "uninhabited enums are unsupported",
        ),
        (
            "multiple-variants-with-uninhabited-variant",
            &b"pub enum Empty {}\npub enum Three { A(u8), B(Empty), C(u16) }\npub fn selected(t: Three) -> u16 { match t { Three::A(x) => x as u16, Three::B(e) => match e {}, Three::C(y) => y } }\n"[..],
            "uninhabited enum variants are unsupported",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(needle),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn panic_abort_elides_dead_cleanup_blocks_for_rust_abi_and_fails_closed_otherwise() {
    // An unreachable diverging `extern "C-unwind"` call while holding a
    // `Vec<u8>` causes `rustc` to retain a real `is_cleanup` block and
    // `UnwindAction::Cleanup` edge in `Runtime(PostCleanup)` MIR even under
    // `-Cpanic=abort` (`fn_can_unwind` stays true for foreign `C-unwind`).
    // Under `-Cpanic=abort` + Rust ABI, capture lowers the diverging foreign
    // call to `TerminatorKind.unsupported`, erases the dead cleanup block to
    // an empty `TerminatorKind.unsupported` block preserving block indices,
    // and rewrites `UnwindAction::Cleanup(_)` to `UnwindAction.unreachable`.
    let cleanup_src = b"\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
        pub fn selected(flag: bool, x: u32) -> u32 {\n\
            let _v = alloc::vec::Vec::<u8>::new();\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            x\n\
        }\n";

    // Positive: Rust ABI + `--panic=abort` succeeds and erases cleanup blocks.
    let ok_cap = Capture::new(cleanup_src);
    let ok_out = ok_cap.selected_command().arg("--panic=abort").output().unwrap();
    assert!(
        ok_out.status.success(),
        "-Cpanic=abort Rust-ABI dead cleanup elision should succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let lean = std::fs::read_to_string(ok_cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.unsupported"), "{lean}");
    assert!(!lean.contains("UnwindAction.cleanup"), "{lean}");
    let cap_json: serde_json::Value = serde_json::from_slice(
        &std::fs::read(ok_cap.output.join("capture.json")).unwrap(),
    )
    .unwrap();
    let blocks = cap_json["program"]["bodies"][0]["blocks"]
        .as_array()
        .expect("captured blocks");
    let unsupported_blocks = blocks
        .iter()
        .filter(|b| b["terminator"]["kind"] == "unsupported")
        .count();
    assert!(
        unsupported_blocks >= 2,
        "expected both the diverging foreign call and the erased cleanup block to lower to unsupported: {blocks:?}"
    );

    // Negative 1: Exact same Rust-ABI body under default `--panic=unwind`
    // stays refused fail-closed on the cleanup block.
    let unwind_cap = Capture::new(cleanup_src);
    let unwind_out = unwind_cap.selected_command().output().unwrap();
    assert_eq!(unwind_out.status.code(), Some(1), "{unwind_out:?}");
    let unwind_fail = status(&unwind_out);
    assert_eq!(unwind_fail["status"], "unsupported", "{unwind_fail}");
    assert!(
        unwind_fail.to_string().contains("cleanup block"),
        "expected cleanup block refusal under -Cpanic=unwind: {unwind_fail}"
    );
    unwind_cap.assert_no_capture_artifacts();

    // Negative 2: Non-Rust ABI (`extern "C"`) with `--allow-foreign-exports`
    // stays refused fail-closed on cleanup blocks even under `--panic=abort`.
    let c_abi_src = b"\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
        pub extern \"C\" fn selected(flag: bool, x: u32) -> u32 {\n\
            let _v = alloc::vec::Vec::<u8>::new();\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            x\n\
        }\n";
    let c_cap = Capture::new(c_abi_src);
    let c_out = c_cap
        .selected_command()
        .args(["--panic=abort", "--allow-foreign-exports"])
        .output()
        .unwrap();
    assert_eq!(c_out.status.code(), Some(1), "{c_out:?}");
    let c_fail = status(&c_out);
    assert_eq!(c_fail["status"], "unsupported", "{c_fail}");
    assert!(
        c_fail.to_string().contains("cleanup block"),
        "expected cleanup block refusal for extern \"C\" even under -Cpanic=abort: {c_fail}"
    );
    c_cap.assert_no_capture_artifacts();

    // Negative 3: Unrelated dead unsupported locals (`fn()`) and live custom
    // `Drop` impls stay refused under `--panic=abort` even with cleanup blocks.
    for (name, bad_src, needle) in [
        (
            "dead-fn-ptr-alongside-cleanup",
            &b"extern crate alloc;\n\
               unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
               pub fn selected(flag: bool, x: u32) -> u32 {\n\
                   let _dead: fn();\n\
                   let _v = alloc::vec::Vec::<u8>::new();\n\
                   if flag { unsafe { foreign_may_unwind() } }\n\
                   x\n\
               }\n"[..],
            "unsupported type",
        ),
        (
            "custom-drop-impl-under-abort",
            &b"pub struct Guard(pub u32);\n\
               impl Drop for Guard { fn drop(&mut self) {} }\n\
               unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
               pub fn selected(flag: bool, x: u32) -> u32 {\n\
                   let _g = Guard(x);\n\
                   if flag { unsafe { foreign_may_unwind() } }\n\
                   x\n\
               }\n"[..],
            "structs with a Drop impl are unsupported",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(needle),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }

    // Negative 4: Returning `ForeignMod` calls with an unwinding ABI (such as
    // `extern "C-unwind"`) can still unwind under `-Cpanic=abort`
    // (`fn_can_unwind` returns `true`), so `rustc` retains a live
    // `UnwindAction::Cleanup` edge when the caller holds droppable state.
    // Capture must refuse that live cleanup edge fail-closed immediately in
    // `extract/calls.rs` even when the foreign item carries
    // `#[anneal::assume_stub]` and `--panic=abort` is active.
    let foreign_unwind_src = b"\
        #![feature(register_tool)]\n\
        #![register_tool(anneal)]\n\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" {\n\
            #[anneal::assume_stub(reason = \"external unwinding C helper\")]\n\
            fn foreign_c_unwind_stub(x: u32) -> u32;\n\
        }\n\
        pub fn selected(b: alloc::boxed::Box<u32>) -> u32 {\n\
            unsafe { foreign_c_unwind_stub(*b) }\n\
        }\n";
    let foreign_unwind_cap = Capture::new(foreign_unwind_src);
    let foreign_unwind_out = foreign_unwind_cap
        .selected_command()
        .args(["--panic=abort", "--allow-unstable-feature=register_tool"])
        .output()
        .unwrap();
    assert_eq!(foreign_unwind_out.status.code(), Some(1), "{foreign_unwind_out:?}");
    let foreign_unwind_fail = status(&foreign_unwind_out);
    assert_eq!(foreign_unwind_fail["status"], "unsupported", "{foreign_unwind_fail}");
    assert!(
        foreign_unwind_fail
            .to_string()
            .contains("cleanup unwinds on call are unsupported"),
        "expected foreign unwinding cleanup refusal before stub ABI check: {foreign_unwind_fail}"
    );
    foreign_unwind_cap.assert_no_capture_artifacts();

    // Positive 2: Admitted `ForeignMod` `extern "C"` and `extern "Rust"` stubs
    // emit `UnwindAction::Unreachable` (not `Cleanup`) under `-Cpanic=abort`,
    // so calling them while holding droppable state alongside a dead cleanup
    // block stays admitted under `--panic=abort`.
    let foreign_admitted_src = b"\
        #![feature(register_tool)]\n\
        #![register_tool(anneal)]\n\
        extern crate alloc;\n\
        unsafe extern \"C\" {\n\
            #[anneal::assume_stub(reason = \"external non-unwinding C helper\")]\n\
            fn foreign_c_stub(x: u32) -> u32;\n\
        }\n\
        unsafe extern \"Rust\" {\n\
            #[anneal::assume_stub(reason = \"external Rust helper\")]\n\
            fn foreign_rust_stub(x: u32) -> u32;\n\
        }\n\
        unsafe extern \"C-unwind\" {\n\
            fn foreign_may_unwind() -> !;\n\
        }\n\
        pub fn selected(flag: bool, b: alloc::boxed::Box<u32>) -> u32 {\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            let mid = unsafe { foreign_c_stub(*b) };\n\
            unsafe { foreign_rust_stub(mid) }\n\
        }\n";
    let foreign_admitted_cap = Capture::new(foreign_admitted_src);
    let foreign_admitted_out = foreign_admitted_cap
        .selected_command()
        .args(["--panic=abort", "--allow-unstable-feature=register_tool"])
        .output()
        .unwrap();
    assert!(
        foreign_admitted_out.status.success(),
        "admitted extern \"C\" and extern \"Rust\" foreign stubs with dead cleanup block should succeed:\n{}\n{}",
        stdout(&foreign_admitted_out),
        stderr(&foreign_admitted_out)
    );
}

#[test]
fn no_drop_glue_drop_elides_to_goto_and_refuses_drop_manually_drop_and_wrappers() {
    // Positive cases: monomorphized `!needs_drop::<T>()` drops across scalars,
    // structs, arrays, zero-length drop-element arrays, tuples, references,
    // `&mut T` / `&mut [T]` / `*mut T` overwrites all elide to `Goto` with
    // zero `TerminatorKind.drop` terminators in the captured Lean AST.
    let src = b"\
        extern crate alloc;\n\
        pub struct Pair { pub a: u8, pub b: u32 }\n\
        pub fn drop_val<T>(_x: T) {}\n\
        pub fn keep_first<T, U>(pair: (T, U)) -> T { pair.0 }\n\
        pub fn overwrite_ref<T>(r: &mut T, v: T) { *r = v; }\n\
        pub fn overwrite_slice<T>(s: &mut [T], i: usize, v: T) { s[i] = v; }\n\
        pub unsafe fn overwrite_ptr<T>(p: *mut T, v: T) { unsafe { *p = v; } }\n";

    for (label, inst) in [
        ("scalar-u8", r#"{"path":"drop_val","args":["u8"]}"#),
        ("struct-pair", r#"{"path":"drop_val","args":["Pair"]}"#),
        ("array-u8-4", r#"{"path":"drop_val","args":["[u8; 4]"]}"#),
        (
            "zero-len-vec-array",
            r#"{"path":"drop_val","args":["[alloc::vec::Vec<u8, alloc::alloc::Global>; 0]"]}"#,
        ),
        ("tuple-partial-move", r#"{"path":"keep_first","args":["u8","u16"]}"#),
        ("ref-overwrite", r#"{"path":"overwrite_ref","args":["Pair"]}"#),
        ("slice-overwrite", r#"{"path":"overwrite_slice","args":["u8"]}"#),
        ("raw-ptr-overwrite", r#"{"path":"overwrite_ptr","args":["u8"]}"#),
    ] {
        let cap = Capture::new(src);
        let out = cap
            .command()
            .arg("--panic=abort")
            .arg("--instantiate")
            .arg(inst)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{label} (`{inst}`) should capture cleanly:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
        assert!(
            lean.contains("Trusted.MirAst.TerminatorKind.goto"),
            "{label}: expected elided Goto terminator:\n{lean}"
        );
        assert!(
            !lean.contains("Trusted.MirAst.TerminatorKind.drop"),
            "{label}: expected zero Drop terminators:\n{lean}"
        );
    }

    // Negative cases: custom `Drop`, `ManuallyDrop`, `PhantomData`, `Wrapping`,
    // `Saturating`, and `async fn` / coroutines stay strictly refused.
    for (name, bad_src, inst_opt, expected_needle) in [
        (
            "custom-drop-generic",
            &b"pub struct Guard(pub u8);\n\
               impl Drop for Guard { fn drop(&mut self) {} }\n\
               pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["Guard"]}"#),
            "structs with a Drop impl are unsupported",
        ),
        (
            "manually-drop-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::mem::ManuallyDrop<u8>"]}"#),
            "ManuallyDrop",
        ),
        (
            "manually-drop-vec",
            &b"extern crate alloc;\n\
               pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(
                r#"{"path":"drop_val","args":["core::mem::ManuallyDrop<alloc::vec::Vec<u8, alloc::alloc::Global>>"]}"#,
            ),
            "ManuallyDrop",
        ),
        (
            "phantom-data-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::marker::PhantomData<u8>"]}"#),
            "PhantomData",
        ),
        (
            "wrapping-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::num::Wrapping<u8>"]}"#),
            "Wrapping",
        ),
        (
            "saturating-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::num::Saturating<u8>"]}"#),
            "Saturating",
        ),
        (
            "async-fn-coroutine",
            &b"pub async fn selected(x: u8) -> u8 { x }\n"[..],
            None,
            "unsupported type",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let mut cmd = if let Some(inst) = inst_opt {
            let mut c = bad.command();
            c.arg("--instantiate").arg(inst);
            c
        } else {
            bad.selected_command()
        };
        let out = cmd.arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(expected_needle),
            "{name}: expected {expected_needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// Intra-body two-level shared references to slice/`str` references (`&&[T]`,
/// `&&str`, `& &mut [T]`) and owned-data primitive tuples lowered to
/// layout-verified synthetic structs capture cleanly and fail closed on
/// disallowed shapes.
#[test]
fn profile_v2_admits_nested_wide_refs_and_owned_primitive_tuples_and_fails_closed() {
    let ok_src = br#"
        extern crate alloc;
        use alloc::boxed::Box;
        use alloc::vec::Vec;
        use core::mem;

        #[derive(Clone, Copy)]
        pub enum MetaErr { Size, Align }

        pub struct PairWrap {
            pub coords: (u32, u8),
            pub opt_pair: Option<(usize, usize)>,
        }

        pub fn nested_slice_local(s: &[u8]) -> usize {
            let r: &&[u8] = &s;
            let copied: &[u8] = *r;
            if copied.is_empty() { 0 } else { copied[0] as usize + copied.len() }
        }

        pub fn nested_str_local(s: &str) -> usize {
            let r: &&str = &s;
            let copied: &str = *r;
            copied.as_bytes().len()
        }

        pub fn nested_mut_slice_match_guard(s: &mut [u8]) -> u8 {
            match s {
                b if !b.is_empty() && b[0] > 10 => {
                    b[0] = b[0] - 1;
                    b[0]
                }
                _ => 0,
            }
        }

        pub fn prim_tuple_ref_and_mut(p: &mut (usize, usize), other: &(u32, u8)) -> usize {
            p.0 = p.1 + other.0 as usize + other.1 as usize;
            p.0
        }

        pub fn prim_tuple_result(a: usize, b: usize, ok: bool) -> Result<(usize, usize), MetaErr> {
            if ok { Ok((a, b)) } else { Err(MetaErr::Size) }
        }

        pub fn prim_tuple_array_slice_heap(
            a: [(u8, u16); 2],
            s: &[(u32, u8)],
            w: &PairWrap,
        ) -> usize {
            let v: Vec<(usize, usize)> = Vec::new();
            let b: Box<(u32, u8)> = Box::new(w.coords);
            let boxed_pair = *b;
            let sz = mem::size_of::<(u32, u8)>();
            let z: (u16, u8) = unsafe { mem::zeroed() };
            let mut cur = (a[0].0 as usize, a[1].1 as usize);
            let prev = mem::replace(&mut cur, (1, 2));
            let opt_sum = match w.opt_pair {
                Some((x, y)) => x + y,
                None => 0,
            };
            prev.0 + prev.1 + s.len() + v.len() + boxed_pair.0 as usize + sz + z.0 as usize + opt_sum
        }

        pub fn prim_tuple_raw_ptr(p: *const (u32, u8)) -> u32 {
            unsafe { (*p).0 }
        }
    "#;
    let ok_cap = Capture::new(ok_src);
    let ok_out = ok_cap
        .command()
        .args(["--scope=crate", "--panic=abort"])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected capture success:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = ok_cap.lean_source();
    assert!(lean.contains("MirTy.struct_"), "{lean}");

    // Fail-closed negative cases:
    for (name, bad_src, needle) in [
        (
            "sig-nested-slice-param",
            &b"pub fn selected<'a>(s: &'a &'a [u8]) -> usize { s.len() }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "sig-nested-str-param",
            &b"pub fn selected<'a>(s: &'a &'a str) -> usize { (*s).as_bytes().len() }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "ret-nested-slice",
            &b"pub fn selected<'a>(s: &'a [u8]) -> &'a &'a [u8] { let _ = s; loop {} }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "local-mut-outer-nested-slice",
            &b"pub fn selected(mut s: &[u8]) -> usize { let r: &mut &[u8] = &mut s; (*r).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-mut-outer-nested-str",
            &b"pub fn selected(mut s: &str) -> usize { let r: &mut &str = &mut s; (*r).as_bytes().len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-shared-mut-str",
            &b"pub fn selected(s: &mut str) -> usize { let r: &&mut str = &s; let _ = r; 0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-nested-slice-of-refs",
            &b"pub fn selected<'a>(s: &[&'a u8]) -> usize { let r = &s; (*r).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-triple-nested-slice",
            &b"pub fn selected(s: &[u8]) -> usize { let r1 = &s; let r2 = &r1; (**r2).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "uninhabited-prim-tuple",
            &b"pub enum Empty {}\npub fn selected(x: (u8, Empty)) -> u8 { x.0 }\n"[..],
            "uninhabited tuples are unsupported",
        ),
        (
            "overflow-pair-behind-ref",
            &b"pub fn selected(p: &(u32, bool)) -> u32 { p.0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "ref-tuple-behind-ref",
            &b"pub fn selected<'a>(p: &(&'a u8, u8)) -> u8 { *p.0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(needle),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

/// Compile `src` as an `rlib` (or `.rmeta` when `extra` asks for metadata
/// only) named `name` against the pinned sysroot, for `--extern` fixtures.
fn compile_extern_dep(dir: &Path, name: &str, src: &str, out: &str, extra: &[&str]) -> PathBuf {
    let sysroot_dir = sysroot();
    let rs = dir.join(format!("{name}_{out}.rs"));
    std::fs::write(&rs, src).unwrap();
    let artifact = dir.join(out);
    let compile = Command::new(sysroot_dir.join("bin/rustc"))
        .current_dir(dir)
        .env("RUSTC_BOOTSTRAP", "1")
        .arg(&rs)
        .args(["--edition=2024", &format!("--crate-name={name}"), "--crate-type=rlib"])
        .args(["--target=x86_64-unknown-linux-gnu", "-Cpanic=abort", "-L", &dir.to_string_lossy()])
        .args(extra)
        .arg("--sysroot")
        .arg(&sysroot_dir)
        .arg("-o")
        .arg(&artifact)
        .output()
        .expect("run rustc for --extern fixture");
    assert!(compile.status.success(), "compile {name} failed: {}", stderr(&compile));
    artifact
}

fn extern_flag(name: &str, path: &Path) -> String {
    format!("--extern={name}={}", path.display())
}

/// Run a library `--select` capture of `src` with `extra` flags.
fn capture_with_externs(src: &str, select: &str, extra: &[String]) -> (Capture, Output) {
    let fixture = Capture::new(src.as_bytes());
    let out = fixture
        .command()
        .arg("--panic=abort")
        .arg(format!("--select={select}"))
        .args(extra)
        .output()
        .unwrap();
    (fixture, out)
}

fn assert_extern_refusal(fixture: &Capture, out: &Output, needle: &str) {
    assert_eq!(out.status.code(), Some(1), "{needle}: {out:?}");
    let failure = status(out);
    assert_ne!(failure["status"], "captured", "{needle}: {failure}");
    assert!(
        failure.to_string().contains(needle) || stderr(out).contains(needle),
        "expected {needle:?} in {failure} / {}",
        stderr(out)
    );
    fixture.assert_no_capture_artifacts();
}

const EXTERN_DEP_SRC: &str = "pub fn helper(x: u64) -> u64 { x.wrapping_add(1) }\n\
    pub fn die() -> ! { loop {} }\n\
    pub const DEP_CONST: u64 = 7;\n\
    #[derive(Clone, Copy)]\n\
    pub struct DepValue(pub u64);\n\
    pub struct DepDrop(pub u64);\n\
    impl Drop for DepDrop { fn drop(&mut self) {} }\n\
    #[macro_export]\n\
    macro_rules! dep_double { ($x:expr) => { $x.wrapping_mul(2) }; }\n";

/// A multi-module library whose unselected module uses an `--extern` crate
/// captures its selected pure-Rust roots, pinning the artifact's SHA-256 in
/// `configuration.externs` (for both `.rlib` and `.rmeta`), while captures
/// without `--extern` keep omitting the field.
#[test]
fn selected_unit_admits_pinned_extern_used_only_by_unselected_modules() {
    let deps = tempfile::tempdir().unwrap();
    let rlib = compile_extern_dep(deps.path(), "dep", EXTERN_DEP_SRC, "libdep.rlib", &[]);
    let rmeta = compile_extern_dep(
        deps.path(),
        "dep",
        EXTERN_DEP_SRC,
        "libdep.rmeta",
        &["--emit=metadata", "-Zalways-encode-mir"],
    );
    let src = "mod uses_dep {\n\
            pub fn call(x: u64) -> u64 { dep::helper(x) + dep::DEP_CONST }\n\
            pub fn hold(v: dep::DepValue) -> u64 { v.0 }\n\
            pub fn drops(v: dep::DepDrop) -> u64 { let _d = v; 0 }\n\
        }\n\
        pub mod pure {\n\
            pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n\
            pub fn folded() -> u64 { dep::DEP_CONST.wrapping_add(dep::dep_double!(3u64)) }\n\
        }\n\
        pub fn outer(x: u64) -> u64 { uses_dep::call(x) + uses_dep::hold(dep::DepValue(x)) }\n";
    for artifact in [&rlib, &rmeta] {
        let (fixture, out) =
            capture_with_externs(src, "pure::selected", &[extern_flag("dep", artifact)]);
        assert!(out.status.success(), "{}: {}", artifact.display(), stdout(&out));
        let manifest = fixture.manifest();
        let digest = sha256_hex(&std::fs::read(artifact).unwrap());
        assert_eq!(manifest["configuration"]["externs"], serde_json::json!({ "dep": digest }));
        assert!(manifest["configuration"].get("pruned_native_libraries").is_none(), "{manifest}");
        assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1, "{manifest}");
    }
    // Constants and declarative macros from the pinned crate are folded into
    // the captured MIR before capture sees it.
    let (fixture, out) = capture_with_externs(src, "pure::folded", &[extern_flag("dep", &rlib)]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"]["externs"]["dep"].is_string());

    // A diagnostic that points into the pinned crate's sources makes rustc
    // probe them for a snippet; that probe is not a capture input, so the
    // capture fails with the compiler's own error.
    let (fixture, out) = capture_with_externs(
        "pub fn selected(x: u64) -> u64 { x }\npub fn bad() -> u64 { dep::helper(true) }\n",
        "selected",
        &[extern_flag("dep", &rlib)],
    );
    assert_eq!(status(&out)["status"], "compiler_failed", "{}", stdout(&out));
    assert!(stderr(&out).contains("dep_libdep.rlib.rs"), "{}", stderr(&out));
    assert!(!stderr(&out).contains("undeclared compiler read"), "{}", stderr(&out));
    fixture.assert_no_capture_artifacts();

    let (plain, out) = capture_with_externs(
        "pub mod pure { pub fn selected(x: u64) -> u64 { x.wrapping_add(1) } }\n",
        "pure::selected",
        &[],
    );
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(plain.manifest()["configuration"].get("externs").is_none());
}

/// Selected MIR that calls into, holds a type from, or drops a value from a
/// pinned `--extern` crate stays refused by the MIR admission gates, while
/// `--assume-stub` boundaries and diverging calls (lowered to unreachable
/// `unsupported` terminators) are the only admitted contact points.
#[test]
fn selected_unit_refuses_runtime_calls_types_and_drop_glue_from_pinned_externs() {
    let deps = tempfile::tempdir().unwrap();
    let rlib = compile_extern_dep(deps.path(), "dep", EXTERN_DEP_SRC, "libdep.rlib", &[]);
    let flag = [extern_flag("dep", &rlib)];
    let src = "pub fn calls(x: u64) -> u64 { dep::helper(x) }\n\
        pub fn holds(x: u64) -> u64 { let v = dep::DepValue(x); v.0 }\n\
        pub fn takes(v: dep::DepValue) -> u64 { v.0 }\n\
        pub fn drops(x: u64) -> u64 { let _d = dep::DepDrop(x); x }\n\
        pub fn reifies() -> u64 { let f: fn(u64) -> u64 = dep::helper; f(1) }\n\
        fn wraps(x: u64) -> u64 { dep::helper(x) }\n\
        pub fn via_stub(x: u64) -> u64 { wraps(x) }\n\
        pub fn diverges(x: u64) -> u64 { if x == 0 { dep::die() } x }\n";
    for (root, reason) in [
        ("calls", "calls to external function `dep::helper` are unsupported"),
        ("holds", "unsupported type: dep::DepValue"),
        ("takes", "unsupported type: dep::DepValue"),
        ("drops", "unsupported type: dep::DepDrop"),
        ("reifies", "unsupported type"),
        ("via_stub", "calls to external function `dep::helper` are unsupported"),
    ] {
        let (fixture, out) = capture_with_externs(src, root, &flag);
        assert_eq!(out.status.code(), Some(1), "{root} must be refused: {}", stdout(&out));
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{root}: {failure}");
        assert!(failure.to_string().contains(reason), "{root}: expected {reason:?} in {failure}");
        fixture.assert_no_capture_artifacts();
    }
    let mut stub = flag.to_vec();
    stub.push("--assume-stub=wraps".to_owned());
    let (fixture, out) = capture_with_externs(src, "via_stub", &stub);
    assert!(out.status.success(), "{}", stdout(&out));
    assert_eq!(fixture.manifest()["configuration"]["assumed_stubs"], serde_json::json!(["wraps"]));
    let (fixture, out) = capture_with_externs(src, "diverges", &flag);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.lean_source().contains("unsupported"), "{}", fixture.lean_source());
}

/// Each declared artifact passes the metadata admission gates even when
/// nothing names it: proc-macro, reserved-name, language-item,
/// global-allocator, panic-runtime, duplicate, and sysroot-artifact
/// `--extern`s are refused, as are sysroot crates loaded after an `--extern`.
#[test]
fn selected_unit_extern_admission_refuses_unsafe_dependency_artifacts() {
    let deps = tempfile::tempdir().unwrap();
    let dir = deps.path();
    let clean_src = "pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let plain =
        compile_extern_dep(dir, "plain", "#![no_std]\npub fn f() {}\n", "libplain.rlib", &[]);
    let plain_copy = dir.join("libplain_copy.rlib");
    std::fs::copy(&plain, &plain_copy).unwrap();
    let spoof =
        compile_extern_dep(dir, "core", "#![no_std]\npub fn f() {}\n", "libspoof.rlib", &[]);
    let lang = compile_extern_dep(
        dir,
        "lang",
        "#![no_std]\n#[panic_handler]\nfn p(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\n",
        "liblang.rlib",
        &[],
    );
    let alloc = compile_extern_dep(
        dir,
        "galloc",
        "use std::alloc::{GlobalAlloc, Layout, System};\npub struct A;\n\
         unsafe impl GlobalAlloc for A {\n\
             unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { System.alloc(l) } }\n\
             unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } }\n\
         }\n#[global_allocator]\nstatic G: A = A;\n",
        "libgalloc.rlib",
        &[],
    );
    let runtime = compile_extern_dep(
        dir,
        "rt",
        "#![no_std]\n#![feature(panic_runtime)]\n#![panic_runtime]\n",
        "librt.rlib",
        &[],
    );
    let mac_rs = dir.join("mac.rs");
    std::fs::write(&mac_rs, "extern crate proc_macro;\n#[proc_macro]\npub fn m(i: proc_macro::TokenStream) -> proc_macro::TokenStream { i }\n").unwrap();
    let mac_so = dir.join("libmac.so");
    let mac = Command::new(sysroot().join("bin/rustc"))
        .arg(&mac_rs)
        .args(["--edition=2024", "--crate-type=proc-macro", "--crate-name=mac", "--sysroot"])
        .arg(sysroot())
        .arg("-o")
        .arg(&mac_so)
        .output()
        .unwrap();
    assert!(mac.status.success(), "{}", stderr(&mac));
    let mac_rlib = dir.join("libmac.rlib");
    std::fs::copy(&mac_so, &mac_rlib).unwrap();
    let sysroot_libc =
        std::fs::read_dir(sysroot().join("lib/rustlib/x86_64-unknown-linux-gnu/lib"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .find(|p| {
                let name = p.file_name().unwrap().to_string_lossy().into_owned();
                name.starts_with("liblibc-") && name.ends_with(".rmeta")
            })
            .expect("sysroot liblibc rmeta");

    for (src, flags, needle) in [
        (clean_src, vec![extern_flag("shim", &spoof)], "reserved or sysroot crate name `core`"),
        (
            "#![no_std]\npub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n",
            vec![extern_flag("lang", &lang)],
            "language item PanicImpl",
        ),
        (clean_src, vec![extern_flag("galloc", &alloc)], "#[global_allocator] in external crate"),
        (clean_src, vec![extern_flag("rt", &runtime)], "runtime"),
        (clean_src, vec![extern_flag("mac", &mac_so)], "`.rlib` or `.rmeta`"),
        (clean_src, vec![extern_flag("mac", &mac_rlib)], "mac"),
        (clean_src, vec![extern_flag("libc", &sysroot_libc)], "target sysroot artifact"),
        (
            clean_src,
            vec![extern_flag("plain", &plain), extern_flag("plain_copy", &plain_copy)],
            "not loaded as its own crate",
        ),
        (
            "#![no_std]\nextern crate plain;\nextern crate std;\n\
             pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n",
            vec![extern_flag("plain", &plain)],
            "loaded after an --extern crate",
        ),
        (clean_src, vec![extern_flag("std", &plain)], "invalid or reserved --extern crate name"),
    ] {
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        if needle.starts_with("invalid or reserved") {
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            fixture.assert_no_capture_artifacts();
            continue;
        }
        assert_extern_refusal(&fixture, &out, needle);
    }

    // A `no_std` crate whose `compiler_builtins` loads after the `no_std`
    // `--extern` is admitted: `compiler_builtins` depends only on `core`.
    let (fixture, out) = capture_with_externs(
        "#![no_std]\npub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n\
         pub fn unselected() { plain::f() }\n",
        "selected",
        &[extern_flag("plain", &plain)],
    );
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"]["externs"]["plain"].is_string());

    // Whole-crate, binary, and `--stdlib-crate` captures still refuse
    // `--extern` before running the compiler.
    for extra in [["--scope=crate"], ["--crate-type=bin"], ["--stdlib-crate=core"]] {
        let fixture = Capture::new(clean_src.as_bytes());
        let out = fixture.command().args(extra).arg(extern_flag("plain", &plain)).output().unwrap();
        assert_ne!(out.status.code(), Some(0), "{extra:?}: {out:?}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `#[link]` native-library directives, crate-local or from an `--extern`
/// crate, need `--allow-pruned-native-libraries` and are then recorded in
/// `configuration.pruned_native_libraries`.
#[test]
fn selected_unit_native_library_directives_require_explicit_opt_in() {
    let deps = tempfile::tempdir().unwrap();
    let linked = compile_extern_dep(
        deps.path(),
        "linked",
        "#[link(name = \"m\")]\nunsafe extern \"C\" { pub fn cos(x: f64) -> f64; }\n",
        "liblinked.rlib",
        &[],
    );
    let clean = "pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let local = "#[link(name = \"m\")]\nunsafe extern \"C\" { fn cos(x: f64) -> f64; }\n\
        pub fn selected(x: u64) -> u64 { x.wrapping_add(1) }\n";
    let allow = "--allow-pruned-native-libraries".to_owned();
    for (src, mut flags, needle) in [
        (clean, vec![extern_flag("linked", &linked)], "--extern crate native libraries"),
        (local, vec![], "crate-local native libraries are unsupported"),
    ] {
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        assert_extern_refusal(&fixture, &out, needle);
        flags.push(allow.clone());
        let (fixture, out) = capture_with_externs(src, "selected", &flags);
        assert!(out.status.success(), "{needle}: {}", stdout(&out));
        assert_eq!(fixture.manifest()["configuration"]["pruned_native_libraries"], true);
    }
    // The opt-in alone, with no directive present, records nothing.
    let (fixture, out) = capture_with_externs(clean, "selected", &[allow]);
    assert!(out.status.success(), "{}", stdout(&out));
    assert!(fixture.manifest()["configuration"].get("pruned_native_libraries").is_none());
}

#[test]
fn static_non_escaping_closures_lower_to_upvar_structs_and_direct_calls() {
    // Each closure is built and called in the body that defines it, with a
    // statically resolved `Fn*` call: `Fn::call` (`&C` environment),
    // `FnMut::call_mut` (`&mut C`), and `FnOnce::call_once` (`C` by value),
    // with zero, one, and two untupled arguments, and with owned upvars.
    for (name, src) in [
        (
            "fn-one-arg",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
        ),
        (
            "fn-two-args",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32, z: u8| x.wrapping_add(y).wrapping_add(z as u32);\n\
                   f(3, 4)\n\
               }\n"[..],
        ),
        (
            "fn-zero-args-no-captures",
            &b"pub fn selected() -> u32 {\n\
                   let f = || 7u32;\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "fn-mut-owned-state",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let mut acc = y;\n\
                   let mut f = move |x: u32| { acc = acc.wrapping_add(x); acc };\n\
                   let a = f(1);\n\
                   a.wrapping_add(f(2))\n\
               }\n"[..],
        ),
        (
            "fn-once-moves-owned-upvar",
            &b"pub struct S(pub u32);\n\
               pub fn selected(y: u32) -> u32 {\n\
                   let s = S(y);\n\
                   let f = move || { let t = s; t.0 };\n\
                   f()\n\
               }\n"[..],
        ),
        (
            "nested-closure-called-in-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = move |x: u32| { let g = move |z: u32| z.wrapping_mul(2); g(x).wrapping_add(y) };\n\
                   f(5)\n\
               }\n"[..],
        ),
    ] {
        let cap = Capture::new(src);
        let out = cap.selected_command().output().unwrap();
        assert!(out.status.success(), "{name}:\n{}\n{}", stdout(&out), stderr(&out));
        let manifest = cap.manifest();
        let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
        let closure_bodies: Vec<_> = bodies
            .iter()
            .filter(|b| b["identity"].as_str().unwrap_or("").contains("{closure#"))
            .collect();
        assert!(!closure_bodies.is_empty(), "{name}: no closure body captured: {manifest}");
        // The closure body is captured as an ordinary callee, never a root.
        let selected = manifest["selected"].as_array().expect("selected");
        assert_eq!(selected.len(), 1, "{name}: {manifest}");
        // The call is lowered to a direct `call` terminator.
        let calls = bodies
            .iter()
            .flat_map(|b| b["blocks"].as_array().unwrap().iter())
            .filter(|blk| blk["terminator"]["kind"] == "call")
            .count();
        assert!(calls >= 1, "{name}: no direct call terminator: {manifest}");
        let lean = cap.lean_source();
        assert!(lean.contains("Trusted.MirAst.TerminatorKind.call"), "{name}: {lean}");
    }
}

#[test]
fn static_closures_admit_whole_crate_scope_when_their_function_is_captured() {
    let cap = Capture::new(
        b"pub fn selected(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              f(3)\n\
          }\n\
          pub fn unused_closure() -> u32 {\n\
              let _f = || 9u32;\n\
              1\n\
          }\n",
    );
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let census = manifest["census"].as_array().expect("census");
    let closures: Vec<_> =
        census.iter().filter(|item| item["kind"] == "Closure").collect();
    assert_eq!(closures.len(), 2, "{manifest}");
    for item in closures {
        assert_eq!(item["required"], true, "{item}");
    }
    // Every admitted closure body, called or not, is captured and audited.
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    for identity in ["selected::{closure#0}", "unused_closure::{closure#0}"] {
        assert!(
            bodies
                .iter()
                .any(|b| b["identity"].as_str().unwrap_or("").ends_with(identity)),
            "missing captured closure body {identity}: {manifest}"
        );
    }

    // An uncalled closure body is still audited: inline assembly in it is
    // refused even though no captured body calls it.
    let asm = Capture::new(
        b"pub fn selected() -> u32 {\n\
              let _f = || unsafe { core::arch::asm!(\"nop\") };\n\
              1\n\
          }\n",
    );
    let out = asm.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().to_lowercase().contains("asm"), "{fail}");
    assert!(
        fail["unsupported"]
            .as_array()
            .expect("unsupported obligations")
            .iter()
            .any(|item| item["path"] == "selected::{closure#0}"
                && item["reason"].as_str().unwrap_or("").to_lowercase().contains("asm")),
        "{fail}"
    );
    asm.assert_no_capture_artifacts();
}

#[test]
fn closures_inside_stubbed_functions_stay_uncaptured_in_whole_crate_scope() {
    // A stubbed function's closures are body-internal children of the stub:
    // neither the admitted static closure nor the by-reference one (which
    // would be refused if captured) enters `program.bodies`.
    let cap = Capture::new(
        b"pub fn stubbed(y: u32) -> u32 {\n\
              let f = move |x: u32| x.wrapping_add(y);\n\
              let g = |x: u32| x.wrapping_add(y);\n\
              f(1).wrapping_add(g(2))\n\
          }\n\
          pub fn selected() -> u32 {\n\
              1\n\
          }\n",
    );
    let out =
        cap.command().args(["--scope=crate", "--assume-stub=stubbed"]).output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies");
    assert!(
        !bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").contains("{closure#")),
        "closures of a stubbed function must not be captured: {manifest}"
    );
    let census = manifest["census"].as_array().expect("census");
    for item in census.iter().filter(|item| item["kind"] == "Closure") {
        assert_eq!(item["selected"], false, "{item}");
    }
}

#[test]
fn closure_argument_tuples_must_be_fresh_temporaries() {
    // A tuple passed through an explicit `Fn*` call must be a fresh
    // temporary built by a tuple aggregate in the call's block; a tuple local
    // (here one whose field address is taken) moved into the call's
    // temporary is refused.
    let bad = Capture::new(
        b"#![feature(fn_traits, unboxed_closures)]\n\
          pub struct S(pub u32);\n\
          pub fn selected() -> u32 {\n\
              let k = S(2);\n\
              let f = move |x: S| { let k = k; x.0.wrapping_add(k.0) };\n\
              let mut t = (S(1),);\n\
              let p = &raw mut t.0;\n\
              let _ = p;\n\
              core::ops::FnOnce::call_once(f, t)\n\
          }\n",
    );
    let out = bad
        .selected_command()
        .arg("--panic=abort")
        .arg("--allow-unstable-feature=fn_traits")
        .arg("--allow-unstable-feature=unboxed_closures")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    assert!(fail.to_string().contains("is not built in the call's block"), "{fail}");
    bad.assert_no_capture_artifacts();
}

#[test]
fn closures_that_escape_or_leave_the_admitted_fragment_fail_closed() {
    for (name, src, needle) in [
        (
            "by-reference-capture",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let f = |x: u32| x.wrapping_add(y);\n\
                   f(3)\n\
               }\n"[..],
            "by-reference captures are unsupported",
        ),
        (
            "escapes-into-external-call",
            &b"pub fn selected(y: u32) -> Option<u32> {\n\
                   Some(3u32).map(move |x| x.wrapping_add(y))\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "returned-closure",
            &b"pub fn selected(y: u32) -> impl Fn(u32) -> u32 {\n\
                   move |x| x.wrapping_add(y)\n\
               }\n"[..],
            "returning a closure",
        ),
        (
            "fn-pointer-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let f: fn(u32) -> u32 = |x| x.wrapping_add(1);\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "dyn-fn-coercion",
            &b"pub fn selected() -> u32 {\n\
                   let c = |x: u32| x.wrapping_add(1);\n\
                   let f: &dyn Fn(u32) -> u32 = &c;\n\
                   f(3)\n\
               }\n"[..],
            "closure value escapes through",
        ),
        (
            "stored-in-tuple",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let p = (move || y, 1u8);\n\
                   (p.0)()\n\
               }\n"[..],
            "holds a closure inside another type",
        ),
        (
            "passed-to-generic-local-fn",
            &b"fn apply<F: Fn() -> u32>(f: F) -> u32 { f() }\n\
               pub fn selected(y: u32) -> u32 {\n\
                   apply(move || y)\n\
               }\n"[..],
            "closure value escapes into a call",
        ),
        (
            "closure-captures-closure",
            &b"pub fn selected(y: u32) -> u32 {\n\
                   let g = move || y;\n\
                   let h = move || g();\n\
                   h()\n\
               }\n"[..],
            "closures capturing closures are unsupported",
        ),
        (
            "closure-with-drop-glue",
            &b"extern crate alloc;\n\
               pub fn selected() -> usize {\n\
                   let v = alloc::vec::Vec::<u8>::new();\n\
                   let f = move || v.len();\n\
                   f()\n\
               }\n"[..],
            "closures with drop glue are unsupported",
        ),
        (
            "closure-in-generic-function",
            &b"fn helper<T: Copy>(_t: T) -> u32 { let f = || 1u32; f() }\n\
               pub fn selected() -> u32 { helper(0u8) }\n"[..],
            "closures in generic functions",
        ),
    ] {
        let bad = Capture::new(src);
        // Under `-Cpanic=abort` a captured `Vec` adds no cleanup block, so
        // the closure type itself is what is refused.
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures `f32` and `f64` as opaque bit patterns: arguments,
/// returns, struct fields, constants (as exact bit patterns), reads and writes
/// through raw pointers, and transmutes to and from integers of the same size.
/// Every operation that interprets the bits stays refused: arithmetic,
/// negation, comparisons, numeric casts, other transmutes, and `f32::to_bits`.
#[test]
fn profile_v2_captures_floats_as_opaque_bit_patterns() {
    let source = b"
pub struct Pair {
    pub a: f32,
    pub b: f64,
}

pub fn selected(x: f32, p: Pair, out: *mut f64) -> (f32, Pair) {
    let nan = f32::NAN;
    let neg_zero: f64 = -0.0;
    unsafe { *out = neg_zero };
    let q = Pair { a: nan, b: p.b };
    let _keep = p.a;
    let bits: u32 = unsafe { core::mem::transmute(x) };
    let back: f32 = unsafe { core::mem::transmute(bits) };
    (back, q)
}
";
    let fixture = Capture::new(source);
    let out = fixture.selected_command().output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(status(&out)["status"], "captured");
    let lean = fixture.lean_source();
    for width in ["f32", "f64"] {
        assert!(
            lean.contains(&format!("Trusted.MirAst.MirTy.float Trusted.MirAst.FloatWidth.{width}")),
            "{lean}"
        );
    }
    // `-0.0_f64` is the bit pattern `0x8000_0000_0000_0000`.
    assert!(lean.contains("9223372036854775808"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CastKind.transmute"), "{lean}");

    for (name, bad_src, needle) in [
        ("add", "pub fn selected(x: f32) -> f32 { x + x }\n", "invalid arithmetic operand"),
        ("neg", "pub fn selected(x: f64) -> f64 { -x }\n", "Neg"),
        ("cmp", "pub fn selected(x: f32, y: f32) -> bool { x < y }\n", "invalid comparison"),
        ("eq", "pub fn selected(x: f64, y: f64) -> bool { x == y }\n", "invalid comparison"),
        ("float_to_int", "pub fn selected(x: f32) -> u32 { x as u32 }\n", "FloatToInt"),
        ("int_to_float", "pub fn selected(x: u32) -> f32 { x as f32 }\n", "IntToFloat"),
        ("float_to_float", "pub fn selected(x: f32) -> f64 { x as f64 }\n", "FloatToFloat"),
        ("to_bits", "pub fn selected(x: f32) -> u32 { x.to_bits() }\n", "to_bits"),
        (
            "transmute_usize_to_f64",
            "pub fn selected(x: usize) -> f64 { unsafe { core::mem::transmute(x) } }\n",
            "unsupported cast Transmute",
        ),
        (
            "transmute_bytes_to_f32",
            "pub fn selected(x: [u8; 4]) -> f32 { unsafe { core::mem::transmute(x) } }\n",
            "unsupported cast Transmute",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures `core::ptr::NonNull<T>` as `*mut T` at the top level of
/// a local, with `NonNull::cast` and `NonNull::as_ptr` lowered to
/// `CoreCallOp.ptrCast .mut` and `NonNull::new_unchecked` to
/// `CoreCallOp.nonNullNewUnchecked`. The trait method mirrors zerocopy's
/// `KnownLayout::raw_from_ptr_len` for sized types.
#[test]
fn profile_v2_captures_non_null_cast_as_ptr_and_new_unchecked() {
    let src = br#"
use core::ptr::NonNull;

pub trait Known {
    fn raw_from_ptr_len(bytes: NonNull<u8>, meta: ()) -> NonNull<Self>;
}

impl Known for u32 {
    fn raw_from_ptr_len(bytes: NonNull<u8>, _meta: ()) -> NonNull<Self> {
        bytes.cast::<Self>()
    }
}

pub fn cast_known(bytes: NonNull<u8>) -> NonNull<u32> {
    <u32 as Known>::raw_from_ptr_len(bytes, ())
}

pub fn as_ptr_of(p: NonNull<[u16; 2]>) -> *mut [u16; 2] {
    p.as_ptr()
}

pub unsafe fn from_raw(p: *mut u64) -> NonNull<u64> {
    unsafe { NonNull::new_unchecked(p) }
}

pub unsafe fn from_raw_slice(p: *mut [u8]) -> NonNull<[u8]> {
    unsafe { NonNull::new_unchecked(p) }
}

pub fn size_of_non_null() -> usize {
    core::mem::size_of::<NonNull<u8>>()
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=cast_known",
            "--select=as_ptr_of",
            "--select=from_raw",
            "--select=from_raw_slice",
            "--select=size_of_non_null",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "(Trusted.MirAst.CoreCallOp.ptrCast Trusted.MirAst.Mutability.mut)",
        "Trusted.MirAst.CoreCallOp.nonNullNewUnchecked ",
        "Trusted.MirAst.CoreCallOp.memSizeOf ",
        "Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.mut",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// `NonNull` stays refused everywhere except the top level of a local, and
/// every producer other than `NonNull::new_unchecked` and `NonNull::cast` is
/// refused, so no null `NonNull` can reach a captured body.
#[test]
fn refuses_nested_and_unmodeled_non_null() {
    for (name, src, needle) in [
        (
            "struct-field",
            "pub struct S { pub p: core::ptr::NonNull<u8> }\n\
             pub fn selected(s: S) -> *mut u8 { s.p.as_ptr() }\n",
            "NonNull",
        ),
        (
            "option-niche",
            "pub fn selected(p: *mut u8) -> Option<core::ptr::NonNull<u8>> {\n\
                 core::ptr::NonNull::new(p)\n\
             }\n",
            "NonNull",
        ),
        (
            "raw-pointer-pointee",
            "pub unsafe fn selected(p: *const core::ptr::NonNull<u8>) -> *mut u8 {\n\
                 unsafe { (*p).as_ptr() }\n\
             }\n",
            "NonNull",
        ),
        (
            "array-element",
            "pub fn selected(p: [core::ptr::NonNull<u8>; 1]) -> *mut u8 { p[0].as_ptr() }\n",
            "NonNull",
        ),
        (
            "tuple-component",
            "pub fn selected(p: (core::ptr::NonNull<u8>, u8)) -> *mut u8 { p.0.as_ptr() }\n",
            "NonNull",
        ),
        (
            "non-null-pointee",
            "pub fn selected(\n\
                 p: core::ptr::NonNull<core::ptr::NonNull<u8>>,\n\
             ) -> *mut core::ptr::NonNull<u8> {\n\
                 p.as_ptr()\n\
             }\n",
            "NonNull",
        ),
        (
            "mem-zeroed",
            "pub unsafe fn selected() -> core::ptr::NonNull<u8> {\n\
                 unsafe { core::mem::zeroed::<core::ptr::NonNull<u8>>() }\n\
             }\n",
            "null NonNull",
        ),
        (
            "unsize-coercion",
            "pub fn selected(p: core::ptr::NonNull<[u8; 2]>) -> core::ptr::NonNull<[u8]> { p }\n",
            "only `NonNull::new_unchecked` and `NonNull::cast` may produce a NonNull",
        ),
        (
            "transmute",
            "pub unsafe fn selected(p: *mut u8) -> core::ptr::NonNull<u8> {\n\
                 unsafe { core::mem::transmute::<*mut u8, core::ptr::NonNull<u8>>(p) }\n\
             }\n",
            "NonNull",
        ),
        (
            "dangling",
            "pub fn selected() -> core::ptr::NonNull<u8> { core::ptr::NonNull::dangling() }\n",
            "dangling",
        ),
        (
            "slice-as-ptr",
            "pub fn selected(p: core::ptr::NonNull<[u8]>) -> *mut [u8] { p.as_ptr() }\n",
            "PtrCast",
        ),
        (
            "from-ref",
            "pub fn selected(r: &u8) -> core::ptr::NonNull<u8> { core::ptr::NonNull::from(r) }\n",
            "unsupported",
        ),
    ] {
        let bad = Capture::new(src.as_bytes());
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}
