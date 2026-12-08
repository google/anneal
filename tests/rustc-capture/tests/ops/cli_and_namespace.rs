// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI subcommand parsing, declared source namespaces, publication guards, and
//! env bindings.

use std::{path::PathBuf, process::Command};

use sha2::{Digest, Sha256};

use crate::common::*;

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
fn explicit_env_bindings_admit_env_macros_override_ambient_and_bind_manifest() {
    // Mirrors real-world crates using
    // `#[doc = concat!(..., env!("CARGO_PKG_VERSION"))]` alongside
    // macro-expanded anonymous `const _` blocks.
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
