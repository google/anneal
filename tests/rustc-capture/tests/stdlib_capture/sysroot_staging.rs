// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_testkit::{rust_src_required, stage_tree};

use super::*;

#[test]
fn verbatim_sysroot_core_captures_selected_scalar_functions() {
    let library = sysroot().join("lib/rustlib/src/rust/library");
    if !library.join("core/src/lib.rs").is_file() {
        // `rust-src` is optional: the packaged omnibus archive omits
        // `lib/rustlib/src`, and a rustup sysroot may lack the component.
        // Set `ANNEAL_TEST_REQUIRE_RUST_SRC=1` or `ANNEAL_CI_STRICT=1` to
        // fail closed instead of silently skipping.
        assert!(
            !rust_src_required(),
            "the selected sysroot {} lacks the `rust-src` tree \
             (fail-closed under ANNEAL_TEST_REQUIRE_RUST_SRC / ANNEAL_CI_STRICT)",
            sysroot().display()
        );
        eprintln!("skipping: sysroot {} lacks the `rust-src` tree", sysroot().display());
        return;
    }
    // Stage `core` and the sibling trees it mounts through `#[path]` and
    // `include_str!` (`../../stdarch/...`, `../../portable-simd/...`) under
    // one declared `library/` root, unmodified.
    let directory = tempfile::tempdir().unwrap();
    let staged_library = directory.path().canonicalize().unwrap().join("library");
    let mut sources = Vec::new();
    for tree in ["core", "stdarch/crates/core_arch", "portable-simd/crates/core_simd"] {
        stage_tree(&library.join(tree), &staged_library.join(tree), &mut sources);
    }
    let output_dir = directory.path().join("output");
    let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    command
        .current_dir(directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(staged_library.join("core/src/lib.rs"))
        .args([
            "--crate-name=core",
            "--edition=2024",
            "--target=x86_64-unknown-linux-gnu",
            "--stdlib-crate=core",
            "--select=str::validations::utf8_is_cont_byte",
            "--select=str::validations::utf8_first_byte",
        ])
        .arg("--out-dir")
        .arg(&output_dir)
        .arg("--sysroot")
        .arg(sysroot());
    for source in &sources {
        command.arg("--source-file").arg(source);
    }
    let output = command.output().unwrap();
    assert!(output.status.success(), "{output:?}");

    let captured = manifest(&output_dir);
    assert_eq!(captured["configuration"]["stdlib_crate"], "core");
    let selected: Vec<&str> = captured["selected"]
        .as_array()
        .unwrap()
        .iter()
        .map(|body| body["path"].as_str().unwrap())
        .collect();
    assert_eq!(
        selected,
        ["str::validations::utf8_first_byte", "str::validations::utf8_is_cont_byte"]
    );
    // Every read is a staged file under `library/`, and reads cross into the
    // sibling `stdarch` tree through `core`'s own relative `#[path]`s.
    let reads = captured["source_files"].as_array().unwrap();
    for read in reads {
        let path = Path::new(read["path"].as_str().unwrap());
        assert!(path.starts_with(&staged_library), "{path:?}");
    }
    assert!(
        reads.iter().any(|read| {
            Path::new(read["path"].as_str().unwrap())
                .starts_with(staged_library.join("stdarch/crates/core_arch"))
        }),
        "no stdarch read"
    );
}
