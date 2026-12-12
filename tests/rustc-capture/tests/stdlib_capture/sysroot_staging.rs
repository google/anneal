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

#[test]
fn stdlib_local_ordering_rejects_fields_reprs_and_names() {
    let bad_orderings = [
        "#[lang = \"Ordering\"] #[repr(i8)] pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0 }",
        "#[lang = \"Ordering\"] #[repr(i8)] pub enum Ordering { Less(u8) = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i16)] pub enum Ordering { Less = 0xff_u8 as i16, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8, align(4))] pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[allow(conflicting_repr_hints)] #[repr(C, i8)] pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8)] pub enum Ordering { First = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
    ];
    for def in bad_orderings {
        let mut f = Fixture::new(&format!("{NO_CORE}{def}\n"));
        let (out, dir) = f.capture("core", &["--select=selected", "--stdlib-crate=core"]);
        assert_refused(&out, &dir, "unsupported", "does not have the modeled shape");
    }

    // Key-value `cfg(miri="1")` and `--allow-unstable-feature` conflicts fail.
    let mut base = Fixture::new(NO_CORE);
    let (out, dir) =
        base.capture("core", &["--select=selected", "--stdlib-crate=core", "--cfg=miri=\"1\""]);
    assert_refused(&out, &dir, "unsupported", "cfg(miri)");
    let (out, dir) = base.capture(
        "core",
        &["--select=selected", "--stdlib-crate=core", "--allow-unstable-feature=lang_items"],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert_refused(&out, &dir, "tool_failed", "cannot be used with");
}

#[test]
fn stdlib_capture_normalizes_source_root_manifest_and_staged_includes() {
    let mut f = Fixture::new(
        "pub fn selected(x: u8) -> u8 { x }\n#[path = \"sub/m.rs\"]\npub mod sub;\n\
         pub const TXT: &str = include_str!(\"sub/inc.txt\");\n",
    );
    let sr_path = f.directory.path().canonicalize().unwrap();
    let (sub, sr) = (sr_path.join("src/sub"), sr_path.to_str().unwrap());
    std::fs::create_dir(&sub).unwrap();
    let (m_rs, inc_txt) = (sub.join("m.rs"), sub.join("inc.txt"));
    std::fs::write(&m_rs, "pub fn m() {}\n").unwrap();
    std::fs::write(&inc_txt, "staged-include").unwrap();

    // Missing include_str target from --source-file fails before capture.
    f.sources.push(m_rs);
    let (bad, bad_dir) = f.capture("session", &["--select=selected", "--source-root", sr]);
    assert_refused(&bad, &bad_dir, "unsupported", "undeclared compiler read");

    f.sources.push(inc_txt);
    let (ok, dir) = f.capture(
        "session",
        &[
            "--select=selected",
            "--edition=2021",
            "--cfg=custom_flag=\"v\"",
            "--env=CORE_ENV=ok",
            "--source-root",
            sr,
        ],
    );
    assert!(ok.status.success(), "{ok:?}");
    let cap = manifest(&dir);
    let cfg = &cap["configuration"];
    assert_eq!(cfg["crate_root"], "src/lib.rs");
    assert_eq!(cfg["edition"], "2021");
    assert_eq!(cfg["opt_level"], 0);
    assert_eq!(cfg["debug_assertions"], false);
    assert_eq!(cfg["overflow_checks"], false);
    assert_eq!(cfg["mir_preserve_ub"], true);
    assert_eq!(cfg["pointer_bits"], 64);
    assert_eq!(cfg["endian"], "little");
    assert_eq!(cfg["cfg"], serde_json::json!(["custom_flag=\"v\""]));
    assert_eq!(cfg["env"], serde_json::json!({ "CORE_ENV": "ok" }));
    assert_eq!(
        cfg["declared_source_files"],
        serde_json::json!(["src/lib.rs", "src/sub/inc.txt", "src/sub/m.rs"])
    );
    let files: Vec<_> =
        cap["source_files"].as_array().unwrap().iter().map(|v| &v["path"]).collect();
    assert_eq!(files, ["src/lib.rs", "src/sub/inc.txt", "src/sub/m.rs"]);
    assert_eq!(cap["compiler"]["commit"], "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1");
}
