// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

fn raw_cap(src: &str, crate_name: &str, extra: &[&str]) -> (Fixture, Output, PathBuf) {
    let mut f = Fixture::new(src);
    let (out, dir) = f.capture(crate_name, extra);
    (f, out, dir)
}

#[test]
fn stdlib_capability_cli_cfgs_crate_types_and_ordering_shapes() {
    // Reject invalid `--stdlib-crate` values and feature-flag conflict.
    for extra in [
        &["--select=selected", "--stdlib-crate=alloc"][..],
        &["--select=selected", "--stdlib-crate=std"][..],
        &["--select=selected", "--stdlib-crate="][..],
        &["--select=selected", "--stdlib-crate=core", "--allow-unstable-feature=auto_traits"][..],
    ] {
        let (_f, out, dir) = raw_cap(NO_CORE, "core", extra);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert_eq!(status(&out)["status"], "tool_failed", "{out:?}");
        assert!(std::fs::symlink_metadata(dir.join("capture.json")).is_err());
    }

    // Refuse `cfg(miri="1")` and `--overflow-checks` under `--stdlib-crate`.
    for flag in ["--cfg=miri=\"1\"", "--overflow-checks"] {
        let (_f, out, dir) =
            raw_cap(NO_CORE, "core", &["--select=selected", "--stdlib-crate=core", flag]);
        let needle = if flag == "--overflow-checks" { "overflow checks" } else { "cfg(miri)" };
        assert_refused(&out, &dir, "unsupported", needle);
    }

    // Admit top-level `#![crate_type = "rlib"]`; reject non-lib / cfg_attr.
    let rlib_src = format!("#![crate_type = \"rlib\"]\n{NO_CORE}");
    let (_ok_f, ok_rlib, _) =
        raw_cap(&rlib_src, "core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(ok_rlib.status.success(), "{ok_rlib:?}");
    for attr in ["#![crate_type = \"bin\"]", "#![cfg_attr(all(), crate_type = \"lib\")]"] {
        let s = format!("{attr}\n{NO_CORE}");
        let (_bad_f, bad_ct, dir) =
            raw_cap(&s, "core", &["--select=selected", "--stdlib-crate=core"]);
        assert_refused(&bad_ct, &dir, "unsupported", "#![crate_type]");
    }

    // Refuse invalid `Ordering` lang-item shapes beyond discriminant values.
    let ordering_bad = [
        "#[lang = \"Ordering\"] #[repr(u8)] \
         pub enum Ordering { Less = 0xff, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(C)] \
         pub enum Ordering { Less = 0xff, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8, align(4))] \
         pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8)] \
         pub enum Ordering { Less(u8) = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8)] \
         pub enum Ordering { Small = 0xff_u8 as i8, Equal = 0, Greater = 1 }",
        "#[lang = \"Ordering\"] #[repr(i8)] pub enum Ordering { Less = 0xff_u8 as i8, Equal = 0 }",
    ];
    for def in ordering_bad {
        let s = format!("{NO_CORE}{def}\n");
        let (_bad_f, bad_o, dir) =
            raw_cap(&s, "core", &["--select=selected", "--stdlib-crate=core"]);
        assert_refused(&bad_o, &dir, "unsupported", "does not have the modeled shape");
    }

    // `#[panic_handler]` on `bin` passes selected scope, fails whole-crate.
    let bin_src = "#![no_std]\n#![no_main]\n#[panic_handler]\n\
        fn p(_: &core::panic::PanicInfo) -> ! { loop {} }\npub fn main() {}\n";
    let (_ok_bin_f, ok_bin, ok_dir) =
        raw_cap(bin_src, "app", &["--crate-type=bin", "--panic=abort", "--select=main"]);
    assert!(ok_bin.status.success(), "{ok_bin:?}");
    assert_eq!(manifest(&ok_dir)["program"]["has_local_panic_handler"], true);
    let (_bad_bin_f, bad_bin, bad_dir) =
        raw_cap(bin_src, "app", &["--crate-type=bin", "--panic=abort", "--scope=crate"]);
    assert_refused(&bad_bin, &bad_dir, "unsupported", "crate-local language item");
}

#[test]
fn feature_allowlist_hard_bans_root_attrs_and_stabilized_lang_edges() {
    // Reject invalid `--allow-unstable-feature` identifiers before rustc runs.
    for bad in ["bad-name", "1bad"] {
        let flag = format!("--allow-unstable-feature={bad}");
        let (_f, bad_name, dir) =
            raw_cap("pub fn selected() {}\n", "s", &["--select=selected", &flag]);
        assert_eq!(bad_name.status.code(), Some(2), "{bad_name:?}");
        assert!(std::fs::symlink_metadata(dir.join("capture.json")).is_err());
    }

    // Reject hard-banned features (`rustc_private`, `rustc_*`, etc.).
    for feat in ["rustc_private", "rustc_attrs", "ergonomic_clones", "lang_items"] {
        let flag = format!("--allow-unstable-feature={feat}");
        let (_f, out, dir) = raw_cap("pub fn selected() {}\n", "s", &["--select=selected", &flag]);
        assert_refused(&out, &dir, "unsupported", "cannot be allowed during capture");
    }

    // Disallowed features emit sorted, deduplicated refusals + clone note.
    let multi = "#![feature(specialization)]\n\
        #![feature(ergonomic_clones, custom_mir, specialization)]\npub fn selected() {}\n";
    let (_mf, out_m, dir_m) = raw_cap(multi, "s", &["--select=selected"]);
    assert_refused(
        &out_m,
        &dir_m,
        "unsupported",
        "#![feature(custom_mir, ergonomic_clones, specialization)]",
    );
    assert!(String::from_utf8_lossy(&out_m.stdout).contains("optimize_use_clone"));

    // Guard `rustc_private`, `unsafe(...)`, and unparsed `cfg_attr`.
    for (src, needle) in [
        (
            "#![feature(rustc_private)]\npub fn selected() {}\n",
            "#![feature(rustc_private)] is unsupported",
        ),
        (
            "#![cfg_attr(all(), unsafe(feature(rustc_private)))]\npub fn selected() {}\n",
            "#![feature(rustc_private)] is unsupported",
        ),
        (
            "#![cfg_attr(all(), doc = include_str!(\"lib.rs\"))]\npub fn selected() {}\n",
            "unparsed (such as non-literal) arguments",
        ),
    ] {
        let (_f, out, dir) = raw_cap(src, "s", &["--select=selected"]);
        assert_refused(&out, &dir, "unsupported", needle);
    }

    // Check active/inactive `cfg_attr` and stabilized `doc_alias` asymmetry.
    let inactive_s = format!("#![cfg_attr(any(), feature(custom_mir))]\n{NO_CORE}");
    let (_inf, inactive_ok, _) =
        raw_cap(&inactive_s, "core", &["--select=selected", "--stdlib-crate=core"]);
    assert!(inactive_ok.status.success(), "{inactive_ok:?}");
    let active_s = format!("#![cfg_attr(all(), feature(custom_mir))]\n{NO_CORE}");
    let (_af, active_bad, dir_ab) =
        raw_cap(&active_s, "core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&active_bad, &dir_ab, "unsupported", "custom_mir");

    let (_norm_f, norm_stab, norm_dir) = raw_cap(
        "#![allow(stable_features)]\n#![feature(doc_alias)]\npub fn selected() {}\n",
        "s",
        &["--select=selected"],
    );
    assert!(norm_stab.status.success(), "{norm_stab:?}");
    assert_eq!(
        manifest(&norm_dir)["configuration"]["stabilized_features_present"],
        serde_json::json!(["doc_alias"])
    );

    let core_doc = format!("#![feature(doc_alias)]\n{NO_CORE}");
    let (_cf, core_stab, core_dir) =
        raw_cap(&core_doc, "core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&core_stab, &core_dir, "unsupported", "pinned --stdlib-crate core allowlist");

    let core_gce_s = format!("#![feature(generic_const_exprs)]\n{NO_CORE}");
    let (_gf, core_gce, gce_dir) =
        raw_cap(&core_gce_s, "core", &["--select=selected", "--stdlib-crate=core"]);
    assert_refused(&core_gce, &gce_dir, "unsupported", "pinned --stdlib-crate core allowlist");
}

#[test]
fn declared_source_namespace_include_bytes_mod_and_symlinks() {
    // Undeclared `include_bytes!` fails; declared logs `read_kind == "binary"`.
    let mut bin_fix =
        Fixture::new("pub fn b() -> u8 { include_bytes!(\"../extra/data.bin\")[0] }\n");
    let data_p = bin_fix.directory.path().canonicalize().unwrap().join("extra/data.bin");
    std::fs::create_dir_all(data_p.parent().unwrap()).unwrap();
    std::fs::write(&data_p, [42u8, 7u8]).unwrap();
    let (out_u, dir_u) = bin_fix.capture("s", &["--select=b"]);
    assert_refused(&out_u, &dir_u, "unsupported", "undeclared compiler read");

    bin_fix.sources.push(data_p.clone());
    let (out_d, dir_d) = bin_fix.capture("s", &["--select=b"]);
    assert!(out_d.status.success(), "{out_d:?}");
    let files = manifest(&dir_d)["source_files"].as_array().unwrap().clone();
    assert!(
        files.iter().any(|f| f["path"] == data_p.to_str().unwrap() && f["read_kind"] == "binary"),
        "{files:?}"
    );

    // Undeclared ambient `src/sub.rs` is hidden (`E0583`) and refused on read.
    let mut mod_fix = Fixture::new("mod sub;\npub fn selected() -> u8 { sub::val() }\n");
    let sub_p = mod_fix.root.parent().unwrap().join("sub.rs");
    std::fs::write(&sub_p, "pub fn val() -> u8 { 5 }\n").unwrap();
    let (out_m, dir_m) = mod_fix.capture("s", &["--select=selected"]);
    assert_refused(&out_m, &dir_m, "compiler_failed", "rustc rejected");
    assert!(String::from_utf8_lossy(&out_m.stderr).contains("E0583"), "{out_m:?}");

    mod_fix.sources.push(sub_p.clone());
    let (out_m_ok, dir_m_ok) = mod_fix.capture("s", &["--select=selected"]);
    assert!(out_m_ok.status.success(), "{out_m_ok:?}");
    let m_files = manifest(&dir_m_ok)["source_files"].as_array().unwrap().clone();
    assert!(
        m_files.iter().any(|f| f["path"] == sub_p.to_str().unwrap() && f["read_kind"] == "text"),
        "{m_files:?}"
    );

    // Undeclared symlink alias to a declared file stays invisible; shared
    // symlinked ancestor resolves `--crate-root` and `--source-file` together.
    #[cfg(unix)]
    {
        let mut sym_fix =
            Fixture::new("pub const S: &str = include_str!(\"alias.rs\");\npub fn selected() {}\n");
        let real_p = sym_fix.root.parent().unwrap().join("real.rs");
        let alias_p = sym_fix.root.parent().unwrap().join("alias.rs");
        std::fs::write(&real_p, "ok").unwrap();
        std::os::unix::fs::symlink(&real_p, &alias_p).unwrap();
        sym_fix.sources.push(real_p);
        let (out_a, dir_a) = sym_fix.capture("s", &["--select=selected"]);
        assert_refused(&out_a, &dir_a, "unsupported", "undeclared compiler read");

        let mut dir_fix = Fixture::new("mod sub;\npub fn selected() -> u8 { sub::val() }\n");
        let snap = dir_fix.directory.path().canonicalize().unwrap().join("snap");
        std::fs::create_dir_all(snap.join("src")).unwrap();
        let snap_root = snap.join("src/lib.rs");
        let snap_sub = snap.join("src/sub.rs");
        std::fs::write(&snap_root, "mod sub;\npub fn selected() -> u8 { sub::val() }\n").unwrap();
        std::fs::write(&snap_sub, "pub fn val() -> u8 { 9 }\n").unwrap();
        let link = dir_fix.directory.path().canonicalize().unwrap().join("current");
        std::os::unix::fs::symlink(&snap, &link).unwrap();
        dir_fix.root = link.join("src/lib.rs");
        dir_fix.sources = vec![dir_fix.root.clone(), link.join("src/sub.rs")];
        let (out_s, dir_s) = dir_fix.capture("s", &["--select=selected"]);
        assert!(out_s.status.success(), "{out_s:?}");
        let s_files = manifest(&dir_s)["source_files"].as_array().unwrap().clone();
        assert!(
            s_files
                .iter()
                .any(|f| f["path"] == snap_sub.to_str().unwrap() && f["read_kind"] == "text"),
            "{s_files:?}"
        );
    }
}
