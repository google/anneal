// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Stdlib feature-filtered and constant-item Phase-0 capture tripwire tests.

use super::*;

#[test]
fn stdlib_core_crate_tripwire_observes_unstable_features_without_manifest_taint() {
    let stdlib_source = br#"#![feature(no_core, lang_items, f16)]
#![no_core]
#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}
impl Copy for u8 {}
pub fn selected(x: u8) -> u8 { x }
"#;

    // Baseline `--stdlib-crate=core` capture succeeds while keeping
    // normal-crate manifest feature taint fields empty/omitted.
    let baseline = CaptureFixture::new(stdlib_source);
    let baseline_out = baseline
        .command_for_crate("core")
        .args(["--select=selected", "--stdlib-crate=core"])
        .output()
        .unwrap();
    assert!(baseline_out.status.success(), "{baseline_out:?}");
    assert_eq!(parse_status(&baseline_out)["status"], "captured");
    let baseline_cfg = &baseline.manifest()["configuration"];
    assert_eq!(baseline_cfg["stdlib_crate"], "core");
    for key in [
        "observed_unstable_features",
        "incomplete_observed_unstable_features",
        "stabilized_features_present",
    ] {
        assert!(baseline_cfg.get(key).is_none(), "unexpected stdlib manifest key {key}");
    }

    // Setting only the feature filter without activating the crate selftest
    // trigger has no effect.
    let filter_only = CaptureFixture::new(stdlib_source);
    let filter_only_out = filter_only
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f16",
        ])
        .output()
        .unwrap();
    assert!(filter_only_out.status.success(), "{filter_only_out:?}");
    assert_eq!(parse_status(&filter_only_out)["status"], "captured");

    // Activating the crate-level selftest filtered on an unstable feature
    // enabled by `--stdlib-crate=core` (`f16`) fails closed with zero
    // artifacts, proving `CrateFacts.observed_unstable_features` is populated
    // under stdlib captures.
    let tripped = CaptureFixture::new(stdlib_source);
    let tripped_out = tripped
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f16",
        ])
        .output()
        .unwrap();
    assert_eq!(tripped_out.status.code(), Some(1), "{tripped_out:?}");
    let failure = parse_status(&tripped_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let diag = failure["diagnostics"][0].as_str().unwrap_or_default();
    assert!(
        diag.contains("[PHASE0_TRIPWIRE:ITREE-DEMO_CRATE-000000000001]"),
        "expected structured stdlib crate-hook tripwire tag, got: {diag}"
    );
    tripped.assert_no_capture_artifacts();

    // Filtering the same crate-level selftest on an allowed `core` feature not
    // enabled by the fixture (`adt_const_params`) admits capture while keeping
    // manifest feature taint fields empty.
    let non_matching = CaptureFixture::new(stdlib_source);
    let non_matching_out = non_matching
        .command_for_crate("core")
        .args([
            "--select=selected",
            "--stdlib-crate=core",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=adt_const_params",
        ])
        .output()
        .unwrap();
    assert!(non_matching_out.status.success(), "{non_matching_out:?}");
    assert_eq!(parse_status(&non_matching_out)["status"], "captured");
    let non_matching_cfg = &non_matching.manifest()["configuration"];
    assert_eq!(non_matching_cfg["stdlib_crate"], "core");
    for key in [
        "observed_unstable_features",
        "incomplete_observed_unstable_features",
        "stabilized_features_present",
    ] {
        assert!(non_matching_cfg.get(key).is_none(), "unexpected stdlib manifest key {key}");
    }
}

#[test]
fn whole_crate_const_assoc_const_and_anon_const_hit_body_tripwire() {
    let const_only_source = br#"
pub const NAMED_SUM: u32 = 1 + 2;

pub enum Tag {
    A = 1 + 1,
}

pub trait ValueProvider {
    const ASSOC_VAL: u32;
}

impl ValueProvider for Tag {
    const ASSOC_VAL: u32 = 3 + 4;
}

pub fn use_arr() -> [u8; 2 + 2] {
    [0; 2 + 2]
}
"#;
    let baseline = CaptureFixture::new(const_only_source);
    let ok_out = baseline.command().arg("--scope=crate").output().unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    assert_eq!(parse_status(&ok_out)["status"], "captured");

    // Under `--scope=crate` with an active per-body tripwire, `Const`,
    // `AssocConst`, and `AnonConst` CTFE MIR items must each enter
    // `unsupported` with `[PHASE0_TRIPWIRE:...]` alongside callable items.
    let tripped = CaptureFixture::new(const_only_source);
    let tripped_out = tripped
        .command()
        .args(["--scope=crate", "--env", "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO-000000000001"])
        .output()
        .unwrap();
    assert_eq!(tripped_out.status.code(), Some(1), "{tripped_out:?}");
    let failure = parse_status(&tripped_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let unsupported = failure["unsupported"].as_array().expect("unsupported items array");
    for expected_path_substr in ["NAMED_SUM", "ASSOC_VAL", "{constant#"] {
        let matched = unsupported
            .iter()
            .find(|item| item["path"].as_str().is_some_and(|p| p.contains(expected_path_substr)));
        let item = matched.unwrap_or_else(|| {
            panic!("missing constant MIR refusal for {expected_path_substr:?} in {failure}")
        });
        let reason = item["reason"].as_str().unwrap_or_default();
        assert!(
            reason.contains("[PHASE0_TRIPWIRE:ITREE-DEMO-000000000001]"),
            "expected structured tripwire tag on constant MIR item {item}, got: {reason}"
        );
    }
    tripped.assert_no_capture_artifacts();
}

const CORE_LANG: &str = "#![no_core]\n#[lang=\"pointee_sized\"] pub trait P {}\n#[lang=\"meta_sized\"] pub trait M: P {}\n#[lang=\"sized\"] pub trait S: M {}\n#[lang=\"copy\"] pub trait C {}\nimpl C for u8 {}\n";

fn assert_refused(krate: &str, src: &[u8], args: &[&str], in_items: bool, want: &str) {
    let f = CaptureFixture::new(src);
    let out = f.command_for_crate(krate).args(args).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{want}: {out:?}");
    let v = parse_status(&out);
    assert_eq!(v["status"], "unsupported", "{want}: {v}");
    let hit = if in_items {
        v["unsupported"].as_array().is_some_and(|xs| {
            xs.iter().any(|u| u["reason"].as_str().is_some_and(|r| r.contains(want)))
        })
    } else {
        v["diagnostics"][0].as_str().is_some_and(|d| d.contains(want))
    };
    assert!(hit, "missing {want:?} in {v}");
    f.assert_no_capture_artifacts();
}

// Stdlib capability invariants, Ordering shape checks, feature policy gates,
// overflow/Assert prohibitions, and PanicImpl rules on normal vs core crates.
#[test]
fn stdlib_capability_ordering_feature_and_lang_item_gates() {
    let mk = |f: &str, e: &str| {
        format!("#![feature(no_core,lang_items{f})]\n{CORE_LANG}{e}pub fn s(x:u8)->u8{{x}}\n")
    };
    let ord = |r: &str, g: &str| {
        format!(
            "#[lang=\"Ordering\"]#[repr({r})]pub enum O{{Less=0xff_u8 as i8,Equal=0,Greater{g}}}\n"
        )
    };
    let sel: &[&str] = &["--select=s", "--stdlib-crate=core"];
    let pos = CaptureFixture::new(mk("", &ord("i8", "=1")).as_bytes());
    let pos_out = pos.command_for_crate("core").args(sel).output().unwrap();
    assert!(pos_out.status.success(), "{pos_out:?}");
    assert_eq!(parse_status(&pos_out)["status"], "captured");
    let bare = mk("", "");
    let bin = bare.replacen("#![no_core]", "#![no_main]\n#![no_core]", 1);
    let pan =
        "#![no_std]\n#[panic_handler] fn p(_:&core::panic::PanicInfo)->!{loop{}}\npub fn s(){}";
    for (k, s, a, w) in [
        ("bad", bare.as_str(), sel, "crate name bad"),
        ("core", &bin, &["--select=s", "--crate-type=bin", "--stdlib-crate=core"], "library"),
        ("core", &bare, &["--scope=crate", "--stdlib-crate=core"], "selected roots"),
        ("core", "pub fn s(x:u8)->u8{x}", sel, "no other crate"),
        ("core", &mk("", &ord("i8,align(2)", "=1")), sel, "Ordering"),
        ("core", &mk("", &ord("i8", "=2")), sel, "Ordering"),
        ("core", &mk("", &ord("i8", "(u8)")), sel, "Ordering"),
        ("core", &mk(",ergonomic_clones", ""), sel, "optimize_use_clone"),
        ("core", &mk(",doc_alias", ""), sel, "doc_alias"),
        ("core", &bare, &["--select=s", "--stdlib-crate=core", "--overflow-checks"], "overflow"),
        ("demo", pan, &["--select=s"], "PanicImpl"),
    ] {
        assert_refused(k, s.as_bytes(), a, false, w);
    }
}

// Whole-crate constant HIR safety, pure-value type admission, and unselected
// CTFE static-reference refusal checks.
#[test]
fn whole_crate_const_safety_shapes_and_tripwire_filters() {
    let ok =
        CaptureFixture::new(b"pub const Z:()=();pub const P:(u8,bool)=(1,true);pub fn g()->u8{1}");
    let ok_out = ok.command().arg("--scope=crate").output().unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    assert_eq!(parse_status(&ok_out)["status"], "captured");

    let sc: &[&str] = &["--scope=crate"];
    for (s, a, items, w) in [
        ("pub const U:u32=unsafe{1};", sc, true, "unsafe blocks"),
        ("const fn k()->usize{1} pub fn g()->[u8;k()]{[0;1]}", sc, true, "calls"),
        ("pub fn g()->[u8;{let _=||1usize;1}]{[0;1]}", sc, true, "closures"),
        ("pub fn g()->[u8;{struct S;1}]{[0;1]}", sc, true, "nested items"),
        ("pub const F:f32=1.0;", sc, true, "unsupported constant type"),
        (
            "pub static S:u8=7;pub const R:&u8=&S;pub fn g()->u8{1}",
            &["--select=g"],
            false,
            "static",
        ),
    ] {
        assert_refused("demo", s.as_bytes(), a, items, w);
    }
}
