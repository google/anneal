// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end producer/consumer parity tests tying `AnnealJniExtract.java`
//! directly to `anneal-ffi-check`'s `parse_jni_manifest_json` and `check_jni`.

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_ffi_check::{
    check_jni, extract_rust_jni_exports_from_source, parse_jni_manifest_json, DiagnosticCode,
    PanicStrategy,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn fixture_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/jni")
}

fn extractor_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../anneal-jni-extract/AnnealJniExtract.java")
}

fn jdk_major_version() -> Option<u32> {
    let out = Command::new("javac").arg("-version").output().ok()?;
    if !out.status.success() {
        return None;
    }
    let text = format!(
        "{} {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    // Parse `javac 27.0.1` or `javac 24` -> major version 27 / 24.
    let token =
        text.split_whitespace().find(|t| t.chars().next().is_some_and(|c| c.is_ascii_digit()))?;
    token.split('.').next()?.parse::<u32>().ok()
}

#[test]
fn golden_manifest_from_java_extractor_parses_and_checks_against_rust_exports() {
    let golden_path = fixture_dir().join("sample_bridge_manifest.json");
    let golden_json = fs::read_to_string(&golden_path).expect("read golden manifest");
    let manifest = parse_jni_manifest_json(&golden_json).expect("parse golden manifest");

    assert_eq!(manifest.classes.len(), 1);
    assert_eq!(manifest.classes[0].internal_name, "com/example/SampleBridge");
    assert_eq!(manifest.classes[0].super_name.as_deref(), Some("java/lang/Object"));
    assert_eq!(manifest.classes[0].fields.len(), 1);
    assert_eq!(manifest.classes[0].fields[0].name, "handle");
    assert_eq!(manifest.classes[0].fields[0].descriptor, "J");
    assert_eq!(manifest.native_methods.len(), 4);

    // Matching Rust source implementing all 4 native methods (static `version`,
    // non-overloaded `checkFlag` with `u8` for JNI `Z`, and both overloaded
    // `compute` long symbols) must pass end-to-end.
    let rust_ok = extract_rust_jni_exports_from_source(
        r#"
use jni::EnvUnowned;
use jni::objects::{JClass, JObject, JString};
use jni::sys::{jint, jlong};

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_version(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_checkFlag(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    code: jint,
) -> u8 {
    env.with_env(|_| Ok(u8::from(code != 0))).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_compute__I(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    x: jint,
) -> jlong {
    env.with_env(|_| Ok(x as jlong)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_compute__JLjava_lang_String_2(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    x: jlong,
    _label: JString<'_>,
) -> jlong {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "aarch64-none-linux-android21",
        PanicStrategy::Unwind,
    )
    .expect("extract matching Rust JNI source");

    let ok_out = check_jni(&manifest, Some(&rust_ok), None);
    assert!(
        ok_out.report.ok,
        "golden Java-extracted manifest must pass against matching Rust exports: {:?}",
        ok_out.report.diagnostics
    );

    // Negative control: returning Rust `bool` for JNI `Z` (`checkFlag`) fails
    // closed with `BoolU8Conflation`.
    let rust_bad = extract_rust_jni_exports_from_source(
        r#"
use jni::EnvUnowned;
use jni::objects::{JClass, JObject, JString};
use jni::sys::{jint, jlong};

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_version(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_checkFlag(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    code: jint,
) -> bool {
    env.with_env(|_| Ok(code != 0)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_compute__I(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    x: jint,
) -> jlong {
    env.with_env(|_| Ok(x as jlong)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_SampleBridge_compute__JLjava_lang_String_2(
    mut env: EnvUnowned<'_>,
    _obj: JObject<'_>,
    x: jlong,
    _label: JString<'_>,
) -> jlong {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "aarch64-none-linux-android21",
        PanicStrategy::Unwind,
    )
    .expect("extract bad Rust JNI source");

    let bad_out = check_jni(&manifest, Some(&rust_bad), None);
    assert!(!bad_out.report.ok);
    assert!(
        bad_out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::BoolU8Conflation),
        "expected BoolU8Conflation for bool return on JNI Z: {:?}",
        bad_out.report.diagnostics
    );
}

#[test]
#[ignore = "requires JDK 24+ (`javac`/`java`); not run in CI — invoke via `cargo test --manifest-path tools/anneal-cpp/Cargo.toml -p anneal-ffi-check --test jni_extract_e2e -- --ignored`"]
fn jdk24_live_java_extractor_matches_checked_in_golden_byte_for_byte() {
    let major = jdk_major_version()
        .expect("JDK 24+ `javac` is required to run ignored live AnnealJniExtract drift test");
    assert!(major >= 24, "JDK 24+ is required for java.lang.classfile (found javac {major})");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir =
        std::env::temp_dir().join(format!("anneal_jni_extract_e2e_{}_{}", std::process::id(), seq));
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let java_src = fixture_dir().join("SampleBridge.java");
    let compile =
        Command::new("javac").arg("-d").arg(&tmp_dir).arg(&java_src).output().expect("run javac");
    assert!(compile.status.success(), "javac failed: {}", String::from_utf8_lossy(&compile.stderr));

    let class_file = tmp_dir.join("com/example/SampleBridge.class");
    let out_manifest = tmp_dir.join("extracted.json");
    let extract = Command::new("java")
        .arg(extractor_path())
        .arg("--output")
        .arg(&out_manifest)
        .arg(&class_file)
        .output()
        .expect("run AnnealJniExtract.java");
    assert!(
        extract.status.success(),
        "AnnealJniExtract.java failed: {}",
        String::from_utf8_lossy(&extract.stderr)
    );

    let live_json = fs::read_to_string(&out_manifest).expect("read extracted manifest");
    let golden_json =
        fs::read_to_string(fixture_dir().join("sample_bridge_manifest.json")).expect("read golden");
    assert_eq!(
        live_json, golden_json,
        "live AnnealJniExtract.java output drifted from checked-in sample_bridge_manifest.json"
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}
