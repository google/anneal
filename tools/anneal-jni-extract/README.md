<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-jni-extract`: JVM Bytecode JNI Manifest Extractor

> [!NOTE]
> **Experimental / unbridged prototype:** `anneal-jni-extract` is an excluded
> host tool outside Anneal's Rust verifier TCB.

`AnnealJniExtract.java` is a zero-dependency Java extractor built on OpenJDK
`java.lang.classfile` (JEP 484, JDK 24+). It inspects compiled `.class` and
`.jar` inputs and emits a deterministic `jni_manifest.json`
(`schema_version: 1`) document consumed by
[`anneal-ffi-check --jni`](../anneal-cpp/ffi-check/README.md).

## Usage

```text
java tools/anneal-jni-extract/AnnealJniExtract.java \
  [--output jni_manifest.json] [--release N] <input.class|input.jar>...
```

Exit codes: `0` on success, `1` on usage, I/O, multi-release JAR without
`--release`, unpaired UTF-16 surrogate, or malformed-classfile error.

## Extracted Facts (`jni_manifest.json` Schema v1)

- **`classes[]`**: Every parsed class's `internal_name`, `super_name` (or
  `null` for `java/lang/Object`), sorted `interfaces[]`, class-level `@Keep` /
  `@UsedByNative` / `@CalledByNative` / `@AccessedByNative` annotations,
  `has_kotlin_metadata`, and full sorted `methods[]` and `fields[]` tables for
  static `FindClass`, `Get{,Static}MethodID`, `Get{,Static}FieldID`, and
  `LazyGet` validation (including inherited member resolution).
- **`native_methods[]`**: Every `ACC_NATIVE` method with `class_internal_name`,
  `method_name`, `jvm_descriptor`, `is_static` (pinning JNI parameter 1 to
  `jclass` vs `jobject`), `is_overloaded`, canonical JNI Specification §2
  `jni_short_symbol` and `jni_long_symbol` (UTF-16 code-unit escaping;
  always emitted even when a component places `0`–`3` after a `_` separator so
  `RegisterNatives`-bound classes extract cleanly, leaving HotSpot static
  `Java_*` binding checks to `anneal-ffi-check --jni`), merged
  `keep_annotations`, and `kotlin_nonnull_hints` (0-based non-null parameter
  indices).

## Verification Scope

`AnnealJniExtract.java` and its checked-in golden fixture
(`tools/anneal-cpp/ffi-check/tests/fixtures/jni/sample_bridge_manifest.json`)
are not yet compiled or executed in CI (the CI container does not bundle a
JDK 24+, and `tools/anneal-jni-extract/` is outside `tools-anneal-cpp` CI check
inputs). CI always parses and cross-checks the checked-in golden fixture via
`tests/jni_extract_e2e.rs`; to run the live JDK 24+ extractor drift test
locally, invoke:

```text
cargo test --manifest-path tools/anneal-cpp/Cargo.toml \
  -p anneal-ffi-check --test jni_extract_e2e -- --ignored
```
