<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-ffi-check`

Fail-closed C/C++ to Rust and JNI (Java/C++/Rust) foreign-function interface
layout, signature, calling-convention, ABI-passing, receiver, lookup, and
panic-strategy parity checker in the `tools/anneal-cpp` workspace.

## Usage

```text
anneal-ffi-check --cpp-bundle BUNDLE.json \
  [--rust-ffi RUST_FFI.json] [--rust-type-sizes SIZES.txt] \
  [--map RUST=CPP]... [--format human|json] \
  [--emit-lean OUT.lean|-] [--lean-namespace NS] \
  [--emit-c-asserts OUT.h|-]

anneal-ffi-check --jni --jni-manifest MANIFEST.json \
  [--rust-jni-exports RUST_JNI.json] \
  [--rust-jni-src FILE.rs --target-triple TRIPLE \
   --panic-strategy unwind|abort|immediate-abort] \
  [--cpp-bundle BUNDLE.json] [--manifest-only] [--format human|json]
```

Exit codes: `0` when all checks pass, `1` on usage/IO/parse/schema errors, and
`2` when one or more FFI parity violations are detected.

## Inputs

- `--cpp-bundle`: `RawCppBundle` (schema v1) JSON emitted by
  `anneal-clang-dump`.
- `--rust-ffi`: compact `schema_version: 1` JSON descriptor (for example,
  emitted by a compile-time `const { size_of / align_of / offset_of! }` probe)
  providing `target_triple`, `pointer_width_bits`, `c_char_is_signed`, optional
  `c_long_bits`, optional `panic_strategy` (`"unwind"` | `"abort"` |
  `"immediate-abort"`), `records`, `enums`, and `functions` (each export may
  carry an optional `panic_analysis` object).
- `--rust-type-sizes`: raw `rustc -Z print-type-sizes` output. When paired with
  `--rust-ffi`, every record, field offset/size, enum width, and rustc padding
  span is cross-verified against the compiler output. In standalone mode
  (without `--rust-ffi`), layout and padding checks run, while unattested facts
  (`#[repr(C)]`, target policy, `is_packed`, and field types) fail closed.
- `--jni`: enables JNI parity mode (mutually exclusive with `--rust-ffi`,
  `--rust-type-sizes`, `--map`, `--emit-lean`, and `--emit-c-asserts`).
- `--jni-manifest`: `jni_manifest.json` (`schema_version: 1`) emitted by
  `tools/anneal-jni-extract/AnnealJniExtract.java` from compiled `.class`/`.jar`
  bytecode. Note that `AnnealJniExtract.java` and its live JDK 24+ drift check
  against `tests/fixtures/jni/sample_bridge_manifest.json` are not yet compiled
  or executed in CI (only the checked-in golden fixture is parsed and verified
  in CI; invoke the ignored live test locally with JDK 24+ via
  `cargo test -p anneal-ffi-check --test jni_extract_e2e -- --ignored`).
- `--rust-jni-exports`: compiler-expanded `rust_jni_exports.json`
  (`schema_version: 1`) describing Rust JNI exports, panic analysis, lookups,
  and dynamic registrations (mutually exclusive with `--rust-jni-src`; see
  schema below — no in-tree compiler producer emits this format yet).
- `--rust-jni-src`: single-file Rust JNI source file parsed directly when
  `--rust-jni-exports` is not used (requires `--target-triple` and
  `--panic-strategy`).
- `--target-triple`: Rust/Clang target triple for `--rust-jni-src` (e.g.,
  `aarch64-linux-android`, `aarch64-none-linux-android21`,
  `x86_64-unknown-linux-gnu`).
- `--panic-strategy`: Rust panic strategy for `--rust-jni-src` (`unwind`,
  `abort`, or `immediate-abort`).
- `--manifest-only`: validates `jni_manifest.json` structure, descriptors, and
  JNI Spec §2 mangling without requiring Rust or C/C++ native inputs.

### `rust_jni_exports.json` Schema (`schema_version: 1`)

No in-tree compiler producer emits `rust_jni_exports.json` yet; the schema is
accepted today for external compiler-expanded descriptors and test fixtures:

- `schema_version` (`1`, required), `target_triple` (string, required),
  `panic_strategy` (`"unwind"` | `"abort"` | `"immediate-abort"`, required),
  `jboolean_is_u8` (optional bool; required `true` to accept `jboolean`
  spellings for JNI `Z` because `jni-sys >= 0.4` aliases `jboolean = bool`).
- `exports[]` (required array): each object specifies `rust_name` (required),
  optional `export_symbol` (defaults to `rust_name`), `abi` (`"system"`, `"C"`,
  `"system-unwind"`, `"C-unwind"`, etc., required), `env_param` (required —
  spell raw `jni-sys` pointers as `*mut jni_sys::JNIEnv` or `*mut JNIEnv` and
  safe wrappers as `EnvUnowned` / `JNIEnv`, while raw by-value
  `jni_sys::JNIEnv` / `jni::sys::JNIEnv` and `*mut jni::JNIEnv` are rejected),
  `receiver_param` (`"jclass"` / `"JClass"` or `"jobject"` / `"JObject"`,
  required), `params[]` (`{ "name", "ty" }`, required), `return_ty` (required;
  use `"void"` for `()`), optional `panic_analysis` (`guard`,
  `has_fallible_outside_guard`, `has_reachable_panic`, `panic_sites`), and
  optional `lookups[]`.
- `registrations[]` (optional array): static or dynamic `RegisterNatives`
  entries (`class_name`, `source_function`, `is_dynamic`,
  `methods: [{ name, signature, fn_ptr }]`).

## Enforced Invariants

- **Aggregate geometry & padding:** `#[repr(C)]`, exact `size_bytes`,
  `align_bytes`, `is_packed`, `is_union`, field `offset_bits`, bitfield and
  unsupported-type rejection, and interval-based interior/tail padding coverage
  requiring `MaybeUninit<u8>` fields or bounded, non-overlapping
  `unread_padding_ranges`.
- **Scalar, pointer & enum parity:** `c_char` signedness, `bool` vs `u8`
  conflation, LP64/LLP64/ILP32 `c_long` widths (checked against
  `lang_policy.c_long_bits` when present), pointer `const`/nullability
  symmetry, bundle-attested `enums[]` width/signedness/discriminant parity,
  typed enum-vs-integer and cross-enum drift rejection (supporting both closed
  Rust `enum`, which requires attested `discriminants` parity against
  `RawCppBundle.enums[].enumerators`, and transparent `c_enum` bindings marked
  `is_transparent_wrapper: true` and cross-checked as `Struct` in
  `--rust-type-sizes`), rejection of C++ `bool`-backed enums
  (`underlying_is_bool` / `c_spelling` of `"bool"`/`"_Bool"`), and fail-closed
  rejection of bare Rust `enum` bindings over unrestricted C integers.
- **Calling convention, direction, ABI passing, unwind safety, and
  `const`-consistency:** `direction: import | export` (default `import`),
  `is_extern_c`, exact linker symbol parity (catching `__asm__` redirects),
  free C functions, `is_variadic`, fail-closed rejection of unprototyped C
  declarations (`has_prototype: false` / `FunctionNoProtoType`), checked layout
  presence for by-value records, System V AMD64 `indirect`/`byval`/`sret`
  classification (including transitively unaligned packed subobjects),
  `extend_int` sign/zero-extension parity, and rejection of polymorphic,
  non-trivially-destructible, non-trivially-copyable, or inherited C++ records
  passed by value.
  - For `import`: transitive in-TU call-graph unwind attestation
    (`exceptions_enabled == false`, `is_definition == true`, `body_stmt`
    present, and zero declaration-only, indirect, virtual, or unmodeled
    reachable callees for `extern "C"`, or `extern "C-unwind"`).
  - For `export`: requires a C/C++ header declaration (`is_definition == false`,
    `has_prototype == true` for C exports; omitted `has_prototype` is accepted
    only in C++ where declarations always carry prototypes), refuses C-variadic
    exports, admits `extern "C"` and (on Linux/Android) `extern "system"`, and
    refuses `extern "C-unwind"` / `extern "system-unwind"` exports fail-closed.
    When both `panic_strategy` (`unwind`, `abort`, or `immediate-abort`) and
    `panic_analysis` are provided, enforces panic-strategy-aware export checks;
    when `panic_strategy` is set without `panic_analysis`, every export fails
    closed as unattested (`MissingPanicGuard` under `unwind`,
    `PanicFreedomUnattested` under `abort`/`immediate-abort`); when
    `panic_analysis` is provided without a top-level `panic_strategy`, checking
    fails closed with `MissingAbiField`.
    Enforces `const`-consistency (`safety_pre_requires_write` fails if the C/C++
    prototype declares `const`) and emits non-fatal disclosure warnings for
    extra-validity-bearing export parameters (top-level closed `enum`, plus
    `bool` and non-null references at top level, inside by-value `#[repr(C)]`
    aggregates, and behind non-null references; closed `enum` in struct fields,
    pointees, and C-produced import returns remains fail-closed with
    `EnumValidityUnverified`) with an explicit caveat that non-flagged
    parameters still require baseline byte initialization.
- **JNI parity mode (`--jni`):** cross-checks `jni_manifest.json` (emitted by
  [`anneal-jni-extract`](../../anneal-jni-extract/README.md)) together with
  optional `rust_jni_exports.json` (or `--rust-jni-src` source extraction) and
  optional `RawCppBundle` (`RegisterNatives` and `FindClass` /
  `Get{,Static}{Method,Field}ID` / `LazyGet` lookups):
  - Enforces JNI Specification §2 short and overloaded long symbol mangling
    (failing closed when an overloaded `ACC_NATIVE` method binds only its short
    symbol) and flags orphan `Java_*` exports and missing native bindings.
  - Enforces parameter 0 (`JNIEnv` / `EnvUnowned`) and parameter 1 receiver
    parity (`is_static` pins `jclass` vs `jobject`), parameter/return type
    parity, and rejects Rust `bool` / C `_Bool` conflation with JNI `Z`
    (`u8` is always accepted on Rust exports; `jboolean` requires
    `"jboolean_is_u8": true` attestation in `rust_jni_exports.json` because
    `jni-sys >= 0.4` aliases `pub type jboolean = bool`). In `--rust-jni-src`
    mode, `#[jni_mangle(...)]` and any non-allowlisted attribute (anything
    outside inert built-ins such as `no_mangle`, `export_name`, lint/doc/inline
    attributes, `link_section`, and `rustfmt::*`/`clippy::*`) on an exported
    function or enclosing item containing export or registration tokens fail
    closed with an unsupported-attribute error (use compiler-expanded
    `--rust-jni-exports` or explicit `#[no_mangle]` / `#[export_name = "..."]`
    exports).
  - Admits `extern "system"` (and `"C"`) on Linux and Android targets while
    refusing `extern "system-unwind"` / `extern "C-unwind"` exports.
  - Applies panic-strategy-aware checks: under `-Cpanic=unwind`, requires
    `EnvUnowned::with_env` or `std::panic::catch_unwind` dominance (explicitly
    rejecting `EnvUnowned::with_env_no_catch` and fallible operations outside
    the guard) unless `has_reachable_panic: false` is attested; under
    `-Cpanic=abort` or `-Cpanic=immediate-abort`, never certifies abort-DoS
    freedom from runtime-inert catching guards and requires attested
    panic-freedom while still flagging `with_env_no_catch`. For defined C/C++
    JNI functions, enforces `-fno-exceptions` and walks the transitive in-TU
    call graph (failing closed on missing `body_stmt`, declaration-only or
    unresolved callees, and indirect/virtual non-JNI calls while treating
    `JNIEnv*`/`JavaVM*` function-table calls as non-throwing).
  - Resolves static `RegisterNatives` tables and constant-string `FindClass`,
    `Get{,Static}{Method,Field}ID`, and `LazyGet` lookups against compiled
    `.class` tables (walking `super_name` and `interfaces` for inherited
    methods/fields—never `<init>`—and failing closed when a referenced parent
    class/interface is absent from `jni_manifest.json`), failing closed on
    runtime-computed strings and on unattributed indirect `JNIEnv*` C
    function-table calls (`callee_symbol: null, is_indirect: true` without
    `vtable_slot`/`jni_op`).
    Static C/C++ lookup and `RegisterNatives` resolution consume consumer-side
    `RawCppBundle` schema extension fields (`jni_lookups`, `jni_registrations`,
    `vtable_slot`, `string_lit`, `fn_ref`, `jni_op`, `member`, `jni_class_name`)
    that `tools/anneal-clang-dump/main.cc` does not yet emit (so real
    `anneal-clang-dump` C/C++ JNI bundles currently fail closed as dynamic, and
    static C/C++ resolution tests exercise synthetic fixture JSON until producer
    support lands; `jni.h` inline `_JNIEnv::*`/`_JavaVM::*` wrapper definitions
    are skipped during body lookup extraction so call sites remain the
    authoritative lookup boundary; inline `RegisterNatives` tables require an
    integer-literal `nMethods` count `1..=table.len()` and register only the
    first `nMethods` entries). `rust_jni_exports.json` also accepts an optional
    `registrations` array checked identically for parity and
    `JniAmbiguousBinding` double bindings. `--rust-jni-src` is a single-file
    source extractor: it inspects direct `find_class`,
    `get_{static_}{method,field}_id`, `call_{static_}method`,
    and `new_object` calls inside exported `#[no_mangle]`/`#[export_name]`
    bodies, flags Rust-side `register_native_methods(...)` and raw `jni-sys`
    `RegisterNatives`/`UnregisterNatives` or `FindClass`/`Get*ID` function-table
    accesses fail-closed as dynamic, and rejects `include!(...)`, out-of-line
    `mod <name>;`, `#[path = ...]`, `#[cfg]` on export/registration scopes, and
    macros containing export/registration tokens. For multi-file crates,
    helper-function lookups, or external macro-generated exports/registrations,
    pass compiler-expanded `--rust-jni-exports <RUST_JNI.json>`.
- **Build-compiled C assertion header (`--emit-c-asserts`):** writes a C11/C++17
  header with `_Static_assert` checks on `CHAR_BIT`, pointer width, `CHAR_MIN`
  signedness, `sizeof(long) * CHAR_BIT`, record `sizeof` / `_Alignof` /
  `offsetof`, enum `sizeof`, and strict-prototype function-pointer witnesses
  (`static R (*const anneal_proto_<sym>)(P...) = &<sym>;`) for verified
  exports. Compile C targets with
  `-Werror=strict-prototypes -Werror=incompatible-function-pointer-types`
  (Clang) or `-Werror=strict-prototypes -Werror=incompatible-pointer-types`
  (GCC).
- **Lean parity export (`--emit-lean`):** emits a Pass-1 Lean 4 module pairing
  `Trusted.CppAst.CppRecordDef` (failing closed unless `fields[].is_const` is
  present) with `Anneal.RepAlgebra.Geometry` and `rfl`-discharged layout parity
  theorems. When `--emit-lean -` or `--emit-c-asserts -` writes to stdout, the
  check report is written to stderr so stdout remains valid source.
