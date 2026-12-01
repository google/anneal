<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-ffi-check`

Fail-closed C/C++ to Rust foreign-function interface layout, calling-convention,
ABI-passing, and unwind-safety checker in the `tools/anneal-cpp` workspace.

## Usage

```text
anneal-ffi-check --cpp-bundle BUNDLE.json \
  [--rust-ffi RUST_FFI.json] [--rust-type-sizes SIZES.txt] \
  [--map RUST=CPP]... [--format human|json] \
  [--emit-lean OUT.lean|-] [--lean-namespace NS]
```

Exit codes: `0` when all checks pass, `1` on usage/IO/parse/schema errors, and
`2` when one or more FFI parity violations are detected.

## Inputs

- `--cpp-bundle`: `RawCppBundle` (schema v1) JSON emitted by
  `anneal-clang-dump`.
- `--rust-ffi`: compact `schema_version: 1` JSON descriptor (for example,
  emitted by a compile-time `const { size_of / align_of / offset_of! }` probe)
  providing `target_triple`, `pointer_width_bits`, `c_char_is_signed`, optional
  `c_long_bits`, `records`, `enums`, and `functions`.
- `--rust-type-sizes`: raw `rustc -Z print-type-sizes` output. When paired with
  `--rust-ffi`, every record, field offset/size, enum width, and rustc padding
  span is cross-verified against the compiler output. In standalone mode
  (without `--rust-ffi`), layout and padding checks run, while unattested facts
  (`#[repr(C)]`, target policy, `is_packed`, and field types) fail closed.

## Enforced Invariants

- **Aggregate geometry & padding:** `#[repr(C)]`, exact `size_bytes`,
  `align_bytes`, `is_packed`, `is_union`, field `offset_bits`, bitfield and
  unsupported-type rejection, and interval-based interior/tail padding coverage
  requiring `MaybeUninit<u8>` fields or bounded, non-overlapping
  `unread_padding_ranges`.
- **Scalar, pointer & enum parity:** `c_char` signedness, `bool` vs `u8`
  conflation, LP64/LLP64/ILP32 `c_long` widths, pointer `const`/nullability
  symmetry, bundle-attested `enums[]` width/signedness parity, and fail-closed
  rejection of bare Rust `enum` bindings over unrestricted C integers.
- **Calling convention, ABI passing & unwind safety:** `is_extern_c`, exact
  linker-symbol parity (catching `__asm__` redirects), free C functions,
  `is_variadic`, checked layout presence for by-value records, System V AMD64
  `indirect`/`byval`/`sret` classification (including transitively unaligned
  packed subobjects), `extend_int` sign/zero-extension parity, transitive
  in-TU call-graph unwind attestation (`exceptions_enabled == false`,
  `is_definition == true`, `body_stmt` present, and zero declaration-only,
  indirect, virtual, or unmodeled reachable callees for `extern "C"`, or
  `extern "C-unwind"`), and rejection of polymorphic,
  non-trivially-destructible, non-trivially-copyable, or inherited C++ records
  passed by value.
- **Lean parity export (`--emit-lean`):** emits a Pass-1 Lean 4 module pairing
  `Trusted.CppAst.CppRecordDef` (failing closed unless `fields[].is_const` is
  present; note that current `anneal-clang-dump` omits `enums[]` and
  `fields[].is_const`, so those checks stay fail-closed until populated) with
  `Anneal.RepAlgebra.Geometry` and `rfl`-discharged layout parity theorems.
  When `--emit-lean -` writes the Lean module to stdout, the check report is
  written to stderr so stdout remains valid Lean 4.
