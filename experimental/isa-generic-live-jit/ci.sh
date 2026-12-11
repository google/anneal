#!/bin/sh
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

set -eu
cd "$(dirname "$0")"
python3 -I -B tests/check_milestone0.py
if command -v rustc >/dev/null 2>&1; then
  OUT_DIR="$(mktemp -d "${TMPDIR:-/tmp}/isa-jit-gate-ci.XXXXXX")"
  trap 'rm -rf "$OUT_DIR"' EXIT
  rustc --edition 2021 --crate-type rlib --crate-name isa_generic_live_jit \
    -C opt-level=2 -C codegen-units=1 \
    rust/src/lib.rs -o "$OUT_DIR/libisa_generic_live_jit.rlib"
  rustc --edition 2021 --test -C opt-level=2 -C codegen-units=1 \
    --extern isa_generic_live_jit="$OUT_DIR/libisa_generic_live_jit.rlib" \
    rust/tests/gate_cross_isa.rs -o "$OUT_DIR/gate_cross_isa"
  "$OUT_DIR/gate_cross_isa"
  rustc --edition 2021 --crate-type rlib \
    --crate-name isa_generic_live_jit_runtime \
    -C opt-level=2 -C codegen-units=1 \
    --extern isa_generic_live_jit="$OUT_DIR/libisa_generic_live_jit.rlib" \
    runtime/src/lib.rs -o "$OUT_DIR/libisa_generic_live_jit_runtime.rlib"
  rustc --edition 2021 --test -C opt-level=2 -C codegen-units=1 \
    --extern isa_generic_live_jit="$OUT_DIR/libisa_generic_live_jit.rlib" \
    --extern isa_generic_live_jit_runtime="$OUT_DIR/libisa_generic_live_jit_runtime.rlib" \
    runtime/tests/runtime_mdwe_and_dispatch.rs \
    -o "$OUT_DIR/runtime_mdwe_and_dispatch"
  "$OUT_DIR/runtime_mdwe_and_dispatch"
  rustc --edition 2021 -C opt-level=2 -C codegen-units=1 \
    --extern isa_generic_live_jit="$OUT_DIR/libisa_generic_live_jit.rlib" \
    --extern isa_generic_live_jit_runtime="$OUT_DIR/libisa_generic_live_jit_runtime.rlib" \
    runtime/examples/bench_and_emit.rs -o "$OUT_DIR/bench_and_emit"
  "$OUT_DIR/bench_and_emit" --emit-stencils >/dev/null
  echo "CI_RUST=RAN"
else
  echo "CI_RUST=SKIPPED (no rustc on sandbox PATH)"
fi
