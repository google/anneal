#!/usr/bin/env bash
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

set -euo pipefail

# Bound wall-clock runtime to match `ci/scripts/run_anneal_mir_eval_check.sh`.
TIMEOUT_SECS=1800
if [[ -z "${CI_SCRIPT_TIMEOUT_ACTIVE:-}" ]]; then
  echo "$0: limit ${TIMEOUT_SECS}s; exit 124 or 137 means it timed out" >&2
  export CI_SCRIPT_TIMEOUT_ACTIVE=1
  exec /usr/bin/timeout --verbose --kill-after=120s "${TIMEOUT_SECS}s" \
    "$BASH" "$0" "$@"
fi
unset CI_SCRIPT_TIMEOUT_ACTIVE

: "${PIN_RUST_TOOLCHAINS__STABLE:?}"

# Mirrors the Cargo cache guards in `ci/scripts/run_exocrate_test.sh` (see
# that script for rationale); refuse caches with steering/creds/bin.
require_inert_cargo_home() {
  local cargo_home="$1" name
  for name in config config.toml credentials credentials.toml bin; do
    if [[ -e "$cargo_home/$name" || -L "$cargo_home/$name" ]]; then
      echo "error: refusing CARGO_HOME $cargo_home: it contains $name" >&2
      exit 1
    fi
  done
}

guard_mounted_cargo_home() {
  local cargo_home="$1" mount="$2"
  [[ -n "$cargo_home" ]] || return 0
  while [[ "$cargo_home" == */ && "$cargo_home" != / ]]; do
    cargo_home="${cargo_home%/}"
  done
  while [[ "$mount" == */ && "$mount" != / ]]; do
    mount="${mount%/}"
  done
  if [[ "$cargo_home" == "$mount" ]] || {
    command -v realpath >/dev/null 2>&1 \
      && [[ "$(realpath -m -- "$cargo_home")" == "$(realpath -m -- "$mount")" ]]
  }; then
    require_inert_cargo_home "$mount"
  fi
}

SCRATCH_ROOT="${HOME:-/scratch}"
if [[ -d /cargo-home && ( -z "${CARGO_HOME:-}" || "${CARGO_HOME}" == "/usr/local/cargo" ) ]]; then
  export CARGO_HOME="/cargo-home"
fi
guard_mounted_cargo_home "${CARGO_HOME:-}" /cargo-home
export CARGO_NET_OFFLINE=true
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${SCRATCH_ROOT}/anneal-corpus-scan-target}"
mkdir -p "$CARGO_TARGET_DIR"

STABLE="${PIN_RUST_TOOLCHAINS__STABLE}"
MANIFEST=tools/anneal-corpus-scan/Cargo.toml

cargo "+${STABLE}" clippy --locked --offline \
  --manifest-path "$MANIFEST" \
  --all-targets \
  -- -D warnings
# Keep the core crate free of OS and filesystem dependencies.
cargo "+${STABLE}" check --locked --offline \
  --manifest-path "$MANIFEST" \
  --lib \
  --target wasm32-unknown-unknown
cargo "+${STABLE}" test --locked --offline \
  --manifest-path "$MANIFEST"
