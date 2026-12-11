#!/usr/bin/env bash
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Build `anneal-rustc-capture.wasm` (`wasm32-wasip1`, LLVM-free) and a minimal
# mono-capable `#![no_std]` target sysroot (`libcore.rmeta` plus a minimal
# `libcompiler_builtins.rmeta` stub) directly with Cargo, without `x.py`.
#
# Inputs are pinned to `trusted/toolchain-epoch-lock.json` and the patch queue
# under `tools/anneal-wasm/patches/rustc-wasi/`.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../.." && pwd)"
PATCH_DIR="${REPO_ROOT}/tools/anneal-wasm/patches/rustc-wasi"
LOCK_FILE="${REPO_ROOT}/trusted/toolchain-epoch-lock.json"

OUT_DIR="${OUT_DIR:-${REPO_ROOT}/target/anneal-rustc-wasm}"
WORK_DIR="${WORK_DIR:-}"
RUST_SRC="${RUST_SRC:-}"
WASI_SDK_PATH="${WASI_SDK_PATH:-}"
WASM_OPT="${WASM_OPT:-}"
RUSTC_CHANNEL="${RUSTC_CHANNEL:-}"
SYSROOT_TARGET="${SYSROOT_TARGET:-x86_64-unknown-linux-gnu}"
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-}"
CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-}"
SKIP_WASM_OPT=0
SKIP_SYSROOT=0
SKIP_WASM=0
CLEANUP_WORK_DIR=0

usage() {
    cat <<'EOF'
Usage: build_rustc_capture_wasm.sh [OPTIONS]

Build `anneal-rustc-capture` for `wasm32-wasip1` (LLVM-free) and a minimal
mono-capable target sysroot (`libcore.rmeta` + `libcompiler_builtins.rmeta`).

Options:
  --out-dir DIR              Output directory (default: <repo>/target/anneal-rustc-wasm)
  --work-dir DIR             Working directory (default: temporary dir cleaned on exit)
  --rust-src DIR             Existing local rust-lang/rust git repo (cloned cleanly into work dir)
  --wasi-sdk DIR             Path to wasi-sdk root (or set WASI_SDK_PATH / put clang on PATH)
  --wasm-opt BIN             Path to wasm-opt binary (or set WASM_OPT / put wasm-opt on PATH)
  --toolchain CHANNEL        Rustup toolchain (default: capture_rustc_channel in epoch lock)
  --sysroot-target TRIPLE    Target triple for libcore.rmeta (default: x86_64-unknown-linux-gnu)
  --cargo-target-dir DIR     Cargo target directory (default: <work-dir>/cargo-target)
  --jobs N                   Parallel Cargo jobs (or set CARGO_BUILD_JOBS)
  --skip-wasm-opt            Skip `wasm-opt -Oz` post-processing
  --skip-sysroot             Skip building libcore.rmeta and libcompiler_builtins.rmeta
  --skip-wasm                Skip building anneal-rustc-capture.wasm
  -h, --help                 Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --out-dir)
            OUT_DIR="$2"
            shift 2
            ;;
        --work-dir)
            WORK_DIR="$2"
            shift 2
            ;;
        --rust-src)
            RUST_SRC="$2"
            shift 2
            ;;
        --wasi-sdk)
            WASI_SDK_PATH="$2"
            shift 2
            ;;
        --wasm-opt)
            WASM_OPT="$2"
            shift 2
            ;;
        --toolchain)
            RUSTC_CHANNEL="$2"
            shift 2
            ;;
        --sysroot-target)
            SYSROOT_TARGET="$2"
            shift 2
            ;;
        --cargo-target-dir)
            CARGO_TARGET_DIR="$2"
            shift 2
            ;;
        --jobs)
            CARGO_BUILD_JOBS="$2"
            shift 2
            ;;
        --skip-wasm-opt)
            SKIP_WASM_OPT=1
            shift
            ;;
        --skip-sysroot)
            SKIP_SYSROOT=1
            shift
            ;;
        --skip-wasm)
            SKIP_WASM=1
            shift
            ;;
        -h|--help)
            usage
            exit 0
            ;;
        *)
            echo "error: unknown option: $1" >&2
            usage >&2
            exit 2
            ;;
    esac
done

if [[ ! -f "${LOCK_FILE}" ]]; then
    echo "error: missing toolchain lock file: ${LOCK_FILE}" >&2
    exit 1
fi

read -r LOCK_COMMIT LOCK_CHANNEL < <(
    python3 -I -B - "${LOCK_FILE}" <<'PY'
import json
import sys

with open(sys.argv[1], "r", encoding="utf-8") as fh:
    data = json.load(fh)
print(data["capture_rustc_commit"], data["capture_rustc_channel"])
PY
)

RUSTC_CHANNEL="${RUSTC_CHANNEL:-${LOCK_CHANNEL}}"

# Parse exact version metadata from the pinned rustup toolchain and verify its
# commit hash against `trusted/toolchain-epoch-lock.json`.
RUSTC_VERBOSE="$(rustc +"${RUSTC_CHANNEL}" --version --verbose)"
RUSTC_VERSION_LINE="$(rustc +"${RUSTC_CHANNEL}" --version)"
CFG_VERSION="${RUSTC_VERSION_LINE#rustc }"
CFG_VER_HASH="$(awk '/^commit-hash: / { print $2 }' <<<"${RUSTC_VERBOSE}")"
CFG_VER_DATE="$(awk '/^commit-date: / { print $2 }' <<<"${RUSTC_VERBOSE}")"
CFG_RELEASE="$(awk '/^release: / { print $2 }' <<<"${RUSTC_VERBOSE}")"

if [[ "${CFG_VER_HASH}" != "${LOCK_COMMIT}" ]]; then
    echo "error: toolchain +${RUSTC_CHANNEL} commit (${CFG_VER_HASH}) != lock (${LOCK_COMMIT})" >&2
    exit 1
fi

if [[ "${CFG_RELEASE}" == *-nightly ]]; then
    CFG_RELEASE_CHANNEL="nightly"
elif [[ "${CFG_RELEASE}" == *-beta* ]]; then
    CFG_RELEASE_CHANNEL="beta"
else
    CFG_RELEASE_CHANNEL="stable"
fi

if [[ -z "${WORK_DIR}" ]]; then
    WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/anneal-rustc-wasm.XXXXXX")"
    CLEANUP_WORK_DIR=1
    trap 'rm -rf "${WORK_DIR}"' EXIT
else
    mkdir -p "${WORK_DIR}"
fi

WORK_DIR="$(cd "${WORK_DIR}" && pwd)"
mkdir -p "${OUT_DIR}"
OUT_DIR="$(cd "${OUT_DIR}" && pwd)"

if [[ -z "${CARGO_TARGET_DIR}" ]]; then
    CARGO_TARGET_DIR="${WORK_DIR}/cargo-target"
fi
mkdir -p "${CARGO_TARGET_DIR}"

PATCHED_RUST="${WORK_DIR}/rust"

prepare_patched_rust() {
    if [[ -d "${PATCHED_RUST}/.git" ]]; then
        echo "==> Resetting existing working rust checkout in ${PATCHED_RUST}"
        git -C "${PATCHED_RUST}" reset --hard -q "${LOCK_COMMIT}"
        git -C "${PATCHED_RUST}" clean -fdq
    elif [[ -n "${RUST_SRC}" ]]; then
        if [[ ! -d "${RUST_SRC}/.git" ]]; then
            echo "error: --rust-src is not a git repository: ${RUST_SRC}" >&2
            exit 1
        fi
        echo "==> Cloning pinned commit ${LOCK_COMMIT} from ${RUST_SRC}"
        rm -rf "${PATCHED_RUST}"
        git clone --no-checkout "${RUST_SRC}" "${PATCHED_RUST}"
        git -C "${PATCHED_RUST}" checkout --detach -q "${LOCK_COMMIT}"
    else
        echo "==> Fetching pinned rust-lang/rust commit ${LOCK_COMMIT}"
        rm -rf "${PATCHED_RUST}"
        mkdir -p "${PATCHED_RUST}"
        git -C "${PATCHED_RUST}" init -q
        git -C "${PATCHED_RUST}" remote add origin https://github.com/rust-lang/rust.git
        git -C "${PATCHED_RUST}" fetch --depth 1 origin "${LOCK_COMMIT}"
        git -C "${PATCHED_RUST}" checkout --detach -q FETCH_HEAD
    fi

    echo "==> Applying WASI patch queue from ${PATCH_DIR}"
    local patch_count=0
    for patch in "${PATCH_DIR}"/*.patch; do
        [[ -e "${patch}" ]] || continue
        echo "    applying $(basename "${patch}")"
        git -C "${PATCHED_RUST}" apply --check "${patch}"
        git -C "${PATCHED_RUST}" apply "${patch}"
        patch_count=$((patch_count + 1))
    done
    if [[ "${patch_count}" -eq 0 ]]; then
        echo "error: no patches found in ${PATCH_DIR}" >&2
        exit 1
    fi
}

build_wasm_binary() {
    if ! rustup target list --installed --toolchain "${RUSTC_CHANNEL}" \
        | grep -qx "wasm32-wasip1"; then
        echo "error: rustup target wasm32-wasip1 is not installed for +${RUSTC_CHANNEL}" >&2
        echo "hint: rustup target add --toolchain ${RUSTC_CHANNEL} wasm32-wasip1" >&2
        exit 1
    fi

    # Resolve WASI C toolchain (needed by native C deps such as blake3/psm).
    local wasi_cc wasi_cxx wasi_ar wasi_sysroot
    if [[ -n "${WASI_SDK_PATH}" ]]; then
        wasi_cc="${WASI_SDK_PATH}/bin/wasm32-wasip1-clang"
        wasi_cxx="${WASI_SDK_PATH}/bin/wasm32-wasip1-clang++"
        wasi_ar="${WASI_SDK_PATH}/bin/llvm-ar"
        wasi_sysroot="${WASI_SDK_PATH}/share/wasi-sysroot"
    elif command -v wasm32-wasip1-clang >/dev/null 2>&1; then
        wasi_cc="$(command -v wasm32-wasip1-clang)"
        local sdk_root
        sdk_root="$(cd "$(dirname "${wasi_cc}")/.." && pwd)"
        wasi_cxx="${sdk_root}/bin/wasm32-wasip1-clang++"
        wasi_ar="${sdk_root}/bin/llvm-ar"
        wasi_sysroot="${sdk_root}/share/wasi-sysroot"
    else
        echo "error: wasm32-wasip1-clang not found; pass --wasi-sdk or set WASI_SDK_PATH" >&2
        exit 1
    fi

    if [[ ! -x "${wasi_cc}" || ! -x "${wasi_ar}" || ! -d "${wasi_sysroot}" ]]; then
        echo "error: incomplete wasi-sdk toolchain under $(dirname "${wasi_cc}")" >&2
        exit 1
    fi

    prepare_patched_rust

    # Stage an isolated manifest copying `trusted/rustc-capture/Cargo.toml` and
    # symlinking `src/` so the repository manifest remains untouched.
    local stage_dir="${WORK_DIR}/capture-crate"
    rm -rf "${stage_dir}"
    mkdir -p "${stage_dir}"
    ln -s "${REPO_ROOT}/trusted/rustc-capture/src" "${stage_dir}/src"
    # Seed Cargo.lock from the pinned rust-lang/rust checkout so transitive
    # compiler dependencies stay pinned to versions compatible with the locked
    # nightly toolchain (for example hashbrown 0.17.0 rather than newer
    # releases requiring post-lock nightly features).
    if [[ -f "${PATCHED_RUST}/Cargo.lock" ]]; then
        cp -f "${PATCHED_RUST}/Cargo.lock" "${stage_dir}/Cargo.lock"
    fi
    {
        echo "[workspace]"
        echo ""
        cat "${REPO_ROOT}/trusted/rustc-capture/Cargo.toml"
        cat <<EOF

[target.'cfg(target_os = "wasi")'.dependencies]
rustc_abi = { path = "${PATCHED_RUST}/compiler/rustc_abi" }
rustc_ast = { path = "${PATCHED_RUST}/compiler/rustc_ast" }
rustc_codegen_ssa = { path = "${PATCHED_RUST}/compiler/rustc_codegen_ssa" }
rustc_data_structures = { path = "${PATCHED_RUST}/compiler/rustc_data_structures" }
rustc_driver = { path = "${PATCHED_RUST}/compiler/rustc_driver" }
rustc_expand = { path = "${PATCHED_RUST}/compiler/rustc_expand" }
rustc_feature = { path = "${PATCHED_RUST}/compiler/rustc_feature" }
rustc_hir = { path = "${PATCHED_RUST}/compiler/rustc_hir" }
rustc_index = { path = "${PATCHED_RUST}/compiler/rustc_index" }
rustc_infer = { path = "${PATCHED_RUST}/compiler/rustc_infer" }
rustc_interface = { path = "${PATCHED_RUST}/compiler/rustc_interface" }
rustc_metadata = { path = "${PATCHED_RUST}/compiler/rustc_metadata" }
rustc_middle = { path = "${PATCHED_RUST}/compiler/rustc_middle" }
rustc_session = { path = "${PATCHED_RUST}/compiler/rustc_session" }
rustc_span = { path = "${PATCHED_RUST}/compiler/rustc_span" }
rustc_target = { path = "${PATCHED_RUST}/compiler/rustc_target" }
rustc_trait_selection = { path = "${PATCHED_RUST}/compiler/rustc_trait_selection" }

[profile.release]
opt-level = "z"
lto = "thin"
panic = "abort"
strip = true
debug = false

[profile.release.package.rustc_thread_pool]
overflow-checks = false
EOF
    } > "${stage_dir}/Cargo.toml"

    local cargo_args=(
        "+${RUSTC_CHANNEL}"
        build
        --manifest-path "${stage_dir}/Cargo.toml"
        --bin anneal-rustc-capture
        --target wasm32-wasip1
        --release
    )
    if [[ -n "${CARGO_BUILD_JOBS}" ]]; then
        cargo_args+=(--jobs "${CARGO_BUILD_JOBS}")
    fi

    echo "==> Building anneal-rustc-capture for wasm32-wasip1 (+${RUSTC_CHANNEL})"
    env \
        RUSTC_BOOTSTRAP=1 \
        CFG_VERSION="${CFG_VERSION}" \
        CFG_RELEASE="${CFG_RELEASE}" \
        CFG_RELEASE_CHANNEL="${CFG_RELEASE_CHANNEL}" \
        CFG_VER_HASH="${CFG_VER_HASH}" \
        CFG_VER_DATE="${CFG_VER_DATE}" \
        CFG_COMPILER_HOST_TRIPLE="wasm32-wasip1" \
        CFG_LIBDIR_RELATIVE="lib" \
        RUSTC_INSTALL_BINDIR="bin" \
        CARGO_TARGET_DIR="${CARGO_TARGET_DIR}" \
        CC_wasm32_wasip1="${wasi_cc}" \
        CXX_wasm32_wasip1="${wasi_cxx}" \
        AR_wasm32_wasip1="${wasi_ar}" \
        CFLAGS_wasm32_wasip1="--sysroot=${wasi_sysroot}" \
        RUSTFLAGS="-C link-arg=-zstack-size=16777216" \
        cargo "${cargo_args[@]}"

    local raw_wasm="${CARGO_TARGET_DIR}/wasm32-wasip1/release/anneal-rustc-capture.wasm"
    cp -f "${raw_wasm}" "${OUT_DIR}/anneal-rustc-capture.wasm"

    if [[ "${SKIP_WASM_OPT}" -eq 0 ]]; then
        local wasm_opt_bin="${WASM_OPT}"
        if [[ -z "${wasm_opt_bin}" ]]; then
            wasm_opt_bin="$(command -v wasm-opt || true)"
        fi
        if [[ -z "${wasm_opt_bin}" || ! -x "${wasm_opt_bin}" ]]; then
            echo "error: wasm-opt not found; pass --wasm-opt, set WASM_OPT, or pass --skip-wasm-opt" >&2
            exit 1
        fi
        echo "==> Running wasm-opt -Oz"
        "${wasm_opt_bin}" -Oz \
            --enable-bulk-memory \
            --enable-sign-ext \
            --enable-nontrapping-float-to-int \
            --enable-mutable-globals \
            --enable-simd \
            --enable-multivalue \
            --enable-reference-types \
            "${OUT_DIR}/anneal-rustc-capture.wasm" \
            -o "${OUT_DIR}/anneal-rustc-capture.oz.wasm"
    fi
}

build_minimal_sysroot() {
    local core_lib_rs=""
    if [[ -f "${PATCHED_RUST}/library/core/src/lib.rs" ]]; then
        core_lib_rs="${PATCHED_RUST}/library/core/src/lib.rs"
    else
        local host_sysroot
        host_sysroot="$(rustc +"${RUSTC_CHANNEL}" --print sysroot)"
        if [[ -f "${host_sysroot}/lib/rustlib/src/rust/library/core/src/lib.rs" ]]; then
            core_lib_rs="${host_sysroot}/lib/rustlib/src/rust/library/core/src/lib.rs"
        else
            echo "error: library/core/src/lib.rs not found (install rust-src or build with --rust-src)" >&2
            exit 1
        fi
    fi

    local sysroot_lib_dir="${OUT_DIR}/sysroot/lib/rustlib/${SYSROOT_TARGET}/lib"
    mkdir -p "${sysroot_lib_dir}"

    echo "==> Building mono-capable libcore.rmeta for ${SYSROOT_TARGET}"
    rustc +"${RUSTC_CHANNEL}" \
        --crate-name core \
        --crate-type rlib \
        --edition 2024 \
        --target "${SYSROOT_TARGET}" \
        -C opt-level=0 \
        -C debuginfo=0 \
        -C force-unwind-tables=no \
        --emit=metadata="${sysroot_lib_dir}/libcore.rmeta" \
        -Z always-encode-mir=yes \
        -Z force-unstable-if-unmarked \
        --cap-lints=allow \
        "${core_lib_rs}"

    echo "==> Building minimal libcompiler_builtins.rmeta stub for ${SYSROOT_TARGET}"
    local stub_rs="${WORK_DIR}/compiler_builtins_stub.rs"
    cat > "${stub_rs}" <<'EOF'
#![feature(compiler_builtins, no_core, staged_api)]
#![compiler_builtins]
#![no_core]
#![stable(feature = "compiler_builtins", since = "1.0.0")]
EOF
    rustc +"${RUSTC_CHANNEL}" \
        --crate-name compiler_builtins \
        --crate-type rlib \
        --edition 2024 \
        --target "${SYSROOT_TARGET}" \
        -C opt-level=0 \
        -C debuginfo=0 \
        --emit=metadata="${sysroot_lib_dir}/libcompiler_builtins.rmeta" \
        -Z force-unstable-if-unmarked \
        --cap-lints=allow \
        "${stub_rs}"
}

if [[ "${SKIP_WASM}" -eq 0 ]]; then
    build_wasm_binary
fi

if [[ "${SKIP_SYSROOT}" -eq 0 ]]; then
    build_minimal_sysroot
fi

echo "==> Writing SHA256SUMS in ${OUT_DIR}"
(
    cd "${OUT_DIR}"
    local_files=()
    [[ -f anneal-rustc-capture.wasm ]] && local_files+=(anneal-rustc-capture.wasm)
    [[ -f anneal-rustc-capture.oz.wasm ]] && local_files+=(anneal-rustc-capture.oz.wasm)
    [[ -f "sysroot/lib/rustlib/${SYSROOT_TARGET}/lib/libcore.rmeta" ]] \
        && local_files+=("sysroot/lib/rustlib/${SYSROOT_TARGET}/lib/libcore.rmeta")
    [[ -f "sysroot/lib/rustlib/${SYSROOT_TARGET}/lib/libcompiler_builtins.rmeta" ]] \
        && local_files+=("sysroot/lib/rustlib/${SYSROOT_TARGET}/lib/libcompiler_builtins.rmeta")
    if [[ "${#local_files[@]}" -gt 0 ]]; then
        sha256sum "${local_files[@]}" > SHA256SUMS
        cat SHA256SUMS
    fi
)

echo "==> Done: ${OUT_DIR}"
