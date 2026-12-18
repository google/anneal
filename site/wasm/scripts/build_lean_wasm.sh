#!/usr/bin/env bash
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Reproducibly build a single-threaded, zero-SharedArrayBuffer Emscripten
# `lean-v4.35.0.wasm.gz.bin` + `lean-runtime.js` from upstream `leanprover/lean4`
# (`trusted/lean/lean-toolchain`).
#
# Prerequisites:
#   - Emscripten SDK (`emcmake`, `em++`) on PATH
#   - `cmake`, `make`, `git`, `python3`, `gzip`
#
# Usage:
#   ./site/wasm/scripts/build_lean_wasm.sh --out-dir /path/to/out [--lean-src /path/to/lean4] [--work-dir /path/to/work] [--jobs 16]

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../.." && pwd)"

OUT_DIR=""
WORK_DIR=""
LEAN_SRC=""
LEAN_TAG=""
JOBS="$(nproc 2>/dev/null || echo 8)"
CLEANUP_WORK=0

usage() {
    cat <<'EOF'
Usage: build_lean_wasm.sh --out-dir DIR [OPTIONS]

Build single-threaded Emscripten `lean.wasm` (`shared_array_buffer: false`)
and `lean-runtime.js` exporting `createLeanModule` for `anneal.rs`.

Options:
  --out-dir DIR       Output directory receiving lean-v4.35.0.wasm.gz.bin, lean.wasm.gz, lean-runtime.js
  --work-dir DIR      Working directory (default: temporary directory cleaned on exit)
  --lean-src DIR      Existing leanprover/lean4 checkout at the pinned tag (copied cleanly into work-dir)
  --lean-tag TAG      Lean 4 git tag (default: read from trusted/lean/lean-toolchain)
  --jobs N            Parallel make jobs (default: nproc)
  -h, --help          Show this help
EOF
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        --out-dir) OUT_DIR="$2"; shift 2 ;;
        --work-dir) WORK_DIR="$2"; shift 2 ;;
        --lean-src) LEAN_SRC="$2"; shift 2 ;;
        --lean-tag) LEAN_TAG="$2"; shift 2 ;;
        --jobs) JOBS="$2"; shift 2 ;;
        -h|--help) usage; exit 0 ;;
        *) echo "Unknown argument: $1" >&2; usage >&2; exit 2 ;;
    esac
done

if [[ -z "$OUT_DIR" ]]; then
    echo "Error: --out-dir is required" >&2
    usage >&2
    exit 2
fi

if [[ -z "$LEAN_TAG" ]]; then
    tc_raw="$(tr -d '[:space:]' < "${REPO_ROOT}/trusted/lean/lean-toolchain")"
    LEAN_TAG="${tc_raw##*:}"
fi

for cmd in emcmake em++ cmake make git python3 gzip; do
    if ! command -v "$cmd" >/dev/null 2>&1; then
        echo "Error: required tool '$cmd' not found on PATH" >&2
        exit 1
    fi
done

if [[ -z "$WORK_DIR" ]]; then
    WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/anneal-lean-wasm.XXXXXX")"
    CLEANUP_WORK=1
    trap 'if [[ "$CLEANUP_WORK" == "1" ]]; then rm -rf -- "$WORK_DIR"; fi' EXIT
else
    mkdir -p "$WORK_DIR"
fi

mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd)"
WORK_DIR="$(cd "$WORK_DIR" && pwd)"

SRC_STAGE0="${WORK_DIR}/src-stage0"
BUILD_DIR="${WORK_DIR}/build"
rm -rf "$SRC_STAGE0" "$BUILD_DIR"
mkdir -p "$SRC_STAGE0" "$BUILD_DIR"

if [[ -n "$LEAN_SRC" ]]; then
    echo "==> Copying stage0 sources from ${LEAN_SRC}"
    cp -a "${LEAN_SRC}/stage0" "${SRC_STAGE0}/stage0"
else
    echo "==> Shallow-cloning leanprover/lean4 @ ${LEAN_TAG}"
    git clone --depth 1 --branch "${LEAN_TAG}" https://github.com/leanprover/lean4.git "${WORK_DIR}/lean4-clone"
    cp -a "${WORK_DIR}/lean4-clone/stage0" "${SRC_STAGE0}/stage0"
fi

echo "==> Applying single-threaded Emscripten browser patches to stage0"
python3 - "${SRC_STAGE0}/stage0/src" <<'PY'
from pathlib import Path
import sys

base = Path(sys.argv[1])

def patch(rel: str, old: str, new: str) -> None:
    p = base / rel
    txt = p.read_text(encoding="utf-8")
    if old not in txt:
        raise SystemExit(f"{rel}: expected snippet not found:\n{old}")
    p.write_text(txt.replace(old, new, 1), encoding="utf-8")

# 1. CMakeLists.txt: single-threaded Emscripten (no -pthread), pass -DLEAN_EMSCRIPTEN to C stdlib
patch(
    "CMakeLists.txt",
    '  set(EMSCRIPTEN_SETTINGS "-s ALLOW_MEMORY_GROWTH=1 -fwasm-exceptions -pthread -flto")\n'
    '  string(APPEND LEANC_EXTRA_CC_FLAGS " -pthread")',
    '  set(EMSCRIPTEN_SETTINGS "-s ALLOW_MEMORY_GROWTH=1 -fwasm-exceptions")\n'
    '  string(APPEND LEANC_EXTRA_CC_FLAGS " -DLEAN_EMSCRIPTEN -fwasm-exceptions")',
)
patch(
    "CMakeLists.txt",
    'string(APPEND LEANC_EXTRA_CC_FLAGS " -fstack-clash-protection")',
    'if(NOT CMAKE_SYSTEM_NAME MATCHES "Emscripten")\n'
    '  string(APPEND LEANC_EXTRA_CC_FLAGS " -fstack-clash-protection")\n'
    'endif()',
)

# 2. thread.h: ensure std::adopt_lock_t is available with MULTI_THREAD=OFF
patch(
    "runtime/thread.h",
    "#include <functional>\n#include <lean/lean.h>",
    "#include <functional>\n#include <mutex>\n#include <lean/lean.h>",
)

# 3. uv/system.cpp: align Emscripten stub signature with uv/system.h
patch(
    "runtime/uv/system.cpp",
    'extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_group() {',
    'extern "C" LEAN_EXPORT lean_obj_res lean_uv_os_get_group(uint64_t) {',
)

# 4. Fix Wasm strict call-arity mismatches on erased IO.RealWorld parameters
patch(
    "runtime/io.cpp",
    'extern "C" LEAN_EXPORT obj_res lean_io_create_tempfile(lean_object * /* w */) {',
    'extern "C" LEAN_EXPORT obj_res lean_io_create_tempfile() {',
)
patch(
    "runtime/io.cpp",
    'extern "C" LEAN_EXPORT obj_res lean_io_create_tempdir(lean_object * /* w */) {',
    'extern "C" LEAN_EXPORT obj_res lean_io_create_tempdir() {',
)
patch(
    "library/module.cpp",
    'extern "C" LEAN_EXPORT object * lean_compacted_region_read(b_obj_arg ofname, b_obj_arg odep_regions, object *) {',
    'extern "C" LEAN_EXPORT object * lean_compacted_region_read(b_obj_arg ofname, b_obj_arg odep_regions) {',
)
patch(
    "library/module.cpp",
    'uint8 allow_closures_u8, object *) {',
    'uint8 allow_closures_u8) {',
)
patch(
    "library/module.cpp",
    'extern "C" LEAN_EXPORT obj_res lean_compacted_region_free(obj_arg region, object *) {',
    'extern "C" LEAN_EXPORT obj_res lean_compacted_region_free(obj_arg region) {',
)
patch(
    "runtime/memory.cpp",
    'extern "C" LEAN_EXPORT lean_obj_res lean_internal_get_default_max_memory() {',
    'extern "C" LEAN_EXPORT lean_obj_res lean_internal_get_default_max_memory(lean_object *) {',
)
patch(
    "runtime/interrupt.cpp",
    'extern "C" LEAN_EXPORT obj_res lean_internal_get_default_max_heartbeat() {',
    'extern "C" LEAN_EXPORT obj_res lean_internal_get_default_max_heartbeat(lean_object *) {',
)
patch(
    "library/ir_interpreter.cpp",
    'extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * decl, object * init_decl, object *) {',
    'extern "C" LEAN_EXPORT object * lean_run_init(object * env, object * opts, object * decl, object * init_decl) {',
)

# 5. io.cpp: return fixed MEMFS app path in both Web Workers and Node
patch(
    "runtime/io.cpp",
    '#elif defined(LEAN_EMSCRIPTEN)\n'
    '    // See https://emscripten.org/docs/api_reference/emscripten.h.html#c.EM_ASM_INT\n'
    '    char* appPath = reinterpret_cast<char*>(EM_ASM_INT({\n'
    '        if ((typeof process === "undefined") || (process.release.name !== "node")) {\n'
    '            return 0;\n'
    '        }\n'
    '\n'
    '        var lengthBytes = lengthBytesUTF8(__filename)+1;\n'
    '        var pathOnWasmHeap = _malloc(lengthBytes);\n'
    '        stringToUTF8(__filename, pathOnWasmHeap, lengthBytes);\n'
    '        return pathOnWasmHeap;\n'
    '    }));\n'
    '    if (appPath == nullptr) {\n'
    '        return io_result_mk_error("no Lean executable file exists in WASM outside of Node.js");\n'
    '    }\n'
    '\n'
    '    object * appPathLean = mk_string(appPath);\n'
    '    free(appPath);\n'
    '    return io_result_mk_ok(appPathLean);',
    '#elif defined(LEAN_EMSCRIPTEN)\n'
    '    return io_result_mk_ok(mk_string("/bin/lean"));',
)

# 6. util/shell.cpp: use caller-populated MEMFS (browser + Node) and initialize rc
patch(
    "util/shell.cpp",
    '#ifdef LEAN_EMSCRIPTEN\n'
    '    // When running in command-line mode under Node.js, we make system directories available in the virtual filesystem.\n'
    '    // This mode is used to compile 32-bit oleans.\n'
    '    EM_ASM(\n'
    '        if ((typeof process === "undefined") || (process.release.name !== "node")) {\n'
    '            throw new Error("The Lean command-line driver can only run under Node.js. For the embeddable WASM library, see lean_wasm.cpp.");\n'
    '        }\n'
    '\n'
    '        var lean_path = process.env["LEAN_PATH"];\n'
    '        if (lean_path) {\n'
    '            ENV["LEAN_PATH"] = lean_path;\n'
    '        }\n'
    '\n'
    '        // We cannot mount /, see https://github.com/emscripten-core/emscripten/issues/2040\n'
    '        FS.mount(NODEFS, { root: "/home" }, "/home");\n'
    '        FS.mount(NODEFS, { root: "/tmp" }, "/tmp");\n'
    '        FS.chdir(process.cwd());\n'
    '    );',
    '#ifdef LEAN_EMSCRIPTEN\n'
    '    // Browser & Node MEMFS mode: caller populates /lib/lean, /src, /work and ENV["LEAN_PATH"].',
)
patch(
    "util/shell.cpp",
    "    int rc;\n    object_ref shell_opts;",
    "    int rc = 0;\n    object_ref shell_opts;",
)

# 7. runtime/compact.cpp: Emscripten links statically into one wasm binary (no dl_iterate_phdr)
patch(
    "runtime/compact.cpp",
    "#else\n    // Linux: use dl_iterate_phdr",
    '#elif defined(LEAN_EMSCRIPTEN)\n'
    '    // Emscripten links statically into a single wasm module with base address 0.\n'
    '    libs.push_back({0, ""});\n'
    '#else\n'
    '    // Linux: use dl_iterate_phdr',
)

# 8. runtime/object.cpp: synchronous single-threaded task_manager for IO.Promise + Task
patch(
    "runtime/object.cpp",
    '    void enqueue_core(unique_lock<mutex> & lock, lean_task_object * t) {\n'
    '        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);\n'
    '        lean_assert(imp);\n'
    '        unsigned prio = imp->m_prio;\n'
    '        if (prio == LEAN_SYNC_PRIO) {\n'
    '            run_task(lock, t);\n'
    '            return;\n'
    '        }',
    '    void enqueue_core(unique_lock<mutex> & lock, lean_task_object * t) {\n'
    '        lean_task_imp* imp = t->m_imp.load(std::memory_order_relaxed);\n'
    '        lean_assert(imp);\n'
    '#if !defined(LEAN_MULTI_THREAD)\n'
    '        run_task(lock, t);\n'
    '        return;\n'
    '#endif\n'
    '        unsigned prio = imp->m_prio;\n'
    '        if (prio == LEAN_SYNC_PRIO) {\n'
    '            run_task(lock, t);\n'
    '            return;\n'
    '        }',
)
patch(
    "runtime/object.cpp",
    'extern "C" LEAN_EXPORT void lean_init_task_manager_using(unsigned num_workers) {\n'
    '    lean_assert(g_task_manager == nullptr);\n'
    '#if defined(LEAN_MULTI_THREAD)\n'
    '    if (num_workers > 0) {\n'
    '        g_task_manager = new task_manager(num_workers);\n'
    '    }\n'
    '#endif\n'
    '}',
    'extern "C" LEAN_EXPORT void lean_init_task_manager_using(unsigned num_workers) {\n'
    '    lean_assert(g_task_manager == nullptr);\n'
    '#if defined(LEAN_MULTI_THREAD)\n'
    '    if (num_workers > 0) {\n'
    '        g_task_manager = new task_manager(num_workers);\n'
    '    }\n'
    '#else\n'
    '    (void)num_workers;\n'
    '    g_task_manager = new task_manager(0);\n'
    '#endif\n'
    '}',
)
patch(
    "runtime/object.cpp",
    'scoped_task_manager::scoped_task_manager(unsigned num_workers) {\n'
    '    lean_assert(g_task_manager == nullptr);\n'
    '#if defined(LEAN_MULTI_THREAD)\n'
    '    if (num_workers > 0) {\n'
    '        g_task_manager = new task_manager(num_workers);\n'
    '    }\n'
    '#endif\n'
    '}',
    'scoped_task_manager::scoped_task_manager(unsigned num_workers) {\n'
    '    lean_assert(g_task_manager == nullptr);\n'
    '#if defined(LEAN_MULTI_THREAD)\n'
    '    if (num_workers > 0) {\n'
    '        g_task_manager = new task_manager(num_workers);\n'
    '    }\n'
    '#else\n'
    '    (void)num_workers;\n'
    '    g_task_manager = new task_manager(0);\n'
    '#endif\n'
    '}',
)
PY

echo "==> Configuring CMake for Emscripten"
cd "$BUILD_DIR"
emcmake cmake "${SRC_STAGE0}/stage0/src" \
    -G "Unix Makefiles" \
    -DSTAGE=0 \
    -DCMAKE_BUILD_TYPE=Release \
    -DMULTI_THREAD=OFF \
    -DUSE_GMP=OFF \
    -DUSE_MIMALLOC=OFF \
    -DUSE_GITHASH=OFF \
    -DUSE_LAKE=OFF \
    -DCCACHE=OFF \
    -DCMAKE_EXECUTABLE_SUFFIX=.js

echo "==> Building Lean runtime, C++ kernel, and stage0 stdlib (-j${JOBS})"
make -j"${JOBS}" leanmain leanshell leanrt leancpp make_stdlib

echo "==> Linking single-threaded lean.wasm + lean-runtime.js"
mkdir -p "${BUILD_DIR}/bin"
em++ -O2 \
    "${BUILD_DIR}/lib/temp/libleanmain.a" \
    "${BUILD_DIR}/lib/temp/libleanshell.a" \
    -Wl,--start-group \
    "${BUILD_DIR}/lib/lean/libleancpp.a" \
    "${BUILD_DIR}/lib/lean/libLean.a" \
    "${BUILD_DIR}/lib/lean/libStd.a" \
    "${BUILD_DIR}/lib/lean/libInit.a" \
    "${BUILD_DIR}/lib/lean/libleanrt.a" \
    -Wl,--end-group \
    "${BUILD_DIR}/libuv/src/libuv/libuv.a" \
    -fwasm-exceptions \
    -s ALLOW_MEMORY_GROWTH=1 \
    -s MAIN_MODULE=1 \
    -s MODULARIZE=1 \
    -s EXPORT_NAME=createLeanModule \
    -s "EXPORTED_FUNCTIONS=['_main','_malloc','_free']" \
    -s "EXPORTED_RUNTIME_METHODS=['FS','ENV','callMain']" \
    -s STACK_SIZE=16777216 \
    -s INITIAL_MEMORY=67108864 \
    -s MAXIMUM_MEMORY=2147483648 \
    -s EXIT_RUNTIME=0 \
    -s ENVIRONMENT=web,worker,node \
    -s ERROR_ON_UNDEFINED_SYMBOLS=0 \
    -o "${BUILD_DIR}/bin/lean-runtime.js"

cp "${BUILD_DIR}/bin/lean-runtime.js" "${OUT_DIR}/lean-runtime.js"
gzip -9 -n -c "${BUILD_DIR}/bin/lean-runtime.wasm" > "${OUT_DIR}/lean-${LEAN_TAG}.wasm.gz.bin"
echo "==> Done: ${OUT_DIR}/lean-${LEAN_TAG}.wasm.gz.bin + ${OUT_DIR}/lean-runtime.js"
ls -lh "${OUT_DIR}/lean-runtime.js" "${OUT_DIR}/lean-${LEAN_TAG}.wasm.gz.bin"
