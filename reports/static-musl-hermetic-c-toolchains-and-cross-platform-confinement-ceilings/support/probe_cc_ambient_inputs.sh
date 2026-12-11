#!/usr/bin/env bash
# Empirically demonstrate ambient host inputs read by the `cc` crate:
# CFLAGS, CC, AR, CPATH (/usr/include shadowing), and PATH hijacking.
#
# Usage:
#   CC_CRATE_PATH=/path/to/cc-1.5.1 bash probe_cc_ambient_inputs.sh
set -euo pipefail

CC_CRATE_PATH="${CC_CRATE_PATH:?Set CC_CRATE_PATH to an unpacked cc crate directory (e.g., from cargo registry)}"
RUSTC_BIN="${RUSTC_BIN:-$(which rustc)}"
CARGO_BIN="${CARGO_BIN:-$(which cargo)}"
ROOT="$(mktemp -d /tmp/cc_ambient_probe.XXXXXX)"
trap 'rm -rf "$ROOT"' EXIT

mkdir -p "$ROOT/src" "$ROOT/fake_bin" "$ROOT/fake_inc"

cat << TOML > "$ROOT/Cargo.toml"
[package]
name = "cc_ambient_probe"
version = "0.1.0"
edition = "2021"

[build-dependencies]
cc = { path = "$CC_CRATE_PATH" }
TOML

cat << 'C' > "$ROOT/helper.c"
#include <stdint.h>
#ifndef AMBIENT_MAGIC
#define AMBIENT_MAGIC 1
#endif
uint32_t ambient_val(void) { return (uint32_t)(AMBIENT_MAGIC); }
C

cat << 'RS' > "$ROOT/build.rs"
fn main() {
    cc::Build::new().file("helper.c").compile("ambient_helper");
    println!("cargo:rerun-if-changed=helper.c");
}
RS

cat << 'RS' > "$ROOT/src/main.rs"
extern "C" { fn ambient_val() -> u32; }
fn main() { println!("ambient_val={}", unsafe { ambient_val() }); }
RS

cat << 'SH' > "$ROOT/fake_bin/cc_spy"
#!/usr/bin/env bash
exec /usr/bin/gcc -DAMBIENT_MAGIC=777 "$@"
SH
chmod +x "$ROOT/fake_bin/cc_spy"

cat << SH > "$ROOT/fake_bin/ar_spy"
#!/usr/bin/env bash
echo "AR_SPY_INVOKED" > "$ROOT/ar_spy.log"
exec /usr/bin/ar "\$@"
SH
chmod +x "$ROOT/fake_bin/ar_spy"

cat << 'SH' > "$ROOT/fake_bin/cc"
#!/usr/bin/env bash
for a in "$@"; do
  if [ "$a" = "-c" ]; then exec /usr/bin/gcc -DAMBIENT_MAGIC=888 "$@"; fi
done
exec /usr/bin/gcc "$@"
SH
chmod +x "$ROOT/fake_bin/cc"

cat << 'H' > "$ROOT/fake_inc/stdint.h"
#include_next <stdint.h>
#define AMBIENT_MAGIC 999
H

run_case() {
  local name="$1"; shift
  local tdir="$ROOT/target_$name"
  rm -rf "$tdir" "$ROOT/ar_spy.log"
  (cd "$ROOT" && env RUSTC="$RUSTC_BIN" CARGO_TARGET_DIR="$tdir" RUSTC_WRAPPER="" "$@" "$CARGO_BIN" run --offline --quiet) > "$ROOT/out_$name.txt"
  local obj; obj="$(find "$tdir/debug/build" -name 'libambient_helper.a' | head -n 1)"
  local sha; sha="$(sha256sum "$obj" | awk '{print $1}')"
  local ar_hit; ar_hit="$( [ -f "$ROOT/ar_spy.log" ] && echo yes || echo no )"
  echo "$name: $(cat "$ROOT/out_$name.txt") | ar_spy=$ar_hit | lib_sha256=${sha:0:16}"
}

run_case baseline     env -u CC -u CFLAGS -u AR -u CPATH
run_case cflags_mod   env -u CC -u AR -u CPATH CFLAGS="-DAMBIENT_MAGIC=42"
run_case cc_mod       env -u CFLAGS -u AR -u CPATH CC="$ROOT/fake_bin/cc_spy"
run_case ar_mod       env -u CC -u CFLAGS -u CPATH AR="$ROOT/fake_bin/ar_spy"
run_case cpath_header env -u CC -u CFLAGS -u AR CPATH="$ROOT/fake_inc"
run_case path_hijack  env -u CC -u CFLAGS -u AR -u CPATH PATH="$ROOT/fake_bin:/usr/bin:/bin"
