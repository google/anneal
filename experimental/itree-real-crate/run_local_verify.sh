#!/usr/bin/env bash
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

set -euo pipefail

script_dir="$(cd "$(dirname "$0")" && pwd)"
exp_dir="$(dirname "$script_dir")"
repo_root="$(dirname "$exp_dir")"
git_common_dir="$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir 2>/dev/null || true)"
main_checkout="$(dirname "${git_common_dir:-$repo_root/.git}")"
parent_ws="$(dirname "$main_checkout")"

lean_run="${ANNEAL_LEAN_RUN:-$HOME/.local/bin/anneal-lean-run}"
run_bounded() {
  if [ -x "$lean_run" ]; then
    ANNEAL_OFFLOAD_ENABLED=0 "$lean_run" --mode build -- "$@"
  else
    "$@"
  fi
}

temp_target=""
temp_olean=""
cleanup() {
  if [ -n "$temp_target" ] && [ -d "$temp_target" ]; then rm -rf "$temp_target"; fi
  if [ -n "$temp_olean" ] && [ -d "$temp_olean" ]; then rm -rf "$temp_olean"; fi
}
trap cleanup EXIT
target_dir="${CARGO_TARGET_DIR:-}"
if [ -z "$target_dir" ]; then
  temp_target="$(mktemp -d "${TMPDIR:-/tmp}/anneal-itree-target.XXXXXX")"
  target_dir="$temp_target"
fi
lean_bin="${ANNEAL_LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}"
olean_dir="${ANNEAL_SHADOW_TB_OLEAN_DIR:-}"
if [ -z "$olean_dir" ]; then
  temp_olean="$(mktemp -d "${TMPDIR:-/tmp}/anneal-itree-olean.XXXXXX")"
  run_bounded python3 - "$repo_root" "$lean_bin" "$temp_olean" <<'PYEOF'
import json, os, pathlib, re, subprocess, sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
root, lean_bin, out = pathlib.Path(sys.argv[1]), sys.argv[2], pathlib.Path(sys.argv[3])
deps, srcs, is_mod = {}, {}, {}
def visit(m):
    if m in srcs: return
    rel = m.replace(".", "/") + ".lean"
    p = next((b / rel for b in (root / "trusted/lean", root / "theory") if (b / rel).is_file()), None)
    if not p: return
    txt = p.read_text(encoding="utf-8")
    is_mod[m] = bool(re.search(r"^(?:--.*\n|\s)*module\b", txt))
    pat = r"^\s*(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9_.]+)"
    edges = [g.group(1) for line in txt.splitlines() if (g := re.match(pat, line))]
    for d in edges: visit(d)
    srcs[m], deps[m] = p, [d for d in edges if d in srcs]
visit("Anneal.MiriTreeBorrows.Retag")
env = dict(os.environ, LEAN_PATH=f"{out}:{pathlib.Path(lean_bin).parent.parent / 'lib/lean'}")
done_mods, running = set(), {}
def build_one(m):
    dst = out / f"{m.replace('.', '/')}.olean"
    dst.parent.mkdir(parents=True, exist_ok=True)
    setup = out / f"{m}.setup.json"
    setup.write_text(json.dumps({"name": m, "isModule": is_mod[m], "imports": None, "importArts": {}, "dynlibs": [], "plugins": [], "options": {}}))
    res = subprocess.run([lean_bin, "-j1", "-M2048", "--setup", str(setup), "-o", str(dst), str(srcs[m])], env=env, capture_output=True, text=True)
    if res.returncode != 0: raise RuntimeError(f"{m} failed:\n{res.stdout}\n{res.stderr}")
with ThreadPoolExecutor(max_workers=4) as pool:
    while len(done_mods) < len(srcs):
        for m in sorted(srcs):
            if m not in done_mods and m not in running and all(d in done_mods for d in deps[m]): running[m] = pool.submit(build_one, m)
        if not running: raise RuntimeError(f"blocked: {sorted(srcs.keys() - done_mods)}")
        done, _ = wait(list(running.values()), return_when=FIRST_COMPLETED)
        for m, fut in list(running.items()):
            if fut in done:
                fut.result(); del running[m]; done_mods.add(m)
PYEOF
  olean_dir="$temp_olean"
fi
zc_dir="${ZEROCOPY_CRATE_DIR:-$parent_ws/zerocopy/zerocopy}"

export CARGO_TARGET_DIR="$target_dir"
export ANNEAL_EXP_REQUIRE_LOCAL_ORACLES=1
if [ -f "$olean_dir/Anneal/MiriTreeBorrows/Retag.olean" ]; then
  export ANNEAL_SHADOW_TB_OLEAN_DIR="$olean_dir"
else
  echo "missing Anneal/MiriTreeBorrows/Retag.olean in $olean_dir" >&2
  exit 2
fi
if [ -f "$zc_dir/Cargo.toml" ]; then
  export ZEROCOPY_CRATE_DIR="$zc_dir"
else
  echo "missing ZEROCOPY_CRATE_DIR/Cargo.toml (got: $zc_dir)" >&2
  exit 2
fi

run_bounded cargo test --offline --locked --manifest-path "$script_dir/Cargo.toml" -- --nocapture
run_bounded cargo run --offline --locked --manifest-path "$script_dir/Cargo.toml" -- probe-shadow-tb "$repo_root" "$ANNEAL_SHADOW_TB_OLEAN_DIR"
run_bounded cargo run --offline --locked --manifest-path "$script_dir/Cargo.toml" -- probe-zerocopy "$ZEROCOPY_CRATE_DIR"
