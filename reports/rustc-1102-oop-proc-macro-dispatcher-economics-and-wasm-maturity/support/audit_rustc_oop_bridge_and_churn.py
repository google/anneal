#!/usr/bin/env python3
"""Revalidate rustc 1.102 OOP proc-macro bridge hazards, churn, and wasm status.

Runs offline against a local `rust-src` sysroot (when installed via `rustup
component add rust-src`), and optionally queries `rust-lang/rust` via `gh api`
(`--live`) to re-check wire-protocol invariants, 12-month churn counts, and
MCP 1017 (`-Z wasm-proc-macros`) implementation PR status.
"""

from __future__ import annotations

import argparse
import base64
import json
import os
import subprocess
import sys
from pathlib import Path

PINNED_REV = "3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1"
CHURN_SINCE = "2025-11-11T00:00:00Z"
CHURN_UNTIL = "2026-11-11T23:59:59Z"

LOCAL_BRIDGE_CHECKS = {
    "library/proc_macro/src/bridge/server.rs": [
        "match ApiTags::decode(&mut reader, &mut ())",
        "panic::catch_unwind(panic::AssertUnwindSafe(call_method))",
        "static ALREADY_RUNNING_SAME_THREAD: Cell<bool>",
    ],
    "library/proc_macro/src/bridge/rpc.rs": [
        "let len = usize::decode(r, s);",
        "let mut vec = Vec::with_capacity(len);",
        "Self::new(u32::decode(r, s)).unwrap()",
    ],
    "library/proc_macro/src/bridge/handle.rs": [
        "self.data.remove(&h).expect(\"use-after-free in `proc_macro` handle\")",
        "Handle::new(counter).expect(\"`proc_macro` handle counter overflowed\")",
    ],
    "library/proc_macro/src/bridge/panic_message.rs": [
        "pub enum PanicMessage",
        "PanicMessage::Unknown",
    ],
    "library/proc_macro/src/bridge/symbol.rs": [
        "string == \"$crate\"",
        "pub(crate) fn invalidate_all()",
    ],
    "library/proc_macro/src/lib.rs": [
        "let value = env::var(key);",
        "BridgeMethods::track_env_var(key, value.as_deref().ok());",
        "BridgeMethods::track_path(path);",
    ],
}

REMOTE_COMPILER_CHECKS = {
    "compiler/rustc_expand/src/proc_macro_server.rs": [
        "ErrorGuaranteed::unchecked_error_guaranteed()",
        "ast::ExprKind::IncludedBytes(byte_sym)",
        "fn track_env_var(&mut self, var: &str, value: Option<&str>)",
        "fn span_local_file(&mut self, span: Self::Span) -> Option<String>",
        "fn span_join(&mut self, first: Self::Span, second: Self::Span) -> Option<Self::Span>",
        "fn span_recover_proc_macro_span(&mut self, id: usize) -> Self::Span",
    ],
    "compiler/rustc_expand/src/proc_macro.rs": [
        "ProcMacroExecutionStrategy::CrossThread",
        "self.client.run1(&strategy, server, input, proc_macro_backtrace)",
    ],
}


def check_local_rust_src() -> tuple[bool, list[str]]:
    notes: list[str] = []
    try:
        sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        return False, [f"rustc not available: {exc}"]

    src_root = Path(sysroot) / "lib" / "rustlib" / "src" / "rust"
    if not src_root.is_dir():
        return False, [f"rust-src not installed under {src_root}"]

    ok = True
    for rel, needles in LOCAL_BRIDGE_CHECKS.items():
        path = src_root / rel
        if not path.is_file():
            notes.append(f"[MISS] {rel}")
            ok = False
            continue
        text = path.read_text(encoding="utf-8")
        for needle in needles:
            if needle not in text:
                notes.append(f"[DIFF] {rel}: missing expected snippet {needle!r}")
                ok = False
        notes.append(f"[OK] local {rel} ({len(text.encode('utf-8'))} B)")
    return ok, notes


def gh_json(endpoint: str, paginate: bool = False) -> object:
    cmd = ["gh", "api"]
    if paginate:
        cmd.append("--paginate")
    cmd.append(endpoint)
    out = subprocess.check_output(cmd, text=True)
    if not paginate:
        return json.loads(out)
    decoder = json.JSONDecoder()
    items: list[object] = []
    idx = 0
    s = out.strip()
    while idx < len(s):
        while idx < len(s) and s[idx].isspace():
            idx += 1
        if idx >= len(s):
            break
        obj, idx = decoder.raw_decode(s, idx)
        if isinstance(obj, list):
            items.extend(obj)
        else:
            items.append(obj)
    return items


def check_live(rev: str) -> tuple[bool, list[str]]:
    notes: list[str] = []
    ok = True

    all_checks = {**LOCAL_BRIDGE_CHECKS, **REMOTE_COMPILER_CHECKS}
    for rel, needles in all_checks.items():
        data = gh_json(f"repos/rust-lang/rust/contents/{rel}?ref={rev}")
        assert isinstance(data, dict)
        text = base64.b64decode(data["content"]).decode("utf-8")
        for needle in needles:
            if needle not in text:
                notes.append(f"[DIFF] {rel}@{rev[:12]}: missing {needle!r}")
                ok = False
        notes.append(f"[OK] remote {rel}@{rev[:12]} ({len(text.encode('utf-8'))} B)")

    churn_paths = [
        "library/proc_macro/src/bridge/server.rs",
        "compiler/rustc_expand/src/proc_macro.rs",
        "compiler/rustc_expand/src/proc_macro_server.rs",
        "compiler/rustc_metadata/src/creader.rs",
        "compiler/rustc_metadata/src/host_dylib.rs",
        "compiler/rustc_public",
        "compiler/rustc_middle/src/mir",
    ]
    for p in churn_paths:
        commits = gh_json(
            f"repos/rust-lang/rust/commits?sha={rev}&path={p}&since={CHURN_SINCE}&until={CHURN_UNTIL}&per_page=100",
            paginate=True,
        )
        assert isinstance(commits, list)
        notes.append(f"[CHURN {CHURN_SINCE[:10]}..{CHURN_UNTIL[:10]}] {p}: {len(commits)} commits")

    for num in (160389, 157590, 157709):
        issue = gh_json(f"repos/rust-lang/rust/issues/{num}")
        assert isinstance(issue, dict)
        notes.append(
            f"[WASM #{num}] state={issue['state']} updated={issue['updated_at'][:10]} title={issue['title']!r}"
        )
    return ok, notes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="Query rust-lang/rust via gh api")
    parser.add_argument("--rev", default=PINNED_REV, help="rust-lang/rust revision for --live")
    args = parser.parse_args(argv)

    ok_local, local_notes = check_local_rust_src()
    for line in local_notes:
        print(line)

    if args.live:
        ok_live, live_notes = check_live(args.rev)
        for line in live_notes:
            print(line)
        return 0 if (ok_local and ok_live) else 1

    if not ok_local:
        print("Hint: install `rust-src` or re-run with `--live` to verify against rust-lang/rust.", file=sys.stderr)
        return 1
    print("[PASS] Local rust-src proc_macro bridge audit checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
