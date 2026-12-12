#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fast deterministic pre-Gate-1/Gate-2 linter for Anneal MIR/rustc changes.

Checks diffs against `--base` (default `origin/main`) in `<30s` with zero LLM
or heavy compiler/Lean builds:

1. Newly added `CoreCallOp` variants missing `ci/stdlib_intrinsics.toml`
   classification, gated off (`false` / `.unsupported`) or missing Lean/Rust
   wiring, or lacking guard-mutation references under `ci/guard_mutation/`.
2. Diff-added Rust negative tests passing CLI-rejected
   `--exclude-trait=core::ops::Drop` (blocking) or asserting `"unsupported"`
   status without verifying a refusal reason substring (advisory).
3. Diff-added `LocalExpnId::fresh` calls lacking a nearby well-formed
   upstream-rustc workaround anchor (`#NNNN`, blocking).
4. Fast deterministic lockstep suite:
   - `ci/gen_stdlib_intrinsics.py --check`
   - `ci/check_taxonomy_lockstep.py`
   - `ci/generate_semantics_profile_card.py --check`
   - `ci/audit_rustc_workarounds.py`
   - `ci/check_fast_manifest_hygiene.py`
5. Trusted review-surface awareness warning: reports exact added non-test
   `trusted/` LOC, warns when exceeding 1,500 LOC (unless mechanical split),
   and warns on any `trusted/audit/**` path touches.
6. Provenance read-guard audit (advisory): warns on added/modified (or
   guard-deleted) `MirSemantics` raw-byte-to-scalar decoders or
   `decodeVal*`/`loadIndirect*`/`ptrRead*` helpers lacking `anyByteHasProv`
   (or explicit allow comment), prompting verification that pointer-bearing
   bytes cannot reach the scalar decode path.
7. Commit-message path and trust-claim drift: flags explicit change-claim
   citations of `trusted/**` (and bullet-header `ci/`/`theory/`/
   `correspondence/` paths) absent from the diff, warns on ambiguous
   contextual `trusted/**` citations, and flags whole-PR zero-TCB claims when
   trusted or CI files change.
8. Shell/Dockerfile `errexit` traps and Python subprocess env sanitization:
   flags `for ...; do ... && ...; done` traps, mixed `&& ...;` chains inside
   Dockerfile `RUN` instructions under `errexit` (tracking `case ... esac`),
   and `ci/**/*.py` `subprocess.{run,Popen,check_output,call,check_call}`
   invocations of untrusted/archive/fixture scripts without unconditionally
   sanitized `env=` (fail-closed allowlist: `strip_actions_env(...,
   include_oidc=True)`, clean dict literals/merges, tracked sanitized vars, or
   caller-supplied function parameters).
9. `trusted/rustc-capture` entrypoint and lowering guards: flags new or
   regressed `pub fn extract_*`/`lower_*` entrypoints omitting `has_errors`
   and `verify_sysroot_only_crates` (including delegated-helper regressions
   and pure-line deletions), `size_of` lowering paths omitting `is_sized` or
   `is_supported_v2_local`, and `CopyForDeref` arms collapsed into `Use`.

Security & isolation: this script reads only Git objects, exported target
trees (`git archive`), or local working-tree data files. Subprocesses in the
lockstep suite always execute the trusted scripts co-located with this file
(never candidate `ci/*.py` scripts) with GitHub Actions and OIDC credential
environment variables stripped (`strip_actions_env(..., include_oidc=True)`).
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import asdict, dataclass
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from typing import Any

# `python3 -I` omits the script's directory from `sys.path`.
_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_ci_lib import strip_actions_env  # noqa: E402
from check_pr_hygiene import (  # noqa: E402
    Git as HygieneGit,
    WORKAROUND_ANCHOR_RE,
    WORKAROUND_ISSUE_RE,
    WORKAROUND_MARKERS,
    WORKAROUND_PENDING,
    WORKAROUND_TAG,
    scan_workarounds,
    tree_workarounds,
    workaround_in_scope,
)
from check_taxonomy_lockstep import (  # noqa: E402
    LEAN_BLOCK_RE,
    LEAN_TOK_RE,
    RUST_BLOCK_RE,
    _strip_comments_and_strings,
    rust_enum_variants,
)
from gen_stdlib_intrinsics import load_registry  # noqa: E402
from pr_preflight import (  # noqa: E402
    _DIFF_BASE_FLAGS,
    _run_git,
    _run_git_bytes,
    resolve_repo_toplevel,
)

SCHEMA = "anneal-mir-preflight/v1"
MAX_TRUSTED_NONTEST_ADDED_LOC = 1500
MECHANICAL_SPLIT_MAX_NET_LOC = 150
MECHANICAL_SPLIT_MIN_DEL_RATIO = 0.90

TERMINATORS_LEAN_PATH = "trusted/lean/Trusted/MirAst/Terminators.lean"
TERMINATORS_RS_PATH = "trusted/rustc-capture/src/ir/terminators.rs"
CALLS_TERM_V2_PATH = "trusted/lean/Trusted/MirSemantics/Step/CallsTermV2.lean"
INTRINSICS_TOML_PATH = "ci/stdlib_intrinsics.toml"

EXCLUDE_TRAIT_DROP_RE = re.compile(
    r"--exclude-trait(?:=|\s+|[\"'],\s*[\"'])core::ops::(?:drop::)?Drop\b"
)
UNSUPPORTED_EQ_RE = re.compile(
    r'(?:assert_eq!\s*\([^;]*?,\s*"unsupported"|==\s*"unsupported")'
)
EMPTY_REFUSAL_CALL_RE = re.compile(
    r'(?:assert_rejected\s*\([^;]*?,\s*"unsupported"\s*,[^;]*?,\s*""\s*\)'
    r'|expect_capture_refused\s*\(\s*""\s*\))'
)
LOCAL_EXPN_FRESH_RE = re.compile(r"\bLocalExpnId::fresh\b")
FN_DEF_RE = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+)*fn\s+\w+"
)

# Rust tokenizer supporting `\\\n` multi-line string continuations while keeping
# `//` single-line and preventing Rust lifetimes (`'a`) from spanning lines.
MIR_RUST_TOK_RE = re.compile(
    r'//[^\n]*|/\*|(?<![A-Za-z0-9_])[bc]?r(#*)"'
    r'|(?<![A-Za-z0-9_])[bc]?"(?:\\[\s\S]|[^"\\])*"'
    r"|(?<![A-Za-z0-9_\'])b?'(?:\\[^\n]{1,10}|[^'\\\n])'"
)

_DIFF_HEADER_PATH_RE = re.compile(r"^diff --git a/(.+) b/(.+)$")
_HUNK_HEADER_RE = re.compile(
    r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@"
)

# Real Profile v2 `CoreCallOp` executor definitions (excluding forwarding
# routers `execCoreCallWithMemOutcome` / `execCoreCallOpWithMemOutcome`).
_CORE_CALL_EXECUTORS: tuple[tuple[str, str, bool], ...] = (
    (
        "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
        "execCoreCallOp",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "execCoreContractOpInfallible",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
        "execCoreContractOpOutcome",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
        "execAllocCoreCallInfallible",
        False,
    ),
    (
        "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
        "execAllocCoreCallOutcome",
        False,
    ),
    (CALLS_TERM_V2_PATH, "evalTerminatorV2", True),
)

_LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|meta|noncomputable|private|protected|unsafe|partial)\s+)*"
    r"(?:def|partial\s+def|abbrev|theorem|lemma|structure|inductive)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.M,
)

# Constants and patterns for provenance, commit-msg, shell/Dockerfile, and
# rustc-capture preflight checks.
PROVENANCE_ALLOW_COMMENT = "-- preflight-allow: provenance-checked-by-caller"
SHELL_ERREXIT_ALLOW_COMMENT = "# preflight-allow: shell-errexit"
SUBPROCESS_ENV_ALLOW_COMMENT = "# preflight-allow: subprocess-env"
CAPTURE_ENTRYPOINT_ALLOW_COMMENT = (
    "// preflight-allow: entrypoint-guarded-by-caller"
)
SIZE_OF_GUARD_ALLOW_COMMENT = "// preflight-allow: size-of-guarded"
COPY_FOR_DEREF_ALLOW_COMMENT = "// preflight-allow: copy-for-deref-semantics"

_LEAN_FN_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|meta|noncomputable|private|protected|unsafe|partial)[ \t]+)*"
    r"(?:def|partial[ \t]+def|abbrev)[ \t]+([A-Za-z_][A-Za-z0-9_']*)",
    re.M,
)
_LEAN_SECTION_BOUNDARY_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|meta|noncomputable|private|protected|unsafe|partial)[ \t]+)*"
    r"(?:def|partial[ \t]+def|abbrev|theorem|lemma|inductive|structure|instance|"
    r"section|namespace|end)\b",
    re.M,
)
_PROV_TARGET_CALL_RE = re.compile(
    r"\b(?:decodeVal|loadIndirect|ptrRead)[A-Za-z0-9_']*\b"
)
_PROV_RAW_BYTE_READ_RE = re.compile(
    r"\binitBytes\?(?![A-Za-z0-9_'])"
    r"|\bAllocByte\.init\s+[A-Za-z_][A-Za-z0-9_']*\s+_"
    r"|(?<![A-Za-z0-9_'])\.init\s+[A-Za-z_][A-Za-z0-9_']*\s+_"
)
_PROV_READ_BYTES_RE = re.compile(r"\breadBytes\b")
_PROV_DECODE_INT_RE = re.compile(r"\b(?:decodeUInt|natOfLeBytes)\b")
_PROV_SCALAR_VALUE_RE = re.compile(
    r"(?<![A-Za-z0-9_'])\.scalar\b"
    r"|\bVal\.scalar\b"
    r"|\bScalarVal\b"
    r"|\bevalConstLit(?:V2)?\b"
    r"|\bBitVec\.ofNat\b"
    r"|\bInt\.ofNat\b"
    r"|\bdecodeUInt\b"
    r"|\bnatOfLeBytes\b"
    r"|(?<![A-Za-z0-9_'])\.(?:bool|char|nonZero|rangeTo|rangeFrom)\b"
)
_PROV_STRICT_SCALAR_RE = re.compile(
    r"(?<![A-Za-z0-9_'])\.scalar\b"
    r"|\bVal\.scalar\b"
    r"|\bScalarVal\b"
    r"|\bevalConstLit(?:V2)?\b"
    r"|\bBitVec\.ofNat\b"
    r"|(?<![A-Za-z0-9_'])\.(?:bool|char|nonZero|rangeTo|rangeFrom)\b"
)
_PROV_PTR_READ_RE = re.compile(r"\bptrRead[A-Za-z0-9_']*\b")
_PROV_DECODE_VAL_RE = re.compile(r"\bdecodeVal[A-Za-z0-9_']*\b")
_PROV_PTR_ONLY_RE = re.compile(r"\breadPtrProv\?(?![A-Za-z0-9_'])")
_PROV_GUARD_RE = re.compile(r"\banyByteHasProv\b")

_URL_RE = re.compile(r"https?://\S+")
_COMMIT_TRUSTED_PATH_RE = re.compile(
    r"(?<![A-Za-z0-9_./:-])"
    r"((?:anneal/)?trusted/[A-Za-z0-9_./-]+\.(?:rs|lean|py|sh|toml|json))"
    r"(?![A-Za-z0-9_/*-]|\.[A-Za-z0-9_])"
)
_COMMIT_BULLET_PATH_RE = re.compile(
    r"^\s*[-*]\s+`?((?:anneal/)?(?:trusted|ci|theory|correspondence)/"
    r"[A-Za-z0-9_./-]+\.(?:rs|lean|py|sh|toml|json))`?"
    r"(?:\s*\(([^)]*)\))?\s*:(.*)$"
)
_COMMIT_CHANGE_VERB_BEFORE_RE = re.compile(
    r"\b(?:add(?:s|ed|ing)?|updat(?:e[sd]?|ing)|modif(?:y|ies|ied|ying)"
    r"|edit(?:s|ed|ing)?|chang(?:e[sd]?|ing)|remov(?:e[sd]?|ing)"
    r"|delet(?:e[sd]?|ing)|patch(?:es|ed|ing)?|fix(?:es|ed|ing)?"
    r"|extend(?:s|ed|ing)?|rewrit(?:e[s]?|ing)|rewrote|refactor(?:s|ed|ing)?)"
    r"(?:\s+(?:the|a|an|to|in|into|of|on|file|files|[A-Za-z0-9_`:.-]+)){0,4}"
    r"\s+`?$",
    re.I,
)
_COMMIT_NEGATION_BEFORE_RE = re.compile(
    r"(?:"
    r"without\s+(?:changing|modifying|touching|editing|altering)"
    r"|(?:zero|no)\s+(?:edits?|changes?|modifications?)"
    r"|\b(?:unchanged|untouched|unmodified|preserving|preserve|omits?|omitting)"
    r"|\bnever\s+(?:reaches?|touches?|modifies?|edits?)"
    r"|\bdoes\s+not\s+(?:touch|modify|change|edit)"
    r"|\b(?:leaving|outside|excluding|instead\s+of|rather\s+than|unlike)"
    r"|\bcompared\s+(?:to|with)"
    r"|\b(?:reverted|dropped|moved\s+out\s+of)"
    r"|\bnot\s+(?:modified|touched|changed)"
    r"|\b(?:follow-?up|wiring\s+pr|future\s+pr|tracked\s+for)"
    r")\b",
    re.I,
)
_COMMIT_DEFERRED_BEFORE_RE = re.compile(
    r"\b(?:follow-?up|wiring\s+pr|future\s+pr|tracked\s+for)\b",
    re.I,
)
_COMMIT_CONTEXTUAL_ADJACENT_RE = re.compile(
    r"\b(?:against|from|via|matching|defined\s+in|declared\s+in|pinned\s+in"
    r"|backed\s+by|lockstep\s+with|see|refers?\s+to|referring\s+to"
    r"|reads?\s+from|reading\s+from)"
    r"(?:\s+(?:the|a|an)){0,2}\s+`?$",
    re.I,
)
_COMMIT_UNCHANGED_AFTER_RE = re.compile(
    r"\b(?:unchanged|untouched|unmodified|not\s+(?:modified|touched|changed))\b",
    re.I,
)
_COMMIT_VERIF_PASS_AFTER_RE = re.compile(
    r"(?:\b(?:(?:tests?|checks?|ci|audit|suite|script|preflight|lint|build|run|replay)"
    r"\s+pass(?:ed|es|ing)?"
    r"|passed\s+(?:all\s+)?(?:[0-9]+(?:/[0-9]+)?\s+)?(?:unit\s+)?"
    r"(?:tests?|checks?|ci|audit|preflight|lint|verification)"
    r"|0\s+(?:errors|warnings|findings))\b"
    r"|^\s*(?:all\s+)?passed(?:\s*$|\s*[.,!;(]"
    r"|\s+(?:on\s+(?:local|ci|host|all|head|main)|with\s+0)\b))",
    re.I,
)
_COMMIT_BULLET_CHANGE_VERB_RE = re.compile(
    r"\b(?:add(?:s|ed|ing)?|updat(?:e[sd]?|ing)|modif(?:y|ies|ied|ying)"
    r"|edit(?:s|ed|ing)?|chang(?:e[sd]?|ing)|remov(?:e[sd]?|ing)"
    r"|delet(?:e[sd]?|ing)|patch(?:es|ed|ing)?|fix(?:es|ed|ing)?"
    r"|extend(?:s|ed|ing)?|rewrit(?:e[s]?|ing)|rewrote|refactor(?:s|ed|ing)?"
    r"|enforc(?:e[sd]?|ing)|implement(?:s|ed|ing)?|wir(?:e[sd]?|ing)"
    r"|introduc(?:e[sd]?|ing)|drop(?:s|ped|ping)?|split(?:s|ting)?)\b",
    re.I,
)
_ZERO_TCB_WHOLE_PR_CLAIM_RE = re.compile(
    r"(?:"
    r"\bthis\s+(?:pr|commit|change|patch|diff)\s+"
    r"(?:is\s+|stays?\s+|remains?\s+)?[\"'`]?(?:zero[- ]?tcb|0[- ]?tcb)[\"'`]?"
    r"(?![A-Za-z0-9_-])"
    r"|(?<![A-Za-z0-9_-])[\"'`]?(?:zero[- ]?tcb|0[- ]?tcb)[\"'`]?\s+"
    r"(?:pr|commit|change|patch|refactor|workstream|surface|delta"
    r"|files?|edits?|changes?|modifications?|loc|lines?|touches?)\b"
    r"|\(\s*(?:zero[- ]?tcb|0[- ]?tcb)\s*\)"
    r")",
    re.I,
)
_ZERO_TCB_COMPONENT_RE = re.compile(
    r"(?<![A-Za-z0-9_-])(?:zero[- ]?tcb|0[- ]?tcb)(?![A-Za-z0-9_-])",
    re.I,
)
_ZERO_TCB_NEGATED_BEFORE_RE = re.compile(
    r"\b(?:non-|not(?:\s+a)?\s+|tests?\s+|testing\s+|covering\s+"
    r"|detect(?:s|ing)?\s+|flags?\s+|flagging\s+|misleading\s+)$",
    re.I,
)
_ZERO_TCB_META_AFTER_RE = re.compile(
    r"""^["'`]?\s+(?:diffs?|tests?|cases?|checks?|claims?|fixtures?|paths?|detector|guard|rule|wording)\b""",
    re.I,
)

_SHELL_TOK_RE = re.compile(
    r";;&|;&|;;|&&|\|\||[;()|&{}!]|[^\s;()|&{}!]+"
)
_SHELL_GUARD_AFTER_RE = re.compile(
    r"\|\|\s*(?:exit|return|die|fail)\b"
)
_SHELL_CMD_START_TOKS = frozenset(
    {
        "\n",
        ";",
        ";;",
        ";&",
        ";;&",
        "&&",
        "||",
        "|",
        "{",
        "(",
        "do",
        "then",
        "else",
        "elif",
        "!",
    }
)
_SUBPROCESS_EXEC_FNS = frozenset(
    {"run", "Popen", "check_output", "call", "check_call"}
)
_SHELL_HEREDOC_OP_RE = re.compile(
    r"<<(-?)[ \t]*(?:'([^'\n]+)'|\"([^\"\n]+)\"|\\?([A-Za-z0-9_.-]+))"
)
_SHELL_SET_ERREXIT_RE = re.compile(
    r"\bset\s+(?:(?:[-+]o\s+[A-Za-z0-9_-]+|[-+](?!o\b)[A-Za-z]+)\s+)*"
    r"(?:-[A-Za-z]*e[A-Za-z]*|-o\s+errexit)\b"
)
_UNTRUSTED_TARGET_RE = re.compile(
    r"\b(?:untrusted|archive|tarball|fixture|candidate|exported|extracted|"
    r"unpacked|guest|external|user_script|scan_dir|pr_tree|pr_dir|"
    r"stage_dir|unpack_dir|extract_dir)[A-Za-z0-9_]*\b",
    re.I,
)
_SCRIPT_EXEC_RE = re.compile(
    r"\b(?:bash|sh|python3?|sys\.executable|script|hook)\b|\.(?:py|sh)\b",
    re.I,
)

_PUB_CAPTURE_ENTRY_RE = re.compile(
    r"^\s*pub\s+(?:async\s+|unsafe\s+|const\s+)*fn\s+"
    r"((?:extract_|lower_)[A-Za-z0-9_]+)\b"
)
_ANY_RUST_FN_RE = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+|unsafe\s+|const\s+)*fn\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)\b"
)
_SIZE_OF_LOWERING_RE = re.compile(
    r'"(?:core|std)::mem::size_of"|\bsym::size_of\b|\bNullOp::SizeOf\b'
)
_MEM_SIZE_OF_CTOR_RE = re.compile(r"\bCoreCallOp::MemSizeOf\b")
_COPY_FOR_DEREF_RE = re.compile(r"\bCopyForDeref\b")
_PAT_USE_COLLAPSE_RE = re.compile(
    r"\b(?:Rvalue|Operand)::Use\b|(?:^|\|)\s*Use\s*[({.]"
)
_RHS_USE_CONSTRUCT_RE = re.compile(r"\bRvalue::Use\b")
_DEREF_REBORROW_PRESERVED_RE = re.compile(
    r"\b(?:CopyForDeref|Reborrow|UseRetag|reborrow|deref_reborrow|"
    r"copy_for_deref)\b"
)

# Helpers shared by many `CoreCallOp` arms; excluded when matching
# op-specific helpers to `ci/guard_mutation/*.toml` entries.
_GENERIC_LEAN_HELPERS = frozenset({
    "beq",
    "true",
    "false",
    "none",
    "some",
    "ok",
    "error",
    "fault",
    "unsupported",
    "undefined",
    "panicked",
    "ofExcept",
    "refValidInMem",
    "extractCallerMemory",
    "checkValV2",
    "layoutOfTyV2",
    "isSupportedV2LocalTy",
    "isSupportedV2DataTy",
    "isSupportedV2PointeeTy",
    "isUnsizedTy",
    "execCoreCallOp",
    "execCoreContractOpOutcome",
    "execCoreContractOpInfallible",
    "execAllocCoreCallOutcome",
    "execAllocCoreCallInfallible",
})


@dataclass(frozen=True)
class Finding:
    check: str
    severity: str  # "error" | "warning"
    code: str
    path: str
    line: int | None
    message: str

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


def _camel_to_snake(name: str) -> str:
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name).lower()


def _normalize_repo_path(path: str) -> str:
    norm = path.replace("\\", "/")
    while norm.startswith(("./", "/")):
        norm = norm[2:] if norm.startswith("./") else norm[1:]
    if norm.startswith("anneal/"):
        norm = norm[len("anneal/") :]
        while norm.startswith(("./", "/")):
            norm = norm[2:] if norm.startswith("./") else norm[1:]
    return norm


def _is_trusted_path(path: str) -> bool:
    return _normalize_repo_path(path).startswith("trusted/")


def _is_trusted_test_path(path: str) -> bool:
    norm = _normalize_repo_path(path)
    if not norm.startswith("trusted/"):
        return False
    parts = [seg for seg in norm.split("/") if seg]
    fname = parts[-1] if parts else ""
    if any(seg in ("tests", "benches", "fixtures") for seg in parts):
        return True
    if fname in ("tests.rs", "test.rs"):
        return True
    if fname.endswith(("_test.rs", "_tests.rs", "Test.lean", "Tests.lean")):
        return True
    if fname.startswith("test_") and fname.endswith((".rs", ".lean")):
        return True
    return False


def _git_blob_text(
    repo_dir: Path,
    rev: str,
    rel_path: str,
) -> str | None:
    res = _run_git(repo_dir, ["show", f"{rev}:{rel_path}"])
    if res.returncode != 0:
        return None
    return res.stdout


def _target_file_text(
    repo_dir: Path,
    head_ref: str,
    rel_path: str,
    *,
    working_tree: bool,
) -> str | None:
    if working_tree:
        p = repo_dir / rel_path
        if p.is_symlink() or not p.is_file():
            return None
        return p.read_text(encoding="utf-8", errors="replace")
    return _git_blob_text(repo_dir, head_ref, rel_path)


def _list_target_files(
    repo_dir: Path,
    head_ref: str,
    prefix: str,
    suffix: str,
    *,
    working_tree: bool,
) -> list[str]:
    if working_tree:
        root = repo_dir / prefix
        if not root.is_dir():
            return []
        found = []
        for p in sorted(root.rglob(f"*{suffix}")):
            if p.is_file() and not p.is_symlink():
                found.append(p.relative_to(repo_dir).as_posix())
        return found
    res = _run_git(repo_dir, ["ls-tree", "-r", "--name-only", "-z", head_ref, prefix])
    if res.returncode != 0:
        return []
    return sorted(
        p for p in res.stdout.split("\x00") if p and p.endswith(suffix)
    )


def _resolve_merge_base(repo_dir: Path, base_ref: str, head_ref: str) -> str:
    res = _run_git(
        repo_dir, ["merge-base", "--end-of-options", base_ref, head_ref]
    )
    if res.returncode != 0 or not res.stdout.strip():
        err = (res.stderr or res.stdout).strip()
        raise RuntimeError(
            f"git merge-base {base_ref} {head_ref} failed: {err}"
        )
    return res.stdout.strip()


def _parse_diff_added_and_removed(
    patch: str,
) -> tuple[
    dict[str, list[tuple[int, str]]],
    dict[str, list[tuple[int, str, bool]]],
]:
    """Extract post-image added lines and `(anchor_line, text, is_trailing)`."""
    added: dict[str, list[tuple[int, str]]] = {}
    removed: dict[str, list[tuple[int, str, bool]]] = {}
    cur_file: str | None = None
    cur_line = 0
    hunk_new_start = 0
    hunk_new_count = 0
    rem_old = 0
    rem_new = 0
    in_hunk = False
    hunk_removed: list[str] = []

    def _flush_hunk_removed() -> None:
        if cur_file is None or not hunk_removed:
            hunk_removed.clear()
            return
        # A deleted line sits directly above the next untouched post-image line
        # (`next_line`) iff no deleted non-comment code line follows it in the
        # same hunk. Trailing entries anchor at `next_line - 1` (`0` before line
        # 1) with `is_trailing=True`; earlier entries belonged to deleted code
        # inside the hunk and anchor at `max(1, hunk_new_start)` with
        # `is_trailing=False` so they never leak across a code fence.
        seen_code_after = False
        flags_rev: list[bool] = []
        for txt in reversed(hunk_removed):
            flags_rev.append(not seen_code_after)
            s = txt.strip()
            if s and not s.startswith(("#", "//", "/*", "--", "/-")):
                seen_code_after = True
        trailing_anchor = (
            hunk_new_start
            if hunk_new_count == 0
            else hunk_new_start + hunk_new_count - 1
        )
        hunk_anchor = (
            hunk_new_start if hunk_new_count == 0 else max(1, hunk_new_start)
        )
        for txt, is_trailing in zip(hunk_removed, reversed(flags_rev)):
            removed[cur_file].append(
                (trailing_anchor if is_trailing else hunk_anchor, txt, is_trailing)
            )
        hunk_removed.clear()

    for raw in patch.split("\n"):
        if in_hunk:
            if raw.startswith("\\"):
                continue
            if rem_old == 0 and rem_new == 0:
                _flush_hunk_removed()
                in_hunk = False
            else:
                if raw.startswith("+") and rem_new > 0:
                    if cur_file is not None and cur_line > 0:
                        added[cur_file].append((cur_line, raw[1:]))
                    cur_line += 1
                    rem_new -= 1
                    continue
                if raw.startswith("-") and rem_old > 0:
                    if cur_file is not None:
                        hunk_removed.append(raw[1:])
                    rem_old -= 1
                    continue
                if raw.startswith(" ") and rem_old > 0 and rem_new > 0:
                    cur_line += 1
                    rem_old -= 1
                    rem_new -= 1
                    continue
                raise ValueError(
                    f"malformed diff hunk line in {cur_file or '<unknown>'}: "
                    f"{raw[:80]!r} (rem_old={rem_old}, rem_new={rem_new})"
                )

        if raw.startswith("diff --git "):
            _flush_hunk_removed()
            m_hdr = _DIFF_HEADER_PATH_RE.match(raw)
            cur_file = m_hdr.group(2) if m_hdr else None
            if cur_file is not None:
                added.setdefault(cur_file, [])
                removed.setdefault(cur_file, [])
            cur_line = 0
            continue
        if raw.startswith("+++ "):
            target = raw[4:]
            if target == "/dev/null":
                cur_file = None
            elif target.startswith("b/"):
                cur_file = target[2:]
                added.setdefault(cur_file, [])
                removed.setdefault(cur_file, [])
            else:
                cur_file = target
                added.setdefault(cur_file, [])
                removed.setdefault(cur_file, [])
            continue
        if raw.startswith("--- "):
            continue
        if raw.startswith("@@ "):
            _flush_hunk_removed()
            m = _HUNK_HEADER_RE.match(raw)
            if not m:
                raise ValueError(
                    f"malformed hunk header in {cur_file or '<unknown>'}: "
                    f"{raw[:80]!r}"
                )
            old_c, new_c = m.group(2), m.group(4)
            rem_old = 1 if old_c is None else int(old_c)
            rem_new = 1 if new_c is None else int(new_c)
            hunk_new_start = int(m.group(3))
            hunk_new_count = rem_new
            cur_line = hunk_new_start
            in_hunk = True
    if in_hunk and (rem_old != 0 or rem_new != 0):
        raise ValueError(
            f"truncated diff hunk in {cur_file or '<unknown>'} "
            f"(rem_old={rem_old}, rem_new={rem_new})"
        )
    _flush_hunk_removed()
    return added, removed


def _parse_added_diff_lines(patch: str) -> dict[str, list[tuple[int, str]]]:
    """Extract post-image `(line_number, text)` strictly within hunk bounds."""
    added, _ = _parse_diff_added_and_removed(patch)
    return added


def _collect_diff_added_and_removed(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> tuple[
    dict[str, list[tuple[int, str]]],
    dict[str, list[tuple[int, str, bool]]],
]:
    diff_range = [mb_sha] if working_tree else [f"{mb_sha}..{head_ref}"]
    res = _run_git(
        repo_dir,
        [*_DIFF_BASE_FLAGS, "--unified=0", *diff_range],
        timeout=60.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git diff failed: {res.stderr.strip()}")
    added, removed = _parse_diff_added_and_removed(res.stdout)
    if working_tree:
        untracked = _run_git(
            repo_dir,
            ["ls-files", "--others", "--exclude-standard", "-z"],
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\x00"):
                if not rel:
                    continue
                p = repo_dir / rel
                if not p.is_file() or p.is_symlink():
                    continue
                try:
                    raw_text = p.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    continue
                if not raw_text:
                    lines = []
                elif raw_text.endswith("\n"):
                    lines = raw_text[:-1].split("\n")
                else:
                    lines = raw_text.split("\n")
                added[rel] = [(idx, ln) for idx, ln in enumerate(lines, 1)]
    return added, removed


def _collect_diff_added_lines(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> dict[str, list[tuple[int, str]]]:
    added, _ = _collect_diff_added_and_removed(
        repo_dir, mb_sha, head_ref, working_tree=working_tree
    )
    return added


def _collect_diff_numstat(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[tuple[str, int, int]]:
    diff_range = [mb_sha] if working_tree else [f"{mb_sha}..{head_ref}"]
    res = _run_git(
        repo_dir,
        [*_DIFF_BASE_FLAGS, "--numstat", *diff_range],
        timeout=60.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git diff --numstat failed: {res.stderr.strip()}")
    rows: list[tuple[str, int, int]] = []
    for raw in res.stdout.splitlines():
        if not raw:
            continue
        parts = raw.split("\t")
        if len(parts) < 3:
            continue
        add_s, del_s, path = parts[0], parts[1], parts[-1]
        adds = int(add_s) if add_s.isdigit() else 0
        dels = int(del_s) if del_s.isdigit() else 0
        rows.append((path, adds, dels))
    if working_tree:
        seen = {p for p, _, _ in rows}
        untracked = _run_git(
            repo_dir,
            ["ls-files", "--others", "--exclude-standard", "-z"],
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\x00"):
                if not rel or rel in seen:
                    continue
                p = repo_dir / rel
                if not p.is_file() or p.is_symlink():
                    continue
                try:
                    raw_text = p.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    n = 0
                else:
                    if not raw_text:
                        n = 0
                    elif raw_text.endswith("\n"):
                        n = len(raw_text[:-1].split("\n"))
                    else:
                        n = len(raw_text.split("\n"))
                rows.append((rel, n, 0))
    return rows


def lean_inductive_ctors_from_text(src: str, name: str) -> list[str] | None:
    """Parse constructor names of Lean `inductive <name>` from source text."""
    ctor_re = re.compile(
        r"\|\s*(?:@\[[^\]]*\]\s*|(?:private|protected)\s+)*"
        r"([A-Za-z_][A-Za-z0-9_']*)"
    )
    lines = _strip_comments_and_strings(
        src, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
    ).split("\n")
    for idx, line in enumerate(lines):
        if re.match(r"^\s*inductive\s+" + re.escape(name) + r"\b", line):
            mw0 = re.search(r"\bwhere\b", line)
            seen_where = mw0 is not None
            ctors = ctor_re.findall(line[mw0.end() :]) if mw0 else []
            base = len(line) - len(line.lstrip())
            for nxt in lines[idx + 1 :]:
                stripped = nxt.lstrip()
                if not stripped:
                    continue
                ind = len(nxt) - len(stripped)
                if (
                    ind <= base
                    and not stripped.startswith("|")
                    and not (not seen_where and re.match(r"where\b", stripped))
                ):
                    break
                if not seen_where and (mw := re.search(r"\bwhere\b", stripped)):
                    seen_where = True
                    ctors.extend(ctor_re.findall(stripped[mw.end() :]))
                elif stripped.startswith("|"):
                    ctors.extend(ctor_re.findall(nxt))
            return ctors
    return None


def _extract_lean_match_arms(
    clean_text: str,
    ctor: str,
    *,
    require_core_call_prefix: bool = False,
) -> list[tuple[int, str]]:
    """Extract `(start_indent, arm_body)` for all Lean `.<ctor>` match arms."""
    lines = clean_text.split("\n")
    ctor_pat = rf"(?:(?<![A-Za-z0-9_])|\bCoreCallOp)\.{re.escape(ctor)}\b"
    if require_core_call_prefix:
        pat = re.compile(
            rf"^(\s*)\|(?:(?!=>)[^\n])*\.coreCall\b"
            rf"(?:(?!=>)[^\n])*{ctor_pat}"
        )
    else:
        pat = re.compile(
            rf"^(\s*)\|(?:(?!=>)[^\n])*{ctor_pat}"
        )
    arms: list[tuple[int, str]] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = pat.match(line)
        if not m:
            i += 1
            continue
        indent = len(m.group(1))
        arm_lines = [line]
        j = i + 1
        while j < len(lines):
            nxt = lines[j]
            stripped = nxt.lstrip()
            if not stripped:
                j += 1
                continue
            nxt_ind = len(nxt) - len(stripped)
            if nxt_ind < indent:
                break
            if (
                nxt_ind == indent
                and stripped.startswith("|")
                and "=>" in "\n".join(arm_lines)
            ):
                break
            arm_lines.append(nxt)
            j += 1
        arms.append((indent, "\n".join(arm_lines)))
        i = j
    return arms


def _extract_lean_def_body(clean_text: str, def_name: str) -> str:
    """Return the declaration body for Lean `def <def_name>`."""
    pat = re.compile(
        rf"^\s*(?:@\[[^\]]*\]\s*)*"
        rf"(?:(?:public|meta|noncomputable|private|protected|unsafe|"
        rf"partial)\s+)*(?:def|partial\s+def)\s+{re.escape(def_name)}\b",
        re.M,
    )
    m = pat.search(clean_text)
    if not m:
        return ""
    rest = clean_text[m.end() :]
    end_m = re.search(
        r"\n(?:@\[[^\]]*\]\s*)*"
        r"(?:(?:public|meta|noncomputable|private|protected|unsafe|"
        r"partial)\s+)*(?:def|partial\s+def|theorem|lemma|abbrev|inductive|"
        r"structure|instance|section|namespace|end)\b",
        rest,
    )
    return rest[: end_m.start()] if end_m else rest


def _collect_lean_declared_symbols(
    sem_clean: dict[str, str],
) -> tuple[set[str], dict[str, dict[str, str]]]:
    """Return `(declared_names, {file_rel: {sym: normalized_decl_text}})`."""
    declared_syms: set[str] = set()
    bodies_by_file: dict[str, dict[str, str]] = {}
    for rel, txt in sem_clean.items():
        ms = list(_LEAN_DECL_RE.finditer(txt))
        file_map: dict[str, str] = {}
        for i, m in enumerate(ms):
            sym = m.group(1)
            declared_syms.add(sym)
            end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
            file_map[sym] = " ".join(txt[m.start() : end].split())
        bodies_by_file[rel] = file_map
    return declared_syms, bodies_by_file


def _arm_rhs_after_arrow(arm_text: str) -> str:
    idx = arm_text.find("=>")
    if idx < 0:
        return ""
    return arm_text[idx + 2 :].strip()


def _is_unconditional_unsupported_rhs(rhs: str) -> bool:
    norm = " ".join(rhs.split())
    return norm in {
        ".error .unsupported",
        ".fault .unsupported",
        "some (.error .unsupported)",
        "some (.fault .unsupported)",
        "CoreCallOutcome.fault .unsupported",
        "some (CoreCallOutcome.fault .unsupported)",
        "false",
    }


def _arm_dispatches_meaningfully(arms: list[tuple[str, str]]) -> bool:
    if not arms:
        return False
    for _, arm in arms:
        rhs = _arm_rhs_after_arrow(arm)
        if rhs and not _is_unconditional_unsupported_rhs(rhs):
            return True
    return False


def _core_call_admitted_gated_false(calls_term_src: str, ctor: str) -> bool:
    clean = _strip_comments_and_strings(
        calls_term_src, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
    )
    body = _extract_lean_def_body(clean, "coreCallOperandsAdmittedV2")
    if not body:
        return False
    for _, arm in _extract_lean_match_arms(body, ctor):
        rhs = _arm_rhs_after_arrow(arm)
        if " ".join(rhs.split()) == "false":
            return True
    return False


def _extract_dedicated_helpers(
    arm_text: str,
    helper_freq: dict[str, int],
    declared_syms: set[str],
) -> set[str]:
    rhs = _arm_rhs_after_arrow(arm_text)
    if not rhs:
        return set()
    cands = set(re.findall(r"\b([a-z][A-Za-z0-9_']{3,})\b", rhs))
    out: set[str] = set()
    for ident in cands:
        if ident not in declared_syms or ident in _GENERIC_LEAN_HELPERS:
            continue
        if helper_freq.get(ident, 0) <= 4:
            out.add(ident)
    return out


def _load_target_guard_mutations(
    repo_dir: Path,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[dict[str, Any]]:
    guards: list[dict[str, Any]] = []
    toml_paths = _list_target_files(
        repo_dir, head_ref, "ci/guard_mutation", ".toml", working_tree=working_tree
    )
    for rel in toml_paths:
        txt = _target_file_text(
            repo_dir, head_ref, rel, working_tree=working_tree
        )
        if txt is None:
            continue
        try:
            doc = tomllib.loads(txt)
        except tomllib.TOMLDecodeError:
            continue
        for g in doc.get("guards") or []:
            if not isinstance(g, dict):
                continue
            target_file = _normalize_repo_path(str(g.get("target_file") or ""))
            if target_file.startswith("trusted/lean/Trusted/MirSemantics/"):
                guards.append(g)
    return guards


def _ctor_has_guard_mutation(
    ctor: str,
    rust_variant: str | None,
    arms: list[tuple[str, str]],
    guards: list[dict[str, Any]],
    helper_freq: dict[str, int],
    declared_syms: set[str],
    def_bodies_by_file: dict[str, dict[str, str]],
) -> bool:
    snake = _camel_to_snake(ctor)
    helpers: set[str] = set()
    for _, arm in arms:
        helpers |= _extract_dedicated_helpers(arm, helper_freq, declared_syms)

    ctor_dot_re = re.compile(rf"(?:CoreCallOp)?\.{re.escape(ctor)}\b")
    snake_re = re.compile(rf"(?<![a-z0-9]){re.escape(snake)}(?![a-z0-9])")
    rust_re = (
        re.compile(rf"CoreCallOp::{re.escape(rust_variant)}\b")
        if rust_variant
        else None
    )

    for g in guards:
        id_only = " ".join(
            str(g.get(k) or "") for k in ("guard_id", "theorem_name")
        )
        anchor = str(g.get("anchor") or "")
        id_and_anchor = f"{id_only} {anchor}"
        if ctor_dot_re.search(id_and_anchor):
            return True
        if rust_re and rust_re.search(id_and_anchor):
            return True
        if snake_re.search(id_only.lower()):
            return True
        for h in helpers:
            if re.search(rf"\b{re.escape(h)}\b", id_and_anchor):
                return True
        clean_anchor = _strip_comments_and_strings(
            anchor, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
        )
        anc_norm = " ".join(clean_anchor.split())
        if len(anc_norm) >= 24:
            tf = _normalize_repo_path(str(g.get("target_file") or ""))
            for arm_file, arm in arms:
                if tf == arm_file and anc_norm in " ".join(arm.split()):
                    return True
            tf_defs = def_bodies_by_file.get(tf, {})
            if any(anc_norm in tf_defs.get(h, "") for h in helpers):
                return True
    return False


def check_core_call_ops(
    repo_dir: Path,
    base_ref: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> list[Finding]:
    """Check newly added `CoreCallOp` variants for wiring and guard coverage."""
    findings: list[Finding] = []
    base_lean = _git_blob_text(repo_dir, base_ref, TERMINATORS_LEAN_PATH) or ""
    head_lean = (
        _target_file_text(
            repo_dir, head_ref, TERMINATORS_LEAN_PATH, working_tree=working_tree
        )
        or ""
    )
    base_rust = _git_blob_text(repo_dir, base_ref, TERMINATORS_RS_PATH) or ""
    head_rust = (
        _target_file_text(
            repo_dir, head_ref, TERMINATORS_RS_PATH, working_tree=working_tree
        )
        or ""
    )

    base_ctors = set(lean_inductive_ctors_from_text(base_lean, "CoreCallOp") or ())
    head_ctors = lean_inductive_ctors_from_text(head_lean, "CoreCallOp") or []
    base_vars = set(
        _strip_rust_variants(base_rust, "CoreCallOp") or ()
    )
    head_vars = _strip_rust_variants(head_rust, "CoreCallOp") or []

    new_ctors = [c for c in head_ctors if c not in base_ctors]
    new_vars = [v for v in head_vars if v not in base_vars]
    if not new_ctors and not new_vars:
        return findings

    # Load `ci/stdlib_intrinsics.toml` from target snapshot (via temp file for
    # non-working-tree git commits so `load_registry` handles regular files).
    toml_txt = _target_file_text(
        repo_dir, head_ref, INTRINSICS_TOML_PATH, working_tree=working_tree
    )
    classified_lean: set[str] = set()
    classified_rust: set[str] = set()
    if toml_txt is None:
        findings.append(
            Finding(
                check="core_call_op",
                severity="error",
                code="missing_intrinsics_toml",
                path=INTRINSICS_TOML_PATH,
                line=None,
                message="ci/stdlib_intrinsics.toml is missing at target",
            )
        )
    else:
        with tempfile.TemporaryDirectory(prefix="mir-preflight-toml-") as td:
            reg_path = Path(td) / "stdlib_intrinsics.toml"
            reg_path.write_text(toml_txt, encoding="utf-8")
            specs, excluded, reg_errs = load_registry(reg_path)
        for err in reg_errs:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="invalid_intrinsics_toml",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=err,
                )
            )
        for s in specs:
            if s.status == "implemented":
                classified_lean.add(s.lean_ctor)
                classified_rust.add(s.rust_variant)
        for e in excluded:
            classified_lean.add(e.lean_ctor)
            classified_rust.add(e.rust_variant)

    for ctor in new_ctors:
        if ctor not in classified_lean:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_missing_classification",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} is not classified as "
                        "implemented or [[excluded]] in ci/stdlib_intrinsics.toml"
                    ),
                )
            )
    for var in new_vars:
        if var not in classified_rust:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_missing_classification",
                    path=INTRINSICS_TOML_PATH,
                    line=None,
                    message=(
                        f"new Rust CoreCallOp::{var} is not classified in "
                        "ci/stdlib_intrinsics.toml"
                    ),
                )
            )

    # Check CallsTermV2 gating and real executor dispatch arms in MirSemantics.
    calls_term_src = (
        _target_file_text(
            repo_dir, head_ref, CALLS_TERM_V2_PATH, working_tree=working_tree
        )
        or ""
    )
    sem_files = _list_target_files(
        repo_dir,
        head_ref,
        "trusted/lean/Trusted/MirSemantics",
        ".lean",
        working_tree=working_tree,
    )
    sem_clean: dict[str, str] = {}
    for rel in sem_files:
        txt = _target_file_text(
            repo_dir, head_ref, rel, working_tree=working_tree
        )
        if txt is not None:
            sem_clean[rel] = _strip_comments_and_strings(
                txt, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
            )

    declared_syms, def_bodies_by_file = _collect_lean_declared_symbols(
        sem_clean
    )
    executor_bodies = [
        (rel, req_prefix, _extract_lean_def_body(sem_clean[rel], fn_name))
        for rel, fn_name, req_prefix in _CORE_CALL_EXECUTORS
        if rel in sem_clean
    ]

    # Compute declared helper frequency strictly over real executor arms.
    helper_freq: dict[str, int] = {}
    all_ctor_arms: dict[str, list[tuple[str, str]]] = {}
    for ctor in head_ctors:
        arms: list[tuple[str, str]] = []
        for rel, req_prefix, body in executor_bodies:
            if not body:
                continue
            for _, arm in _extract_lean_match_arms(
                body, ctor, require_core_call_prefix=req_prefix
            ):
                arms.append((rel, arm))
        all_ctor_arms[ctor] = arms
        seen_in_ctor: set[str] = set()
        for _, arm in arms:
            rhs = _arm_rhs_after_arrow(arm)
            for ident in re.findall(r"\b([a-z][A-Za-z0-9_']{3,})\b", rhs):
                if ident in declared_syms:
                    seen_in_ctor.add(ident)
        for ident in seen_in_ctor:
            helper_freq[ident] = helper_freq.get(ident, 0) + 1

    # Check Rust extract reachability under `trusted/rustc-capture/src/`.
    extract_files = _list_target_files(
        repo_dir,
        head_ref,
        "trusted/rustc-capture/src/extract",
        ".rs",
        working_tree=working_tree,
    )
    extract_clean = "\n".join(
        _strip_comments_and_strings(
            txt, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        )
        for rel in extract_files
        if (
            txt := _target_file_text(
                repo_dir, head_ref, rel, working_tree=working_tree
            )
        )
        is not None
    )

    guards = _load_target_guard_mutations(
        repo_dir, head_ref, working_tree=working_tree
    )
    ctor_to_rust = {v[0].lower() + v[1:]: v for v in head_vars if v}

    for ctor in new_ctors:
        if calls_term_src and _core_call_admitted_gated_false(
            calls_term_src, ctor
        ):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_gated_false",
                    path=CALLS_TERM_V2_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} is gated off (`false`) in "
                        "coreCallOperandsAdmittedV2"
                    ),
                )
            )
        arms = all_ctor_arms.get(ctor, [])
        if not arms:
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_dead_arm",
                    path=TERMINATORS_LEAN_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} has no dispatch arm in "
                        "Profile v2 CoreCallOp executors"
                    ),
                )
            )
        elif not _arm_dispatches_meaningfully(arms):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_dead_arm",
                    path=TERMINATORS_LEAN_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} only has trivial `.unsupported` "
                        "or `false` arms in Profile v2 CoreCallOp executors"
                    ),
                )
            )

        rust_var = ctor_to_rust.get(ctor)
        if not _ctor_has_guard_mutation(
            ctor,
            rust_var,
            arms,
            guards,
            helper_freq,
            declared_syms,
            def_bodies_by_file,
        ):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_no_guard_mutation",
                    path="ci/guard_mutation",
                    line=None,
                    message=(
                        f"new CoreCallOp.{ctor} has zero matching guard-mutation "
                        "entries in ci/guard_mutation/*.toml"
                    ),
                )
            )

    for var in new_vars:
        if not re.search(rf"\bCoreCallOp::{re.escape(var)}\b", extract_clean):
            findings.append(
                Finding(
                    check="core_call_op",
                    severity="error",
                    code="core_call_op_unused_in_extract",
                    path=TERMINATORS_RS_PATH,
                    line=None,
                    message=(
                        f"new CoreCallOp::{var} is never constructed in "
                        "trusted/rustc-capture/src/extract/"
                    ),
                )
            )

    return findings


def _strip_rust_variants(src: str, name: str) -> list[str] | None:
    """Parse Rust enum variants using multi-line-safe tokenization."""
    cleaned = _strip_comments_and_strings(
        src, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
    )
    if not cleaned:
        return None
    # Delegate syntax extraction after comment/string stripping.
    return rust_enum_variants(cleaned, name)


def _strip_rust_comments_preserving_strings(src: str) -> str:
    """Strip Rust `//` and nested `/* */` comments, preserving strings/lines."""
    out: list[str] = []
    pos, n = 0, len(src)
    while pos < n:
        m = MIR_RUST_TOK_RE.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        out.append(src[pos : m.start()])
        tok = m.group(0)
        if tok == "/*":
            depth, cur = 1, m.end()
            while depth > 0:
                bm = RUST_BLOCK_RE.search(src, cur)
                if not bm:
                    out.append("\n" * src[m.end() :].count("\n"))
                    cur = n
                    break
                out.append("\n" * src[cur : bm.start()].count("\n"))
                depth += 1 if bm.group(0) == "/*" else -1
                cur = bm.end()
            out.append(" ")
            pos = cur
        elif m.lastindex and m.group(1) is not None:
            end_tok = '"' + m.group(1)
            j = src.find(end_tok, m.end())
            end_pos = n if j == -1 else j + len(end_tok)
            out.append(src[m.start() : end_pos])
            pos = end_pos
        elif tok.startswith("//"):
            # Keep trailing newline right after `m.end()`.
            pos = m.end()
        else:
            out.append(src[m.start() : m.end()])
            pos = m.end()
    return "".join(out)


def _is_rust_test_file(rel_path: str) -> bool:
    norm = _normalize_repo_path(rel_path)
    if not norm.endswith(".rs"):
        return False
    return (
        norm.startswith("tests/")
        or "/tests/" in norm
        or norm.endswith(("_test.rs", "_tests.rs", "tests.rs", "test.rs"))
    )


def _enclosing_test_fn_window(
    clean_lines: list[str],
    no_str_lines: list[str],
    target_lineno: int,
) -> str:
    """Return text of the enclosing test `fn` starting from `fn` signature."""
    idx0 = max(0, min(len(clean_lines) - 1, target_lineno - 1))
    start: int | None = None
    for k in range(idx0, max(-1, idx0 - 120), -1):
        if FN_DEF_RE.match(clean_lines[k]):
            start = k
            break
    if start is None:
        start = max(0, idx0 - 40)
        for k in range(idx0, start - 1, -1):
            if clean_lines[k].startswith("}"):
                start = min(idx0, k + 1)
                break
    end = min(len(clean_lines), idx0 + 30)
    brace_depth = 0
    saw_open = False
    for k in range(start, min(len(clean_lines), max(idx0 + 80, start + 400))):
        line = no_str_lines[k]
        brace_depth += line.count("{") - line.count("}")
        if "{" in line:
            saw_open = True
        if saw_open and brace_depth <= 0 and k >= idx0:
            end = k + 1
            break
    return "\n".join(clean_lines[start:end])


def _enclosing_tests_cli_drop_rejection(window_text: str) -> bool:
    """True when the enclosing test explicitly checks CLI allowlist refusal."""
    return bool(
        re.search(r"closed\s+--exclude-trait\s+allowlist", window_text)
        or re.search(r"assert_result\([^;]*,\s*2\s*,", window_text)
        or re.search(r"\.code\(\),\s*Some\(2\)", window_text)
    )


def _window_checks_refusal_reason(window_text: str) -> bool:
    """True when the surrounding test verifies a non-empty refusal reason."""
    if re.search(r"\.contains\(", window_text):
        return True
    if re.search(r'\bassert_refused\s*\([^;]*,\s*"[^"]+"', window_text):
        return True
    if re.search(
        r'\bassert_rejected\s*\([^;]*,\s*"[^"]+"\s*\)\s*(?:;|\.|\))',
        window_text,
    ):
        return True
    if re.search(r'\bexpect_capture_refused\s*\(\s*"[^"]+"', window_text):
        return True
    if re.search(r"\b(?:needle|expected_detail|diagnostic)\b", window_text):
        return True
    if re.search(r'\bfailure\s*\[\s*"(?:reason|detail|message)"\s*\]', window_text):
        return True
    return False


def check_negative_test_quality(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
) -> list[Finding]:
    """Flag CLI-rejected `--exclude-trait=core::ops::Drop` & weak assertions."""
    findings: list[Finding] = []
    for rel_path, added_lines in sorted(added_by_file.items()):
        if not _is_rust_test_file(rel_path):
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        clean_lines = _strip_rust_comments_preserving_strings(full_text).split(
            "\n"
        )
        no_str_lines = _strip_comments_and_strings(
            full_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        ).split("\n")
        seen_weak_windows: set[str] = set()

        # Check pair of adjacent added lines in case `--exclude-trait` and
        # `core::ops::Drop` are split across sequential array elements.
        for pos, (lineno, _raw) in enumerate(added_lines):
            idx = lineno - 1
            if idx < 0 or idx >= len(clean_lines):
                continue
            line = clean_lines[idx]
            drop_hit = bool(EXCLUDE_TRAIT_DROP_RE.search(line))
            if (
                not drop_hit
                and "--exclude-trait" in line
                and pos + 1 < len(added_lines)
                and added_lines[pos + 1][0] == lineno + 1
            ):
                nxt_idx = added_lines[pos + 1][0] - 1
                if 0 <= nxt_idx < len(clean_lines):
                    combined = line + " " + clean_lines[nxt_idx]
                    drop_hit = bool(EXCLUDE_TRAIT_DROP_RE.search(combined))

            weak_hit = bool(
                UNSUPPORTED_EQ_RE.search(line)
                or EMPTY_REFUSAL_CALL_RE.search(line)
            )
            if not drop_hit and not weak_hit:
                continue

            window = _enclosing_test_fn_window(
                clean_lines, no_str_lines, lineno
            )
            if drop_hit and not _enclosing_tests_cli_drop_rejection(window):
                findings.append(
                    Finding(
                        check="negative_test_quality",
                        severity="error",
                        code="exclude_trait_cli_rejected",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "negative test uses CLI-rejected "
                            "`--exclude-trait=core::ops::Drop` "
                            "(only core::fmt::Debug/Display and "
                            "core::error::Error pass CLI parsing)"
                        ),
                    )
                )
            if weak_hit and not _window_checks_refusal_reason(window):
                win_key = f"{rel_path}:{hash(window)}"
                if win_key not in seen_weak_windows:
                    seen_weak_windows.add(win_key)
                    findings.append(
                        Finding(
                            check="negative_test_quality",
                            severity="warning",
                            code="weak_unsupported_assertion",
                            path=rel_path,
                            line=lineno,
                            message=(
                                "negative test asserts `unsupported` "
                                "without checking a refusal reason substring"
                            ),
                        )
                    )
    return findings


def _line_has_valid_workaround_anchor(line: str) -> bool:
    m = WORKAROUND_ANCHOR_RE.match(line)
    if not m:
        return False
    if m.group("marker") not in WORKAROUND_MARKERS[".rs"]:
        return False
    ref = m.group("ref")
    rest = m.group("rest")
    if ref == WORKAROUND_PENDING:
        return False
    if not WORKAROUND_ISSUE_RE.fullmatch(ref):
        return False
    return bool(re.match(r":\s+\S", rest))


def check_rustc_workaround_anchors(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
) -> list[Finding]:
    """Require a workaround `#NNNN` anchor near added `LocalExpnId::fresh` calls."""
    findings: list[Finding] = []
    for rel_path, added_lines in sorted(added_by_file.items()):
        if not rel_path.endswith(".rs") or not added_lines:
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        clean_lines = _strip_comments_and_strings(
            full_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        ).split("\n")
        raw_lines = full_text.split("\n")
        for lineno, _raw in added_lines:
            idx = lineno - 1
            if idx < 0 or idx >= len(clean_lines):
                continue
            if not LOCAL_EXPN_FRESH_RE.search(clean_lines[idx]):
                continue
            lo = max(0, idx - 60)
            hi = min(len(raw_lines), idx + 4)
            has_anchor = any(
                _line_has_valid_workaround_anchor(raw_lines[k])
                for k in range(lo, hi)
            )
            if not has_anchor:
                findings.append(
                    Finding(
                        check="rustc_workaround_anchors",
                        severity="error",
                        code="unanchored_local_expn_id_fresh",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "`LocalExpnId::fresh` call lacks a nearby "
                            f"well-formed `{WORKAROUND_TAG}(#NNNN)` anchor "
                            f"(e.g. `{WORKAROUND_TAG}(#4502): ...`)"
                        ),
                    )
                )
    return findings


def _export_git_tree(repo_dir: Path, head_sha: str, dest_dir: Path) -> None:
    """Export git commit `head_sha` into `dest_dir` via `git archive`."""
    res = _run_git_bytes(
        repo_dir,
        ["archive", "--worktree-attributes", "--format=tar", head_sha],
        timeout=60.0,
    )
    if res.returncode != 0:
        err = res.stderr.decode("utf-8", "replace").strip()
        raise RuntimeError(f"git archive {head_sha} failed: {err}")
    try:
        with tarfile.open(fileobj=io.BytesIO(res.stdout), mode="r|*") as tf:
            tf.extraction_filter = tarfile.tar_filter
            tf.extractall(dest_dir)
    except (tarfile.TarError, OSError) as exc:
        raise RuntimeError(
            f"failed to extract git archive {head_sha}: {exc}"
        ) from exc


def _scan_working_tree_workarounds(
    repo_dir: Path,
    head_sha: str,
) -> tuple[list[str], set[str]]:
    """Return `(rendered_findings, changed_or_deleted_rel_paths)` in worktree."""
    changed_paths: set[str] = set()
    dirty_paths: set[str] = set()
    st_res = _run_git(repo_dir, ["status", "--porcelain=v1", "-uall", "-z"])
    if st_res.returncode == 0:
        entries = st_res.stdout.split("\x00")
        i = 0
        while i < len(entries):
            entry = entries[i]
            i += 1
            if len(entry) < 4:
                continue
            code = entry[:2]
            rel = _normalize_repo_path(entry[3:])
            if "R" in code or "C" in code:
                # Porcelain v1 `-z` puts new path first, then old path.
                old_rel = (
                    _normalize_repo_path(entries[i]) if i < len(entries) else ""
                )
                i += 1
                if old_rel:
                    changed_paths.add(old_rel)
            changed_paths.add(rel)
            if code != "!!":
                dirty_paths.add(rel)

    # Also include files modified/deleted relative to HEAD in index or worktree.
    diff_res = _run_git(repo_dir, ["diff", "--name-only", "-z", head_sha])
    if diff_res.returncode == 0:
        for rel in diff_res.stdout.split("\x00"):
            if rel:
                norm = _normalize_repo_path(rel)
                changed_paths.add(norm)
                dirty_paths.add(norm)

    rendered: list[str] = []
    for rel in sorted(dirty_paths):
        if not workaround_in_scope(rel):
            continue
        p = repo_dir / rel
        if p.is_symlink() or not p.is_file():
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        _, wf = scan_workarounds(rel, text)
        for item in wf:
            rendered.append(item.render())
    return rendered, changed_paths


def check_lockstep_suite(
    repo_dir: Path,
    head_ref: str,
    *,
    working_tree: bool,
    ci_dir: Path | None = None,
) -> tuple[list[Finding], list[dict[str, Any]]]:
    """Run the 5 fast deterministic CI lockstep and hygiene checks."""
    trusted_ci = (ci_dir if ci_dir is not None else _CI_DIR).resolve()
    head_res = _run_git(
        repo_dir,
        ["rev-parse", "--verify", "--end-of-options", f"{head_ref}^{{commit}}"],
    )
    if head_res.returncode != 0 or not head_res.stdout.strip():
        raise RuntimeError(
            f"cannot resolve {head_ref!r}: {head_res.stderr.strip()}"
        )
    head_sha = head_res.stdout.strip()
    cur_res = _run_git(
        repo_dir,
        ["rev-parse", "--verify", "--end-of-options", "HEAD^{commit}"],
    )
    cur_head_sha = cur_res.stdout.strip() if cur_res.returncode == 0 else ""
    status_res = _run_git(repo_dir, ["status", "--porcelain=v1", "-z"])
    dirty_tree = (status_res.returncode != 0) or bool(status_res.stdout)

    need_export = (not working_tree) and (
        head_sha != cur_head_sha or dirty_tree
    )

    with tempfile.TemporaryDirectory(prefix="mir-preflight-export-") as td:
        if need_export:
            scan_dir = Path(td)
            _export_git_tree(repo_dir, head_sha, scan_dir)
        else:
            scan_dir = repo_dir

        head_arg = "HEAD" if working_tree else head_sha
        audit_args = [
            sys.executable,
            "-I",
            "-B",
            str(trusted_ci / "audit_rustc_workarounds.py"),
            "--repo",
            str(repo_dir),
            "--head",
            head_arg,
        ]
        if working_tree:
            audit_args.append("--json")

        commands: list[tuple[str, str, list[str]]] = [
            (
                "gen_stdlib_intrinsics",
                "ci/gen_stdlib_intrinsics.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "gen_stdlib_intrinsics.py"),
                    "--check",
                    "--repo-root",
                    str(scan_dir),
                    "--registry",
                    str(scan_dir / "ci/stdlib_intrinsics.toml"),
                ],
            ),
            (
                "check_taxonomy_lockstep",
                "ci/check_taxonomy_lockstep.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "check_taxonomy_lockstep.py"),
                    "--root",
                    str(scan_dir),
                    "--taxonomy",
                    str(
                        scan_dir
                        / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json"
                    ),
                ],
            ),
            # FIXME: Temporarily disabled during the MIR completeness sprint so
            # `docs/semantics/PROFILE_CARD.md` stays intentionally frozen
            # without causing per-PR rebase churn across parallel MIR PRs.
            # Re-enable and regenerate `docs/semantics/PROFILE_CARD.md` after
            # the sprint.
            # (
            #     "generate_semantics_profile_card",
            #     "ci/generate_semantics_profile_card.py",
            #     [
            #         sys.executable,
            #         "-I",
            #         "-B",
            #         str(trusted_ci / "generate_semantics_profile_card.py"),
            #         "--check",
            #         "--repo-root",
            #         str(scan_dir),
            #     ],
            # ),
            (
                "audit_rustc_workarounds",
                "ci/audit_rustc_workarounds.py",
                audit_args,
            ),
            (
                "check_fast_manifest_hygiene",
                "ci/check_fast_manifest_hygiene.py",
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(trusted_ci / "check_fast_manifest_hygiene.py"),
                    "--repo-root",
                    str(scan_dir),
                ],
            ),
        ]

        findings: list[Finding] = []
        results: list[dict[str, Any]] = []
        env = strip_actions_env(os.environ, include_oidc=True)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        for name, rel_script, cmd in commands:
            script = Path(cmd[3])
            if not script.is_file():
                findings.append(
                    Finding(
                        check="lockstep_suite",
                        severity="error",
                        code="missing_lockstep_script",
                        path=rel_script,
                        line=None,
                        message=f"lockstep script missing: {rel_script}",
                    )
                )
                results.append({"name": name, "ok": False, "returncode": 2})
                continue
            proc = subprocess.run(
                cmd,
                cwd=str(scan_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=60.0,
                check=False,
            )
            ok = proc.returncode == 0
            rc_out = proc.returncode
            snippet = ""

            if name == "audit_rustc_workarounds" and working_tree:
                wt_errs, changed_paths = _scan_working_tree_workarounds(
                    repo_dir, cur_head_sha or head_sha
                )
                parsed_json: dict[str, Any] | None = None
                try:
                    cand = json.loads(proc.stdout)
                    if isinstance(cand, dict) and "findings" in cand:
                        parsed_json = cand
                except json.JSONDecodeError:
                    parsed_json = None

                if parsed_json is not None:
                    kept_head: list[str] = []
                    for item in parsed_json.get("findings") or []:
                        if not isinstance(item, dict):
                            continue
                        p = _normalize_repo_path(str(item.get("path") or ""))
                        if p not in changed_paths:
                            kept_head.append(
                                f"{p}:{item.get('line')}: "
                                f"{item.get('message')}"
                            )
                    all_msgs = kept_head + wt_errs
                    ok = (len(all_msgs) == 0) and (
                        proc.returncode in (0, 1)
                    )
                    if not ok:
                        rc_out = 1 if all_msgs else proc.returncode
                        snippet = " | ".join(all_msgs[:4])[:300]
                elif ok and wt_errs:
                    ok = False
                    rc_out = 1
                    snippet = " | ".join(wt_errs[:4])[:300]

            results.append({"name": name, "ok": ok, "returncode": rc_out})
            if not ok:
                if not snippet:
                    detail = (proc.stderr or proc.stdout).strip().splitlines()
                    snippet = " | ".join(detail[-4:])[:300]
                findings.append(
                    Finding(
                        check="lockstep_suite",
                        severity="error",
                        code=f"lockstep_{name}_failed",
                        path=rel_script,
                        line=None,
                        message=f"{name} failed (rc={rc_out}): {snippet}",
                    )
                )
        return findings, results


def check_trusted_surface_awareness(
    numstats: list[tuple[str, int, int]],
) -> tuple[list[Finding], dict[str, Any]]:
    """Compute exact non-test `trusted/` added LOC and warn on audit/cap."""
    trusted_added = 0
    trusted_nontest_added = 0
    trusted_nontest_deleted = 0
    audit_files: list[str] = []

    for rel, adds, dels in numstats:
        norm = _normalize_repo_path(rel)
        if norm.startswith("trusted/audit/") or norm == "trusted/audit":
            audit_files.append(norm)
        if _is_trusted_path(norm):
            trusted_added += adds
            if not _is_trusted_test_path(norm):
                trusted_nontest_added += adds
                trusted_nontest_deleted += dels

    findings: list[Finding] = []
    for af in sorted(set(audit_files)):
        findings.append(
            Finding(
                check="trusted_surface_awareness",
                severity="warning",
                code="trusted_audit_touched",
                path=af,
                line=None,
                message=(
                    f"touches `{af}` (security-critical audit surface; "
                    "verify intentional TCB/audit modification)"
                ),
            )
        )

    mechanical = False
    if trusted_nontest_added > MAX_TRUSTED_NONTEST_ADDED_LOC:
        net = abs(trusted_nontest_added - trusted_nontest_deleted)
        del_ratio = (
            trusted_nontest_deleted / float(trusted_nontest_added)
            if trusted_nontest_added > 0
            else 0.0
        )
        if (
            net <= MECHANICAL_SPLIT_MAX_NET_LOC
            and del_ratio >= MECHANICAL_SPLIT_MIN_DEL_RATIO
        ):
            mechanical = True
        else:
            findings.append(
                Finding(
                    check="trusted_surface_awareness",
                    severity="warning",
                    code="trusted_loc_exceeded",
                    path="trusted/",
                    line=None,
                    message=(
                        f"non-test trusted/ added LOC={trusted_nontest_added} "
                        f"(del={trusted_nontest_deleted}) exceeds advisory "
                        f"threshold of {MAX_TRUSTED_NONTEST_ADDED_LOC}"
                    ),
                )
            )

    summary = {
        "trusted_added_loc": trusted_added,
        "trusted_nontest_added_loc": trusted_nontest_added,
        "trusted_nontest_deleted_loc": trusted_nontest_deleted,
        "max_trusted_nontest_added_loc": MAX_TRUSTED_NONTEST_ADDED_LOC,
        "mechanical_split_exempt": mechanical,
        "trusted_audit_files": sorted(set(audit_files)),
    }
    return findings, summary


def _collect_diff_changed_paths(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    *,
    working_tree: bool,
) -> set[str]:
    """Return normalized paths touched in `mb_sha..head_ref` (no renames)."""
    diff_range = [mb_sha] if working_tree else [f"{mb_sha}..{head_ref}"]
    res = _run_git(
        repo_dir,
        [*_DIFF_BASE_FLAGS, "--name-only", "-z", *diff_range],
        timeout=60.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git diff --name-only failed: {res.stderr.strip()}")
    paths = {
        _normalize_repo_path(p)
        for p in res.stdout.split("\x00")
        if p
    }
    if working_tree:
        untracked = _run_git(
            repo_dir,
            ["ls-files", "--others", "--exclude-standard", "-z"],
        )
        if untracked.returncode == 0:
            for rel in untracked.stdout.split("\x00"):
                if rel:
                    paths.add(_normalize_repo_path(rel))
    return paths


def _lean_decl_spans(
    clean_text: str,
) -> list[tuple[str, int, int]]:
    """Return `(decl_name, start_line_1based, end_line_1based)` for Lean defs."""
    boundaries = [m.start() for m in _LEAN_SECTION_BOUNDARY_RE.finditer(clean_text)]
    clean_lines = clean_text.split("\n")
    spans: list[tuple[str, int, int]] = []
    total_lines = len(clean_lines)
    for m in _LEAN_FN_DECL_RE.finditer(clean_text):
        name = m.group(1)
        start_pos = m.start()
        start_line = clean_text.count("\n", 0, start_pos) + 1
        end_line = total_lines
        for bpos in boundaries:
            if bpos > start_pos:
                end_line = clean_text.count("\n", 0, bpos)
                break
        while end_line > start_line and not clean_lines[end_line - 1].strip():
            end_line -= 1
        spans.append((name, start_line, max(start_line, end_line)))
    return spans


def _split_lean_pattern_arms(
    clean_lines: list[str],
    start_line: int,
    end_line: int,
) -> list[tuple[int, int]]:
    """Split a multi-equation Lean `def` (no `:=` before first `|`) into arms."""
    decl_line = clean_lines[start_line - 1]
    decl_indent = len(decl_line) - len(decl_line.lstrip())
    first_arm_ln: int | None = None
    for ln in range(start_line + 1, end_line + 1):
        stripped = clean_lines[ln - 1].lstrip()
        if stripped.startswith("|"):
            first_arm_ln = ln
            break
    if first_arm_ln is None:
        return []
    # Single-equation `def foo ... := match ... with | ...` puts `:=` before
    # the first `|`. Split top-level dispatcher matches
    # (`:= match op, args with`), but keep raw-byte scrutinees
    # (`match initBytes? bytes with`) as one whole declaration so the scrutinee
    # stays paired with its arms.
    header_before_first_arm = "\n".join(
        clean_lines[start_line - 1 : first_arm_ln - 1]
    )
    if ":=" in header_before_first_arm:
        post_assign = header_before_first_arm.split(":=", 1)[1]
        if not re.search(r"\bmatch\b", post_assign):
            return []
        if (
            _PROV_RAW_BYTE_READ_RE.search(post_assign)
            or _PROV_READ_BYTES_RE.search(post_assign)
            or _PROV_TARGET_CALL_RE.search(post_assign)
        ):
            return []

    # Track open nested `match`/`fun |` indentation levels so nested `match`
    # arms (even at `decl_indent + 2` in column-0 defs) stay inside their
    # enclosing equation RHS, while allowing column shifts across top-level
    # equation arms (as in `Bytes.lean` `decodeValV2`).
    first_arm_indent = len(clean_lines[first_arm_ln - 1]) - len(
        clean_lines[first_arm_ln - 1].lstrip()
    )
    max_arm_indent = max(decl_indent + 2, first_arm_indent)
    top_starts: list[int] = []
    match_indents: list[int] = []
    nested_match_re = re.compile(r"\bmatch\b|\bfun\s*\|")
    for ln in range(first_arm_ln, end_line + 1):
        line = clean_lines[ln - 1]
        stripped = line.lstrip()
        if not stripped:
            continue
        indent = len(line) - len(stripped)
        while match_indents and indent < match_indents[-1]:
            match_indents.pop()
        if stripped.startswith("|"):
            if not match_indents and indent <= max_arm_indent:
                top_starts.append(ln)
                if "=>" in stripped:
                    rhs_tail = stripped.split("=>", 1)[1]
                    if nested_match_re.search(rhs_tail):
                        match_indents.append(indent + 1)
                continue
        if nested_match_re.search(stripped):
            match_indents.append(indent)
    if len(top_starts) < 2:
        return []
    arms: list[tuple[int, int]] = []
    for i, ln in enumerate(top_starts):
        nxt = top_starts[i + 1] - 1 if i + 1 < len(top_starts) else end_line
        while nxt > ln and not clean_lines[nxt - 1].strip():
            nxt -= 1
        arms.append((ln, max(ln, nxt)))
    return arms


def _unit_reads_raw_bytes_to_scalar(
    unit_clean: str,
    *,
    prov_guard_deleted: bool = False,
) -> bool:
    """True when Lean code decodes raw memory bytes into a scalar/integer."""
    if prov_guard_deleted:
        return True
    if (
        _PROV_READ_BYTES_RE.search(unit_clean)
        and _PROV_DECODE_VAL_RE.search(unit_clean)
        and _PROV_PTR_READ_RE.search(unit_clean)
    ):
        return True
    has_raw_read = bool(_PROV_RAW_BYTE_READ_RE.search(unit_clean)) or (
        bool(_PROV_READ_BYTES_RE.search(unit_clean))
        and bool(_PROV_DECODE_INT_RE.search(unit_clean))
    )
    if not has_raw_read:
        return False
    if not _PROV_SCALAR_VALUE_RE.search(unit_clean):
        return False
    # Pointer/handle decoders that inspect provenance via `readPtrProv?` and
    # never construct scalar/integer values are handled as pointers.
    if _PROV_PTR_ONLY_RE.search(unit_clean) and not _PROV_STRICT_SCALAR_RE.search(
        unit_clean
    ):
        return False
    return True


def _raw_lines_have_comment(
    raw_lines: list[str],
    start_line: int,
    end_line: int,
    marker: str,
    *,
    lookback: int = 3,
    min_line: int = 1,
) -> bool:
    lo = max(0, max(min_line - 1, start_line - 1 - lookback))
    hi = min(len(raw_lines), end_line)
    return any(marker in raw_lines[i] for i in range(lo, hi))


def _comment_only_min_line(
    raw_lines: list[str],
    start_line: int,
    *,
    lookback: int = 3,
    floor_line: int = 1,
    code_lines: list[str] | None = None,
    allow_rust_attrs: bool = False,
) -> int:
    """Return earliest 1-based line allowed for comment lookback above `start_line`.

    Scans backward from `start_line - 1` at most `lookback` lines (bounded by
    `floor_line`), stopping at the first non-empty code line so an allow
    comment on a preceding item, call, arm, or loop cannot bleed across code.
    """
    lo = max(floor_line, start_line - lookback)
    for ln in range(start_line - 1, lo - 1, -1):
        if code_lines is not None:
            code = code_lines[ln - 1].strip()
            if not code:
                continue
            if allow_rust_attrs and code.startswith("#["):
                continue
            return ln + 1
        s = raw_lines[ln - 1].strip()
        if not s or s.startswith("#"):
            continue
        return ln + 1
    return lo


def _span_touched_lines(
    added_nums: set[int],
    removed_lines: list[tuple[int, str, bool]],
    start_line: int,
    end_line: int,
    boundary_re: re.Pattern[str],
    *,
    allow_comment: str | None = None,
    lookback: int = 3,
    min_line: int = 1,
) -> list[int]:
    """Return sorted post-image lines touched by additions or guard deletions."""
    touched = {ln for ln in added_nums if start_line <= ln <= end_line}
    # Trailing deletions (`is_trailing=True`: pure deletions or comments at the
    # tail of a hunk with no following deleted code) sat immediately above
    # `ln + 1` (with `ln == 0` before line 1), so an allow comment deleted
    # right above `min_line` anchors at `min_line - 1`. Non-trailing deletions
    # (`is_trailing=False`: followed by deleted code in the same hunk) belonged
    # to the deleted code and must never cross `min_line` into a following item.
    trailing_allow_lo = max(0, max(min_line - 1, start_line - 1 - lookback))
    in_hunk_allow_lo = max(1, max(min_line, start_line - lookback))
    for ln, txt, is_trailing in removed_lines:
        if allow_comment and allow_comment in txt:
            is_comment_only = txt.lstrip().startswith(
                ("#", "//", "/*", "--", "/-")
            )
            if is_trailing:
                if (
                    is_comment_only and trailing_allow_lo <= ln <= start_line - 1
                ) or (start_line <= ln < end_line):
                    touched.add(start_line)
            else:
                if (
                    is_comment_only and in_hunk_allow_lo <= ln <= start_line - 1
                ) or (start_line <= ln <= end_line):
                    touched.add(start_line)
            continue
        if start_line <= ln < end_line or (
            ln == end_line and bool(boundary_re.search(txt))
        ):
            touched.add(ln)
    return sorted(touched)


_PROV_DELETION_RE = re.compile(r"\banyByteHasProv\b")


def check_provenance_read_guards(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
    removed_by_file: dict[str, list[tuple[int, str, bool]]] | None = None,
) -> list[Finding]:
    """Emit advisory audit warnings on MirSemantics raw-byte scalar reads lacking `anyByteHasProv`."""
    findings: list[Finding] = []
    removed_map = removed_by_file or {}
    candidate_files = sorted(set(added_by_file.keys()) | set(removed_map.keys()))
    for rel_path in candidate_files:
        added_lines = added_by_file.get(rel_path, [])
        removed_lines = removed_map.get(rel_path, [])
        norm = _normalize_repo_path(rel_path)
        if (
            not norm.startswith("trusted/lean/Trusted/MirSemantics/")
            or not norm.endswith(".lean")
            or (not added_lines and not removed_lines)
        ):
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        clean_text = _strip_comments_and_strings(
            full_text, LEAN_TOK_RE, LEAN_BLOCK_RE, "/-"
        )
        raw_lines = full_text.split("\n")
        clean_lines = clean_text.split("\n")
        added_nums = {ln for ln, _ in added_lines}

        prev_decl_end = 0
        for decl_name, d_start, d_end in _lean_decl_spans(clean_text):
            # Fence lookback at the last non-empty code line before `d_start`
            # (and at least `prev_decl_end + 1`) so comments on a preceding
            # declaration cannot bleed into this declaration.
            last_code_before = prev_decl_end
            for back in range(d_start - 1, prev_decl_end, -1):
                if clean_lines[back - 1].strip():
                    last_code_before = back
                    break
            decl_min_line = last_code_before + 1
            prev_decl_end = d_end

            decl_touched = _span_touched_lines(
                added_nums,
                removed_lines,
                d_start,
                d_end,
                _PROV_DELETION_RE,
                allow_comment=PROVENANCE_ALLOW_COMMENT,
                lookback=3,
                min_line=decl_min_line,
            )
            if not decl_touched:
                continue
            decl_trailing_allow_lo = max(0, max(decl_min_line - 1, d_start - 4))
            decl_in_hunk_allow_lo = max(1, max(decl_min_line, d_start - 3))
            decl_allow_deleted = any(
                PROVENANCE_ALLOW_COMMENT in txt
                and txt.lstrip().startswith(("--", "/-"))
                and (
                    (decl_trailing_allow_lo <= ln <= d_start - 1)
                    if is_trailing
                    else (decl_in_hunk_allow_lo <= ln <= d_start)
                )
                for ln, txt, is_trailing in removed_lines
            )
            decl_prov_deleted = any(
                d_start <= ln <= d_end and bool(_PROV_DELETION_RE.search(txt))
                for ln, txt, _ in removed_lines
            )
            decl_clean = "\n".join(clean_lines[d_start - 1 : d_end])
            is_target = bool(
                _PROV_TARGET_CALL_RE.match(decl_name)
                or _PROV_TARGET_CALL_RE.search(decl_clean)
                or _PROV_RAW_BYTE_READ_RE.search(decl_clean)
                or decl_prov_deleted
            )
            if not is_target:
                continue
            if _raw_lines_have_comment(
                raw_lines,
                d_start,
                d_start,
                PROVENANCE_ALLOW_COMMENT,
                min_line=decl_min_line,
            ):
                continue

            arms = _split_lean_pattern_arms(clean_lines, d_start, d_end)
            if arms:
                # Only the declaration header before the first arm may provide
                # a shared provenance guard; earlier arms must never exempt
                # subsequent arms.
                header_clean = "\n".join(clean_lines[d_start - 1 : arms[0][0] - 1])
                header_prov_deleted = any(
                    d_start <= ln < arms[0][0]
                    and bool(_PROV_DELETION_RE.search(txt))
                    for ln, txt, _ in removed_lines
                )
                emitted_arm_warning = False
                any_arm_has_guard_or_allow = False
                prev_arm_end = d_start
                for a_start, a_end in arms:
                    arm_min_line = prev_arm_end + 1
                    prev_arm_end = a_end
                    arm_touched = _span_touched_lines(
                        added_nums,
                        removed_lines,
                        a_start,
                        a_end,
                        _PROV_DELETION_RE,
                        allow_comment=PROVENANCE_ALLOW_COMMENT,
                        lookback=3,
                        min_line=arm_min_line,
                    )
                    if (
                        not arm_touched
                        and not decl_allow_deleted
                        and not header_prov_deleted
                    ):
                        continue
                    arm_prov_deleted = any(
                        a_start <= ln <= a_end
                        and bool(_PROV_DELETION_RE.search(txt))
                        for ln, txt, _ in removed_lines
                    )
                    arm_clean = "\n".join(clean_lines[a_start - 1 : a_end])
                    if _PROV_GUARD_RE.search(arm_clean) or _raw_lines_have_comment(
                        raw_lines,
                        a_start,
                        a_end,
                        PROVENANCE_ALLOW_COMMENT,
                        min_line=arm_min_line,
                    ):
                        any_arm_has_guard_or_allow = True
                    if not _unit_reads_raw_bytes_to_scalar(
                        arm_clean, prov_guard_deleted=arm_prov_deleted
                    ):
                        continue
                    if _PROV_GUARD_RE.search(arm_clean) or _PROV_GUARD_RE.search(
                        header_clean
                    ):
                        continue
                    if _raw_lines_have_comment(
                        raw_lines,
                        a_start,
                        a_end,
                        PROVENANCE_ALLOW_COMMENT,
                        min_line=arm_min_line,
                    ):
                        continue
                    emitted_arm_warning = True
                    findings.append(
                        Finding(
                            check="provenance_read_guards",
                            severity="warning",
                            code="unguarded_provenance_scalar_read",
                            path=rel_path,
                            line=arm_touched[0] if arm_touched else a_start,
                            message=(
                                f"`{decl_name}` arm reads raw bytes into a "
                                "scalar/integer without checking "
                                "`anyByteHasProv` (advisory audit: Profile v2 "
                                "`initBytes?` drops provenance only where "
                                "pointer bytes cannot reach the scalar path; "
                                "verify or annotate with "
                                f"`{PROVENANCE_ALLOW_COMMENT}`)"
                            ),
                        )
                    )
                if (
                    header_prov_deleted
                    and not emitted_arm_warning
                    and not any_arm_has_guard_or_allow
                    and not _PROV_GUARD_RE.search(header_clean)
                ):
                    findings.append(
                        Finding(
                            check="provenance_read_guards",
                            severity="warning",
                            code="unguarded_provenance_scalar_read",
                            path=rel_path,
                            line=decl_touched[0],
                            message=(
                                f"`{decl_name}` deleted a pre-match "
                                "`anyByteHasProv` header guard without "
                                "preserving it in the header or arms (advisory "
                                "audit: verify provenance is still checked or "
                                f"annotate with `{PROVENANCE_ALLOW_COMMENT}`)"
                            ),
                        )
                    )
                continue

            if not _unit_reads_raw_bytes_to_scalar(
                decl_clean, prov_guard_deleted=decl_prov_deleted
            ):
                continue
            if _PROV_GUARD_RE.search(decl_clean):
                continue
            if _raw_lines_have_comment(
                raw_lines,
                d_start,
                d_end,
                PROVENANCE_ALLOW_COMMENT,
                min_line=decl_min_line,
            ):
                continue
            findings.append(
                Finding(
                    check="provenance_read_guards",
                    severity="warning",
                    code="unguarded_provenance_scalar_read",
                    path=rel_path,
                    line=decl_touched[0],
                    message=(
                        f"`{decl_name}` reads raw bytes into a scalar/integer "
                        "without checking `anyByteHasProv` (advisory audit: "
                        "Profile v2 `initBytes?` drops provenance only where "
                        "pointer bytes cannot reach the scalar path; verify or "
                        f"annotate with `{PROVENANCE_ALLOW_COMMENT}`)"
                    ),
                )
            )
    return findings


def _strip_fenced_code_blocks(text: str) -> str:
    """Remove triple-backtick fenced blocks from commit prose."""
    out: list[str] = []
    in_fence = False
    for line in text.splitlines():
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            continue
        if not in_fence:
            out.append(line)
    return "\n".join(out)


def _split_prose_chunks(prose: str) -> list[str]:
    """Split commit prose into paragraph/bullet chunks without merging bullets."""
    chunks: list[str] = []
    cur: list[str] = []
    bullet_start_re = re.compile(r"^\s*(?:[-*]|\d+\.)\s+")
    for line in prose.splitlines():
        if not line.strip():
            if cur:
                chunks.append(" ".join(cur))
                cur = []
            continue
        if bullet_start_re.match(line) and cur:
            chunks.append(" ".join(cur))
            cur = [line.strip()]
        else:
            cur.append(line.strip())
    if cur:
        chunks.append(" ".join(cur))
    return chunks


def _is_tcb_or_ci_policy_path(norm_path: str) -> bool:
    if norm_path.startswith(("trusted/", ".github/")):
        return True
    if norm_path == "ci/checks.toml":
        return True
    if norm_path.startswith("ci/") and norm_path.endswith((".py", ".sh")):
        return True
    return False


def check_commit_msg_path_drift(
    repo_dir: Path,
    mb_sha: str,
    head_ref: str,
    changed_paths: set[str],
    *,
    working_tree: bool,
) -> list[Finding]:
    """Check commit messages in `mb_sha..head_ref` for path and zero-TCB drift."""
    log_head = "HEAD" if working_tree else head_ref
    res = _run_git(
        repo_dir,
        ["log", "-z", "--format=%H%n%B", f"{mb_sha}..{log_head}"],
        timeout=30.0,
    )
    if res.returncode != 0:
        raise RuntimeError(f"git log failed: {res.stderr.strip()}")
    if not res.stdout.strip():
        return []

    findings: list[Finding] = []
    tcb_touched = sorted(
        p for p in changed_paths if _is_tcb_or_ci_policy_path(p)
    )
    trusted_touched = sorted(p for p in changed_paths if p.startswith("trusted/"))

    for record in res.stdout.split("\x00"):
        if not record.strip() or "\n" not in record:
            continue
        sha, body = record.split("\n", 1)
        short_sha = sha.strip()[:9]
        prose = _strip_fenced_code_blocks(body)
        seen_error_paths: set[str] = set()
        seen_warn_paths: dict[str, int] = {}

        # (a) Explicit bullet-header change claims for `trusted/`, `ci/`,
        # `theory/`, `correspondence/` paths (`- trusted/foo.lean: ...`).
        # Skip non-`trusted/` command logs under `Verification:`/`Testing:`
        # headings (e.g. `- ci/prebuild_bundled_oleans.py: Prebuilt ...`).
        in_verification_section = False
        verif_heading_re = re.compile(
            r"^\s*(?:#{1,3}\s*)?(?:verification|testing|checks|validation)"
            r"(?:\s*\([^)]*\))?:\s*$",
            re.I,
        )
        other_heading_re = re.compile(
            r"^\s*(?:#{1,3}\s*)?[A-Za-z][A-Za-z0-9 _/-]{1,40}:\s*$"
        )
        lines = prose.splitlines()
        line_idx = 0
        while line_idx < len(lines):
            raw_line = lines[line_idx]
            line_idx += 1
            if verif_heading_re.match(raw_line):
                in_verification_section = True
                continue
            if (
                not raw_line.startswith((" ", "\t", "-", "*"))
                and other_heading_re.match(raw_line)
            ):
                in_verification_section = False
                continue
            clean_line = _URL_RE.sub(" ", raw_line)
            bm = _COMMIT_BULLET_PATH_RE.match(clean_line)
            if not bm:
                continue
            cited = _normalize_repo_path(bm.group(1))
            qualifier = bm.group(2) or ""
            rest_parts = [bm.group(3)]
            while line_idx < len(lines):
                nxt = lines[line_idx]
                if not nxt.strip():
                    break
                if nxt[0] not in (" ", "\t"):
                    break
                if re.match(r"^\s*[-*]\s+", nxt):
                    break
                if verif_heading_re.match(nxt):
                    break
                rest_parts.append(_URL_RE.sub(" ", nxt).strip())
                line_idx += 1
            rest = " ".join(p for p in rest_parts if p)
            if cited in changed_paths or cited in seen_error_paths:
                continue
            is_trusted = cited.startswith("trusted/")
            if in_verification_section and not is_trusted:
                continue
            rest_clause = re.split(r"[.;:](?:\s|$)", rest[:100])[0]
            if _COMMIT_UNCHANGED_AFTER_RE.search(
                qualifier
            ) or _COMMIT_UNCHANGED_AFTER_RE.search(rest_clause):
                continue
            if _COMMIT_VERIF_PASS_AFTER_RE.search(
                rest_clause
            ) and not _COMMIT_BULLET_CHANGE_VERB_RE.search(rest_clause):
                continue
            seen_error_paths.add(cited)
            findings.append(
                Finding(
                    check="commit_msg_path_drift",
                    severity="error",
                    code=(
                        "commit_msg_stale_trusted_path"
                        if is_trusted
                        else "commit_msg_stale_file_path"
                    ),
                    path=cited,
                    line=None,
                    message=(
                        f"commit {short_sha} lists `{cited}` as changed, but "
                        "it is not modified in the diff"
                    ),
                )
            )

        # (b) In-prose `trusted/...` citations not in diff: emit `error` only
        # for unambiguous change-verb claims within the same clause, and
        # advisory `warning` for other non-contextual citations (never merging
        # across bullet boundaries).
        for chunk in _split_prose_chunks(prose):
            flat = " ".join(_URL_RE.sub(" ", chunk).split())
            for m in _COMMIT_TRUSTED_PATH_RE.finditer(flat):
                cited = _normalize_repo_path(m.group(1))
                if cited in changed_paths or cited in seen_error_paths:
                    continue
                before_full = flat[max(0, m.start() - 100) : m.start()]
                clause_before = re.split(r"[.;:](?:\s|$)", before_full)[-1]
                after_raw = flat[m.end() : min(len(flat), m.end() + 100)]
                after_clean = after_raw.lstrip("`\"')")
                m_qual = re.match(r"^\s*\(([^)]*)\)", after_clean)
                after_qual = m_qual.group(1) if m_qual else ""
                if m_qual:
                    after_clean = after_clean[m_qual.end() :]
                after_clean = re.sub(r"^\s*:\s*", "", after_clean)
                clause_after = re.split(r"[.;:](?:\s|$)", after_clean[:60])[0]
                is_explicit_change = bool(
                    _COMMIT_CHANGE_VERB_BEFORE_RE.search(clause_before[-60:])
                )
                # Match negation strictly within the same clause (plus
                # immediate colon-prefixed follow-up/wiring-PR deferrals), and
                # restrict bare prepositions (`from`, `via`, `against`) to
                # directly adjacent phrases so earlier sentences never hide a
                # stale change claim.
                is_deferred = (
                    not clause_before.strip(" `\"'(")
                    and bool(_COMMIT_DEFERRED_BEFORE_RE.search(before_full[-60:]))
                )
                if (
                    is_deferred
                    or _COMMIT_NEGATION_BEFORE_RE.search(clause_before)
                    or _COMMIT_CONTEXTUAL_ADJACENT_RE.search(clause_before[-45:])
                    or _COMMIT_UNCHANGED_AFTER_RE.search(after_qual)
                    or _COMMIT_UNCHANGED_AFTER_RE.search(clause_after)
                    or (
                        not is_explicit_change
                        and _COMMIT_VERIF_PASS_AFTER_RE.search(clause_after)
                    )
                ):
                    continue
                if not is_explicit_change and cited in seen_warn_paths:
                    continue
                new_finding = Finding(
                    check="commit_msg_path_drift",
                    severity="error" if is_explicit_change else "warning",
                    code=(
                        "commit_msg_stale_trusted_path"
                        if is_explicit_change
                        else "commit_msg_contextual_trusted_path"
                    ),
                    path=cited,
                    line=None,
                    message=(
                        f"commit {short_sha} claims changes to `{cited}`, "
                        "which is not modified in the diff"
                        if is_explicit_change
                        else f"commit {short_sha} references `{cited}`, "
                        "which is not modified in the diff (advisory: "
                        "verify citation is contextual)"
                    ),
                )
                if is_explicit_change:
                    seen_error_paths.add(cited)
                    if cited in seen_warn_paths:
                        findings[seen_warn_paths.pop(cited)] = new_finding
                    else:
                        findings.append(new_finding)
                else:
                    seen_warn_paths[cited] = len(findings)
                    findings.append(new_finding)

        # (c) Flag whole-PR misleading zero-TCB claims as `error` when trusted
        # or CI files change; emit advisory `warning` on component-level
        # zero-TCB wording only when `trusted/**` itself is modified.
        if tcb_touched:
            emitted_zero_tcb = False
            for chunk in _split_prose_chunks(prose):
                for zm in _ZERO_TCB_WHOLE_PR_CLAIM_RE.finditer(chunk):
                    before = chunk[max(0, zm.start() - 28) : zm.start()]
                    after = chunk[zm.end() : min(len(chunk), zm.end() + 32)]
                    if _ZERO_TCB_NEGATED_BEFORE_RE.search(before):
                        continue
                    if _ZERO_TCB_META_AFTER_RE.search(after):
                        continue
                    sample = ", ".join(tcb_touched[:3])
                    if len(tcb_touched) > 3:
                        sample += f", ... (+{len(tcb_touched) - 3} more)"
                    findings.append(
                        Finding(
                            check="commit_msg_path_drift",
                            severity="error",
                            code="misleading_zero_tcb_claim",
                            path="COMMIT_MSG",
                            line=None,
                            message=(
                                f"commit {short_sha} claims `{zm.group(0)}` "
                                f"while diff modifies trusted/CI paths ({sample})"
                            ),
                        )
                    )
                    emitted_zero_tcb = True
                    break
                if emitted_zero_tcb:
                    break
            if not emitted_zero_tcb and trusted_touched:
                for chunk in _split_prose_chunks(prose):
                    for zm in _ZERO_TCB_COMPONENT_RE.finditer(chunk):
                        before = chunk[max(0, zm.start() - 28) : zm.start()]
                        after = chunk[zm.end() : min(len(chunk), zm.end() + 32)]
                        if _ZERO_TCB_NEGATED_BEFORE_RE.search(before):
                            continue
                        if _ZERO_TCB_META_AFTER_RE.search(after):
                            continue
                        sample = ", ".join(trusted_touched[:3])
                        if len(trusted_touched) > 3:
                            sample += f", ... (+{len(trusted_touched) - 3} more)"
                        findings.append(
                            Finding(
                                check="commit_msg_path_drift",
                                severity="warning",
                                code="component_zero_tcb_with_trusted_diff",
                                path="COMMIT_MSG",
                                line=None,
                                message=(
                                    f"commit {short_sha} mentions `{zm.group(0)}` "
                                    f"while diff modifies trusted paths ({sample}); "
                                    "verify wording is scoped to a non-TCB component"
                                ),
                            )
                        )
                        emitted_zero_tcb = True
                        break
                    if emitted_zero_tcb:
                        break
    return findings


_SHELL_CASE_CMD_START_WORDS = frozenset(
    {"if", "then", "else", "elif", "do", "while", "until", "time"}
)
_SHELL_KW_DELIMS = frozenset(" \t\r\n;|&(){")


def _strip_shell_quotes_and_comments(text: str) -> str:
    """Strip shell quotes (`'...'`, `$'...'`, `"..."`), comments, and heredocs.

    Preserves 1-based line numbers and tracks nested `$(...)` command
    substitutions inside double quotes, standalone `(( ... ))` bash arithmetic,
    and `case ... esac` blocks so pattern `)` never pops `$(...)`. Marks
    backslash line continuations with `\\x1f\\n` so the tokenizer increments
    line numbers without emitting a statement-terminating newline token.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    # Mode stack: "normal", "double", "single", "ansi_single", "cmdsub",
    # "paren", "array", "arith", "arith_paren", "param", "case_word",
    # "case_pat", "case_body".
    modes: list[str] = ["normal"]
    # Parallel metadata for each active "case_*" frame:
    # [saw_word_or_pat_started: bool, extglob_depth: int].
    case_meta: list[list[Any]] = []
    at_cmd_start = True
    pending_heredocs: list[tuple[str, bool]] = []

    def _consume_heredocs(pos: int) -> int:
        while pending_heredocs and pos < n:
            delim, strip_tabs = pending_heredocs.pop(0)
            while pos < n:
                nl = text.find("\n", pos)
                line_end = n if nl == -1 else nl
                raw_ln = text[pos:line_end].rstrip("\r")
                candidate = raw_ln.lstrip("\t") if strip_tabs else raw_ln
                out.append(" " * (line_end - pos))
                if nl != -1:
                    out.append("\n")
                    pos = nl + 1
                else:
                    pos = n
                if candidate == delim:
                    break
        return pos

    def _match_kw(kw: str) -> bool:
        end = i + len(kw)
        if text[i:end] != kw:
            return False
        if i > 0 and text[i - 1] not in _SHELL_KW_DELIMS:
            return False
        if end < n and text[end] not in " \t\r\n;|&()":
            return False
        return True

    def _mark_word_token(cur_top: str) -> None:
        nonlocal at_cmd_start
        if cur_top in ("case_word", "case_pat") and case_meta:
            case_meta[-1][0] = True
        else:
            at_cmd_start = False

    while i < n:
        ch = text[i]
        top = modes[-1]
        masked = "double" in modes or "arith" in modes or "array" in modes

        if top == "single":
            if ch == "'":
                modes.pop()
                at_cmd_start = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if top == "ansi_single":
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == "'":
                modes.pop()
                at_cmd_start = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if top == "double":
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == "$" and text[i : i + 3] == "$((":
                modes.append("arith")
                out.append("   ")
                i += 3
                continue
            if ch == "$" and text[i : i + 2] == "$(":
                modes.append("cmdsub")
                at_cmd_start = True
                out.append("  ")
                i += 2
                continue
            if ch == "$" and text[i : i + 2] == "${":
                modes.append("param")
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                modes.pop()
                at_cmd_start = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if top == "param":
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == "$" and text[i : i + 3] == "$((":
                modes.append("arith")
                out.append("   ")
                i += 3
                continue
            if ch == "$" and text[i : i + 2] == "$(":
                modes.append("cmdsub")
                at_cmd_start = True
                out.append("  " if masked else "$(")
                i += 2
                continue
            if ch == "$" and text[i : i + 2] == "${":
                modes.append("param")
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                modes.append("double")
                out.append(" ")
                i += 1
                continue
            if not masked and ch == "$" and i + 1 < n and text[i + 1] == "'":
                modes.append("ansi_single")
                out.append("  ")
                i += 2
                continue
            if not masked and ch == "'":
                modes.append("single")
                out.append(" ")
                i += 1
                continue
            if ch == "}":
                modes.pop()
                at_cmd_start = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if top == "arith":
            if ch == "$" and text[i : i + 3] == "$((":
                modes.append("arith")
                out.append("   ")
                i += 3
                continue
            if ch == "$" and text[i : i + 2] == "$(":
                modes.append("cmdsub")
                at_cmd_start = True
                out.append("  ")
                i += 2
                continue
            if ch == "(":
                modes.append("arith_paren")
                out.append(" ")
                i += 1
                continue
            if ch == ")" and text[i : i + 2] == "))":
                modes.pop()
                at_cmd_start = False
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if top == "arith_paren":
            if ch == "$" and text[i : i + 3] == "$((":
                modes.append("arith")
                out.append("   ")
                i += 3
                continue
            if ch == "$" and text[i : i + 2] == "$(":
                modes.append("cmdsub")
                at_cmd_start = True
                out.append("  ")
                i += 2
                continue
            if ch == "(":
                modes.append("arith_paren")
                out.append(" ")
                i += 1
                continue
            if ch == ")":
                modes.pop()
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if top == "array":
            if ch == "\\" and i + 1 < n:
                nxt = text[i + 1]
                if nxt == "\n":
                    out.append(
                        "\x1f\n"
                        if not ("double" in modes or "arith" in modes)
                        else "\n"
                    )
                else:
                    out.append("  ")
                i += 2
                continue
            if ch == "$" and i + 1 < n and text[i + 1] == "'":
                modes.append("ansi_single")
                out.append("  ")
                i += 2
                continue
            if ch == "'":
                modes.append("single")
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                modes.append("double")
                out.append(" ")
                i += 1
                continue
            if ch == "$" and text[i : i + 3] == "$((":
                modes.append("arith")
                out.append("   ")
                i += 3
                continue
            if ch == "$" and text[i : i + 2] == "$(":
                modes.append("cmdsub")
                at_cmd_start = True
                out.append("  ")
                i += 2
                continue
            if ch == "$" and text[i : i + 2] == "${":
                modes.append("param")
                out.append("  ")
                i += 2
                continue
            if ch == "#" and (i == 0 or text[i - 1] in " \t\n("):
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
                continue
            if ch == "(":
                modes.append("array")
                out.append(" ")
                i += 1
                continue
            if ch == ")":
                modes.pop()
                at_cmd_start = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        # Shell command context ("normal", "cmdsub", "paren", "case_*").
        if ch == "\\" and i + 1 < n:
            nxt = text[i + 1]
            if nxt == "\n":
                out.append("\x1f\n" if not masked else "\n")
            else:
                _mark_word_token(top)
                out.append("  ")
            i += 2
            continue
        if ch == "$" and i + 1 < n and text[i + 1] == "'":
            _mark_word_token(top)
            modes.append("ansi_single")
            out.append("  ")
            i += 2
            continue
        if ch == "'":
            _mark_word_token(top)
            modes.append("single")
            out.append(" ")
            i += 1
            continue
        if ch == '"':
            _mark_word_token(top)
            modes.append("double")
            out.append(" ")
            i += 1
            continue
        if ch == "$" and text[i : i + 3] == "$((":
            _mark_word_token(top)
            modes.append("arith")
            out.append("   ")
            i += 3
            continue
        if ch == "$" and text[i : i + 2] == "$(":
            _mark_word_token(top)
            modes.append("cmdsub")
            at_cmd_start = True
            out.append("  " if masked else "$(")
            i += 2
            continue
        if ch == "$" and text[i : i + 2] == "${":
            _mark_word_token(top)
            modes.append("param")
            out.append("  ")
            i += 2
            continue
        if ch == "#" and (i == 0 or text[i - 1] in " \t\n;&|("):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "\n":
            out.append("\n")
            i += 1
            if top not in ("case_word", "case_pat"):
                at_cmd_start = True
            if pending_heredocs:
                i = _consume_heredocs(i)
            continue
        if ch in " \t\r":
            out.append(" " if masked else ch)
            i += 1
            continue

        if top == "case_word":
            if case_meta[-1][0] and _match_kw("in"):
                modes[-1] = "case_pat"
                case_meta[-1] = [False, 0]
                out.append("  " if masked else "in")
                i += 2
                continue
            case_meta[-1][0] = True
            out.append(" " if masked else ch)
            i += 1
            continue

        if top == "case_pat":
            if not case_meta[-1][0] and _match_kw("esac"):
                modes.pop()
                case_meta.pop()
                at_cmd_start = False
                out.append("    " if masked else "esac")
                i += 4
                continue
            if ch == "(":
                if not case_meta[-1][0]:
                    case_meta[-1][0] = True
                else:
                    case_meta[-1][1] += 1
                out.append(" " if masked else "(")
                i += 1
                continue
            if ch == ")":
                if case_meta[-1][1] > 0:
                    case_meta[-1][1] -= 1
                else:
                    modes[-1] = "case_body"
                    at_cmd_start = True
                out.append(" " if masked else ")")
                i += 1
                continue
            case_meta[-1][0] = True
            out.append(" " if masked else ch)
            i += 1
            continue

        if top == "case_body":
            if text[i : i + 3] == ";;&":
                modes[-1] = "case_pat"
                case_meta[-1] = [False, 0]
                at_cmd_start = True
                out.append("   " if masked else ";;&")
                i += 3
                continue
            if text[i : i + 2] in (";;", ";&"):
                op = text[i : i + 2]
                modes[-1] = "case_pat"
                case_meta[-1] = [False, 0]
                at_cmd_start = True
                out.append("  " if masked else op)
                i += 2
                continue
            if at_cmd_start and _match_kw("esac"):
                modes.pop()
                case_meta.pop()
                at_cmd_start = False
                out.append("    " if masked else "esac")
                i += 4
                continue

        if (
            ch == "("
            and text[i : i + 2] == "(("
            and _is_bash_arith_double_paren(text, i)
        ):
            modes.append("arith")
            out.append("  ")
            i += 2
            continue
        if ch == "(" and i > 0 and text[i - 1] == "=":
            modes.append("array")
            at_cmd_start = False
            out.append(" ")
            i += 1
            continue
        if ch == "(" and top in ("cmdsub", "paren", "case_body"):
            modes.append("paren")
            at_cmd_start = not (i > 0 and text[i - 1] == "=")
            out.append(" " if masked else "(")
            i += 1
            continue
        if ch == ")" and top == "paren":
            modes.pop()
            at_cmd_start = False
            out.append(" " if masked else ")")
            i += 1
            continue
        if ch == ")" and top == "cmdsub":
            modes.pop()
            at_cmd_start = False
            out.append(" " if masked else ")")
            i += 1
            continue
        if ch == "<" and text[i : i + 3] == "<<<":
            at_cmd_start = False
            out.append("   " if masked else "<<<")
            i += 3
            continue
        if ch == "<" and text[i : i + 2] == "<<":
            hm = _SHELL_HEREDOC_OP_RE.match(text, i)
            if hm:
                strip_tabs = hm.group(1) == "-"
                delim = hm.group(2) or hm.group(3) or hm.group(4) or ""
                if delim:
                    pending_heredocs.append((delim, strip_tabs))
                out.append(" " * (hm.end() - i))
                i = hm.end()
                continue
        if text[i : i + 2] in ("&&", "||"):
            op = text[i : i + 2]
            at_cmd_start = True
            out.append("  " if masked else op)
            i += 2
            continue
        if ch in ";|{(":
            at_cmd_start = not (ch == "(" and i > 0 and text[i - 1] == "=")
            out.append(" " if masked else ch)
            i += 1
            continue
        if at_cmd_start and _match_kw("case"):
            modes.append("case_word")
            case_meta.append([False, 0])
            out.append("    " if masked else "case")
            i += 4
            continue
        if at_cmd_start and ch == "!" and (
            i + 1 >= n or text[i + 1] in " \t\r\n;|&()"
        ):
            at_cmd_start = True
            out.append(" " if masked else "!")
            i += 1
            continue
        if at_cmd_start and ch.isalpha():
            matched_start_kw = False
            for kw in _SHELL_CASE_CMD_START_WORDS:
                if _match_kw(kw):
                    out.append(" " * len(kw) if masked else kw)
                    i += len(kw)
                    at_cmd_start = True
                    matched_start_kw = True
                    break
            if matched_start_kw:
                continue
        at_cmd_start = False
        out.append(" " if masked else ch)
        i += 1
    return "".join(out)


def _is_bash_arith_double_paren(text: str, start: int) -> bool:
    """True when `text[start:start+2] == '(('` closes with adjacent `))`."""
    n = len(text)
    j = start + 2
    depth = 0
    quote: str | None = None
    while j < n:
        ch = text[j]
        if quote == "'":
            if ch == "'":
                quote = None
            j += 1
            continue
        if quote == '"':
            if ch == "\\" and j + 1 < n:
                j += 2
                continue
            if ch == '"':
                quote = None
            j += 1
            continue
        if ch == "\\" and j + 1 < n:
            j += 2
            continue
        if ch in ("'", '"'):
            quote = ch
            j += 1
            continue
        if ch == "(":
            depth += 1
            j += 1
            continue
        if ch == ")":
            if depth == 0:
                return j + 1 < n and text[j + 1] == ")"
            depth -= 1
            j += 1
            continue
        j += 1
    return False


def _tokenize_shell_with_lines(
    stripped_text: str,
    base_line: int = 1,
) -> list[tuple[str, int, int]]:
    """Return `(token, line_1based, char_offset)` with logical `\\n` markers."""
    tokens: list[tuple[str, int, int]] = []
    line = base_line
    offset = 0
    for seg in stripped_text.split("\n"):
        is_cont = seg.endswith("\x1f")
        clean_seg = seg[:-1] if is_cont else seg
        for m in _SHELL_TOK_RE.finditer(clean_seg):
            tokens.append((m.group(0), line, offset + m.start()))
        if not is_cont:
            tokens.append(("\n", line, offset + len(clean_seg)))
        offset += len(seg) + 1
        line += 1
    return tokens


def _scan_shell_for_and_traps(
    rel_path: str,
    raw_lines: list[str],
    stripped_text: str,
    added_nums: set[int],
    *,
    base_line: int = 1,
    removed_lines: list[tuple[int, str, bool]] | None = None,
    force_touched: bool = False,
) -> list[Finding]:
    """Flag `for ...; do ... && ...; done` traps under `set -e`."""
    findings: list[Finding] = []
    tokens = _tokenize_shell_with_lines(stripped_text, base_line=base_line)
    # Stack entries:
    # - ["for"|"while"|"if", in_header: bool, start_line: int,
    #    pending_traps: list[int]] (pending_traps on "for" entries only)
    # - ["case_word", False, start_line: int]
    # - ["case_pat", False, start_line: int, pat_started: bool,
    #    extglob_depth: int]
    # - ["case_body", False, start_line: int]
    stack: list[list[Any]] = []
    bracket_stack: list[str] = []
    reported_lines: set[int] = set()
    candidate_traps: list[tuple[int, int, list[int]]] = []
    at_cmd_start = True

    def _in_for_body() -> bool:
        return any(item[0] == "for" and not item[1] for item in stack)

    def _in_condition_header() -> bool:
        return any(
            item[0] in ("for", "while", "if") and item[1] for item in stack
        )

    def _top_for_entry() -> list[Any] | None:
        for item in reversed(stack):
            if item[0] == "for":
                return item
        return None

    for idx, (tok, lineno, _off) in enumerate(tokens):
        if stack and stack[-1][0] == "case_word":
            if tok == "\n":
                continue
            if tok == "in":
                stack[-1] = ["case_pat", False, stack[-1][2], False, 0]
                at_cmd_start = True
            else:
                at_cmd_start = False
            continue
        if stack and stack[-1][0] == "case_pat":
            if tok == "\n":
                continue
            if tok == "esac" and not stack[-1][3]:
                stack.pop()
                at_cmd_start = False
                continue
            if tok == "(":
                if not stack[-1][3]:
                    stack[-1][3] = True
                else:
                    stack[-1][4] += 1
                at_cmd_start = False
                continue
            if tok == ")":
                if stack[-1][4] > 0:
                    stack[-1][4] -= 1
                    at_cmd_start = False
                else:
                    stack[-1] = ["case_body", False, stack[-1][2]]
                    at_cmd_start = True
                continue
            stack[-1][3] = True
            at_cmd_start = False
            continue

        if tok == "\n":
            if not bracket_stack:
                at_cmd_start = True
            continue
        if bracket_stack:
            if tok == bracket_stack[-1]:
                bracket_stack.pop()
                at_cmd_start = False
            continue
        if at_cmd_start and tok in ("[[", "["):
            bracket_stack.append("]]" if tok == "[[" else "]")
            at_cmd_start = False
            continue

        if stack and stack[-1][0] == "case_body":
            if tok in (";;", ";&", ";;&"):
                stack[-1] = ["case_pat", False, stack[-1][2], False, 0]
                at_cmd_start = True
                continue
            if at_cmd_start and tok == "esac":
                stack.pop()
                at_cmd_start = False
                continue

        if at_cmd_start and tok == "case":
            stack.append(["case_word", False, lineno])
            at_cmd_start = False
            continue
        if at_cmd_start and tok == "for":
            stack.append(["for", True, lineno, [0]])
            at_cmd_start = False
            continue
        if at_cmd_start and tok in ("while", "until"):
            stack.append(["while", True, lineno])
            at_cmd_start = True
            continue
        if at_cmd_start and tok == "if":
            stack.append(["if", True, lineno])
            at_cmd_start = True
            continue
        if at_cmd_start and tok == "elif":
            if stack and stack[-1][0] == "if":
                stack[-1][1] = True
            at_cmd_start = True
            continue
        if at_cmd_start and tok == "do":
            for item in reversed(stack):
                if item[0] in ("for", "while") and item[1]:
                    item[1] = False
                    break
            at_cmd_start = True
            continue
        if at_cmd_start and tok == "then":
            for item in reversed(stack):
                if item[0] == "if" and item[1]:
                    item[1] = False
                    break
            at_cmd_start = True
            continue
        if at_cmd_start and tok == "done":
            for k in range(len(stack) - 1, -1, -1):
                if stack[k][0] in ("for", "while"):
                    if stack[k][0] == "for":
                        stack[k][3][0] = lineno
                    del stack[k]
                    break
            at_cmd_start = False
            continue
        if at_cmd_start and tok == "fi":
            for k in range(len(stack) - 1, -1, -1):
                if stack[k][0] == "if":
                    del stack[k]
                    break
            at_cmd_start = False
            continue

        if (
            tok == "&&"
            and _in_for_body()
            and not _in_condition_header()
            and lineno not in reported_lines
        ):
            # Allow idiomatic loop-control guards like `[ -z "$m" ] && continue`
            # or `[[ ... ]] && break`.
            prev_tok = tokens[idx - 1][0] if idx > 0 else ""
            nxt_tok = tokens[idx + 1][0] if idx + 1 < len(tokens) else ""
            if prev_tok in ("]", "]]") and nxt_tok in ("continue", "break"):
                at_cmd_start = True
                continue
            # Look ahead to statement end for `|| exit`/`return`, continuing
            # across logical newlines that follow `&&`, `||`, or `|`.
            lookahead: list[str] = []
            prev_non_nl = "&&"
            for j in range(idx + 1, min(len(tokens), idx + 64)):
                ntok = tokens[j][0]
                if ntok == "\n":
                    if prev_non_nl in ("&&", "||", "|"):
                        continue
                    break
                if ntok in (
                    ";",
                    ";;",
                    ";&",
                    ";;&",
                    "{",
                    "(",
                    "done",
                    "fi",
                    "esac",
                    "else",
                    "elif",
                ):
                    break
                lookahead.append(ntok)
                prev_non_nl = ntok
            tail = " ".join(lookahead)
            if _SHELL_GUARD_AFTER_RE.search(tail):
                at_cmd_start = True
                continue
            top_for = _top_for_entry()
            loop_start = int(top_for[2]) if top_for is not None else base_line
            end_box = top_for[3] if top_for is not None else [lineno]
            reported_lines.add(lineno)
            candidate_traps.append((lineno, loop_start, end_box))
            at_cmd_start = True
            continue

        at_cmd_start = tok in _SHELL_CMD_START_TOKS

    last_line = tokens[-1][1] if tokens else base_line
    for lineno, loop_start, end_box in candidate_traps:
        loop_end = end_box[0] if end_box[0] >= lineno else last_line
        loop_min_line = _comment_only_min_line(
            raw_lines, loop_start, lookback=3, floor_line=1
        )
        loop_touched = bool(
            _span_touched_lines(
                added_nums,
                removed_lines or [],
                loop_start,
                loop_end,
                _SHELL_GUARD_AFTER_RE,
                allow_comment=SHELL_ERREXIT_ALLOW_COMMENT,
                lookback=3,
                min_line=loop_min_line,
            )
        )
        if not force_touched and not loop_touched and lineno not in added_nums:
            continue
        if _raw_lines_have_comment(
            raw_lines,
            loop_start,
            lineno,
            SHELL_ERREXIT_ALLOW_COMMENT,
            min_line=loop_min_line,
        ):
            continue
        findings.append(
            Finding(
                check="shell_errexit_and_env",
                severity="error",
                code="shell_for_loop_and_errexit_trap",
                path=rel_path,
                line=lineno,
                message=(
                    "`&&` inside a `for` loop masks non-zero failures "
                    "under `set -e` (split into separate statements, "
                    "guard with `if ...; then` or `|| exit 1`, or "
                    f"annotate with `{SHELL_ERREXIT_ALLOW_COMMENT}`)"
                ),
            )
        )
    return findings


def _parse_dockerfile_shell_errexit(line: str) -> bool | None:
    """Parse a Dockerfile `SHELL [...]` directive and report `errexit` state."""
    m = re.match(r"^\s*SHELL\s+(\[.*\])\s*$", line, re.I)
    if not m:
        return None
    try:
        argv = json.loads(m.group(1))
    except json.JSONDecodeError:
        return None
    if not isinstance(argv, list) or not all(isinstance(x, str) for x in argv):
        return None
    for idx, arg in enumerate(argv[1:], 1):
        if arg == "--errexit":
            return True
        if arg == "-o" and idx + 1 < len(argv) and argv[idx + 1] == "errexit":
            return True
        if re.fullmatch(r"-[A-Za-z]+", arg) and "e" in arg[1:]:
            return True
    return False


_DOCKERFILE_HEREDOC_RUN_RE = re.compile(
    r"^(?:(?:(?:/usr/bin/env\s+)?(?:(?:/(?:usr/)?bin/)?(?:ba|da|z|a|k|mk)?sh)\b"
    r"([^<\n]*?))\s+)?"
    r"<<(-?)[ \t]*(?:'([^'\n]+)'|\"([^\"\n]+)\"|\\?([A-Za-z0-9_.-]+))"
    r"(?:\s*(?:#.*)?)?$"
)
_SHELL_FLAG_ERREXIT_RE = re.compile(
    r"(?:^|\s)(?:-[A-Za-z]*e[A-Za-z]*|-o\s+errexit|--errexit)(?:\s|$)"
)


def _extract_shell_header_heredocs(header_text: str) -> list[tuple[str, bool]]:
    """Return `[(delim, strip_tabs), ...]` for unquoted heredocs in a header."""
    delims: list[tuple[str, bool]] = []
    i = 0
    n = len(header_text)
    modes: list[str] = ["normal"]
    while i < n:
        ch = header_text[i]
        top = modes[-1]
        if top == "single":
            if ch == "'":
                modes.pop()
            i += 1
            continue
        if top == "ansi_single":
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == "'":
                modes.pop()
            i += 1
            continue
        if top == "double":
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                modes.pop()
            i += 1
            continue
        if top == "arith":
            if ch == ")" and header_text[i : i + 2] == "))":
                modes.pop()
                i += 2
                continue
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == "$" and i + 1 < n and header_text[i + 1] == "'":
            modes.append("ansi_single")
            i += 2
            continue
        if ch == "'":
            modes.append("single")
            i += 1
            continue
        if ch == '"':
            modes.append("double")
            i += 1
            continue
        if ch == "$" and header_text[i : i + 3] == "$((":
            modes.append("arith")
            i += 3
            continue
        if (
            ch == "("
            and header_text[i : i + 2] == "(("
            and _is_bash_arith_double_paren(header_text, i)
        ):
            modes.append("arith")
            i += 2
            continue
        if ch == "#" and (i == 0 or header_text[i - 1] in " \t\n;&|("):
            break
        if ch == "<" and header_text[i : i + 3] == "<<<":
            i += 3
            continue
        if ch == "<" and header_text[i : i + 2] == "<<":
            hm = _SHELL_HEREDOC_OP_RE.match(header_text, i)
            if hm:
                strip_tabs = hm.group(1) == "-"
                delim = hm.group(2) or hm.group(3) or hm.group(4) or ""
                if delim:
                    delims.append((delim, strip_tabs))
                i = hm.end()
                continue
        i += 1
    return delims


def _parse_dockerfile_run_blocks(
    raw_lines: list[str],
) -> list[tuple[int, int, str, bool]]:
    """Return `[(start_line, end_line, cmd_text, shell_has_errexit), ...]`."""
    shell_has_errexit = False
    runs: list[tuple[int, int, str, bool]] = []
    i = 0
    n = len(raw_lines)
    while i < n:
        line = raw_lines[i]
        stripped = line.lstrip()
        if not stripped or stripped.startswith("#"):
            i += 1
            continue
        if re.match(r"^FROM\s+", stripped, re.I):
            shell_has_errexit = False
            i += 1
            continue
        parsed_shell = _parse_dockerfile_shell_errexit(line)
        if parsed_shell is not None:
            shell_has_errexit = parsed_shell
            i += 1
            continue
        if re.match(r"^RUN\s+", stripped, re.I):
            start_ln = i + 1
            parts = [
                re.sub(
                    r"^\s*RUN\s+",
                    "",
                    line,
                    count=1,
                    flags=re.I,
                )
            ]
            j = i
            while j < n and raw_lines[j].rstrip().endswith("\\"):
                j += 1
                # Dockerfile/BuildKit permits `#` comment and blank lines
                # inside `\`-continued `RUN` instructions without trailing `\`.
                while j < n and (
                    not raw_lines[j].strip()
                    or raw_lines[j].lstrip().startswith("#")
                ):
                    parts.append("\\")
                    j += 1
                if j < n:
                    parts.append(raw_lines[j])
            # Strip leading BuildKit `--flag[=val]` options across all leading
            # continuation lines while preserving exact 1-based line alignment.
            opt_lead_re = re.compile(r"^\s*(?:--[a-z0-9-]+(?:=\S+)?\s+)*", re.I)
            opt_only_re = re.compile(
                r"^\s*--[a-z0-9-]+(?:=\S+)?(?:\s+--[a-z0-9-]+(?:=\S+)?)*\s*\\?\s*$",
                re.I,
            )
            for p_idx in range(len(parts)):
                if parts[p_idx].strip() == "\\":
                    continue
                if opt_only_re.match(parts[p_idx]):
                    parts[p_idx] = (
                        "\\" if parts[p_idx].rstrip().endswith("\\") else ""
                    )
                    continue
                parts[p_idx] = opt_lead_re.sub("", parts[p_idx], count=1)
                break
            joined_header = " ".join(
                p.rstrip().removesuffix("\\").strip()
                for p in parts
                if p.strip() != "\\"
            )
            joined_header = re.sub(
                r"^(?:--[a-z0-9-]+(?:=\S+)?\s+)*", "", joined_header
            ).strip()
            hm = _DOCKERFILE_HEREDOC_RUN_RE.match(joined_header)
            if hm:
                shell_flags = hm.group(1)
                strip_tabs = hm.group(2) == "-"
                delim = hm.group(3) or hm.group(4) or hm.group(5) or ""
                k = j + 1
                while k < n:
                    raw_k = raw_lines[k].rstrip("\r")
                    cand = raw_k.lstrip("\t") if strip_tabs else raw_k
                    if cand == delim:
                        break
                    k += 1
                body_lines = raw_lines[j + 1 : k]
                first_non_empty = next(
                    (ln.strip() for ln in body_lines if ln.strip()), ""
                )
                is_non_shell = False
                run_errexit = shell_has_errexit
                if first_non_empty.startswith("#!"):
                    if not re.search(
                        r"\b(?:ba|da|z|a|k|mk)?sh\b", first_non_empty
                    ):
                        is_non_shell = True
                    else:
                        run_errexit = bool(
                            _SHELL_FLAG_ERREXIT_RE.search(first_non_empty)
                        )
                elif shell_flags is not None:
                    run_errexit = bool(
                        _SHELL_FLAG_ERREXIT_RE.search(shell_flags)
                    )
                if not is_non_shell:
                    cmd_lines = (
                        [""] * len(parts)
                        + body_lines
                        + ([""] if k < n else [])
                    )
                    end_ln = min(n, k + 1) if k < n else n
                    runs.append(
                        (start_ln, end_ln, "\n".join(cmd_lines), run_errexit)
                    )
                i = k + 1
                continue
            # Advance past any non-script BuildKit heredoc bodies (such as
            # `RUN cat <<'EOF' > /tmp/file` or `RUN python3 <<EOF`) so body
            # lines starting with `FROM`/`SHELL`/`RUN` never corrupt later
            # Dockerfile directive parsing.
            extra_heredocs = _extract_shell_header_heredocs(joined_header)
            k = j
            if extra_heredocs:
                k = j + 1
                for h_delim, h_strip_tabs in extra_heredocs:
                    while k < n:
                        raw_k = raw_lines[k].rstrip("\r")
                        cand = raw_k.lstrip("\t") if h_strip_tabs else raw_k
                        k += 1
                        if cand == h_delim:
                            break
                end_ln = min(n, k)
                runs.append(
                    (start_ln, end_ln, "\n".join(parts), shell_has_errexit)
                )
                i = k
                continue
            end_ln = min(n, j + 1)
            runs.append((start_ln, end_ln, "\n".join(parts), shell_has_errexit))
            i = j + 1
            continue
        i += 1
    return runs


def _scan_dockerfile_mixed_and_semicolon(
    rel_path: str,
    raw_lines: list[str],
    run_start: int,
    run_end: int,
    cmd_text: str,
    added_nums: set[int],
    *,
    removed_lines: list[tuple[int, str, bool]] | None = None,
) -> list[Finding]:
    """Flag mixed `&& ...;` chains inside a Dockerfile `RUN` under `errexit`."""
    run_min_line = _comment_only_min_line(
        raw_lines, run_start, lookback=2, floor_line=1
    )
    run_touched = _span_touched_lines(
        added_nums,
        removed_lines or [],
        run_start,
        run_end,
        _SHELL_GUARD_AFTER_RE,
        allow_comment=SHELL_ERREXIT_ALLOW_COMMENT,
        lookback=2,
        min_line=run_min_line,
    )
    if not run_touched:
        return []
    if _raw_lines_have_comment(
        raw_lines,
        run_start,
        run_end,
        SHELL_ERREXIT_ALLOW_COMMENT,
        lookback=2,
        min_line=run_min_line,
    ):
        return []

    stripped = _strip_shell_quotes_and_comments(cmd_text)
    tokens = _tokenize_shell_with_lines(stripped, base_line=run_start)
    findings: list[Finding] = []
    bracket_stack: list[str] = []
    cond_depth = 0
    # Stack entries:
    # - ["root"|"if_body"|"loop_body"|"subshell"|"brace"|"case_word"
    #    |"case_body", saw_and: bool]
    # - ["case_pat", False, pat_started: bool, extglob_depth: int]
    frame_stack: list[list[Any]] = [["root", False]]
    at_cmd_start = True
    prev_non_nl = ""
    compound_end_tokens = frozenset(
        {
            "do",
            "then",
            "done",
            "fi",
            "else",
            "elif",
            "esac",
            ";;",
            ";&",
            ";;&",
            "}",
            ")",
        }
    )

    for idx, (tok, lineno, _off) in enumerate(tokens):
        if tok == "\n":
            if (
                frame_stack[-1][0] not in ("case_word", "case_pat")
                and not bracket_stack
                and prev_non_nl not in ("&&", "||", "|")
            ):
                frame_stack[-1][1] = False
            if not bracket_stack:
                at_cmd_start = True
            continue
        if frame_stack[-1][0] == "case_word":
            if tok == "in":
                frame_stack[-1] = ["case_pat", False, False, 0]
                at_cmd_start = True
            else:
                at_cmd_start = False
            prev_non_nl = tok
            continue
        if frame_stack[-1][0] == "case_pat":
            if tok == "esac" and not frame_stack[-1][2]:
                if len(frame_stack) > 1:
                    frame_stack.pop()
                at_cmd_start = False
                prev_non_nl = tok
                continue
            if tok == "(":
                if not frame_stack[-1][2]:
                    frame_stack[-1][2] = True
                else:
                    frame_stack[-1][3] += 1
                at_cmd_start = False
                prev_non_nl = tok
                continue
            if tok == ")":
                if frame_stack[-1][3] > 0:
                    frame_stack[-1][3] -= 1
                    at_cmd_start = False
                else:
                    frame_stack[-1] = ["case_body", False]
                    at_cmd_start = True
                prev_non_nl = tok
                continue
            frame_stack[-1][2] = True
            at_cmd_start = False
            prev_non_nl = tok
            continue

        if bracket_stack:
            if tok == bracket_stack[-1]:
                bracket_stack.pop()
                at_cmd_start = False
            prev_non_nl = tok
            continue
        if at_cmd_start and tok in ("[[", "["):
            bracket_stack.append("]]" if tok == "[[" else "]")
            at_cmd_start = False
            prev_non_nl = tok
            continue

        if frame_stack[-1][0] == "case_body":
            if tok in (";;", ";&", ";;&"):
                frame_stack[-1] = ["case_pat", False, False, 0]
                at_cmd_start = True
                prev_non_nl = tok
                continue
            if at_cmd_start and tok == "esac":
                if len(frame_stack) > 1:
                    frame_stack.pop()
                at_cmd_start = False
                prev_non_nl = tok
                continue

        if at_cmd_start and tok == "case":
            frame_stack.append(["case_word", False])
            at_cmd_start = False
            prev_non_nl = tok
            continue
        if at_cmd_start and tok in ("if", "while", "until", "for"):
            cond_depth += 1
            at_cmd_start = tok != "for"
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "elif":
            if len(frame_stack) > 1 and frame_stack[-1][0] == "if_body":
                frame_stack.pop()
            cond_depth += 1
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "then":
            cond_depth = max(0, cond_depth - 1)
            frame_stack.append(["if_body", False])
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "do":
            cond_depth = max(0, cond_depth - 1)
            frame_stack.append(["loop_body", False])
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "else":
            if len(frame_stack) > 1 and frame_stack[-1][0] == "if_body":
                frame_stack[-1][1] = False
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "fi":
            for k in range(len(frame_stack) - 1, 0, -1):
                if frame_stack[k][0] == "if_body":
                    del frame_stack[k]
                    break
            at_cmd_start = False
            prev_non_nl = tok
            continue
        if at_cmd_start and tok == "done":
            for k in range(len(frame_stack) - 1, 0, -1):
                if frame_stack[k][0] == "loop_body":
                    del frame_stack[k]
                    break
            at_cmd_start = False
            prev_non_nl = tok
            continue
        if tok == "(":
            frame_stack.append(["subshell", False])
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if tok == "{":
            frame_stack.append(["brace", False])
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if tok == ")":
            if len(frame_stack) > 1 and frame_stack[-1][0] == "subshell":
                frame_stack.pop()
            at_cmd_start = False
            prev_non_nl = tok
            continue
        if tok == "}":
            if len(frame_stack) > 1 and frame_stack[-1][0] == "brace":
                frame_stack.pop()
            at_cmd_start = False
            prev_non_nl = tok
            continue

        if tok == "&&" and cond_depth == 0:
            nxt_tok = next(
                (t for t, _, _ in tokens[idx + 1 :] if t != "\n"), ""
            )
            if not (prev_non_nl in ("]", "]]") and nxt_tok in ("continue", "break")):
                frame_stack[-1][1] = True
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if tok == "||" and cond_depth == 0:
            nxt_tok = next(
                (t for t, _, _ in tokens[idx + 1 :] if t != "\n"), ""
            )
            if nxt_tok in ("exit", "return", "die", "fail"):
                frame_stack[-1][1] = False
            at_cmd_start = True
            prev_non_nl = tok
            continue
        if tok == ";" and cond_depth == 0:
            nxt_tok = next(
                (t for t, _, _ in tokens[idx + 1 :] if t != "\n"), ""
            )
            if (
                frame_stack[-1][1]
                and nxt_tok
                and nxt_tok not in compound_end_tokens
            ):
                findings.append(
                    Finding(
                        check="shell_errexit_and_env",
                        severity="error",
                        code="dockerfile_mixed_and_semicolon_errexit_trap",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "mixed `&& ...;` chain inside Dockerfile `RUN` "
                            "disables `errexit` on non-final `&&` operands "
                            "(use `&&` consistently or separate statements; "
                            f"or annotate with `{SHELL_ERREXIT_ALLOW_COMMENT}`)"
                        ),
                    )
                )
            frame_stack[-1][1] = False
            at_cmd_start = True
            prev_non_nl = tok
            continue
        at_cmd_start = tok in _SHELL_CMD_START_TOKS
        prev_non_nl = tok
    return findings


def _is_strip_actions_env_call(
    expr: ast.expr | None, *, require_oidc: bool = True
) -> bool:
    if not isinstance(expr, ast.Call):
        return False
    is_target = (
        isinstance(expr.func, ast.Name)
        and expr.func.id == "strip_actions_env"
    ) or (
        isinstance(expr.func, ast.Attribute)
        and expr.func.attr == "strip_actions_env"
    )
    if not is_target:
        return False
    if not require_oidc:
        return True
    return any(
        kw.arg == "include_oidc"
        and isinstance(kw.value, ast.Constant)
        and kw.value.value is True
        for kw in expr.keywords
    )


class _ClassScopeDict(dict):
    """Scope dict tag for `ast.ClassDef` bodies (non-enclosing for methods)."""


def _lookup_lexical_var(
    var: str,
    scopes: list[dict[str, ast.expr | None]],
    sanitized_scopes: list[set[str]],
    unsanitized_scopes: list[set[str]] | None = None,
) -> tuple[bool, ast.expr | None, bool, bool]:
    """Return `(found, bound_expr, is_sanit, is_unsanit)` from innermost scope."""
    unsanit_list = unsanitized_scopes or [set() for _ in scopes]
    for depth, (binds, sanit, unsanit) in enumerate(
        zip(reversed(scopes), reversed(sanitized_scopes), reversed(unsanit_list))
    ):
        if depth > 0 and isinstance(binds, _ClassScopeDict):
            continue
        if var in binds or var in sanit or var in unsanit:
            return True, binds.get(var), var in sanit, var in unsanit
    return False, None, False, False


def _is_pure_none_var(
    var: str,
    scopes: list[dict[str, ast.expr | None]],
    sanitized_scopes: list[set[str]],
    unsanitized_scopes: list[set[str]] | None = None,
) -> bool:
    """True when `var`'s lexical binding is solely `None` (e.g. `env=None`)."""
    found, bound, is_sanit, is_unsanit = _lookup_lexical_var(
        var, scopes, sanitized_scopes, unsanitized_scopes
    )
    return (
        found
        and not is_sanit
        and not is_unsanit
        and isinstance(bound, ast.Constant)
        and bound.value is None
    )


def _is_pure_none_expr(
    expr: ast.expr | None,
    scopes: list[dict[str, ast.expr | None]],
    sanitized_scopes: list[set[str]],
    unsanitized_scopes: list[set[str]] | None = None,
) -> bool:
    """True when `expr` is literal `None` or a pure-`None` optional variable."""
    if isinstance(expr, ast.Constant) and expr.value is None:
        return True
    if isinstance(expr, ast.NamedExpr):
        return _is_pure_none_expr(
            expr.value, scopes, sanitized_scopes, unsanitized_scopes
        )
    if isinstance(expr, ast.Name):
        return _is_pure_none_var(
            expr.id, scopes, sanitized_scopes, unsanitized_scopes
        )
    return False


def _is_sanitized_env_expr(
    expr: ast.expr | None,
    scopes: list[dict[str, ast.expr | None]],
    sanitized_scopes: list[set[str]],
    unsanitized_scopes: list[set[str]] | None = None,
    seen_vars: frozenset[str] = frozenset(),
    *,
    allow_none_passthrough: bool = False,
) -> bool:
    """True iff `expr` unconditionally evaluates to a sanitized `env=` mapping.

    Fail-closed allowlist: accepts `strip_actions_env(..., include_oidc=True)`,
    clean explicit dict literals / `dict(...)` / `|` merges / `.copy()` /
    `copy.{copy,deepcopy}` whose base/unpacked operands are all sanitized,
    tracked sanitized variables, and documented caller-supplied function
    parameters (unconditional when lacking a default, or after `None`/truthiness
    narrowing when defaulting to `None`). Rejects missing/`None` env,
    `os.environ`, `strip_actions_env` without `include_oidc=True`, `DictComp`,
    `dict(os.environ.items())`, `copy.copy(os.environ)`, unbound names, and
    arbitrary unknown calls such as `make_env()`.
    """
    if expr is None:
        return False
    if isinstance(expr, ast.Constant) and expr.value is None:
        return allow_none_passthrough
    if isinstance(expr, ast.NamedExpr):
        return _is_sanitized_env_expr(
            expr.value,
            scopes,
            sanitized_scopes,
            unsanitized_scopes,
            seen_vars,
            allow_none_passthrough=allow_none_passthrough,
        )
    if _is_strip_actions_env_call(expr, require_oidc=True):
        return True
    if isinstance(expr, ast.IfExp):
        none_chk = _extract_none_check(expr.test)
        body_narrow: str | None = None
        else_narrow: str | None = None
        if none_chk is not None:
            var_name, is_none_on_true = none_chk
            if _is_pure_none_var(
                var_name, scopes, sanitized_scopes, unsanitized_scopes
            ):
                if is_none_on_true:
                    else_narrow = var_name
                else:
                    body_narrow = var_name

        def _check_branch(
            branch_expr: ast.expr, narrowed_var: str | None
        ) -> bool:
            if narrowed_var is not None:
                b_scopes = [*scopes, {narrowed_var: None}]
                b_sanit = [*sanitized_scopes, {narrowed_var}]
                b_unsanit = [
                    *(unsanitized_scopes or [set() for _ in scopes]),
                    set(),
                ]
                return _is_sanitized_env_expr(
                    branch_expr,
                    b_scopes,
                    b_sanit,
                    b_unsanit,
                    seen_vars,
                    allow_none_passthrough=allow_none_passthrough,
                )
            return _is_sanitized_env_expr(
                branch_expr,
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=allow_none_passthrough,
            )

        return _check_branch(expr.body, body_narrow) and _check_branch(
            expr.orelse, else_narrow
        )
    if isinstance(expr, ast.BoolOp):
        if isinstance(expr.op, ast.Or) and expr.values:
            # Non-final `or` operands only return when truthy, so `None` falls
            # through to later operands; any non-None operand must be sanitized,
            # and the final operand must satisfy `allow_none_passthrough`.
            for val in expr.values[:-1]:
                if not _is_sanitized_env_expr(
                    val,
                    scopes,
                    sanitized_scopes,
                    unsanitized_scopes,
                    seen_vars,
                    allow_none_passthrough=True,
                ):
                    return False
            return _is_sanitized_env_expr(
                expr.values[-1],
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=allow_none_passthrough,
            )
        # `a and b` can evaluate to a falsy `a` (e.g. `None` or `False`);
        # fail closed rather than assuming truthiness.
        return False
    if isinstance(expr, ast.Dict):
        for k, v in zip(expr.keys, expr.values):
            if k is None and not _is_sanitized_env_expr(
                v,
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=False,
            ):
                return False
        return True
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr):
        return _is_sanitized_env_expr(
            expr.left,
            scopes,
            sanitized_scopes,
            unsanitized_scopes,
            seen_vars,
            allow_none_passthrough=False,
        ) and _is_sanitized_env_expr(
            expr.right,
            scopes,
            sanitized_scopes,
            unsanitized_scopes,
            seen_vars,
            allow_none_passthrough=False,
        )
    if isinstance(expr, ast.Call):
        if (
            isinstance(expr.func, ast.Attribute)
            and expr.func.attr == "copy"
            and not expr.args
            and not expr.keywords
        ):
            return _is_sanitized_env_expr(
                expr.func.value,
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=False,
            )
        if (
            isinstance(expr.func, ast.Attribute)
            and isinstance(expr.func.value, ast.Name)
            and expr.func.value.id == "copy"
            and expr.func.attr in ("copy", "deepcopy")
            and len(expr.args) == 1
            and not expr.keywords
        ):
            return _is_sanitized_env_expr(
                expr.args[0],
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=False,
            )
        if isinstance(expr.func, ast.Name) and expr.func.id == "dict":
            if len(expr.args) > 1:
                return False
            if expr.args and not _is_sanitized_env_expr(
                expr.args[0],
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars,
                allow_none_passthrough=False,
            ):
                return False
            return all(
                _is_sanitized_env_expr(
                    kw.value,
                    scopes,
                    sanitized_scopes,
                    unsanitized_scopes,
                    seen_vars,
                    allow_none_passthrough=False,
                )
                for kw in expr.keywords
                if kw.arg is None
            )
        return False
    if isinstance(expr, ast.Name):
        var = expr.id
        if var in seen_vars:
            return False
        found, bound, is_sanit, is_unsanit = _lookup_lexical_var(
            var, scopes, sanitized_scopes, unsanitized_scopes
        )
        if not found:
            return False
        if is_sanit:
            return True
        if is_unsanit:
            return False
        if isinstance(bound, ast.Constant) and bound.value is None:
            return allow_none_passthrough
        if bound is not None:
            return _is_sanitized_env_expr(
                bound,
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
                seen_vars | {var},
                allow_none_passthrough=allow_none_passthrough,
            )
        return False
    return False


def _stmts_always_exit(body: list[ast.stmt]) -> bool:
    """True when a Python statement list exits unconditionally before falling through."""
    for s in body:
        if isinstance(s, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
            return True
        if isinstance(s, ast.If) and s.orelse:
            if _stmts_always_exit(s.body) and _stmts_always_exit(s.orelse):
                return True
    return False


def _join_branch_states(
    branches: list[tuple[dict[str, ast.expr | None], set[str], set[str]]],
    outer_scopes: list[dict[str, ast.expr | None]],
    outer_sanit: list[set[str]],
    outer_unsanit: list[set[str]],
) -> tuple[dict[str, ast.expr | None], set[str], set[str]]:
    """Join post-branch `(binds, sanit, unsanit)` states conservatively."""
    if not branches:
        return {}, set(), set()
    joined_sanit = set.intersection(*(s for _, s, _ in branches))
    joined_unsanit = set.union(*(u for _, _, u in branches)) - joined_sanit
    all_vars: set[str] = set()
    for b, s, u in branches:
        all_vars.update(b.keys())
        all_vars.update(s)
        all_vars.update(u)
    joined_binds: dict[str, ast.expr | None] = {}
    for var in all_vars:
        if var in joined_sanit:
            for b, _, _ in branches:
                if var in b:
                    joined_binds[var] = b[var]
                    break
            continue
        has_unsanit_branch = False
        has_outer_pure_none = False
        best_bind: ast.expr | None = None
        saw_bind = False
        for b, s, u in branches:
            if var in s:
                continue
            if var in u:
                has_unsanit_branch = True
                if var in b and b[var] is not None:
                    cand = b[var]
                    is_const_none = (
                        isinstance(cand, ast.Constant) and cand.value is None
                    )
                    if not saw_bind or not is_const_none:
                        best_bind = cand
                        saw_bind = True
                continue
            if var in b:
                cand = b[var]
                if not (isinstance(cand, ast.Constant) and cand.value is None):
                    if cand is None or not _is_sanitized_env_expr(
                        cand,
                        outer_scopes + [b],
                        outer_sanit + [s],
                        outer_unsanit + [u],
                    ):
                        has_unsanit_branch = True
                if not saw_bind:
                    best_bind = cand
                    saw_bind = True
            else:
                if not _is_sanitized_env_expr(
                    ast.Name(id=var, ctx=ast.Load()),
                    outer_scopes + [b],
                    outer_sanit + [s],
                    outer_unsanit + [u],
                ):
                    if _is_pure_none_var(
                        var,
                        outer_scopes + [b],
                        outer_sanit + [s],
                        outer_unsanit + [u],
                    ):
                        has_outer_pure_none = True
                    else:
                        has_unsanit_branch = True
        if has_unsanit_branch:
            joined_unsanit.add(var)
            if saw_bind:
                joined_binds[var] = best_bind
        elif has_outer_pure_none:
            joined_binds[var] = ast.Constant(value=None)
        elif saw_bind:
            joined_binds[var] = best_bind
    return joined_binds, joined_sanit, joined_unsanit


def _extract_none_check(test: ast.expr) -> tuple[str, bool] | None:
    """Return `(var_name, is_none_on_true)` for `x is [not] None` or truthy guards."""
    if isinstance(test, ast.Name):
        return test.id, False
    if (
        isinstance(test, ast.UnaryOp)
        and isinstance(test.op, ast.Not)
        and isinstance(test.operand, ast.Name)
    ):
        return test.operand.id, True
    if not isinstance(test, ast.Compare) or len(test.ops) != 1 or len(test.comparators) != 1:
        return None
    op = test.ops[0]
    if isinstance(op, ast.Is):
        is_none_on_true = True
    elif isinstance(op, ast.IsNot):
        is_none_on_true = False
    else:
        return None
    left, right = test.left, test.comparators[0]
    if isinstance(left, ast.Name) and isinstance(right, ast.Constant) and right.value is None:
        return left.id, is_none_on_true
    if isinstance(right, ast.Name) and isinstance(left, ast.Constant) and left.value is None:
        return right.id, is_none_on_true
    return None


def _expr_referenced_names(expr: ast.expr | None) -> set[str]:
    if expr is None:
        return set()
    return {
        n.id for n in ast.walk(expr) if isinstance(n, ast.Name)
    }


def _scan_python_subprocess_env(
    rel_path: str,
    full_text: str,
    added_nums: set[int],
    *,
    removed_lines: list[tuple[int, str, bool]] | None = None,
) -> list[Finding]:
    """Flag `subprocess.{run,Popen,check_output,call,check_call}` on untrusted scripts lacking sanitized `env=`."""
    norm = _normalize_repo_path(rel_path)
    parts = norm.split("/")
    fname = parts[-1] if parts else ""
    if (
        fname.startswith("test_")
        or fname.endswith(("_test.py", "_tests.py"))
        or any(seg.endswith("_tests") or seg == "tests" for seg in parts)
    ):
        return []
    try:
        tree = ast.parse(full_text, filename=rel_path)
    except SyntaxError:
        return []

    raw_lines = full_text.split("\n")
    removed_list = removed_lines or []
    removed_strip_lines = {
        max(1, ln) for ln, txt, _ in removed_list if "strip_actions_env" in txt
    }
    findings: list[Finding] = []
    imported_subproc_fns: dict[str, str] = {}
    all_fn_ranges: list[tuple[int, int]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module == "subprocess":
            for alias in node.names:
                if alias.name in _SUBPROCESS_EXEC_FNS:
                    local = alias.asname or alias.name
                    imported_subproc_fns[local] = f"subprocess.{alias.name}"
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            f_lo = node.lineno
            f_hi = getattr(node, "end_lineno", f_lo) or f_lo
            all_fn_ranges.append((f_lo, f_hi))

    reported_calls: set[tuple[int, int]] = set()
    touched_vars_by_scope: list[set[str]] = [set()]
    fn_bounds_stack: list[tuple[int, int]] = [(1, len(raw_lines))]
    loop_exits_stack: list[
        dict[
            str,
            list[tuple[dict[str, ast.expr | None], set[str], set[str]]],
        ]
        | None
    ] = [None]
    try_snapshots_stack: list[
        list[tuple[dict[str, ast.expr | None], set[str], set[str]]] | None
    ] = [None]
    aug_add_cache: dict[tuple[int, int], ast.BinOp] = {}

    def _combine_add_expr(prior: ast.expr, added: ast.expr) -> ast.expr:
        """Combine `cmd += [...]` segments without unbounded loop growth."""
        nodes: list[ast.expr] = []
        work: list[ast.expr] = [prior]
        while work and len(nodes) < 16:
            cur = work.pop()
            if (
                isinstance(cur, ast.BinOp)
                and isinstance(cur.op, ast.Add)
                and getattr(cur, "lineno", None) is None
            ):
                work.append(cur.right)
                work.append(cur.left)
            else:
                nodes.append(cur)
        if any(n is added for n in nodes) or len(nodes) >= 16:
            return prior
        key = (id(prior), id(added))
        cached = aug_add_cache.get(key)
        if cached is None:
            cached = ast.BinOp(left=prior, op=ast.Add(), right=added)
            aug_add_cache[key] = cached
        return cached

    def _expr_src_text(expr: ast.expr) -> str:
        """Return source text for `expr`, unfolding synthetic `+=` chains."""
        if (
            isinstance(expr, ast.BinOp)
            and isinstance(expr.op, ast.Add)
            and getattr(expr, "lineno", None) is None
        ):
            parts: list[str] = []
            work: list[ast.expr] = [expr]
            while work:
                cur = work.pop()
                if (
                    isinstance(cur, ast.BinOp)
                    and isinstance(cur.op, ast.Add)
                    and getattr(cur, "lineno", None) is None
                ):
                    work.append(cur.right)
                    work.append(cur.left)
                else:
                    seg = ast.get_source_segment(full_text, cur) or ""
                    if seg:
                        parts.append(seg)
            return "\n".join(parts)
        return ast.get_source_segment(full_text, expr) or ""

    def _record_try_snapshot(
        sc: list[dict[str, ast.expr | None]],
        san: list[set[str]],
        unsan: list[set[str]],
    ) -> None:
        if not try_snapshots_stack or try_snapshots_stack[-1] is None:
            return
        snap = (dict(sc[-1]), set(san[-1]), set(unsan[-1]))
        for frame in reversed(try_snapshots_stack):
            if frame is None:
                break
            if (
                not frame
                or frame[-1][1] != snap[1]
                or frame[-1][2] != snap[2]
                or frame[-1][0] != snap[0]
            ):
                frame.append(snap)

    def _var_was_touched(var: str, sc: list[dict[str, ast.expr | None]], san: list[set[str]], unsan: list[set[str]]) -> bool:
        for d, (b, s, u, tv) in enumerate(zip(reversed(sc), reversed(san), reversed(unsan), reversed(touched_vars_by_scope))):
            if not (d > 0 and isinstance(b, _ClassScopeDict)) and (var in b or var in s or var in u or var in tv):
                return var in tv
        return False

    def _iter_target_names(target: ast.AST | None) -> list[str]:
        if target is None:
            return []
        if isinstance(target, ast.Name):
            return [target.id]
        if isinstance(target, (ast.Tuple, ast.List)):
            names: list[str] = []
            for elt in target.elts:
                names.extend(_iter_target_names(elt))
            return names
        if isinstance(target, ast.Starred):
            return _iter_target_names(target.value)
        return []

    def _line_in_enclosing_scopes(ln: int) -> bool:
        enclosing_set = set(fn_bounds_stack[1:])
        for f_lo, f_hi in all_fn_ranges:
            if (f_lo, f_hi) not in enclosing_set and f_lo <= ln <= f_hi:
                return False
        return True

    def _expand_env_names(
        seed: set[str],
        sc: list[dict[str, ast.expr | None]],
        san: list[set[str]],
        unsan: list[set[str]],
    ) -> set[str]:
        expanded = set(seed)
        work = list(seed)
        while work:
            var = work.pop()
            found, bound, _, _ = _lookup_lexical_var(var, sc, san, unsan)
            if found and bound is not None:
                for ref in _expr_referenced_names(bound):
                    if ref not in expanded:
                        expanded.add(ref)
                        work.append(ref)
        return expanded

    def _removed_line_affects_call(c_end: int, env_names: set[str]) -> bool:
        for ln in removed_strip_lines:
            if _line_in_enclosing_scopes(ln) and (
                ln <= c_end or not any(lo <= ln <= hi for lo, hi in all_fn_ranges)
            ):
                return True
        if env_names:
            var_re = re.compile(
                r"\b(?:" + "|".join(re.escape(v) for v in sorted(env_names)) + r")\b"
            )
            for ln, txt, _ in removed_list:
                norm_ln = max(1, ln)
                if _line_in_enclosing_scopes(norm_ln) and var_re.search(txt):
                    return True
        return False

    def _check_call(
        child: ast.Call,
        scopes: list[dict[str, ast.expr | None]],
        sanitized_scopes: list[set[str]],
        unsanitized_scopes: list[set[str]],
    ) -> None:
        call_key = (child.lineno, child.col_offset)
        if call_key in reported_calls:
            return
        call_name: str | None = None
        if (
            isinstance(child.func, ast.Attribute)
            and isinstance(child.func.value, ast.Name)
            and child.func.value.id == "subprocess"
            and child.func.attr in _SUBPROCESS_EXEC_FNS
        ):
            call_name = f"subprocess.{child.func.attr}"
        elif (
            isinstance(child.func, ast.Name)
            and child.func.id in imported_subproc_fns
        ):
            call_name = imported_subproc_fns[child.func.id]
        if call_name is None:
            return
        c_start = child.lineno
        c_end = getattr(child, "end_lineno", c_start) or c_start

        kw_map = {kw.arg: kw.value for kw in child.keywords if kw.arg}
        env_expr = kw_map.get("env")
        env_names = _expr_referenced_names(env_expr)
        encl_start, _encl_end = fn_bounds_stack[-1]
        call_min_line = _comment_only_min_line(
            raw_lines, c_start, lookback=2, floor_line=encl_start
        )
        call_touched = bool(
            _span_touched_lines(
                added_nums,
                removed_list,
                c_start,
                c_end,
                re.compile(r"strip_actions_env"),
                allow_comment=SUBPROCESS_ENV_ALLOW_COMMENT,
                lookback=2,
                min_line=call_min_line,
            )
        )
        arg0_node = child.args[0] if child.args else kw_map.get("args")
        cwd_node = kw_map.get("cwd")
        all_env_names = _expand_env_names(
            env_names, scopes, sanitized_scopes, unsanitized_scopes
        )
        all_arg_names = _expand_env_names(_expr_referenced_names(arg0_node) | _expr_referenced_names(cwd_node), scopes, sanitized_scopes, unsanitized_scopes)
        env_touched = any(
            _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes) for v in (all_env_names | all_arg_names)
        ) or _removed_line_affects_call(c_end, all_env_names)
        if not call_touched and not env_touched:
            return
        if _raw_lines_have_comment(
            raw_lines,
            c_start,
            c_end,
            SUBPROCESS_ENV_ALLOW_COMMENT,
            lookback=2,
            min_line=call_min_line,
        ):
            return

        shell_true = (
            "shell" in kw_map
            and isinstance(kw_map["shell"], ast.Constant)
            and kw_map["shell"].value is True
        )
        arg0_src = (
            ast.get_source_segment(full_text, arg0_node) or ""
            if arg0_node is not None
            else ""
        )
        cwd_src = (
            ast.get_source_segment(full_text, cwd_node) or ""
            if cwd_node is not None
            else ""
        )
        if isinstance(cwd_node, ast.Name) and (b_c := _lookup_lexical_var(cwd_node.id, scopes, sanitized_scopes, unsanitized_scopes)[1]) is not None:
            cwd_src += "\n" + _expr_src_text(b_c)

        # Resolve lexical AST binding for a bare variable command (`cmd`).
        context_src = f"{arg0_src}\n{cwd_src}"
        if isinstance(arg0_node, ast.Name):
            found, bound, _, _ = _lookup_lexical_var(
                arg0_node.id, scopes, sanitized_scopes, unsanitized_scopes
            )
            if found and bound is not None:
                bound_src = _expr_src_text(bound)
                if bound_src:
                    context_src += "\n" + bound_src

        is_untrusted_exec = shell_true or (
            bool(_UNTRUSTED_TARGET_RE.search(context_src))
            and (
                bool(_SCRIPT_EXEC_RE.search(context_src))
                or bool(_UNTRUSTED_TARGET_RE.search(cwd_src))
            )
        )
        if not is_untrusted_exec:
            return

        if not _is_sanitized_env_expr(
            env_expr, scopes, sanitized_scopes, unsanitized_scopes
        ):
            reported_calls.add(call_key)
            findings.append(
                Finding(
                    check="shell_errexit_and_env",
                    severity="error",
                    code="subprocess_untrusted_unsanitized_env",
                    path=rel_path,
                    line=c_start,
                    message=(
                        f"`{call_name}` invokes an untrusted/archive/"
                        "fixture script or shell without a sanitized "
                        "`env=` (use `strip_actions_env(..., "
                        "include_oidc=True)` or annotate with "
                        f"`{SUBPROCESS_ENV_ALLOW_COMMENT}`)"
                    ),
                )
            )

    def _record_assign_in(
        stmt_node: ast.AST,
        tgt_name: str,
        val_expr: ast.expr,
        scopes: list[dict[str, ast.expr | None]],
        sanitized_scopes: list[set[str]],
        unsanitized_scopes: list[set[str]],
    ) -> None:
        # Evaluate sanitization against pre-assignment scopes so
        # self-reassignment like `env = {**env, "K": "V"}` preserves
        # prior sanitized/unsanitized state.
        is_sanit = _is_sanitized_env_expr(
            val_expr, scopes, sanitized_scopes, unsanitized_scopes
        )
        is_pure_none = not is_sanit and _is_pure_none_expr(
            val_expr, scopes, sanitized_scopes, unsanitized_scopes
        )
        s_lo = getattr(stmt_node, "lineno", 0)
        s_hi = getattr(stmt_node, "end_lineno", s_lo) or s_lo
        val_touched = bool(s_lo and any(s_lo <= ln <= s_hi for ln in added_nums)) or any(
            _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes)
            for v in _expr_referenced_names(val_expr)
        )
        cur_binds = scopes[-1]
        cur_sanit = sanitized_scopes[-1]
        cur_unsanit = unsanitized_scopes[-1]
        if is_sanit:
            cur_binds[tgt_name] = val_expr
            cur_sanit.add(tgt_name)
            cur_unsanit.discard(tgt_name)
        elif is_pure_none:
            cur_binds[tgt_name] = ast.Constant(value=None)
            cur_sanit.discard(tgt_name)
            cur_unsanit.discard(tgt_name)
        else:
            cur_binds[tgt_name] = val_expr
            cur_sanit.discard(tgt_name)
            cur_unsanit.add(tgt_name)
        if val_touched:
            touched_vars_by_scope[-1].add(tgt_name)

    def _taint_target_names(
        stmt_node: ast.AST,
        target: ast.AST | None,
        scopes: list[dict[str, ast.expr | None]],
        sanitized_scopes: list[set[str]],
        unsanitized_scopes: list[set[str]],
        ref_expr: ast.expr | None = None,
    ) -> None:
        names = _iter_target_names(target)
        if not names:
            return
        cur_binds = scopes[-1]
        cur_sanit = sanitized_scopes[-1]
        cur_unsanit = unsanitized_scopes[-1]
        s_lo = getattr(stmt_node, "lineno", 0)
        s_hi = getattr(stmt_node, "end_lineno", s_lo) or s_lo
        touched = bool(s_lo and any(s_lo <= ln <= s_hi for ln in added_nums)) or any(
            _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes)
            for v in _expr_referenced_names(ref_expr)
        )
        for name in names:
            cur_sanit.discard(name)
            cur_unsanit.add(name)
            cur_binds[name] = None
            if touched:
                touched_vars_by_scope[-1].add(name)

    def _scan_expr_calls(
        node: ast.AST,
        scopes: list[dict[str, ast.expr | None]],
        sanitized_scopes: list[set[str]],
        unsanitized_scopes: list[set[str]],
    ) -> None:
        if isinstance(node, ast.IfExp):
            _scan_expr_calls(
                node.test, scopes, sanitized_scopes, unsanitized_scopes
            )
            b_state = (
                dict(scopes[-1]),
                set(sanitized_scopes[-1]),
                set(unsanitized_scopes[-1]),
            )
            e_state = (
                dict(scopes[-1]),
                set(sanitized_scopes[-1]),
                set(unsanitized_scopes[-1]),
            )
            _scan_expr_calls(
                node.body,
                scopes[:-1] + [b_state[0]],
                sanitized_scopes[:-1] + [b_state[1]],
                unsanitized_scopes[:-1] + [b_state[2]],
            )
            _scan_expr_calls(
                node.orelse,
                scopes[:-1] + [e_state[0]],
                sanitized_scopes[:-1] + [e_state[1]],
                unsanitized_scopes[:-1] + [e_state[2]],
            )
            jb, js, ju = _join_branch_states(
                [b_state, e_state],
                scopes[:-1],
                sanitized_scopes[:-1],
                unsanitized_scopes[:-1],
            )
            scopes[-1].clear()
            scopes[-1].update(jb)
            sanitized_scopes[-1].clear()
            sanitized_scopes[-1].update(js)
            unsanitized_scopes[-1].clear()
            unsanitized_scopes[-1].update(ju)
            return
        if isinstance(node, ast.BoolOp) and node.values:
            # First operand is always evaluated; subsequent operands may
            # short-circuit, so join all prefix states conservatively.
            _scan_expr_calls(
                node.values[0], scopes, sanitized_scopes, unsanitized_scopes
            )
            if len(node.values) > 1:
                run_b = dict(scopes[-1])
                run_s = set(sanitized_scopes[-1])
                run_u = set(unsanitized_scopes[-1])
                prefix_states = [(dict(run_b), set(run_s), set(run_u))]
                for val in node.values[1:]:
                    _scan_expr_calls(
                        val,
                        scopes[:-1] + [run_b],
                        sanitized_scopes[:-1] + [run_s],
                        unsanitized_scopes[:-1] + [run_u],
                    )
                    prefix_states.append(
                        (dict(run_b), set(run_s), set(run_u))
                    )
                jb, js, ju = _join_branch_states(
                    prefix_states,
                    scopes[:-1],
                    sanitized_scopes[:-1],
                    unsanitized_scopes[:-1],
                )
                scopes[-1].clear()
                scopes[-1].update(jb)
                sanitized_scopes[-1].clear()
                sanitized_scopes[-1].update(js)
                unsanitized_scopes[-1].clear()
                unsanitized_scopes[-1].update(ju)
            return
        if isinstance(node, ast.NamedExpr):
            _scan_expr_calls(
                node.value, scopes, sanitized_scopes, unsanitized_scopes
            )
            if isinstance(node.target, ast.Name):
                _record_assign_in(
                    node,
                    node.target.id,
                    node.value,
                    scopes,
                    sanitized_scopes,
                    unsanitized_scopes,
                )
            return
        if isinstance(node, ast.Lambda):
            for dflt in node.args.defaults:
                _scan_expr_calls(
                    dflt, scopes, sanitized_scopes, unsanitized_scopes
                )
            for dflt in node.args.kw_defaults:
                if dflt is not None:
                    _scan_expr_calls(
                        dflt, scopes, sanitized_scopes, unsanitized_scopes
                    )
            p_binds, p_sanit, p_unsanit, p_touched = _bind_fn_params(
                node, scopes, sanitized_scopes, unsanitized_scopes
            )
            l_lo = node.lineno
            l_hi = getattr(node, "end_lineno", l_lo) or l_lo
            scopes.append(p_binds)
            sanitized_scopes.append(p_sanit)
            unsanitized_scopes.append(p_unsanit)
            touched_vars_by_scope.append(p_touched)
            fn_bounds_stack.append((l_lo, l_hi))
            try_snapshots_stack.append(None)
            try:
                _scan_expr_calls(
                    node.body, scopes, sanitized_scopes, unsanitized_scopes
                )
            finally:
                try_snapshots_stack.pop()
                fn_bounds_stack.pop()
                touched_vars_by_scope.pop()
                scopes.pop()
                sanitized_scopes.pop()
                unsanitized_scopes.pop()
            return
        if isinstance(
            node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        ):
            # First generator's iterable is evaluated eagerly in enclosing
            # scope; subsequent clauses/elements run 0+ times so walrus
            # bindings are joined with `pre_state` and loop targets stay local.
            if node.generators:
                _scan_expr_calls(
                    node.generators[0].iter,
                    scopes,
                    sanitized_scopes,
                    unsanitized_scopes,
                )
            pre_state = (
                dict(scopes[-1]),
                set(sanitized_scopes[-1]),
                set(unsanitized_scopes[-1]),
            )
            post_b = dict(pre_state[0])
            post_s = set(pre_state[1])
            post_u = set(pre_state[2])
            c_scopes = scopes[:-1] + [post_b]
            c_sanit = sanitized_scopes[:-1] + [post_s]
            c_unsanit = unsanitized_scopes[:-1] + [post_u]
            comp_targets: set[str] = set()
            for g_idx, gen in enumerate(node.generators):
                if g_idx > 0:
                    _scan_expr_calls(gen.iter, c_scopes, c_sanit, c_unsanit)
                comp_targets.update(_iter_target_names(gen.target))
                _taint_target_names(
                    node,
                    gen.target,
                    c_scopes,
                    c_sanit,
                    c_unsanit,
                    ref_expr=gen.iter,
                )
                for if_expr in gen.ifs:
                    _scan_expr_calls(if_expr, c_scopes, c_sanit, c_unsanit)
            if isinstance(node, ast.DictComp):
                _scan_expr_calls(node.key, c_scopes, c_sanit, c_unsanit)
                _scan_expr_calls(node.value, c_scopes, c_sanit, c_unsanit)
            else:
                _scan_expr_calls(node.elt, c_scopes, c_sanit, c_unsanit)
            for t_name in comp_targets:
                if t_name in pre_state[0]:
                    post_b[t_name] = pre_state[0][t_name]
                else:
                    post_b.pop(t_name, None)
                if t_name in pre_state[1]:
                    post_s.add(t_name)
                else:
                    post_s.discard(t_name)
                if t_name in pre_state[2]:
                    post_u.add(t_name)
                else:
                    post_u.discard(t_name)
            jb, js, ju = _join_branch_states(
                [pre_state, (post_b, post_s, post_u)],
                scopes[:-1],
                sanitized_scopes[:-1],
                unsanitized_scopes[:-1],
            )
            scopes[-1].clear()
            scopes[-1].update(jb)
            sanitized_scopes[-1].clear()
            sanitized_scopes[-1].update(js)
            unsanitized_scopes[-1].clear()
            unsanitized_scopes[-1].update(ju)
            return
        if isinstance(node, ast.Call):
            for child in ast.iter_child_nodes(node):
                if isinstance(
                    child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
                ):
                    continue
                _scan_expr_calls(
                    child, scopes, sanitized_scopes, unsanitized_scopes
                )
            _check_call(node, scopes, sanitized_scopes, unsanitized_scopes)
            # In-place `<var>.update(...)` taints `<var>` unless every
            # positional argument and `**` mapping unpack is sanitized.
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "update"
                and isinstance(node.func.value, ast.Name)
            ):
                var = node.func.value.id
                bad_pos = any(
                    not _is_sanitized_env_expr(
                        arg,
                        scopes,
                        sanitized_scopes,
                        unsanitized_scopes,
                        allow_none_passthrough=False,
                    )
                    for arg in node.args
                )
                bad_kw = any(
                    kw.arg is None
                    and not _is_sanitized_env_expr(
                        kw.value,
                        scopes,
                        sanitized_scopes,
                        unsanitized_scopes,
                        allow_none_passthrough=False,
                    )
                    for kw in node.keywords
                )
                if bad_pos or bad_kw:
                    c_lo = node.lineno
                    c_hi = getattr(node, "end_lineno", c_lo) or c_lo
                    arg_refs: set[str] = set()
                    for a in node.args:
                        arg_refs.update(_expr_referenced_names(a))
                    for kw in node.keywords:
                        arg_refs.update(_expr_referenced_names(kw.value))
                    upd_touched = any(c_lo <= ln <= c_hi for ln in added_nums) or any(
                        _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes) for v in arg_refs
                    )
                    sanitized_scopes[-1].discard(var)
                    unsanitized_scopes[-1].add(var)
                    scopes[-1][var] = None
                    if upd_touched:
                        touched_vars_by_scope[-1].add(var)
            return
        for child in ast.iter_child_nodes(node):
            if isinstance(
                child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
            ):
                continue
            _scan_expr_calls(
                child, scopes, sanitized_scopes, unsanitized_scopes
            )

    def _bind_fn_params(
        fn_node: ast.FunctionDef | ast.AsyncFunctionDef | ast.Lambda,
        outer_scopes: list[dict[str, ast.expr | None]],
        outer_sanit: list[set[str]],
        outer_unsanit: list[set[str]],
    ) -> tuple[dict[str, ast.expr | None], set[str], set[str], set[str]]:
        p_binds: dict[str, ast.expr | None] = {}
        p_sanit: set[str] = set()
        p_unsanit: set[str] = set()
        p_touched: set[str] = set()

        def _bind_default(arg_name: str, dflt: ast.expr | None) -> None:
            if dflt is None:
                # Documented exemption: required caller-supplied parameters
                # without a default are assumed caller-sanitized.
                p_binds[arg_name] = None
                p_sanit.add(arg_name)
                return
            d_lo = getattr(dflt, "lineno", 0)
            d_hi = getattr(dflt, "end_lineno", d_lo) or d_lo
            if (d_lo and any(d_lo <= ln <= d_hi for ln in added_nums)) or any(
                _var_was_touched(v, outer_scopes, outer_sanit, outer_unsanit)
                for v in _expr_referenced_names(dflt)
            ):
                p_touched.add(arg_name)
            if _is_sanitized_env_expr(
                dflt, outer_scopes, outer_sanit, outer_unsanit
            ):
                p_binds[arg_name] = dflt
                p_sanit.add(arg_name)
                return
            if _is_pure_none_expr(
                dflt, outer_scopes, outer_sanit, outer_unsanit
            ):
                p_binds[arg_name] = ast.Constant(value=None)
                return
            p_binds[arg_name] = dflt
            p_unsanit.add(arg_name)

        pos_args = list(fn_node.args.posonlyargs) + list(fn_node.args.args)
        defaults = list(fn_node.args.defaults)
        pad = len(pos_args) - len(defaults)
        for idx_a, arg in enumerate(pos_args):
            dflt = defaults[idx_a - pad] if idx_a >= pad else None
            _bind_default(arg.arg, dflt)
        for arg, dflt in zip(fn_node.args.kwonlyargs, fn_node.args.kw_defaults):
            _bind_default(arg.arg, dflt)
        if fn_node.args.vararg:
            p_binds[fn_node.args.vararg.arg] = None
        if fn_node.args.kwarg:
            p_binds[fn_node.args.kwarg.arg] = None
        return p_binds, p_sanit, p_unsanit, p_touched

    def _walk_stmts(
        stmts: list[ast.stmt],
        scopes: list[dict[str, ast.expr | None]],
        sanitized_scopes: list[set[str]],
        unsanitized_scopes: list[set[str]],
    ) -> None:
        def _walk_branch(
            body: list[ast.stmt],
            start_binds: dict[str, ast.expr | None],
            start_sanit: set[str],
            start_unsanit: set[str],
        ) -> tuple[dict[str, ast.expr | None], set[str], set[str]]:
            b_binds: dict[str, ast.expr | None] = (
                _ClassScopeDict(start_binds)
                if isinstance(scopes[-1], _ClassScopeDict)
                else dict(start_binds)
            )
            b_sanit = set(start_sanit)
            b_unsanit = set(start_unsanit)
            b_scopes = scopes[:-1] + [b_binds]
            b_sanit_scopes = sanitized_scopes[:-1] + [b_sanit]
            b_unsanit_scopes = unsanitized_scopes[:-1] + [b_unsanit]
            _walk_stmts(body, b_scopes, b_sanit_scopes, b_unsanit_scopes)
            return b_scopes[-1], b_sanit_scopes[-1], b_unsanit_scopes[-1]

        def _apply_state(
            new_binds: dict[str, ast.expr | None],
            new_sanit: set[str],
            new_unsanit: set[str],
        ) -> None:
            scopes[-1].clear()
            scopes[-1].update(new_binds)
            sanitized_scopes[-1].clear()
            sanitized_scopes[-1].update(new_sanit)
            unsanitized_scopes[-1].clear()
            unsanitized_scopes[-1].update(new_unsanit)

        def _record_assign(
            stmt_node: ast.stmt, tgt_name: str, val_expr: ast.expr
        ) -> None:
            _record_assign_in(
                stmt_node,
                tgt_name,
                val_expr,
                scopes,
                sanitized_scopes,
                unsanitized_scopes,
            )

        for stmt in stmts:
            _record_try_snapshot(scopes, sanitized_scopes, unsanitized_scopes)
            cur_binds = scopes[-1]
            cur_sanit = sanitized_scopes[-1]
            cur_unsanit = unsanitized_scopes[-1]
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in stmt.decorator_list:
                    _scan_expr_calls(
                        dec, scopes, sanitized_scopes, unsanitized_scopes
                    )
                for dflt in stmt.args.defaults:
                    _scan_expr_calls(
                        dflt, scopes, sanitized_scopes, unsanitized_scopes
                    )
                for dflt in stmt.args.kw_defaults:
                    if dflt is not None:
                        _scan_expr_calls(
                            dflt, scopes, sanitized_scopes, unsanitized_scopes
                        )
                p_binds, p_sanit, p_unsanit, p_touched = _bind_fn_params(
                    stmt, scopes, sanitized_scopes, unsanitized_scopes
                )
                f_lo = stmt.lineno
                f_hi = getattr(stmt, "end_lineno", f_lo) or f_lo
                scopes.append(p_binds)
                sanitized_scopes.append(p_sanit)
                unsanitized_scopes.append(p_unsanit)
                touched_vars_by_scope.append(p_touched)
                fn_bounds_stack.append((f_lo, f_hi))
                loop_exits_stack.append(None)
                try_snapshots_stack.append(None)
                _walk_stmts(
                    stmt.body, scopes, sanitized_scopes, unsanitized_scopes
                )
                try_snapshots_stack.pop()
                loop_exits_stack.pop()
                fn_bounds_stack.pop()
                touched_vars_by_scope.pop()
                scopes.pop()
                sanitized_scopes.pop()
                unsanitized_scopes.pop()
                continue
            if isinstance(stmt, ast.ClassDef):
                for dec in stmt.decorator_list:
                    _scan_expr_calls(
                        dec, scopes, sanitized_scopes, unsanitized_scopes
                    )
                for base in stmt.bases:
                    _scan_expr_calls(
                        base, scopes, sanitized_scopes, unsanitized_scopes
                    )
                for kw in stmt.keywords:
                    _scan_expr_calls(
                        kw.value, scopes, sanitized_scopes, unsanitized_scopes
                    )
                scopes.append(_ClassScopeDict())
                sanitized_scopes.append(set())
                unsanitized_scopes.append(set())
                touched_vars_by_scope.append(set())
                loop_exits_stack.append(None)
                try_snapshots_stack.append(None)
                _walk_stmts(
                    stmt.body, scopes, sanitized_scopes, unsanitized_scopes
                )
                try_snapshots_stack.pop()
                loop_exits_stack.pop()
                touched_vars_by_scope.pop()
                scopes.pop()
                sanitized_scopes.pop()
                unsanitized_scopes.pop()
                continue
            if isinstance(stmt, ast.Break):
                if loop_exits_stack and loop_exits_stack[-1] is not None:
                    loop_exits_stack[-1]["breaks"].append(
                        (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                    )
                break
            if isinstance(stmt, ast.Continue):
                if loop_exits_stack and loop_exits_stack[-1] is not None:
                    loop_exits_stack[-1]["continues"].append(
                        (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                    )
                break

            if isinstance(stmt, ast.Assign):
                _scan_expr_calls(
                    stmt.value, scopes, sanitized_scopes, unsanitized_scopes
                )
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        _record_assign(stmt, tgt.id, stmt.value)
                    else:
                        _taint_target_names(
                            stmt,
                            tgt,
                            scopes,
                            sanitized_scopes,
                            unsanitized_scopes,
                            ref_expr=stmt.value,
                        )
                continue
            if isinstance(stmt, ast.AnnAssign):
                if stmt.value is not None:
                    _scan_expr_calls(
                        stmt.value, scopes, sanitized_scopes, unsanitized_scopes
                    )
                if isinstance(stmt.target, ast.Name) and stmt.value is not None:
                    _record_assign(stmt, stmt.target.id, stmt.value)
                continue
            if isinstance(stmt, ast.AugAssign):
                _scan_expr_calls(
                    stmt.value, scopes, sanitized_scopes, unsanitized_scopes
                )
                if isinstance(stmt.target, ast.Name):
                    s_lo = stmt.lineno
                    s_hi = getattr(stmt, "end_lineno", s_lo) or s_lo
                    rhs_touched = any(
                        s_lo <= ln <= s_hi for ln in added_nums
                    ) or any(
                        _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes)
                        for v in _expr_referenced_names(stmt.value)
                    )
                    if rhs_touched:
                        touched_vars_by_scope[-1].add(stmt.target.id)
                    if not _is_sanitized_env_expr(
                        stmt.value,
                        scopes,
                        sanitized_scopes,
                        unsanitized_scopes,
                        allow_none_passthrough=True,
                    ):
                        cur_sanit.discard(stmt.target.id)
                        cur_unsanit.add(stmt.target.id)
                        prior = cur_binds.get(stmt.target.id)
                        if prior is None:
                            cur_binds[stmt.target.id] = stmt.value
                        elif isinstance(stmt.op, ast.Add):
                            cur_binds[stmt.target.id] = _combine_add_expr(
                                prior, stmt.value
                            )
                continue

            if isinstance(stmt, (ast.With, ast.AsyncWith)):
                for item in stmt.items:
                    _scan_expr_calls(
                        item.context_expr,
                        scopes,
                        sanitized_scopes,
                        unsanitized_scopes,
                    )
                    if item.optional_vars is not None:
                        _taint_target_names(
                            stmt,
                            item.optional_vars,
                            scopes,
                            sanitized_scopes,
                            unsanitized_scopes,
                            ref_expr=item.context_expr,
                        )
                _walk_stmts(
                    stmt.body, scopes, sanitized_scopes, unsanitized_scopes
                )
                continue

            for field_name, val in ast.iter_fields(stmt):
                if field_name in ("body", "orelse", "finalbody", "handlers", "cases"):
                    continue
                if isinstance(val, ast.AST):
                    _scan_expr_calls(
                        val, scopes, sanitized_scopes, unsanitized_scopes
                    )
                elif isinstance(val, list):
                    for item in val:
                        if isinstance(item, ast.AST):
                            _scan_expr_calls(
                                item,
                                scopes,
                                sanitized_scopes,
                                unsanitized_scopes,
                            )

            if isinstance(stmt, ast.If):
                true_pre = (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                false_pre = (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                none_chk = _extract_none_check(stmt.test)
                if none_chk is not None:
                    var_name, is_none_on_true = none_chk
                    if _is_pure_none_var(
                        var_name, scopes, sanitized_scopes, unsanitized_scopes
                    ):
                        non_none_pre = false_pre if is_none_on_true else true_pre
                        non_none_pre[1].add(var_name)
                        non_none_pre[2].discard(var_name)
                        non_none_pre[0][var_name] = None
                elif isinstance(stmt.test, ast.BoolOp) and isinstance(
                    stmt.test.op, ast.And
                ):
                    for conj in stmt.test.values:
                        c_chk = _extract_none_check(conj)
                        if (
                            c_chk is not None
                            and not c_chk[1]
                            and _is_pure_none_var(
                                c_chk[0],
                                scopes,
                                sanitized_scopes,
                                unsanitized_scopes,
                            )
                        ):
                            true_pre[1].add(c_chk[0])
                            true_pre[2].discard(c_chk[0])
                            true_pre[0][c_chk[0]] = None
                b_true = _walk_branch(stmt.body, *true_pre)
                if stmt.orelse:
                    b_false = _walk_branch(stmt.orelse, *false_pre)
                else:
                    b_false = false_pre
                live: list[
                    tuple[dict[str, ast.expr | None], set[str], set[str]]
                ] = []
                if not _stmts_always_exit(stmt.body):
                    live.append(b_true)
                if not stmt.orelse or not _stmts_always_exit(stmt.orelse):
                    live.append(b_false)
                if live:
                    _apply_state(
                        *_join_branch_states(
                            live,
                            scopes[:-1],
                            sanitized_scopes[:-1],
                            unsanitized_scopes[:-1],
                        )
                    )
                    continue
                break

            if isinstance(stmt, (ast.Return, ast.Raise)):
                break

            try_types: tuple[type, ...] = (ast.Try,)
            if hasattr(ast, "TryStar"):
                try_types = (ast.Try, getattr(ast, "TryStar"))
            if isinstance(stmt, try_types):
                pre = (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                try_loop_frame: (
                    dict[
                        str,
                        list[tuple[dict[str, ast.expr | None], set[str], set[str]]],
                    ]
                    | None
                ) = None
                if (
                    stmt.finalbody
                    and loop_exits_stack
                    and loop_exits_stack[-1] is not None
                ):
                    try_loop_frame = {"breaks": [], "continues": []}
                    loop_exits_stack.append(try_loop_frame)
                try:
                    # Collect post-statement snapshots within `try:` so
                    # mid-block exceptions after a temporary taint reach
                    # `except:` and `finally:`.
                    try_snapshots: list[
                        tuple[dict[str, ast.expr | None], set[str], set[str]]
                    ] = [pre]
                    t_binds = dict(pre[0])
                    t_sanit = set(pre[1])
                    t_unsanit = set(pre[2])
                    t_scopes = scopes[:-1] + [t_binds]
                    t_sanit_scopes = sanitized_scopes[:-1] + [t_sanit]
                    t_unsanit_scopes = unsanitized_scopes[:-1] + [t_unsanit]
                    try_snapshots_stack.append(try_snapshots)
                    try:
                        for sub in stmt.body:
                            _walk_stmts(
                                [sub],
                                t_scopes,
                                t_sanit_scopes,
                                t_unsanit_scopes,
                            )
                            _record_try_snapshot(
                                t_scopes, t_sanit_scopes, t_unsanit_scopes
                            )
                            if _stmts_always_exit([sub]):
                                break
                    finally:
                        try_snapshots_stack.pop()
                    try_state = (
                        dict(t_scopes[-1]),
                        set(t_sanit_scopes[-1]),
                        set(t_unsanit_scopes[-1]),
                    )
                    except_pre = _join_branch_states(
                        try_snapshots,
                        scopes[:-1],
                        sanitized_scopes[:-1],
                        unsanitized_scopes[:-1],
                    )
                    live_paths: list[
                        tuple[dict[str, ast.expr | None], set[str], set[str]]
                    ] = []
                    fin_candidates: list[
                        tuple[dict[str, ast.expr | None], set[str], set[str]]
                    ] = list(try_snapshots)
                    if stmt.orelse:
                        if stmt.finalbody:
                            else_snaps: list[
                                tuple[
                                    dict[str, ast.expr | None],
                                    set[str],
                                    set[str],
                                ]
                            ] = [try_state]
                            try_snapshots_stack.append(else_snaps)
                            try:
                                else_state = _walk_branch(
                                    stmt.orelse, *try_state
                                )
                            finally:
                                try_snapshots_stack.pop()
                            fin_candidates.extend(else_snaps)
                        else:
                            else_state = _walk_branch(stmt.orelse, *try_state)
                        fin_candidates.append(else_state)
                        if not _stmts_always_exit(
                            stmt.body
                        ) and not _stmts_always_exit(stmt.orelse):
                            live_paths.append(else_state)
                    elif not _stmts_always_exit(stmt.body):
                        live_paths.append(try_state)
                    for h in stmt.handlers:
                        h_pre = (
                            dict(except_pre[0]),
                            set(except_pre[1]),
                            set(except_pre[2]),
                        )
                        if h.name:
                            h_pre[1].discard(h.name)
                            h_pre[2].add(h.name)
                            h_pre[0][h.name] = None
                            h_lo = getattr(h, "lineno", 0)
                            h_hi = (
                                (h.body[0].lineno - 1) if h.body else h_lo
                            )
                            if h_lo and any(
                                h_lo <= ln <= max(h_lo, h_hi)
                                for ln in added_nums
                            ):
                                touched_vars_by_scope[-1].add(h.name)
                        if stmt.finalbody:
                            h_snaps: list[
                                tuple[
                                    dict[str, ast.expr | None],
                                    set[str],
                                    set[str],
                                ]
                            ] = [h_pre]
                            try_snapshots_stack.append(h_snaps)
                            try:
                                h_state = _walk_branch(h.body, *h_pre)
                            finally:
                                try_snapshots_stack.pop()
                            fin_candidates.extend(h_snaps)
                        else:
                            h_state = _walk_branch(h.body, *h_pre)
                        fin_candidates.append(h_state)
                        if not _stmts_always_exit(h.body):
                            live_paths.append(h_state)
                finally:
                    if try_loop_frame is not None:
                        loop_exits_stack.pop()
                if try_loop_frame is not None:
                    fin_candidates.extend(try_loop_frame["breaks"])
                    fin_candidates.extend(try_loop_frame["continues"])
                if live_paths:
                    after_try = _join_branch_states(
                        live_paths,
                        scopes[:-1],
                        sanitized_scopes[:-1],
                        unsanitized_scopes[:-1],
                    )
                else:
                    after_try = (dict(pre[0]), set(pre[1]), set(pre[2]))
                if stmt.finalbody:
                    # Check calls inside `finally:` against all possible entry
                    # states (`fin_start`), then compute normal post-`finally`
                    # fallthrough state from `after_try` so pre-`try` state
                    # does not pollute code after `try: env = ... finally:`.
                    fin_start = _join_branch_states(
                        fin_candidates,
                        scopes[:-1],
                        sanitized_scopes[:-1],
                        unsanitized_scopes[:-1],
                    )
                    fin_state = _walk_branch(stmt.finalbody, *fin_start)
                    fin_always_exits = _stmts_always_exit(stmt.finalbody)
                    if try_loop_frame is not None and loop_exits_stack[-1] is not None:
                        for exit_key in ("breaks", "continues"):
                            if try_loop_frame[exit_key]:
                                ex_in = _join_branch_states(
                                    try_loop_frame[exit_key],
                                    scopes[:-1],
                                    sanitized_scopes[:-1],
                                    unsanitized_scopes[:-1],
                                )
                                ex_out = _walk_branch(stmt.finalbody, *ex_in)
                                if not fin_always_exits:
                                    loop_exits_stack[-1][exit_key].append(ex_out)
                    if live_paths:
                        post_fin = _walk_branch(stmt.finalbody, *after_try)
                        _apply_state(*post_fin)
                        if fin_always_exits:
                            break
                    else:
                        _apply_state(*fin_state)
                        break
                else:
                    _apply_state(*after_try)
                    if not live_paths:
                        break
                continue

            if hasattr(ast, "Match") and isinstance(stmt, ast.Match):
                pre = (dict(cur_binds), set(cur_sanit), set(cur_unsanit))
                live_cases: list[
                    tuple[dict[str, ast.expr | None], set[str], set[str]]
                ] = []
                has_irrefutable_wildcard = False

                def _match_pattern_names(pat: ast.AST) -> list[str]:
                    bound_names: list[str] = []
                    for sub_p in ast.walk(pat):
                        if isinstance(sub_p, (ast.MatchAs, ast.MatchStar)):
                            if sub_p.name:
                                bound_names.append(sub_p.name)
                        elif isinstance(sub_p, ast.MatchMapping):
                            if sub_p.rest:
                                bound_names.append(sub_p.rest)
                    return bound_names

                for c in stmt.cases:
                    c_pre = (dict(pre[0]), set(pre[1]), set(pre[2]))
                    pat_names = _match_pattern_names(c.pattern)
                    if pat_names:
                        p_lo = getattr(c.pattern, "lineno", stmt.lineno)
                        p_hi = getattr(c.pattern, "end_lineno", p_lo) or p_lo
                        p_touched = any(
                            p_lo <= ln <= p_hi for ln in added_nums
                        ) or any(
                            _var_was_touched(v, scopes, sanitized_scopes, unsanitized_scopes)
                            for v in _expr_referenced_names(stmt.subject)
                        )
                        for pname in pat_names:
                            c_pre[1].discard(pname)
                            c_pre[2].add(pname)
                            c_pre[0][pname] = None
                            if p_touched:
                                touched_vars_by_scope[-1].add(pname)
                    if c.guard is not None:
                        _scan_expr_calls(
                            c.guard,
                            scopes[:-1] + [c_pre[0]],
                            sanitized_scopes[:-1] + [c_pre[1]],
                            unsanitized_scopes[:-1] + [c_pre[2]],
                        )
                    if (
                        isinstance(c.pattern, ast.MatchAs)
                        and c.pattern.pattern is None
                        and c.guard is None
                    ):
                        has_irrefutable_wildcard = True
                    c_state = _walk_branch(c.body, *c_pre)
                    if not _stmts_always_exit(c.body):
                        live_cases.append(c_state)
                if not has_irrefutable_wildcard:
                    live_cases.append((dict(pre[0]), set(pre[1]), set(pre[2])))
                if live_cases:
                    _apply_state(
                        *_join_branch_states(
                            live_cases,
                            scopes[:-1],
                            sanitized_scopes[:-1],
                            unsanitized_scopes[:-1],
                        )
                    )
                    continue
                break

            if isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
                pre = (dict(cur_binds), set(cur_sanit), set(cur_unsanit))

                def _with_loop_target(
                    st: tuple[dict[str, ast.expr | None], set[str], set[str]],
                ) -> tuple[dict[str, ast.expr | None], set[str], set[str]]:
                    lb, ls, lu = dict(st[0]), set(st[1]), set(st[2])
                    if isinstance(stmt, (ast.For, ast.AsyncFor)):
                        _taint_target_names(
                            stmt,
                            stmt.target,
                            scopes[:-1] + [lb],
                            sanitized_scopes[:-1] + [ls],
                            unsanitized_scopes[:-1] + [lu],
                            ref_expr=stmt.iter,
                        )
                    return lb, ls, lu

                def _loop_state_key(
                    st: tuple[dict[str, ast.expr | None], set[str], set[str]],
                ) -> tuple[Any, ...]:
                    b, s, u = st
                    b_key = frozenset(
                        (
                            k,
                            None
                            if v is None
                            else (
                                ("NONE_CONST",)
                                if isinstance(v, ast.Constant)
                                and v.value is None
                                else ("NODE", id(v))
                            ),
                        )
                        for k, v in b.items()
                    )
                    return (
                        b_key,
                        frozenset(s),
                        frozenset(u),
                        frozenset(touched_vars_by_scope[-1]),
                    )

                body_always_exits = _stmts_always_exit(stmt.body)
                all_breaks: list[
                    tuple[dict[str, ast.expr | None], set[str], set[str]]
                ] = []
                all_normal_exits: list[
                    tuple[dict[str, ast.expr | None], set[str], set[str]]
                ] = [pre]

                # Pass 1 models iteration 1; iterate up to 4 passes until the
                # back-edge (including `continue` states and newly touched
                # variables) converges, avoiding exponential re-walks on nested
                # loops while propagating `break`, `continue`, and multi-hop
                # loop-carried taint.
                cur_in = _with_loop_target(pre)
                prev_in_key = _loop_state_key(cur_in)
                max_loop_passes = 4
                for pass_idx in range(max_loop_passes):
                    loop_frame: dict[
                        str,
                        list[
                            tuple[
                                dict[str, ast.expr | None], set[str], set[str]
                            ]
                        ],
                    ] = {"breaks": [], "continues": []}
                    loop_exits_stack.append(loop_frame)
                    try:
                        body_out = _walk_branch(stmt.body, *cur_in)
                    finally:
                        loop_exits_stack.pop()
                    all_breaks.extend(loop_frame["breaks"])
                    back_edges: list[
                        tuple[dict[str, ast.expr | None], set[str], set[str]]
                    ] = [pre]
                    if not body_always_exits:
                        back_edges.append(body_out)
                    back_edges.extend(loop_frame["continues"])
                    all_normal_exits.extend(back_edges[1:])
                    if pass_idx == max_loop_passes - 1:
                        break
                    next_head = _join_branch_states(
                        back_edges,
                        scopes[:-1],
                        sanitized_scopes[:-1],
                        unsanitized_scopes[:-1],
                    )
                    if isinstance(stmt, ast.While):
                        wb = dict(next_head[0])
                        ws = set(next_head[1])
                        wu = set(next_head[2])
                        _scan_expr_calls(
                            stmt.test,
                            scopes[:-1] + [wb],
                            sanitized_scopes[:-1] + [ws],
                            unsanitized_scopes[:-1] + [wu],
                        )
                        next_head = (wb, ws, wu)
                    next_in = _with_loop_target(next_head)
                    next_in_key = _loop_state_key(next_in)
                    if next_in_key == prev_in_key:
                        break
                    cur_in = next_in
                    prev_in_key = next_in_key

                normal_after = _join_branch_states(
                    all_normal_exits,
                    scopes[:-1],
                    sanitized_scopes[:-1],
                    unsanitized_scopes[:-1],
                )
                loop_paths: list[
                    tuple[dict[str, ast.expr | None], set[str], set[str]]
                ] = []
                if stmt.orelse:
                    else_state = _walk_branch(stmt.orelse, *normal_after)
                    if not _stmts_always_exit(stmt.orelse):
                        loop_paths.append(else_state)
                else:
                    loop_paths.append(normal_after)
                loop_paths.extend(all_breaks)
                if loop_paths:
                    _apply_state(
                        *_join_branch_states(
                            loop_paths,
                            scopes[:-1],
                            sanitized_scopes[:-1],
                            unsanitized_scopes[:-1],
                        )
                    )
                    continue
                break

            if hasattr(stmt, "body") and isinstance(stmt.body, list):
                _walk_stmts(
                    stmt.body, scopes, sanitized_scopes, unsanitized_scopes
                )
            if hasattr(stmt, "orelse") and isinstance(stmt.orelse, list):
                _walk_stmts(
                    stmt.orelse, scopes, sanitized_scopes, unsanitized_scopes
                )
            if hasattr(stmt, "finalbody") and isinstance(stmt.finalbody, list):
                _walk_stmts(
                    stmt.finalbody, scopes, sanitized_scopes, unsanitized_scopes
                )
        _record_try_snapshot(scopes, sanitized_scopes, unsanitized_scopes)

    _walk_stmts(tree.body, [{}], [set()], [set()])
    return findings


def check_shell_errexit_and_env(
    repo_dir: Path,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
    removed_by_file: dict[str, list[tuple[int, str, bool]]] | None = None,
) -> list[Finding]:
    """Check shell/Dockerfile `errexit` traps and Python subprocess env hygiene."""
    findings: list[Finding] = []
    removed_map = removed_by_file or {}
    candidate_files = sorted(set(added_by_file.keys()) | set(removed_map.keys()))
    for rel_path in candidate_files:
        added_lines = added_by_file.get(rel_path, [])
        removed_lines = removed_map.get(rel_path, [])
        if not added_lines and not removed_lines:
            continue
        norm = _normalize_repo_path(rel_path)
        if not norm.startswith("ci/"):
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        raw_lines = full_text.split("\n")
        added_nums = {ln for ln, _ in added_lines}

        if norm.endswith(".sh"):
            stripped = _strip_shell_quotes_and_comments(full_text)
            findings.extend(
                _scan_shell_for_and_traps(
                    rel_path,
                    raw_lines,
                    stripped,
                    added_nums,
                    removed_lines=removed_lines,
                )
            )
        elif norm.startswith("ci/docker/") and norm.endswith(".Dockerfile"):
            for r_start, r_end, cmd_text, shell_errexit in (
                _parse_dockerfile_run_blocks(raw_lines)
            ):
                stripped = _strip_shell_quotes_and_comments(cmd_text)
                has_errexit = shell_errexit or bool(
                    _SHELL_SET_ERREXIT_RE.search(stripped)
                )
                if not has_errexit:
                    continue
                run_min_line = _comment_only_min_line(
                    raw_lines, r_start, lookback=2, floor_line=1
                )
                run_header_allowed = _raw_lines_have_comment(
                    raw_lines,
                    r_start,
                    r_start,
                    SHELL_ERREXIT_ALLOW_COMMENT,
                    lookback=2,
                    min_line=run_min_line,
                )
                run_allow_deleted = bool(
                    _span_touched_lines(
                        set(),
                        removed_lines,
                        r_start,
                        r_start,
                        re.compile(r"(?!)"),
                        allow_comment=SHELL_ERREXIT_ALLOW_COMMENT,
                        lookback=2,
                        min_line=run_min_line,
                    )
                )
                if not run_header_allowed:
                    findings.extend(
                        _scan_shell_for_and_traps(
                            rel_path,
                            raw_lines,
                            stripped,
                            added_nums,
                            base_line=r_start,
                            removed_lines=removed_lines,
                            force_touched=run_allow_deleted,
                        )
                    )
                findings.extend(
                    _scan_dockerfile_mixed_and_semicolon(
                        rel_path,
                        raw_lines,
                        r_start,
                        r_end,
                        cmd_text,
                        added_nums,
                        removed_lines=removed_lines,
                    )
                )
        elif norm.endswith(".py"):
            findings.extend(
                _scan_python_subprocess_env(
                    rel_path,
                    full_text,
                    added_nums,
                    removed_lines=removed_lines,
                )
            )
    return findings


def _rust_cfg_test_lines(no_str_lines: list[str]) -> set[int]:
    """Return 1-based line numbers inside inline `#[cfg(test)]` blocks."""
    test_lines: set[int] = set()
    n = len(no_str_lines)
    i = 0
    cfg_re = re.compile(r"^\s*#\[cfg\([^)]*\btest\b[^)]*\)\]")
    while i < n:
        m = cfg_re.match(no_str_lines[i])
        if m:
            depth = 0
            paren_depth = 0
            bracket_depth = 0
            saw_open = False
            rest_same_line = no_str_lines[i][m.end() :]
            j = i if rest_same_line.strip() else i + 1
            while j < n:
                cur = rest_same_line if j == i else no_str_lines[j]
                ended_item = False
                for ch in cur:
                    if not saw_open:
                        if ch == "(":
                            paren_depth += 1
                        elif ch == ")":
                            paren_depth = max(0, paren_depth - 1)
                        elif ch == "[":
                            bracket_depth += 1
                        elif ch == "]":
                            bracket_depth = max(0, bracket_depth - 1)
                        elif (
                            ch == ";"
                            and paren_depth == 0
                            and bracket_depth == 0
                        ):
                            ended_item = True
                            break
                        elif (
                            ch == "{"
                            and paren_depth == 0
                            and bracket_depth == 0
                        ):
                            saw_open = True
                            depth = 1
                    else:
                        if ch == "{":
                            depth += 1
                        elif ch == "}":
                            depth -= 1
                            if depth <= 0:
                                break
                test_lines.add(j + 1)
                if ended_item or (saw_open and depth <= 0):
                    j += 1
                    break
                j += 1
            i = max(i + 1, j)
            continue
        i += 1
    return test_lines


def _rust_fn_spans(
    no_str_lines: list[str],
) -> list[tuple[str, bool, int, int]]:
    """Return `(fn_name, is_pub_entry, start_line, end_line)` for Rust fns."""
    spans: list[tuple[str, bool, int, int]] = []
    n = len(no_str_lines)
    i = 0
    while i < n:
        line = no_str_lines[i]
        m = _ANY_RUST_FN_RE.match(line)
        if not m:
            i += 1
            continue
        fn_name = m.group(1)
        is_pub_entry = bool(_PUB_CAPTURE_ENTRY_RE.match(line))
        start_ln = i + 1
        brace_depth = 0
        paren_depth = 0
        bracket_depth = 0
        saw_open = False
        end_ln = start_ln
        j = i
        while j < n:
            cur = no_str_lines[j]
            ended_bodyless = False
            for ch in cur:
                if not saw_open:
                    if ch == "(":
                        paren_depth += 1
                    elif ch == ")":
                        paren_depth = max(0, paren_depth - 1)
                    elif ch == "[":
                        bracket_depth += 1
                    elif ch == "]":
                        bracket_depth = max(0, bracket_depth - 1)
                    elif (
                        ch == ";"
                        and paren_depth == 0
                        and bracket_depth == 0
                    ):
                        end_ln = j + 1
                        ended_bodyless = True
                        break
                    elif (
                        ch == "{"
                        and paren_depth == 0
                        and bracket_depth == 0
                    ):
                        saw_open = True
                        brace_depth = 1
                else:
                    if ch == "{":
                        brace_depth += 1
                    elif ch == "}":
                        brace_depth -= 1
                        if brace_depth <= 0:
                            end_ln = j + 1
                            break
            if ended_bodyless or (saw_open and brace_depth <= 0):
                break
            j += 1
        spans.append((fn_name, is_pub_entry, start_ln, end_ln))
        i = max(i + 1, end_ln)
    return spans


def _compute_rust_guarded_fns(
    fn_spans: list[tuple[str, bool, int, int]],
    no_str_lines: list[str],
) -> tuple[set[str], dict[str, bool]]:
    """Return `(guarded_local_fns, pub_entry_guarded_map)` for a Rust file."""
    guarded_local: set[str] = set()
    bodies: dict[tuple[str, int, int], str] = {}
    for fn_name, _is_pub, fs, fe in fn_spans:
        body = "\n".join(no_str_lines[fs - 1 : fe])
        bodies[(fn_name, fs, fe)] = body
        if (
            re.search(r"\bhas_errors\b", body)
            and re.search(r"\bverify_sysroot_only_crates\b", body)
        ) or re.search(
            r"(?<![.:])\brun_capture\s*\(|\blowering::collect\s*\(", body
        ):
            guarded_local.add(fn_name)

    changed = True
    while changed:
        changed = False
        for fn_name, _is_pub, fs, fe in fn_spans:
            if fn_name in guarded_local:
                continue
            body = bodies[(fn_name, fs, fe)]
            if any(
                re.search(rf"(?<![.:])\b{re.escape(g)}\s*\(", body)
                for g in guarded_local
            ):
                guarded_local.add(fn_name)
                changed = True

    pub_guarded: dict[str, bool] = {}
    for fn_name, is_pub_entry, _fs, _fe in fn_spans:
        if is_pub_entry:
            pub_guarded[fn_name] = fn_name in guarded_local
    return guarded_local, pub_guarded


def _enclosing_fn_bounds(
    fn_spans: list[tuple[str, bool, int, int]],
    lineno: int,
    total_lines: int,
) -> tuple[int, int]:
    for _fn_name, _is_pub, fs, fe in fn_spans:
        if fs <= lineno <= fe:
            return fs, fe
    return 1, total_lines


_RUST_NON_IF_CONT_START_RE = re.compile(
    r"^(?:let|return|match|for|while|loop|break|continue|else|"
    r"pub|fn|struct|enum|impl|trait|const|static|type|use|mod)\b"
)


_RUST_BARE_ELSE_RE = re.compile(r"^(?:\}\s*)?else\b(?!\s+if\b)")
_RUST_TRAILING_ELSE_RE = re.compile(r"\}\s*else\s*\{\s*$")
_RUST_ELSE_IF_RE = re.compile(r"^(?:\}\s*)?else\s+if\b")
_RUST_IF_LEADING_RE = re.compile(r"^(\s*(?:\}\s*)?(?:else\s+)?)(if)\b")
_RUST_IF_EXPR_POS_RE = re.compile(
    r"(?:^|(?:[(\[=,;]|\b(?:else|return|break|yield)\b)\s*)\b(if)\b"
)
_RUST_COND_CONT_AFTER_BRACE_RE = re.compile(
    r"^(?:=|&&|\|\||!=|==|<=|>=|<|>|\+|-|\*|/|\.|as\b|\)|\]|,)"
)


def _rust_find_if_expr_col(line: str) -> int | None:
    """Return 0-based col of `if` starting a statement or expression `if`."""
    m_lead = _RUST_IF_LEADING_RE.match(line)
    if m_lead:
        return m_lead.start(2)
    for m in _RUST_IF_EXPR_POS_RE.finditer(line):
        if "{" not in line[: m.start(1)]:
            return m.start(1)
    return None


def _rust_is_valid_if_header_span(
    no_str_lines: list[str],
    if_idx: int,
    target_idx: int,
) -> bool:
    """True when `if_idx` starts an open `if`/`else if` condition reaching `target_idx`."""
    hdr_k = no_str_lines[if_idx]
    elif_cut = _rust_trailing_inline_else_if_cut(hdr_k)
    if_col = elif_cut[1] if elif_cut is not None else _rust_find_if_expr_col(hdr_k)
    if if_col is None:
        return False
    lines_to_check = [hdr_k[if_col:]] + [
        no_str_lines[j] for j in range(if_idx + 1, target_idx)
    ]
    d = 0
    p = 0
    b = 0
    for seg in lines_to_check:
        for col, ch in enumerate(seg):
            if d == 0 and ch == ";":
                return False
            if ch == "(":
                p += 1
            elif ch == ")":
                p = max(0, p - 1)
            elif ch == "[":
                b += 1
            elif ch == "]":
                b = max(0, b - 1)
            elif ch == "{":
                d += 1
            elif ch == "}":
                d -= 1
                if d < 0:
                    return False
                if d == 0 and p == 0 and b == 0:
                    tail = seg[col + 1 :].strip()
                    if not tail or tail.startswith((";", "else", ")", ",", "?")):
                        return False
    # Also scan `target_idx` up to its body-opening `{` so multi-line
    # parenthesized struct patterns (`if let Some(Foo {\n a,\n}) = op {`)
    # close `d`/`p` before the `if` body `{`.
    tgt_line = no_str_lines[target_idx]
    for col, ch in enumerate(tgt_line):
        if d == 0 and p == 0 and b == 0 and ch == "{":
            break
        if d == 0 and ch == ";":
            return False
        if ch == "(":
            p += 1
        elif ch == ")":
            p = max(0, p - 1)
        elif ch == "[":
            b += 1
        elif ch == "]":
            b = max(0, b - 1)
        elif ch == "{":
            d += 1
        elif ch == "}":
            d -= 1
            if d < 0:
                return False
            if d == 0 and p == 0 and b == 0:
                tail = tgt_line[col + 1 :].strip()
                if not tail or tail.startswith((";", "else", ")", ",", "?")):
                    return False
    return d == 0


def _find_rust_if_header_idx(
    no_str_lines: list[str],
    idx0: int,
    min_idx: int,
) -> int | None:
    """Return 0-based index of enclosing `if`/`else if` header, or `None`."""
    line0 = no_str_lines[idx0]
    stripped0 = line0.lstrip()
    if stripped0.startswith("|") or "=>" in line0:
        return None
    if _rust_find_if_expr_col(line0) is not None:
        return idx0
    # Seed `back_brace` with any leading unmatched `}` on `idx0` before a
    # top-level `{` (e.g., `}) = op {` closing a multi-line struct pattern).
    back_brace = 0
    cur_d0 = 0
    for ch in line0:
        if ch == "{":
            if cur_d0 == 0:
                break
            cur_d0 += 1
        elif ch == "}":
            cur_d0 -= 1
            if cur_d0 < 0:
                back_brace += 1
                cur_d0 = 0
    for k in range(idx0 - 1, max(min_idx - 1, idx0 - 20), -1):
        raw_k = no_str_lines[k]
        prev_s = raw_k.strip()
        if not prev_s:
            continue
        if _ANY_RUST_FN_RE.match(raw_k):
            break
        if _rust_find_if_expr_col(raw_k) is not None:
            if _rust_is_valid_if_header_span(no_str_lines, k, idx0):
                return k
            break
        if back_brace == 0 and (
            ";" in prev_s
            or "=>" in prev_s
            or _RUST_NON_IF_CONT_START_RE.match(prev_s)
        ):
            break
        crossed_open = False
        for ch in reversed(prev_s):
            if ch == "}":
                back_brace += 1
            elif ch == "{":
                back_brace -= 1
                if back_brace < 0:
                    crossed_open = True
                    break
        if crossed_open:
            break
        if prev_s.endswith("}") and back_brace > 0:
            break
    return None


def _rust_brace_block_end_pos(
    no_str_lines: list[str],
    open_idx: int,
    open_col: int,
    max_idx: int,
) -> tuple[int, int]:
    """Return `(0-based line, col)` of matching `}` for `{` at `(open_idx, open_col)`."""
    depth = 0
    saw_open = False
    end_idx = open_idx
    end_col = open_col
    for k in range(open_idx, max_idx):
        cur = no_str_lines[k]
        start_c = open_col if k == open_idx else 0
        for col in range(start_c, len(cur)):
            ch = cur[col]
            if ch == "{":
                depth += 1
                saw_open = True
            elif ch == "}":
                depth -= 1
                if saw_open and depth <= 0:
                    return k, col
        end_idx = k
        end_col = max(0, len(cur) - 1)
    return end_idx, end_col


def _rust_brace_block_end(
    no_str_lines: list[str],
    open_idx: int,
    open_col: int,
    max_idx: int,
) -> int:
    """Return 1-based closing line of the `{ ... }` block at `(open_idx, open_col)`."""
    end_idx, _ = _rust_brace_block_end_pos(
        no_str_lines, open_idx, open_col, max_idx
    )
    return end_idx + 1


def _rust_if_chain_start_line(
    no_str_lines: list[str],
    else_hdr_idx: int,
    min_idx: int,
) -> int:
    """Return 1-based start line of the opening `if` for an `else`/`else if`."""
    cur_hdr = else_hdr_idx
    for _ in range(64):
        hdr_line = no_str_lines[cur_hdr]
        m_else = re.search(r"\belse\b", hdr_line)
        close_idx: int | None = None
        close_col = -1
        if m_else:
            rbrace = hdr_line[: m_else.start()].rfind("}")
            if rbrace >= 0:
                close_idx = cur_hdr
                close_col = rbrace
        if close_idx is None:
            for k in range(cur_hdr - 1, min_idx - 1, -1):
                s = no_str_lines[k].rstrip()
                if not s:
                    continue
                if s.endswith("}"):
                    close_idx = k
                    close_col = len(s) - 1
                break
        if close_idx is None:
            return cur_hdr + 1
        depth = 0
        open_idx: int | None = None
        for k in range(close_idx, min_idx - 1, -1):
            seg = (
                no_str_lines[k][: close_col + 1]
                if k == close_idx
                else no_str_lines[k]
            )
            for ch in reversed(seg):
                if ch == "}":
                    depth += 1
                elif ch == "{":
                    depth -= 1
                    if depth == 0:
                        open_idx = k
                        break
            if open_idx is not None:
                break
        if open_idx is None:
            return cur_hdr + 1
        if_hdr = _find_rust_if_header_idx(no_str_lines, open_idx, min_idx)
        prev_hdr = if_hdr if if_hdr is not None else open_idx
        if _RUST_ELSE_IF_RE.match(no_str_lines[prev_hdr].lstrip()):
            cur_hdr = prev_hdr
            continue
        return prev_hdr + 1
    return cur_hdr + 1


def _rust_closing_brace_is_arm_rhs_block(
    no_str_lines: list[str],
    close_idx: int,
    min_idx: int,
) -> bool:
    """True when the trailing `}` on `close_idx` closes a `=> { ... }` arm RHS."""
    line = no_str_lines[close_idx]
    close_col = line.rfind("}")
    if close_col < 0:
        return False
    depth = 0
    open_idx: int | None = None
    open_col = -1
    for k in range(close_idx, min_idx - 1, -1):
        seg = no_str_lines[k][: close_col + 1] if k == close_idx else no_str_lines[k]
        for col in range(len(seg) - 1, -1, -1):
            ch = seg[col]
            if ch == "}":
                depth += 1
            elif ch == "{":
                depth -= 1
                if depth == 0:
                    open_idx = k
                    open_col = col
                    break
        if open_idx is not None:
            break
    if open_idx is None:
        return False
    prefix = no_str_lines[open_idx][:open_col].strip()
    if not prefix:
        for prev in range(open_idx - 1, max(min_idx - 1, open_idx - 4), -1):
            ps = no_str_lines[prev].strip()
            if ps:
                prefix = ps
                break
    return "=>" in prefix


def _rust_enclosing_arm_or_block(
    no_str_lines: list[str],
    target_line: int,
    fn_spans: list[tuple[str, bool, int, int]] | None = None,
) -> tuple[int, int]:
    """Return `(start_line, end_line)` for the Rust match arm or `if` block."""
    n = len(no_str_lines)
    idx0 = max(0, min(n - 1, target_line - 1))
    fn_start, fn_end = _enclosing_fn_bounds(fn_spans or [], target_line, n)
    min_idx = fn_start - 1
    max_idx = min(n, fn_end)

    # Detect brace-delimited `if`/`else if` statements explicitly (never trigger
    # on Rust struct-pattern match arms like `NullOp::SizeOf { .. } =>`).
    line0 = no_str_lines[idx0]
    stripped0 = line0.lstrip()
    if_header_idx = _find_rust_if_header_idx(no_str_lines, idx0, min_idx)
    if if_header_idx is not None:
        # Locate the unmatched `{` opening the `if` body, skipping balanced
        # `{ .. }` struct patterns inside `if let Foo { .. } = x` conditions.
        body_open: tuple[int, int] | None = None
        single_line_end: int | None = None
        k = if_header_idx
        start_col_override: int | None = None
        scan_limit = min(max_idx, if_header_idx + 20)
        paren_d = 0
        bracket_d = 0
        inner_brace_d = 0
        while k < scan_limit:
            cur = no_str_lines[k]
            if start_col_override is not None:
                start_col = start_col_override
                start_col_override = None
            else:
                start_col = 0
                if k == if_header_idx:
                    if_col = _rust_find_if_expr_col(cur)
                    if if_col is not None:
                        start_col = if_col
            c_depth = 0
            last_open_col = -1
            last_close_col = -1
            hit_arrow = False
            j_col = start_col
            while j_col < len(cur):
                if (
                    c_depth == 0
                    and inner_brace_d == 0
                    and paren_d == 0
                    and bracket_d == 0
                    and cur[j_col : j_col + 2] == "=>"
                ):
                    hit_arrow = True
                    break
                ch = cur[j_col]
                if ch == "(" and c_depth == 0:
                    paren_d += 1
                elif ch == ")" and c_depth == 0:
                    paren_d = max(0, paren_d - 1)
                elif ch == "[" and c_depth == 0:
                    bracket_d += 1
                elif ch == "]" and c_depth == 0:
                    bracket_d = max(0, bracket_d - 1)
                elif ch == "{":
                    if paren_d > 0 or bracket_d > 0 or inner_brace_d > 0:
                        inner_brace_d += 1
                    else:
                        if c_depth == 0:
                            last_open_col = j_col
                        c_depth += 1
                elif ch == "}":
                    if inner_brace_d > 0:
                        inner_brace_d -= 1
                    elif c_depth > 0:
                        c_depth -= 1
                        if c_depth == 0:
                            last_close_col = j_col
                j_col += 1
            if hit_arrow:
                break
            if c_depth > 0 and last_open_col >= 0:
                end_i, end_c = _rust_brace_block_end_pos(
                    no_str_lines, k, last_open_col, max_idx
                )
                after_close = no_str_lines[end_i][end_c + 1 :].strip()
                if _RUST_COND_CONT_AFTER_BRACE_RE.match(after_close):
                    k = end_i
                    start_col_override = end_c + 1
                    continue
                body_open = (k, last_open_col)
                break
            if last_close_col >= 0:
                tail_after = cur[last_close_col + 1 :].strip()
                if not tail_after or tail_after.startswith(
                    (";", "else", ")", ",", "?")
                ):
                    single_line_end = k + 1
                    break
            k += 1
        if body_open is not None:
            end_line = _rust_brace_block_end(
                no_str_lines, body_open[0], body_open[1], max_idx
            )
            return if_header_idx + 1, max(target_line, end_line)
        if single_line_end is not None:
            return if_header_idx + 1, max(target_line, single_line_end)

    # Match arm (or standalone statement): scan backward across balanced
    # multiline patterns (including struct patterns `Use { ... } | ... =>`).
    start_idx = idx0
    paren_bal = 0
    bracket_bal = 0
    brace_bal = 0
    prev_started_with_pipe = stripped0.startswith("|")
    head0 = line0.split("=>", 1)[0]
    for ch in reversed(head0):
        if ch == ")":
            paren_bal += 1
        elif ch == "(":
            paren_bal = max(0, paren_bal - 1)
        elif ch == "]":
            bracket_bal += 1
        elif ch == "[":
            bracket_bal = max(0, bracket_bal - 1)
        elif ch == "}":
            brace_bal += 1
        elif ch == "{":
            brace_bal = max(0, brace_bal - 1)

    for k in range(idx0 - 1, max(min_idx - 1, idx0 - 40), -1):
        raw_k = no_str_lines[k]
        s = raw_k.strip()
        if not s:
            continue
        if _ANY_RUST_FN_RE.match(raw_k):
            start_idx = k + 1
            break
        balanced = paren_bal == 0 and bracket_bal == 0 and brace_bal == 0
        if balanced and s.endswith((",", ";", "{")):
            start_idx = k + 1
            break
        if balanced and s.endswith("}") and (
            not prev_started_with_pipe
            or _rust_closing_brace_is_arm_rhs_block(no_str_lines, k, min_idx)
        ):
            start_idx = k + 1
            break
        if balanced and "=>" in s:
            start_idx = k + 1
            break
        for ch in reversed(raw_k):
            if ch == ")":
                paren_bal += 1
            elif ch == "(":
                paren_bal = max(0, paren_bal - 1)
            elif ch == "]":
                bracket_bal += 1
            elif ch == "[":
                bracket_bal = max(0, bracket_bal - 1)
            elif ch == "}":
                brace_bal += 1
            elif ch == "{":
                brace_bal = max(0, brace_bal - 1)
        prev_started_with_pipe = s.startswith("|")
        start_idx = k

    # Scan forward from `start_idx` until `=>` is seen and the RHS completes,
    # or until a top-level statement `;` / closing `}` is reached for non-arm
    # statements (e.g., `let is_sz = path == "core::mem::size_of";`).
    saw_arrow = False
    is_block_arm: bool | None = None
    brace_depth = 0
    paren_depth = 0
    bracket_depth = 0
    end_idx = idx0
    saw_rhs_brace = False
    block_arm_re = re.compile(r"^(?:'[A-Za-z_]\w*\s*:\s*)?(?:(?:unsafe|async|const|move|try)\s+)*(?:\{|(?:if|match|loop|while)\b|for\s+(?!<))")

    def _arm_block_done(seg: str, idx: int) -> bool:
        s_r = seg.rstrip()
        if brace_depth > 0 or paren_depth > 0 or bracket_depth > 0:
            return False
        if s_r.endswith(","):
            return True
        nxt = next((no_str_lines[j].lstrip() for j in range(idx + 1, min(max_idx, idx + 8)) if no_str_lines[j].lstrip()), "")
        return saw_rhs_brace and s_r.endswith("}") and not re.match(r"^(?:else\b|[.?{=]|&&|\|\||!=|==|<=|>=|<|>|\+|-|\*|/|as\b)", nxt)

    for k in range(start_idx, min(max_idx, start_idx + 120)):
        line = no_str_lines[k]
        if not saw_arrow:
            pos = line.find("=>")
            if pos >= 0:
                saw_arrow = True
                brace_depth = 0
                paren_depth = 0
                bracket_depth = 0
                rhs_part = line[pos + 2 :]
                rhs_s = rhs_part.lstrip()
                if rhs_s:
                    is_block_arm = bool(block_arm_re.match(rhs_s))
                saw_rhs_brace = "{" in rhs_part
                brace_depth += rhs_part.count("{") - rhs_part.count("}")
                paren_depth += rhs_part.count("(") - rhs_part.count(")")
                bracket_depth += rhs_part.count("[") - rhs_part.count("]")
                end_idx = k
                if is_block_arm and _arm_block_done(rhs_part, k):
                    break
                if (
                    is_block_arm is False
                    and brace_depth <= 0
                    and paren_depth <= 0
                    and bracket_depth <= 0
                    and rhs_part.rstrip().endswith(",")
                ):
                    break
                continue
            saw_stmt_semi = False
            hit_outer_close = False
            for ch in line:
                if ch == "{":
                    brace_depth += 1
                elif ch == "}":
                    brace_depth -= 1
                    if brace_depth < 0:
                        hit_outer_close = True
                        break
                elif ch == "(":
                    paren_depth += 1
                elif ch == ")":
                    paren_depth = max(0, paren_depth - 1)
                elif ch == "[":
                    bracket_depth += 1
                elif ch == "]":
                    bracket_depth = max(0, bracket_depth - 1)
                elif (
                    ch == ";"
                    and brace_depth == 0
                    and paren_depth == 0
                    and bracket_depth == 0
                ):
                    saw_stmt_semi = True
                    break
            if hit_outer_close:
                break
            end_idx = k
            if saw_stmt_semi:
                break
            continue

        line_s = line.lstrip()
        if (
            is_block_arm is False
            and brace_depth == 0
            and paren_depth == 0
            and bracket_depth == 0
            and "=>" in line
        ):
            break
        if is_block_arm is None and line_s:
            is_block_arm = bool(block_arm_re.match(line_s))
        if "{" in line:
            saw_rhs_brace = True
        brace_depth += line.count("{") - line.count("}")
        paren_depth += line.count("(") - line.count(")")
        bracket_depth += line.count("[") - line.count("]")
        if brace_depth < 0:
            break
        end_idx = k
        if is_block_arm and _arm_block_done(line, k):
            break
        if (
            is_block_arm is False
            and brace_depth <= 0
            and paren_depth <= 0
            and bracket_depth <= 0
            and line.rstrip().endswith(",")
        ):
            break
    return start_idx + 1, max(target_line, end_idx + 1)


def _rust_mask_code_and_comment_spans(
    src: str,
) -> tuple[str, list[tuple[int, int]]]:
    """Mask Rust comments/strings with spaces (same length) and return comment spans."""
    out: list[str] = []
    comment_spans: list[tuple[int, int]] = []
    pos, n = 0, len(src)

    def _blank(s: str) -> str:
        return "".join("\n" if ch == "\n" else " " for ch in s)

    while pos < n:
        m = MIR_RUST_TOK_RE.search(src, pos)
        if not m:
            out.append(src[pos:])
            break
        out.append(src[pos : m.start()])
        tok = m.group(0)
        if tok == "/*":
            depth, cur = 1, m.end()
            while depth > 0:
                bm = RUST_BLOCK_RE.search(src, cur)
                if not bm:
                    cur = n
                    break
                depth += 1 if bm.group(0) == "/*" else -1
                cur = bm.end()
            comment_spans.append((m.start(), cur))
            out.append(_blank(src[m.start() : cur]))
            pos = cur
        elif m.lastindex and m.group(1) is not None:
            end_tok = '"' + m.group(1)
            j = src.find(end_tok, m.end())
            cur = n if j == -1 else j + len(end_tok)
            out.append(_blank(src[m.start() : cur]))
            pos = cur
        else:
            if tok.startswith("//"):
                comment_spans.append((m.start(), m.end()))
            out.append(_blank(tok))
            pos = m.end()
    return "".join(out), comment_spans


def _rust_lines_have_real_comment(
    raw_lines: list[str],
    start_line: int,
    end_line: int,
    marker: str,
) -> bool:
    """True iff `marker` appears inside a real Rust comment in `start_line..end_line`."""
    if start_line > end_line:
        return False
    chunk = "\n".join(raw_lines[start_line - 1 : end_line])
    if marker not in chunk:
        return False
    _, comment_spans = _rust_mask_code_and_comment_spans(chunk)
    search_from = 0
    while True:
        pos = chunk.find(marker, search_from)
        if pos < 0:
            return False
        if any(cs <= pos and pos + len(marker) <= ce for cs, ce in comment_spans):
            return True
        search_from = pos + 1


def _rust_mask_post_ctor_same_line(
    raw_line: str,
    code_line: str,
) -> tuple[str, str]:
    """Mask closed `{ ... }` sibling blocks after `CoreCallOp::MemSizeOf` on one line."""
    m = _MEM_SIZE_OF_CTOR_RE.search(code_line)
    if not m:
        return raw_line, code_line
    pos = m.end()
    while pos < len(code_line) and code_line[pos] in " \t":
        pos += 1
    if pos < len(code_line) and code_line[pos] == "{":
        depth = 0
        while pos < len(code_line):
            if code_line[pos] == "{":
                depth += 1
            elif code_line[pos] == "}":
                depth -= 1
                if depth == 0:
                    pos += 1
                    break
            pos += 1
    open_stack: list[int] = []
    closed_spans: list[tuple[int, int]] = []
    for i in range(pos, len(code_line)):
        ch = code_line[i]
        if ch == "{":
            open_stack.append(i)
        elif ch == "}" and open_stack:
            closed_spans.append((open_stack.pop(), i))
    if not closed_spans:
        return raw_line, code_line
    raw_chars = list(raw_line)
    code_chars = list(code_line)
    for o_pos, c_pos in closed_spans:
        for i in range(o_pos, c_pos + 1):
            raw_chars[i] = " "
            code_chars[i] = " "
    return "".join(raw_chars), "".join(code_chars)


def _rust_top_level_arrow_col(line: str, limit: int | None = None) -> int:
    bd = pd = kd = 0
    for i, ch in enumerate(line[:limit]):
        if ch == "{": bd += 1
        elif ch == "}": bd = max(0, bd - 1)
        elif ch == "(": pd += 1
        elif ch == ")": pd = max(0, pd - 1)
        elif ch == "[": kd += 1
        elif ch == "]": kd = max(0, kd - 1)
        elif bd == pd == kd == 0 and ch == "=" and i + 1 < len(line) and line[i + 1] == ">":
            return i
    return -1


def _rust_trailing_inline_else_if_cut(hdr_line: str) -> tuple[int, int, int] | None:
    """Return `(mask_start, mask_end, bpos)` before a trailing `} else if ...`."""
    inline_elses = _find_rust_inline_else_branches(hdr_line)
    cut, bpos = (inline_elses[-1][0] + 1, inline_elses[-1][1]) if inline_elses and hdr_line[inline_elses[-1][1] :].count("{") > hdr_line[inline_elses[-1][1] :].count("}") else (None, -1)
    if cut is None and (m_elifs := list(re.finditer(r"\}\s*else\s+if\b", hdr_line))):
        tail = hdr_line[m_elifs[-1].end() :]
        if ";" not in tail and not re.search(r"\}\s*else\b", tail) and tail.count("{") == tail.count("}") and not tail.rstrip().endswith("}"):
            cut = m_elifs[-1].start() + 1
    arrow = _rust_top_level_arrow_col(hdr_line, cut) if cut is not None else -1
    return ((arrow + 2 if 0 <= arrow < cut else 0), cut, bpos) if cut is not None else None


def _extract_rust_dominating_prefix(
    raw_lines: list[str],
    no_str_lines: list[str],
    p_start: int,
    p_end: int,
    allow_comment: str,
    *,
    check_lookback: bool = True,
) -> tuple[str, bool, list[tuple[int, int]]]:
    """Extract dominating prefix text/waiver after stripping closed sibling `{ ... }` blocks.

    Returns `(dom_code_text, has_dominating_allow, closed_line_spans)`:
    - `dom_code_text`: prefix code with comments, strings, and all closed
      `{ ... }` blocks completely contained in `p_start..p_end` masked out.
    - `has_dominating_allow`: True iff `allow_comment` appears in a dominating
      comment (on/above `p_start` or in the unmasked prefix not belonging to a
      closed sibling block).
    - `closed_line_spans`: 1-based `(open_line, close_line)` ranges of maximal
      closed `{ ... }` blocks inside `p_start..p_end`.
    """
    first_raw = raw_lines[p_start - 1]
    first_code = _rust_mask_code_and_comment_spans(first_raw)[0] if check_lookback else ""
    if check_lookback and (cb := first_raw.find("*/")) >= 0 and (first_raw.find("/*") < 0 or cb < first_raw.find("/*")):
        first_code = " " * (cb + 2) + first_code[cb + 2 :]
    hdr_cut = _rust_trailing_inline_else_if_cut(first_code) if check_lookback else None
    header_allow = False
    if check_lookback and (hdr_cut is None or first_code[hdr_cut[0] : hdr_cut[1]].strip() == "}"):
        p_min_line = _comment_only_min_line(
            raw_lines,
            p_start,
            lookback=3,
            floor_line=1,
            code_lines=no_str_lines,
            allow_rust_attrs=True,
        )
        if p_min_line < p_start:
            header_allow = _rust_lines_have_real_comment(
                raw_lines,
                p_min_line,
                p_start - 1,
                allow_comment,
            )
    if hdr_cut is not None:
        first_raw = first_raw[: hdr_cut[0]] + " " * (hdr_cut[1] - hdr_cut[0]) + first_raw[hdr_cut[1] :]
    chunk_raw = "\n".join([first_raw, *raw_lines[p_start:p_end]])
    masked_code, comment_spans = _rust_mask_code_and_comment_spans(chunk_raw)

    open_stack: list[int] = []
    closed_spans: list[tuple[int, int]] = []
    for pos, ch in enumerate(masked_code):
        if ch == "{":
            open_stack.append(pos)
        elif ch == "}":
            if open_stack:
                o_pos = open_stack.pop()
                closed_spans.append((o_pos, pos))

    # Keep only outermost (maximal) closed `{ ... }` blocks within the prefix;
    # any `{` still on `open_stack` is an enclosing block (`fn`, outer arm/if).
    closed_spans.sort(key=lambda sp: (sp[0], -sp[1]))
    maximal_spans: list[tuple[int, int]] = []
    last_end = -1
    for o_pos, c_pos in closed_spans:
        if o_pos > last_end:
            maximal_spans.append((o_pos, c_pos))
            last_end = c_pos

    code_chars = list(masked_code)
    raw_chars = list(chunk_raw)
    closed_line_spans: list[tuple[int, int]] = []
    for o_pos, c_pos in maximal_spans:
        o_ln = p_start + chunk_raw.count("\n", 0, o_pos)
        c_ln = p_start + chunk_raw.count("\n", 0, c_pos)
        closed_line_spans.append((o_ln, c_ln))
        for i in range(o_pos, c_pos + 1):
            if code_chars[i] != "\n":
                code_chars[i] = " "
                raw_chars[i] = " "

    dom_code_text = "".join(code_chars)
    if header_allow:
        return dom_code_text, True, closed_line_spans

    dom_raw_lines = "".join(raw_chars).split("\n")
    line_starts: list[int] = [0]
    for off_i, seg in enumerate(dom_raw_lines[:-1]):
        line_starts.append(line_starts[off_i] + len(seg) + 1)
    closed_start_lines = {o_ln for o_ln, _ in closed_line_spans}
    has_allow = False
    for off, raw_ln in enumerate(dom_raw_lines):
        ln = p_start + off
        if allow_comment not in raw_ln:
            continue
        in_real_comment = False
        search_from = 0
        while True:
            pos_c = raw_ln.find(allow_comment, search_from)
            if pos_c < 0:
                break
            abs_pos = line_starts[off] + pos_c
            if any(
                cs <= abs_pos and abs_pos + len(allow_comment) <= ce
                for cs, ce in comment_spans
            ):
                in_real_comment = True
                break
            search_from = pos_c + 1
        if not in_real_comment:
            continue
        # Reject comments on a closed sibling block's own header/close line.
        if any(o_ln <= ln <= c_ln for o_ln, c_ln in closed_line_spans):
            continue
        # Reject standalone comment blocks directly attached to an immediately
        # following closed sibling `{ ... }` block (e.g., waiver on a sibling).
        is_comment_only = raw_ln.lstrip().startswith(("//", "/*"))
        if is_comment_only:
            attached_to_sibling = False
            for nxt_off in range(off + 1, len(dom_raw_lines)):
                nxt_ln = p_start + nxt_off
                nxt_s = raw_lines[nxt_ln - 1].strip()
                if (
                    not nxt_s
                    or nxt_s.startswith(("//", "/*", "*", "*/", "#["))
                ):
                    continue
                if nxt_ln in closed_start_lines:
                    attached_to_sibling = True
                break
            if attached_to_sibling:
                continue
        has_allow = True
        break

    return dom_code_text, has_allow, closed_line_spans


def _rust_is_match_arm_pattern_line(
    no_str_lines: list[str],
    idx0: int,
    max_idx: int,
) -> bool:
    """True when `idx0` lies on a multi-line match arm pattern before `=>`."""
    brace_d = 0
    for k in range(idx0, min(max_idx, idx0 + 25)):
        line = no_str_lines[k]
        if k > idx0 and _ANY_RUST_FN_RE.match(line):
            return False
        for i, ch in enumerate(line):
            if ch == "{":
                brace_d += 1
            elif ch == "}":
                brace_d -= 1
                if brace_d < 0:
                    return False
            elif brace_d == 0 and ch == ";":
                return False
            elif brace_d == 0 and ch == "=" and i + 1 < len(line) and line[i + 1] == ">":
                return True
    return False


def _find_rust_inline_else_branches(line: str) -> list[tuple[int, int]]:
    """Return `(rbrace_pos, body_open_brace_pos)` for inline `} else [if ...] {`."""
    out: list[tuple[int, int]] = []
    n = len(line)
    for m in re.finditer(r"\}\s*else\b", line):
        pos = m.end()
        while pos < n and line[pos] in " \t":
            pos += 1
        if pos >= n:
            continue
        if line[pos] == "{":
            out.append((m.start(), pos))
            continue
        if not re.match(r"if\b", line[pos:]):
            continue
        j = pos + 2
        paren_d = 0
        bracket_d = 0
        while j < n:
            ch = line[j]
            if paren_d == 0 and bracket_d == 0:
                if ch == ";":
                    break
                if ch == "{":
                    # Skip balanced struct-pattern `{ .. }` inside `else if`
                    # conditions when followed by a condition continuation.
                    depth = 0
                    close_j = -1
                    for k in range(j, n):
                        if line[k] == "{":
                            depth += 1
                        elif line[k] == "}":
                            depth -= 1
                            if depth == 0:
                                close_j = k
                                break
                    if close_j >= 0 and _RUST_COND_CONT_AFTER_BRACE_RE.match(
                        line[close_j + 1 :].strip()
                    ):
                        j = close_j + 1
                        continue
                    out.append((m.start(), j))
                    break
            if ch == "(":
                paren_d += 1
            elif ch == ")":
                paren_d = max(0, paren_d - 1)
            elif ch == "[":
                bracket_d += 1
            elif ch == "]":
                bracket_d = max(0, bracket_d - 1)
            j += 1
    return out


def _rust_block_open_line(
    no_str_lines: list[str],
    b_start: int,
    b_end: int,
) -> int | None:
    """Return 1-based line of `{` matching the closing `}` of `b_start..b_end`."""
    tail_line = no_str_lines[b_end - 1]
    m_el = re.search(r"\}\s*else\b", tail_line)
    if m_el:
        tail_line = tail_line[: m_el.start() + 1]
    close_col = tail_line.rfind("}")
    if close_col < 0:
        return None
    depth = 0
    for k in range(b_end - 1, b_start - 2, -1):
        seg = (
            tail_line[: close_col + 1] if k == b_end - 1 else no_str_lines[k]
        )
        for ch in reversed(seg):
            if ch == "}":
                depth += 1
            elif ch == "{":
                depth -= 1
                if depth == 0:
                    return k + 1
    return None


def _rust_enclosing_ctor_arm_and_prefixes(
    no_str_lines: list[str],
    lineno: int,
    fn_spans: list[tuple[str, bool, int, int]],
    *,
    pre_anchor_no_str: str | None = None,
    is_direct: bool = False,
) -> tuple[int, int, list[tuple[int, int]]]:
    """Return `(inner_start, inner_end, dominating_prefixes)` around a size_of site.

    Locates the innermost enclosing match arm or `if` block as the block
    identity, and collects only the dominating prefix of each outer enclosing
    arm/`if` strictly preceding any nested `match`/`if` container header so
    sibling arms inside a nested `match` can never leak guards.
    """
    fs, fe = _enclosing_fn_bounds(fn_spans, lineno, len(no_str_lines))
    # Locate the opening `{` line of the enclosing function signature (which
    # may sit several lines after `fn ...(` on multi-line signatures) so
    # stepping out of the function body breaks instead of shrinking
    # `cur_boundary`.
    fn_open_idx = fs - 1
    sig_p_depth = 0
    sig_b_depth = 0
    for sig_i in range(fs - 1, min(len(no_str_lines), fe)):
        found_fn_brace = False
        for ch in no_str_lines[sig_i]:
            if ch == "(":
                sig_p_depth += 1
            elif ch == ")":
                sig_p_depth = max(0, sig_p_depth - 1)
            elif ch == "[":
                sig_b_depth += 1
            elif ch == "]":
                sig_b_depth = max(0, sig_b_depth - 1)
            elif ch == "{" and sig_p_depth == 0 and sig_b_depth == 0:
                fn_open_idx = sig_i
                found_fn_brace = True
                break
        if found_fn_brace:
            break
    inner_span: tuple[int, int] | None = None
    cur_boundary = lineno
    prefixes: list[tuple[int, int]] = []

    def _record_enclosing(cand: tuple[int, int]) -> None:
        nonlocal inner_span, cur_boundary
        if not (cand[0] <= lineno <= cand[1]):
            return
        if inner_span is None:
            inner_span = cand
            cur_boundary = cand[0]
        elif cand[0] < cur_boundary:
            prefixes.append((cand[0], cur_boundary - 1))
            cur_boundary = cand[0]

    cur_line = no_str_lines[lineno - 1]
    brace_depth = 0
    if pre_anchor_no_str is not None:
        pre_ctor = pre_anchor_no_str
    else:
        m_ctor_pos = _MEM_SIZE_OF_CTOR_RE.search(cur_line)
        pre_ctor = cur_line[: m_ctor_pos.start()] if m_ctor_pos else cur_line
    m_inline_else = _find_rust_inline_else_branches(pre_ctor)
    if "=>" in cur_line:
        _record_enclosing(
            _rust_enclosing_arm_or_block(no_str_lines, lineno, fn_spans)
        )
    elif _RUST_BARE_ELSE_RE.match(cur_line.lstrip()):
        m_else = re.search(r"\belse\b", cur_line)
        bpos = cur_line.find("{", m_else.end()) if m_else else -1
        if bpos >= 0:
            else_end = _rust_brace_block_end(
                no_str_lines, lineno - 1, bpos, min(len(no_str_lines), fe)
            )
            _record_enclosing((lineno, max(lineno, else_end)))
            cur_boundary = min(
                cur_boundary,
                _rust_if_chain_start_line(no_str_lines, lineno - 1, fs - 1),
            )
            if m_else:
                brace_depth += cur_line[: m_else.start()].count("}")
    elif m_inline_else:
        # Single-line `if cond { <guards> } else [if c2] { MemSizeOf ... }`:
        # match the same nth inline `else` branch on `cur_line`.
        cur_inline_elses = _find_rust_inline_else_branches(cur_line)
        el_idx = min(len(m_inline_else), len(cur_inline_elses)) - 1
        if el_idx >= 0:
            rbrace_pos, bpos = cur_inline_elses[el_idx]
            else_end = _rust_brace_block_end(
                no_str_lines, lineno - 1, bpos, min(len(no_str_lines), fe)
            )
            _record_enclosing((lineno, max(lineno, else_end)))
            cur_boundary = min(
                cur_boundary,
                _rust_if_chain_start_line(no_str_lines, lineno - 1, fs - 1),
            )
            prefix_before_else = cur_line[: rbrace_pos + 1]
            # Net unmatched closing braces before `else` on this line (0 for a
            # complete single-line `if cond { ... } else {`).
            for ch in reversed(prefix_before_else):
                if ch == "}":
                    brace_depth += 1
                elif ch == "{":
                    brace_depth = max(0, brace_depth - 1)
    else:
        if_hdr0 = _find_rust_if_header_idx(no_str_lines, lineno - 1, fs - 1)
        if if_hdr0 is not None:
            _record_enclosing(
                _rust_enclosing_arm_or_block(
                    no_str_lines, if_hdr0 + 1, fn_spans
                )
            )
            if _RUST_ELSE_IF_RE.match(no_str_lines[if_hdr0].lstrip()):
                cur_boundary = min(
                    cur_boundary,
                    _rust_if_chain_start_line(no_str_lines, if_hdr0, fs - 1),
                )
                m_else = re.search(r"\belse\b", no_str_lines[if_hdr0])
                if m_else:
                    brace_depth += no_str_lines[if_hdr0][
                        : m_else.start()
                    ].count("}")
        elif is_direct and _rust_is_match_arm_pattern_line(
            no_str_lines, lineno - 1, min(len(no_str_lines), fe)
        ):
            _record_enclosing(
                _rust_enclosing_arm_or_block(no_str_lines, lineno, fn_spans)
            )
    up_start_idx = (
        inner_span[0] - 2
        if inner_span is not None and inner_span[0] < lineno
        else lineno - 2
    )
    for idx in range(up_start_idx, fs - 2, -1):
        line = no_str_lines[idx]
        stepped_out = False
        for ch in reversed(line):
            if ch == "}":
                brace_depth += 1
            elif ch == "{":
                brace_depth -= 1
                if brace_depth < 0:
                    stepped_out = True
                    brace_depth = 0
        if idx <= fn_open_idx or _ANY_RUST_FN_RE.match(line):
            break
        if not stepped_out:
            if brace_depth == 0 and "=>" in line:
                _record_enclosing(
                    _rust_enclosing_arm_or_block(
                        no_str_lines, idx + 1, fn_spans
                    )
                )
            continue
        hdr_idx = idx
        if line.strip() == "{" and idx > fs - 1:
            for prev in range(idx - 1, max(fs - 2, idx - 4), -1):
                if no_str_lines[prev].strip():
                    hdr_idx = prev
                    break
        hdr_line = no_str_lines[hdr_idx]
        if _rust_top_level_arrow_col(hdr_line) >= 0:
            _record_enclosing(
                _rust_enclosing_arm_or_block(
                    no_str_lines, hdr_idx + 1, fn_spans
                )
            )
        elif _RUST_BARE_ELSE_RE.match(hdr_line.lstrip()):
            m_else = re.search(r"\belse\b", line) if idx == hdr_idx else None
            bpos = line.find("{", m_else.end() if m_else else 0)
            if bpos >= 0:
                else_end = _rust_brace_block_end(
                    no_str_lines, idx, bpos, min(len(no_str_lines), fe)
                )
                _record_enclosing((hdr_idx + 1, max(lineno, else_end)))
                cur_boundary = min(
                    cur_boundary,
                    _rust_if_chain_start_line(no_str_lines, hdr_idx, fs - 1),
                )
        elif _RUST_TRAILING_ELSE_RE.search(hdr_line):
            # Single-line `if cond { <guards> } else {` header: isolate the
            # `else` body starting on the next line so `<guards>` on `hdr_idx`
            # never leak into the `else` branch.
            m_trail = _RUST_TRAILING_ELSE_RE.search(hdr_line)
            bpos = hdr_line.rfind("{") if m_trail else -1
            if bpos >= 0:
                else_end = _rust_brace_block_end(
                    no_str_lines, hdr_idx, bpos, min(len(no_str_lines), fe)
                )
                else_start = min(lineno, hdr_idx + 2)
                _record_enclosing((else_start, max(lineno, else_end)))
                cur_boundary = min(
                    cur_boundary,
                    _rust_if_chain_start_line(no_str_lines, hdr_idx, fs - 1),
                )
        elif (elif_cut := _rust_trailing_inline_else_if_cut(hdr_line)) is not None:
            bpos = elif_cut[2] if elif_cut[2] >= 0 and idx == hdr_idx else line.find("{")
            if bpos >= 0:
                _record_enclosing((hdr_idx + 1, max(lineno, _rust_brace_block_end(no_str_lines, idx, bpos, min(len(no_str_lines), fe)))))
                cur_boundary = min(cur_boundary, _rust_if_chain_start_line(no_str_lines, hdr_idx, fs - 1))
        else:
            if_hdr = _find_rust_if_header_idx(no_str_lines, hdr_idx, fs - 1)
            if if_hdr is not None:
                if _rust_trailing_inline_else_if_cut(no_str_lines[if_hdr]) is not None and (bpos := line.rfind("{")) >= 0:
                    _record_enclosing((if_hdr + 1, max(lineno, _rust_brace_block_end(no_str_lines, idx, bpos, min(len(no_str_lines), fe)))))
                    cur_boundary = min(cur_boundary, _rust_if_chain_start_line(no_str_lines, if_hdr, fs - 1))
                else:
                    _record_enclosing(
                        _rust_enclosing_arm_or_block(
                            no_str_lines, if_hdr + 1, fn_spans
                        )
                    )
                    if _RUST_ELSE_IF_RE.match(no_str_lines[if_hdr].lstrip()):
                        cur_boundary = min(
                            cur_boundary,
                            _rust_if_chain_start_line(
                                no_str_lines, if_hdr, fs - 1
                            ),
                        )
            elif inner_span is not None:
                cur_boundary = min(cur_boundary, hdr_idx + 1)
    if inner_span is not None:
        if fs < cur_boundary:
            prefixes.append((fs, cur_boundary - 1))
        return inner_span[0], inner_span[1], prefixes
    return fs, fe, []


_SIZE_OF_DELETION_RE = re.compile(r"\b(?:is_sized|is_supported_v2_local)\b")
_COPY_FOR_DEREF_DELETION_RE = re.compile(
    r"\b(?:CopyForDeref|Reborrow|UseRetag|reborrow)\b"
)


def check_capture_entrypoint_guards(
    repo_dir: Path,
    base_ref: str,
    head_ref: str,
    added_by_file: dict[str, list[tuple[int, str]]],
    *,
    working_tree: bool,
    removed_by_file: dict[str, list[tuple[int, str, bool]]] | None = None,
    changed_paths: set[str] | None = None,
) -> list[Finding]:
    """Check `trusted/rustc-capture/src` entrypoints, `size_of` guards, and `CopyForDeref`."""
    findings: list[Finding] = []
    removed_map = removed_by_file or {}
    candidate_files = sorted(
        set(added_by_file.keys())
        | set(removed_map.keys())
        | set(changed_paths or ())
    )
    for rel_path in candidate_files:
        added_lines = added_by_file.get(rel_path, [])
        removed_lines = removed_map.get(rel_path, [])
        norm = _normalize_repo_path(rel_path)
        if (
            not norm.startswith("trusted/rustc-capture/src/")
            or not norm.endswith(".rs")
            or _is_rust_test_file(norm)
            or (
                not added_lines
                and not removed_lines
                and norm not in (changed_paths or ())
            )
        ):
            continue
        full_text = _target_file_text(
            repo_dir, head_ref, rel_path, working_tree=working_tree
        )
        if full_text is None:
            continue
        raw_lines = full_text.split("\n")
        clean_lines = _strip_rust_comments_preserving_strings(full_text).split(
            "\n"
        )
        no_str_lines = _strip_comments_and_strings(
            full_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
        ).split("\n")
        cfg_test_lines = _rust_cfg_test_lines(no_str_lines)
        added_nums = {
            ln for ln, _ in added_lines if ln not in cfg_test_lines
        }
        # Trailing deletions (including pure-deletion hunks `new_count == 0`)
        # immediately following a `#[cfg(test)]` block anchor at its closing
        # `}` line `ln` (which is in `cfg_test_lines`), even though the deleted
        # production line sat at `ln + 1` (outside `cfg_test_lines`). Keep
        # trailing deletions whenever `ln + 1` is not in `cfg_test_lines`.
        non_test_removed = [
            (ln, txt, is_trailing)
            for ln, txt, is_trailing in removed_lines
            if (
                ln not in cfg_test_lines
                or (is_trailing and (ln + 1) not in cfg_test_lines)
            )
        ]
        if not added_nums and not non_test_removed:
            continue

        # Compute base guard status using only non-test spans so `#[cfg(test)]`
        # helpers/entrypoints can never collide with production names.
        base_text = _git_blob_text(repo_dir, base_ref, rel_path) or ""
        base_pub_guarded: dict[str, bool] = {}
        base_pub_allowed: set[str] = set()
        if base_text:
            base_raw_lines = base_text.split("\n")
            base_no_str = _strip_comments_and_strings(
                base_text, MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
            ).split("\n")
            base_cfg_test = _rust_cfg_test_lines(base_no_str)
            base_spans = [
                sp for sp in _rust_fn_spans(base_no_str)
                if sp[2] not in base_cfg_test
            ]
            _, base_pub_guarded = _compute_rust_guarded_fns(
                base_spans, base_no_str
            )
            prev_base_fe = 0
            for b_name, b_is_pub, b_fs, b_fe in base_spans:
                b_min_line = _comment_only_min_line(
                    base_raw_lines,
                    b_fs,
                    lookback=3,
                    floor_line=prev_base_fe + 1,
                    code_lines=base_no_str,
                    allow_rust_attrs=True,
                )
                prev_base_fe = max(prev_base_fe, b_fe)
                if b_is_pub and _raw_lines_have_comment(
                    base_raw_lines,
                    b_fs,
                    b_fe,
                    CAPTURE_ENTRYPOINT_ALLOW_COMMENT,
                    min_line=b_min_line,
                ):
                    base_pub_allowed.add(b_name)

        all_fn_spans = _rust_fn_spans(no_str_lines)
        fn_spans = [sp for sp in all_fn_spans if sp[2] not in cfg_test_lines]
        _, head_pub_guarded = _compute_rust_guarded_fns(fn_spans, no_str_lines)

        # (a) New or regressed `pub fn extract_*` / `lower_*` entrypoints
        # omitting guards (always check `lost_guard` / `lost_allow` across the
        # modified file so helper edits and pure-line deletions are caught).
        prev_fe = 0
        for fn_name, is_pub_entry, fs, fe in fn_spans:
            fn_min_line = _comment_only_min_line(
                raw_lines,
                fs,
                lookback=3,
                floor_line=prev_fe + 1,
                code_lines=no_str_lines,
                allow_rust_attrs=True,
            )
            prev_fe = max(prev_fe, fe)
            if not is_pub_entry:
                continue
            has_allow_now = _raw_lines_have_comment(
                raw_lines,
                fs,
                fe,
                CAPTURE_ENTRYPOINT_ALLOW_COMMENT,
                min_line=fn_min_line,
            )
            if has_allow_now:
                continue
            is_new_pub = fn_name not in base_pub_guarded
            lost_guard = base_pub_guarded.get(
                fn_name, False
            ) and not head_pub_guarded.get(fn_name, False)
            lost_allow = fn_name in base_pub_allowed and not has_allow_now
            if not lost_guard and not lost_allow:
                if not is_new_pub:
                    continue
                if not any(fs <= ln <= fe for ln in added_nums):
                    continue
            if not head_pub_guarded.get(fn_name, False):
                findings.append(
                    Finding(
                        check="capture_entrypoint_guards",
                        severity="error",
                        code="capture_entrypoint_missing_guards",
                        path=rel_path,
                        line=fs,
                        message=(
                            f"`pub fn {fn_name}` omits error/sysroot guards "
                            "(`has_errors` and `verify_sysroot_only_crates`, "
                            "or delegation to a guarded helper; or annotate "
                            f"with `{CAPTURE_ENTRYPOINT_ALLOW_COMMENT}`)"
                        ),
                    )
                )

        # (b) Added/modified (or guard-deleted) `size_of` lowering paths
        # omitting `is_sized` or `is_supported_v2_local`.
        is_lowering_module = norm.startswith(
            (
                "trusted/rustc-capture/src/extract/",
                "trusted/rustc-capture/src/capture/",
            )
        )
        seen_direct_blocks: set[tuple[int, int]] = set()
        seen_ctor_sites: set[tuple[int, int, int]] = set()
        reported_size_of_blocks: set[tuple[int, int]] = set()
        for idx, line in enumerate(clean_lines):
            lineno = idx + 1
            if lineno in cfg_test_lines:
                continue
            matched_direct = bool(_SIZE_OF_LOWERING_RE.search(line))
            matched_ctor = is_lowering_module and bool(
                _MEM_SIZE_OF_CTOR_RE.search(line)
            )
            if not matched_direct and not matched_ctor:
                continue
            if not matched_ctor and any(
                s <= lineno <= e for s, e in seen_direct_blocks
            ):
                continue
            if (
                matched_direct
                and not matched_ctor
                and re.match(r"^\s*let\b", no_str_lines[idx])
                and "{" not in no_str_lines[idx]
                and "=>" not in no_str_lines[idx]
            ):
                # Bare boolean binding like `let is_sz = path == "...";` is
                # checked at the `CoreCallOp::MemSizeOf` lowering block rather
                # than falsely failing on the `let` line itself.
                if is_lowering_module:
                    fs_l, fe_l = _enclosing_fn_bounds(
                        fn_spans, lineno, len(clean_lines)
                    )
                    if any(
                        _MEM_SIZE_OF_CTOR_RE.search(clean_lines[k])
                        for k in range(fs_l - 1, fe_l)
                    ):
                        continue
            if matched_ctor:
                m_c = _MEM_SIZE_OF_CTOR_RE.search(no_str_lines[idx])
                pre_anchor_no_str = (
                    no_str_lines[idx][: m_c.start()] if m_c else no_str_lines[idx]
                )
            else:
                m_d = _SIZE_OF_LOWERING_RE.search(line)
                pre_anchor_no_str = (
                    _strip_comments_and_strings(
                        line[: m_d.start()], MIR_RUST_TOK_RE, RUST_BLOCK_RE, "/*"
                    )
                    if m_d
                    else no_str_lines[idx]
                )
            b_start, b_end, dom_prefixes = (
                _rust_enclosing_ctor_arm_and_prefixes(
                    no_str_lines,
                    lineno,
                    fn_spans,
                    pre_anchor_no_str=pre_anchor_no_str,
                    is_direct=matched_direct,
                )
            )
            if matched_ctor:
                if (b_start, b_end, lineno) in seen_ctor_sites:
                    continue
            elif (b_start, b_end) in seen_direct_blocks:
                continue
            if any(
                s <= b_start and b_end <= e
                for s, e in reported_size_of_blocks
            ):
                continue
            b_min_line = _comment_only_min_line(
                raw_lines,
                b_start,
                lookback=3,
                floor_line=1,
                code_lines=no_str_lines,
                allow_rust_attrs=True,
            )
            extracted_prefixes = [
                (
                    p_start,
                    p_end,
                    *_extract_rust_dominating_prefix(
                        raw_lines,
                        no_str_lines,
                        p_start,
                        p_end,
                        SIZE_OF_GUARD_ALLOW_COMMENT,
                    ),
                )
                for p_start, p_end in dom_prefixes
            ]
            span_touched = bool(
                _span_touched_lines(
                    added_nums,
                    non_test_removed,
                    b_start,
                    b_end,
                    _SIZE_OF_DELETION_RE,
                    allow_comment=SIZE_OF_GUARD_ALLOW_COMMENT,
                    lookback=3,
                    min_line=b_min_line,
                )
            )
            if not span_touched and extracted_prefixes:
                for (
                    p_start,
                    p_end,
                    _p_code,
                    _p_allow,
                    closed_spans,
                ) in extracted_prefixes:
                    p_min_line = _comment_only_min_line(
                        raw_lines,
                        p_start,
                        lookback=3,
                        floor_line=1,
                        code_lines=no_str_lines,
                        allow_rust_attrs=True,
                    )
                    dom_added = {
                        ln
                        for ln in added_nums
                        if p_start <= ln <= p_end
                        and not any(
                            o_ln < ln < c_ln for o_ln, c_ln in closed_spans
                        )
                    }
                    dom_removed = [
                        (ln, txt, is_trailing)
                        for ln, txt, is_trailing in non_test_removed
                        if not any(
                            (o_ln < ln < c_ln)
                            or (ln == c_ln and not is_trailing and o_ln < c_ln)
                            for o_ln, c_ln in closed_spans
                        )
                    ]
                    if _span_touched_lines(
                        dom_added,
                        dom_removed,
                        p_start,
                        p_end,
                        _SIZE_OF_DELETION_RE,
                        allow_comment=SIZE_OF_GUARD_ALLOW_COMMENT,
                        lookback=3,
                        min_line=p_min_line,
                    ):
                        span_touched = True
                        break
            if not span_touched:
                continue
            if matched_ctor:
                seen_ctor_sites.add((b_start, b_end, lineno))
            if matched_direct:
                seen_direct_blocks.add((b_start, b_end))
            inner_pre_code: str | None = None
            inner_pre_allow = False
            if b_start < lineno:
                inner_pre_code, inner_pre_allow, _ = (
                    _extract_rust_dominating_prefix(
                        raw_lines,
                        no_str_lines,
                        b_start,
                        lineno - 1,
                        SIZE_OF_GUARD_ALLOW_COMMENT,
                    )
                )
            elif b_min_line < b_start:
                inner_pre_allow = _rust_lines_have_real_comment(
                    raw_lines,
                    b_min_line,
                    b_start - 1,
                    SIZE_OF_GUARD_ALLOW_COMMENT,
                )
            if inner_pre_allow:
                continue
            if any(p_allow for _, _, _, p_allow, _ in extracted_prefixes):
                continue

            cur_raw = raw_lines[lineno - 1]
            cur_code, _ = _rust_mask_code_and_comment_spans(cur_raw)
            close_blk = cur_raw.find("*/")
            open_blk = cur_raw.find("/*")
            if close_blk >= 0 and (open_blk < 0 or close_blk < open_blk):
                cur_code = " " * (close_blk + 2) + cur_code[close_blk + 2 :]
            if b_start == lineno:
                pre_inline_elses = _find_rust_inline_else_branches(
                    pre_anchor_no_str
                )
                if pre_inline_elses:
                    body_inline_elses = _find_rust_inline_else_branches(
                        cur_code
                    )
                    el_idx = (
                        min(len(pre_inline_elses), len(body_inline_elses)) - 1
                    )
                    if el_idx >= 0:
                        cut = body_inline_elses[el_idx][0] + 1
                        cur_raw = cur_raw[cut:]
                        cur_code = cur_code[cut:]
                if b_end == lineno:
                    # Single-line `if cond { MemSizeOf } else { <guards> }`:
                    # strip trailing `} else ...` after the target site.
                    after_start = 0
                    if matched_ctor:
                        m_c0 = _MEM_SIZE_OF_CTOR_RE.search(cur_code)
                        if m_c0:
                            after_start = m_c0.end()
                    else:
                        m_d0 = _SIZE_OF_LOWERING_RE.search(cur_raw)
                        if m_d0:
                            after_start = m_d0.end()
                    if after_start < len(cur_code):
                        m_post_el = re.search(
                            r"\}\s*else\b", cur_code[after_start:]
                        )
                        if m_post_el:
                            cut = after_start + m_post_el.start() + 1
                            cur_raw = cur_raw[:cut]
                            cur_code = cur_code[:cut]
            if matched_ctor:
                cur_raw, cur_code = _rust_mask_post_ctor_same_line(
                    cur_raw, cur_code
                )
            if _rust_lines_have_real_comment(
                [cur_raw], 1, 1, SIZE_OF_GUARD_ALLOW_COMMENT
            ):
                continue

            post_lines: list[str] = []
            if b_end > lineno:
                has_ctor_in_block = is_lowering_module and any(
                    (k + 1) not in cfg_test_lines
                    and _MEM_SIZE_OF_CTOR_RE.search(clean_lines[k])
                    for k in range(b_start - 1, b_end)
                )
                if matched_ctor:
                    inner_post_code, inner_post_allow, _ = (
                        _extract_rust_dominating_prefix(
                            raw_lines,
                            no_str_lines,
                            lineno + 1,
                            b_end,
                            SIZE_OF_GUARD_ALLOW_COMMENT,
                            check_lookback=False,
                        )
                    )
                    if inner_post_allow:
                        continue
                    post_lines = inner_post_code.split("\n")
                elif not has_ctor_in_block:
                    # Direct arm without `CoreCallOp::MemSizeOf`: mask inner
                    # closed sibling `{ ... }` blocks inside the arm body
                    # without masking the arm's own `{ ... }` block.
                    open_ln = _rust_block_open_line(no_str_lines, b_start, b_end)
                    interior_start = (
                        max(lineno + 1, open_ln + 1)
                        if open_ln is not None
                        else lineno + 1
                    )
                    if interior_start > lineno + 1:
                        if _rust_lines_have_real_comment(
                            raw_lines,
                            lineno + 1,
                            interior_start - 1,
                            SIZE_OF_GUARD_ALLOW_COMMENT,
                        ):
                            continue
                        post_lines.extend(
                            no_str_lines[lineno : interior_start - 1]
                        )
                    if interior_start <= b_end:
                        inner_post_code, inner_post_allow, _ = (
                            _extract_rust_dominating_prefix(
                                raw_lines,
                                no_str_lines,
                                interior_start,
                                b_end,
                                SIZE_OF_GUARD_ALLOW_COMMENT,
                                check_lookback=False,
                            )
                        )
                        if inner_post_allow:
                            continue
                        post_lines.extend(inner_post_code.split("\n"))
                else:
                    if _rust_lines_have_real_comment(
                        raw_lines,
                        lineno + 1,
                        b_end,
                        SIZE_OF_GUARD_ALLOW_COMMENT,
                    ):
                        continue
                    post_lines = list(no_str_lines[lineno:b_end])
                if post_lines:
                    m_tail_el = re.search(r"\}\s*else\b", post_lines[-1])
                    if m_tail_el:
                        post_lines[-1] = post_lines[-1][
                            : m_tail_el.start() + 1
                        ]

            guard_chunks = [
                p_code for _, _, p_code, _, _ in extracted_prefixes
            ]
            body_slice: list[str] = []
            if inner_pre_code is not None:
                body_slice.extend(inner_pre_code.split("\n"))
            body_slice.append(cur_code)
            body_slice.extend(post_lines)
            guard_chunks.append("\n".join(body_slice))
            block_text = "\n".join(guard_chunks)
            missing: list[str] = []
            if not re.search(r"\bis_sized\b", block_text):
                missing.append("is_sized")
            if not re.search(r"\bis_supported_v2_local\b", block_text):
                missing.append("is_supported_v2_local")
            if missing:
                reported_size_of_blocks.add((b_start, b_end))
                findings.append(
                    Finding(
                        check="capture_entrypoint_guards",
                        severity="error",
                        code="size_of_lowering_missing_guards",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "`size_of` lowering path omits required guard(s): "
                            + ", ".join(f"`{m}`" for m in missing)
                            + f" (or annotate with `{SIZE_OF_GUARD_ALLOW_COMMENT}`)"
                        ),
                    )
                )

        # (c) Match arm collapsing `CopyForDeref` into `Use`.
        seen_deref_arms: set[tuple[int, int]] = set()
        for idx, line in enumerate(no_str_lines):
            lineno = idx + 1
            if lineno in cfg_test_lines:
                continue
            if not _COPY_FOR_DEREF_RE.search(line):
                continue
            if any(s <= lineno <= e for s, e in seen_deref_arms):
                continue
            a_start, a_end = _rust_enclosing_arm_or_block(
                no_str_lines, lineno, fn_spans
            )
            if (a_start, a_end) in seen_deref_arms:
                continue
            seen_deref_arms.add((a_start, a_end))
            a_min_line = _comment_only_min_line(
                raw_lines,
                a_start,
                lookback=3,
                floor_line=1,
                code_lines=no_str_lines,
                allow_rust_attrs=True,
            )
            if not _span_touched_lines(
                added_nums,
                non_test_removed,
                a_start,
                a_end,
                _COPY_FOR_DEREF_DELETION_RE,
                allow_comment=COPY_FOR_DEREF_ALLOW_COMMENT,
                lookback=3,
                min_line=a_min_line,
            ):
                continue
            if _raw_lines_have_comment(
                raw_lines,
                a_start,
                a_end,
                COPY_FOR_DEREF_ALLOW_COMMENT,
                min_line=a_min_line,
            ):
                continue
            arm_text = "\n".join(no_str_lines[a_start - 1 : a_end])
            arrow_pos = arm_text.find("=>")
            if arrow_pos < 0:
                continue
            pat_text = arm_text[:arrow_pos]
            rhs_text = arm_text[arrow_pos + 2 :]
            if not _COPY_FOR_DEREF_RE.search(pat_text):
                continue
            pat_collapses = bool(_PAT_USE_COLLAPSE_RE.search(pat_text))
            rhs_collapses = bool(
                _RHS_USE_CONSTRUCT_RE.search(rhs_text)
                and not _DEREF_REBORROW_PRESERVED_RE.search(rhs_text)
            )
            if pat_collapses or rhs_collapses:
                findings.append(
                    Finding(
                        check="capture_entrypoint_guards",
                        severity="error",
                        code="copy_for_deref_collapsed_to_use",
                        path=rel_path,
                        line=lineno,
                        message=(
                            "`CopyForDeref` match arm collapses directly into "
                            "`Use` without preserving deref/reborrow semantics "
                            f"(or annotate with `{COPY_FOR_DEREF_ALLOW_COMMENT}`)"
                        ),
                    )
                )
    return findings


def run_mir_preflight(
    *,
    repo_dir: Path,
    base_ref: str = "origin/main",
    head_ref: str = "HEAD",
    working_tree: bool = False,
    skip_lockstep_suite: bool = False,
    strict_warnings: bool = False,
    ci_dir: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    """Run all MIR/rustc preflight checks and return `(exit_code, report)`."""
    root = resolve_repo_toplevel(repo_dir)
    mb_sha = _resolve_merge_base(root, base_ref, head_ref)
    added_by_file, removed_by_file = _collect_diff_added_and_removed(
        root, mb_sha, head_ref, working_tree=working_tree
    )
    numstats = _collect_diff_numstat(
        root, mb_sha, head_ref, working_tree=working_tree
    )
    changed_paths = _collect_diff_changed_paths(
        root, mb_sha, head_ref, working_tree=working_tree
    )

    all_findings: list[Finding] = []
    all_findings.extend(
        check_core_call_ops(
            root, mb_sha, head_ref, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_negative_test_quality(
            root, head_ref, added_by_file, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_rustc_workaround_anchors(
            root, head_ref, added_by_file, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_provenance_read_guards(
            root,
            head_ref,
            added_by_file,
            working_tree=working_tree,
            removed_by_file=removed_by_file,
        )
    )
    all_findings.extend(
        check_commit_msg_path_drift(
            root, mb_sha, head_ref, changed_paths, working_tree=working_tree
        )
    )
    all_findings.extend(
        check_shell_errexit_and_env(
            root,
            head_ref,
            added_by_file,
            working_tree=working_tree,
            removed_by_file=removed_by_file,
        )
    )
    all_findings.extend(
        check_capture_entrypoint_guards(
            root,
            mb_sha,
            head_ref,
            added_by_file,
            working_tree=working_tree,
            removed_by_file=removed_by_file,
            changed_paths=changed_paths,
        )
    )
    lockstep_results: list[dict[str, Any]] = []
    if not skip_lockstep_suite:
        ls_findings, lockstep_results = check_lockstep_suite(
            root, head_ref, working_tree=working_tree, ci_dir=ci_dir
        )
        all_findings.extend(ls_findings)
    ts_findings, trusted_surface = check_trusted_surface_awareness(numstats)
    all_findings.extend(ts_findings)

    errors = [f for f in all_findings if f.severity == "error"]
    warnings = [f for f in all_findings if f.severity == "warning"]
    ok = (len(errors) == 0) and (not strict_warnings or len(warnings) == 0)
    report: dict[str, Any] = {
        "schema": SCHEMA,
        "ok": ok,
        "repo_root": str(root),
        "base": base_ref,
        "merge_base": mb_sha,
        "head": "WORKTREE" if working_tree else head_ref,
        "working_tree": working_tree,
        "lockstep": lockstep_results,
        "trusted_surface": trusted_surface,
        "errors": [f.to_json() for f in errors],
        "warnings": [f.to_json() for f in warnings],
    }
    return (0 if ok else 1), report


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="mir_preflight_checks.py",
        description=__doc__.split("\n\n", 1)[0],
    )
    p.add_argument(
        "--repo",
        default=".",
        help="Git checkout path (default: current directory).",
    )
    p.add_argument(
        "--base",
        default="origin/main",
        help="Base ref to compute merge-base against (default: origin/main).",
    )
    p.add_argument(
        "--head",
        default="HEAD",
        help="Head commit or ref to check (default: HEAD).",
    )
    p.add_argument(
        "--working-tree",
        action="store_true",
        help="Check uncommitted working-tree changes against merge-base.",
    )
    p.add_argument(
        "--skip-lockstep-suite",
        action="store_true",
        help="Skip invoking the 5 standalone CI lockstep scripts.",
    )
    p.add_argument(
        "--strict-warnings",
        action="store_true",
        help="Exit 1 when any advisory warning is emitted.",
    )
    p.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON report to stdout.",
    )
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        rc, report = run_mir_preflight(
            repo_dir=Path(args.repo).resolve(),
            base_ref=args.base,
            head_ref=args.head,
            working_tree=bool(args.working_tree),
            skip_lockstep_suite=bool(args.skip_lockstep_suite),
            strict_warnings=bool(args.strict_warnings),
        )
    except (
        RuntimeError,
        OSError,
        ValueError,
        subprocess.TimeoutExpired,
        RecursionError,
    ) as exc:
        if args.json:
            print(
                json.dumps({"schema": SCHEMA, "ok": False, "error": str(exc)}),
            )
        else:
            print(f"[mir-preflight] error: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
        return rc

    ts = report["trusted_surface"]
    status = "PASS" if report["ok"] else "FAIL"
    print(
        f"[mir-preflight] {status}: errors={len(report['errors'])} "
        f"warnings={len(report['warnings'])} "
        f"trusted_nontest_added_loc={ts['trusted_nontest_added_loc']}"
        f"/{ts['max_trusted_nontest_added_loc']} "
        f"lockstep={len(report['lockstep'])}"
    )
    for item in report["errors"]:
        loc = (
            f"{item['path']}:{item['line']}"
            if item["line"] is not None
            else item["path"]
        )
        print(f"  [ERROR] {item['code']} ({loc}): {item['message']}")
    for item in report["warnings"]:
        loc = (
            f"{item['path']}:{item['line']}"
            if item["line"] is not None
            else item["path"]
        )
        print(f"  [WARN]  {item['code']} ({loc}): {item['message']}")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
