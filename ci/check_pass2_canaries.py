#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Static, syntactic, and kernel-replay verification for Pass 2 canaries.

Pass 2 differential canaries (`D6`--`D17`) and `RefinementBundles` transfer
witnesses live outside `trusted/` and `correspondence/` under
`ci/fixtures/canaries/`. This checker enforces independent preflight and kernel
guards over those external canary modules (while `anneal-audit` checks and
replays `trusted/`, `theory/`, `correspondence/`, and `vendor/lean-miri/`):

1. **Static hygiene & token allowlist (`--check-static`):** verifies regular
   files (no symlinks or compiled artifacts), Fuchsia license headers, clean
   UTF-8 without bidi overrides or internal identifiers, explicit `prelude` and
   import allowlist (including `«...»` guillemets), absence of escape/meta
   constructs (`sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `unsafe`,
   `partial`, `native_decide`, `set_option`, `run_cmd`, `run_tac`, `by_elab`,
   `elab`, `macro`, `syntax`, `initialize`, `builtin_initialize`, `export`,
   `local`, `scoped`, `@[...]`, `#...`, compiler-reflection names, and
   `Lean`/`Lake`/`IO`/`System` references), and presence of all 15 claims, 15
   canary theorems, and 6 refinement witness theorems.
2. **Boundary isolation (`--check-static` and `--lean`):** verifies no module
   under `trusted/`, `theory/`, or `correspondence/` imports `Pass2Canary*` or
   references `ci/fixtures/canaries`, no legacy `CanaryD*Claim` or
   `CanaryFixtures` remains inside `trusted/correspondence/`, and no module
   name under `ci/fixtures/canaries/` collides with `trusted/`, `theory/`,
   `correspondence/`, or `vendor/lean-miri/`.
3. **CI wiring (`--check-static` only):** verifies `ci/checks.toml`
   (`anneal-audit`, `anneal-ci-tests`) and `ci/run_anneal_check.sh` cover
   `ci/fixtures/canaries/**` and `ci/check_pass2_canaries.py` (`--lean` mode
   skips checking `ci/checks.toml` so `anneal-audit` works on its declared
   input closure).
4. **Sandboxed Lean preflight, build, kernel replay, & cone audit (`--lean`):**
   - Compiles the minimal transitive dependency closure inside `bwrap`
     (`--unshare-user --disable-userns`, allowlisted environment, reusing
     copy-then-hashed SHA-256-verified `.olean`s from `--miri-cache-dir`
     strictly outside the checkout when supplied).
   - Runs per-level compile-environment `Lean.Parser.parseHeader` +
     `Parser.parseCommand` preflight over each canary module immediately before
     compiling it, loading its exact validated header imports with
     `loadExts := true`, tracking lexical `namespace`/`open`/`end` scopes,
     rejecting scoped-extension namespaces (`collectScopedExtensionNamespaces`),
     enforcing a closed command/AST allowlist (`namespace`, `end`, `open`,
     `moduleDoc`, `declaration` of `def`/`theorem` without
     attributes/`unsafe`/`partial`) and zero forbidden terms or identifiers,
     and terminating strictly on `Lean.Parser.Command.eoi`.
   - Compiles `ci/fixtures/canaries/*.lean` inside `bwrap` with
     `-DwarningAsError=true -DElab.async=false -Ddebug.skipKernelTC=false`.
   - Loads base dependencies and `Pass2CanaryProofs` at `trustLevel := 0`,
     `loadExts := false`, `plugins := #[]`, checks header imports, replays
     every canary declaration fresh through `Lean.Kernel.Environment.replay`,
     verifies all 15 claims/proofs and 6 witnesses, and audits the full
     transitive constant cone against unapproved axioms, `unsafe`, `isPartial`,
     `.opaqueInfo`, `sorryAx`, and compiler reflection.
"""

from __future__ import annotations

import argparse
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import tomllib


ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

CANARY_MODULE_FILES = (
    "Pass2CanaryFixtures.lean",
    "Pass2CanaryClaims.lean",
    "Pass2CanaryProofs.lean",
)

BARE_FORBIDDEN_WORDS = frozenset(
    {
        "sorry",
        "sorryAx",
        "admit",
        "axiom",
        "opaque",
        "unsafe",
        "partial",
        "native_decide",
        "set_option",
        "run_cmd",
        "run_tac",
        "by_elab",
        "elab",
        "elab_rules",
        "macro",
        "macro_rules",
        "syntax",
        "syntax_cat",
        "declare_syntax_cat",
        "initialize",
        "builtin_initialize",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "notation",
        "register_simp_attr",
        "implemented_by",
        "extern",
        "csimp",
        "export",
        "local",
        "scoped",
        "attribute",
        "include_str",
        "skipKernelTC",
        "ofReduceBool",
        "ofReduceNat",
        "trustCompiler",
        "reduceBool",
        "reduceNat",
        "Lean",
        "Lake",
        "LakeMain",
        "LeanChecker",
        "Leanc",
        "LeanIR",
        "LeanExport",
        "System",
        "IO",
        "BaseIO",
        "EIO",
        "EST",
        "ST",
        "Task",
        "autoParam",
        "_unsafe_rec",
        "dbgTrace",
        "dbgTraceVal",
        "dbgTraceIfShared",
        "dbgStackTrace",
        "dbgStackTraceIf",
        "dbgSleep",
        "lean_dbg_trace",
        "lean_dbg_trace_if_shared",
        "lean_dbg_stack_trace",
        "lean_dbg_sleep",
        "withPtrAddr",
        "withPtrEq",
        "withPtrEqDecEq",
        "ptrAddrUnsafe",
        "withPtrAddrUnsafe",
        "withPtrEqUnsafe",
        "ptrEq",
        "ptrEqList",
        "isExclusiveUnsafe",
        "lean_ptr_addr",
        "lean_is_exclusive_obj",
        "loadDynlib",
        "loadPlugin",
        "lean_load_dynlib",
        "lean_load_plugin",
        "lean_dynlib_load",
        "lean_dynlib_get",
        "lean_dynlib_symbol_run_as_init",
        "panic",
        "panicCore",
        "panicWithPos",
        "panicWithPosWithDecl",
        "outOfBounds",
        "mkPanicMessage",
        "mkPanicMessageWithDecl",
        "bv_decide",
        "grind",
        "sleep",
        "dbg_trace",
    }
)

FORBIDDEN_QUALIFIED_TOKENS = frozenset(
    {
        "debug.skipKernelTC",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "Lean.reduceBool",
        "Lean.reduceNat",
    }
)

ALLOWED_IMPORT_PREFIXES = (
    "Init.",
    "Trusted",
    "Anneal.",
)

ALLOWED_EXACT_IMPORTS = (
    "Pass2CanaryFixtures",
    "Pass2CanaryClaims",
)

FORBIDDEN_IMPORT_PREFIXES = (
    "Init.System",
    "Init.Meta",
    "Std.Sync",
    "Std.Internal.UV",
    "Std.Uv",
    "Lean",
    "Lake",
)

LEAN_IMPORT_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_.'])(?:(?:public|private|meta)\s+)*import\s+"
    r"(?:all\s+)?([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)\b"
)

LEAN_IMPORT_FULL_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_.'])((?:(?:public|private|meta)\s+)*)import\s+([^\n]+)"
)

HEADER_RE = re.compile(
    r"Copyright \d{4} The Fuchsia Authors.*"
    r"Licensed under a BSD-style license <LICENSE-BSD>, Apache License, "
    r"Version 2\.0",
    re.DOTALL,
)

BIDI_CODEPOINTS = frozenset(
    {
        "\u200b",
        "\u200c",
        "\u200d",
        "\u200e",
        "\u200f",
        "\u061c",
        "\u202a",
        "\u202b",
        "\u202c",
        "\u202d",
        "\u202e",
        "\u2060",
        "\u2061",
        "\u2062",
        "\u2063",
        "\u2064",
        "\u2066",
        "\u2067",
        "\u2068",
        "\u2069",
        "\ufeff",
    }
)

INTERNAL_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "private corporate hostname",
        re.compile(
            r"(?:https?://|ssh://|git@)[A-Za-z0-9._-]+\.(?:corp|internal|local)\b"
            r"|\b[A-Za-z0-9._-]+\.corp\b"
        ),
    ),
    ("workstation path", re.compile(r"(?:^|[\s'\"(`])(?:/Users/|/home/)")),
    ("file URI", re.compile(r"\bfile:///[A-Za-z0-9._/-]+")),
)

COMPILED_SUFFIXES = (
    ".olean",
    ".olean.server",
    ".olean.private",
    ".ilean",
    ".ir",
    ".ir.sig",
)
PROMOTED_OLEAN_SUFFIXES = (".olean", ".olean.server", ".olean.private")

# Exact 15 Pass 2 differential canary `(claim, theorem, required_constants)`
# tuples migrated out of `TrustedBoundary.lean::verifyCorrespondenceClaims`.
CANARY_SPECS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    (
        "Anneal.Pass2Canaries.CanaryD6UseAfterMoveUbClaim",
        "Anneal.Pass2Canaries.canary_D6_use_after_move_ub",
        (
            "Anneal.Pass2Canaries.progUseAfterMoveD6",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD7aBinopCopyThenMoveOkClaim",
        "Anneal.Pass2Canaries.canary_D7a_binop_copy_then_move_ok",
        (
            "Anneal.Pass2Canaries.progBinOpCopyThenMoveD7a",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD7bBinopMoveThenCopyUbClaim",
        "Anneal.Pass2Canaries.canary_D7b_binop_move_then_copy_ub",
        (
            "Anneal.Pass2Canaries.progBinOpMoveThenCopyD7b",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD7cBinopMoveThenMoveUbClaim",
        "Anneal.Pass2Canaries.canary_D7c_binop_move_then_move_ub",
        (
            "Anneal.Pass2Canaries.progBinOpMoveThenMoveD7c",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD8SelfMoveOkClaim",
        "Anneal.Pass2Canaries.canary_D8_self_move_ok",
        (
            "Anneal.Pass2Canaries.progSelfMoveD8",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD9MoveUnitZstOkClaim",
        "Anneal.Pass2Canaries.canary_D9_move_unit_zst_ok",
        (
            "Anneal.Pass2Canaries.progMoveUnitZstD9",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD10AddUncheckedOverflowUbClaim",
        "Anneal.Pass2Canaries.canary_D10_add_unchecked_overflow_ub",
        (
            "Trusted.MirSemantics.progAddUncheckedU32",
            "Trusted.MirSemantics.progAddU32",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD11EnumDiscriminantAndConstOkClaim",
        "Anneal.Pass2Canaries.canary_D11_enum_discriminant_and_const_ok",
        (
            "Trusted.MirSemantics.progEnumExplicitReprU8",
            "Trusted.MirSemantics.progEnumSignedTagIsize",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD12ZstEnumMoveAndDiscrOkClaim",
        "Anneal.Pass2Canaries.canary_D12_zst_enum_move_and_discr_ok",
        (
            "Trusted.MirSemantics.progZstSingleEnumImplicitRet",
            "Trusted.MirSemantics.progZstSingleEnumMoveAndDiscr",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD13EnumInvalidTagAndUninitUbClaim",
        "Anneal.Pass2Canaries.canary_D13_enum_invalid_tag_and_uninit_ub",
        (
            "Trusted.MirSemantics.progEnumInvalidTagConstUb",
            "Trusted.MirSemantics.progEnumUninitDiscrUb",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD14CharCmpAndSwitchOkClaim",
        "Anneal.Pass2Canaries.canary_D14_char_cmp_and_switch_ok",
        (
            "Trusted.MirSemantics.mkBinOpProg",
            "Trusted.MirAst.BinOp.cmp",
            "Trusted.MirAst.MirTy.char",
            "Trusted.MirSemantics.mkCmpDiscriminantProg",
            "Trusted.MirSemantics.progCharSwitch",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD15IntToIntCastClaim",
        "Anneal.Pass2Canaries.canary_D15_int_to_int_cast",
        (
            "Trusted.MirSemantics.mkIntToIntCastProg",
            "Trusted.MirAst.MirTy.char",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD16WithOverflowOkClaim",
        "Anneal.Pass2Canaries.canary_D16_with_overflow_ok",
        (
            "Trusted.MirSemantics.mkBinOpProg",
            "Trusted.MirSemantics.overflowPairTy",
            "Trusted.MirAst.BinOp.addWithOverflow",
            "Trusted.MirAst.BinOp.subWithOverflow",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD17CallAndSysrootCallClaim",
        "Anneal.Pass2Canaries.canary_D17_call_and_sysroot_call",
        (
            "Anneal.Pass2Canaries.progDirectCallD17",
            "Anneal.Pass2Canaries.progSysrootUncheckedAddOkD17",
            "Anneal.Pass2Canaries.progSysrootUncheckedAddUbD17",
            "Anneal.Pass2Canaries.queryU16_19",
            "Trusted.MirSemantics.queryEmpty",
            "Trusted.MirSemantics.scalarNatVal",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
    (
        "Anneal.Pass2Canaries.CanaryD17AssertPanicAbortClaim",
        "Anneal.Pass2Canaries.canary_D17_assert_panic_abort",
        (
            "Anneal.Pass2Canaries.mkAssertProg",
            "Trusted.MirAst.PanicStrategy.abort",
            "Trusted.MirAst.PanicStrategy.unwind",
            "Trusted.MirAst.AssertKind.divByZero",
            "Trusted.MirAst.AssertKind.boundsCheck",
            "Trusted.MirAst.AssertKind.misalignedPtrDeref",
            "Trusted.MirAst.AssertKind.nullPtrDeref",
            "Trusted.MirAst.UnwindAction.continue_",
            "Trusted.MirAst.UnwindAction.cleanup",
            "Trusted.MirSemantics.TerminalOut.aborted",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.ReachesResult",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.encodeProg",
        ),
    ),
)

WITNESS_SPECS: tuple[tuple[str, tuple[str, ...]], ...] = (
    (
        "Anneal.Pass2Canaries.witness_safetyRefinement_D7a",
        (
            "Anneal.Pass2Canaries.progBinOpCopyThenMoveD7a",
            "Anneal.Pass2Canaries.queryU32_42",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.Correspondence.RefBehavior",
            "Trusted.MirSemantics.Behavior",
            "Trusted.MirSemantics.ValidPrefixAtChoices",
            "Trusted.Correspondence.RefDiverges",
            "Trusted.Correspondence.RefDivergesAtChoices",
            "Trusted.Correspondence.RefReachesOutcome",
        ),
    ),
    (
        "Anneal.Pass2Canaries.witness_biFaultEquiv_wellFormed_D8",
        (
            "Anneal.Pass2Canaries.progSelfMoveD8",
            "Anneal.Pass2Canaries.queryU32_42",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefReachesOutcome",
        ),
    ),
    (
        "Anneal.Pass2Canaries.witness_biFaultEquiv_ub_D6",
        (
            "Anneal.Pass2Canaries.progUseAfterMoveD6",
            "Anneal.Pass2Canaries.queryU32_42",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.ReachesResult",
        ),
    ),
    (
        "Anneal.Pass2Canaries.witness_biFaultEquiv_blocked_not_ub_D15",
        (
            "Trusted.MirSemantics.mkIntToIntCastProg",
            "Trusted.MirSemantics.u32Ty",
            "Trusted.MirSemantics.u32Val",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefReachesOutcome",
            "Trusted.Correspondence.RefWellFormed",
            "Trusted.MirSemantics.WellFormed",
            "Trusted.MirSemantics.ReachesResult",
        ),
    ),
    (
        "Anneal.Pass2Canaries.witness_biFaultEquivAtChoices_ub_D6",
        (
            "Anneal.Pass2Canaries.progUseAfterMoveD6",
            "Anneal.Pass2Canaries.queryU32_42",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefReachesOutcomeAtChoices",
            "Trusted.MirSemantics.ReachesResultAtChoices",
        ),
    ),
    (
        "Anneal.Pass2Canaries.witness_biFaultEquivAtChoices_blocked_D15",
        (
            "Trusted.MirSemantics.mkIntToIntCastProg",
            "Trusted.MirSemantics.u32Ty",
            "Trusted.MirSemantics.u32Val",
            "Trusted.Correspondence.encodeProg",
            "Trusted.Correspondence.RefReachesOutcomeAtChoices",
            "Trusted.MirSemantics.ReachesResultAtChoices",
        ),
    ),
)

WITNESS_THEOREMS: tuple[str, ...] = tuple(w for w, _ in WITNESS_SPECS)


def _match_char_literal_end(text: str, start: int) -> int | None:
    """Return index past closing `'` for a Lean char literal, else `None`."""
    n = len(text)
    if start + 2 >= n or text[start] != "'":
        return None
    if start > 0 and (text[start - 1].isalnum() or text[start - 1] in "_'"):
        return None
    nxt = text[start + 1]
    if nxt in ("\n", "'"):
        return None
    if nxt != "\\":
        return start + 3 if text[start + 2] == "'" else None
    esc = text[start + 2]
    j = start + 3
    if esc == "x":
        j += 2
    elif esc == "u":
        if j < n and text[j] == "{":
            j += 1
            while j < n and text[j] in "0123456789abcdefABCDEF":
                j += 1
            if j >= n or text[j] != "}":
                return None
            j += 1
        else:
            j += 4
    if j < n and text[j] == "'" and "\n" not in text[start : j + 1]:
        return j + 1
    return None


def _skip_lean_ws_and_comments(text: str, start: int) -> int | None:
    """Advance past Lean whitespace and comments; None on unclosed `/-`."""
    i = start
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif ch == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                return None
        else:
            break
    return i


def _match_interpolated_prefix(
    text: str, start: int
) -> tuple[int, int | None] | None:
    """Match `(s|m|f|println)![<ws_or_comment>]*(" | r#*")` at `start`."""
    if start > 0 and (text[start - 1].isalnum() or text[start - 1] in "_'"):
        return None
    n = len(text)
    kw: str | None = None
    for cand in ("println!", "s!", "m!", "f!"):
        if text.startswith(cand, start):
            kw = cand
            break
    if kw is None:
        return None
    j = start + len(kw)
    if j < n and (text[j].isalnum() or text[j] in "_'"):
        if text[j] == "r":
            k = j + 1
            while k < n and text[k] == "#":
                k += 1
            if k < n and text[k] == '"':
                return (k + 1 - start, k - (j + 1))
        return None
    next_j = _skip_lean_ws_and_comments(text, j)
    if next_j is None or next_j >= n:
        return None
    j = next_j
    if text[j] == '"':
        return (j + 1 - start, None)
    if text[j] == "r":
        k = j + 1
        while k < n and text[k] == "#":
            k += 1
        if k < n and text[k] == '"':
            return (k + 1 - start, k - (j + 1))
    return None


def strip_lean_comments_and_strings(
    text: str,
    *,
    preserve_guillemets: bool = False,
    fail_unterminated: bool = False,
    fail_interpolated: bool = False,
    strip_strings: bool = True,
) -> str:
    """Replace Lean comments (and optionally strings/chars) with spaces.

    Preserves newlines, handles zero-hash (`r"..."`) and hashed raw strings,
    handles atomic `«...»` guillemet identifiers, and preserves interpolated
    splice expressions inside `(s|m|f|println)!` strings (including raw or
    whitespace/comment-separated forms). Raises `ValueError` when
    `fail_unterminated` hits an unclosed delimiter or `fail_interpolated` sees
    string interpolation.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    # Stack entries: ("code", brace_depth, None) or ("str", interp, hashes).
    modes: list[tuple[str, int | bool, int | None]] = [("code", 0, None)]

    while i < n:
        ch = text[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif modes[-1][0] == "str":
            is_interp = bool(modes[-1][1])
            str_raw_hashes = modes[-1][2]
            if str_raw_hashes is not None:
                close_pat = '"' + ("#" * str_raw_hashes)
                if text.startswith(close_pat, i):
                    out.append(
                        " " * len(close_pat) if strip_strings else close_pat
                    )
                    modes.pop()
                    i += len(close_pat)
                elif is_interp and text.startswith("{{", i):
                    out.append("  " if strip_strings else "{{")
                    i += 2
                elif is_interp and ch == "{":
                    out.append(" " if strip_strings else "{")
                    modes.append(("code", 0, None))
                    i += 1
                else:
                    out.append(
                        ("\n" if ch == "\n" else " ") if strip_strings else ch
                    )
                    i += 1
            elif ch == "\\" and i + 1 < n:
                if strip_strings:
                    out.append("  " if text[i + 1] != "\n" else " \n")
                else:
                    out.append(text[i : i + 2])
                i += 2
            elif is_interp and ch == "{":
                out.append(" " if strip_strings else "{")
                modes.append(("code", 0, None))
                i += 1
            elif ch == '"':
                out.append(" " if strip_strings else '"')
                modes.pop()
                i += 1
            else:
                out.append(
                    ("\n" if ch == "\n" else " ") if strip_strings else ch
                )
                i += 1
        else:
            interp = _match_interpolated_prefix(text, i)
            if interp is not None:
                plen, interp_raw = interp
                if fail_interpolated:
                    raise ValueError(
                        "interpolated strings (`s!\"`, `m!\"`, `f!\"`, "
                        "`println!\"`) are forbidden"
                    )
                seg = text[i : i + plen]
                if strip_strings:
                    out.append("".join("\n" if c == "\n" else " " for c in seg))
                else:
                    out.append(seg)
                modes.append(("str", True, interp_raw))
                i += plen
                continue
            if (
                ch == "r"
                and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'"))
            ):
                j = i + 1
                while j < n and text[j] == "#":
                    j += 1
                if j >= i + 1 and j < n and text[j] == '"':
                    raw_hashes = j - (i + 1)
                    out.append(
                        " " * (j - i + 1) if strip_strings else text[i : j + 1]
                    )
                    modes.append(("str", False, raw_hashes))
                    i = j + 1
                    continue
            if ch == "«":
                close_idx = text.find("»", i + 1)
                if close_idx == -1:
                    if fail_unterminated:
                        raise ValueError(
                            "unterminated Lean guillemet identifier `«...»` "
                            "at EOF"
                        )
                    out.append(text[i:] if preserve_guillemets else text[i + 1 :])
                    i = n
                else:
                    out.append(
                        text[i : close_idx + 1]
                        if preserve_guillemets
                        else text[i + 1 : close_idx]
                    )
                    i = close_idx + 1
                continue
            if ch == "»":
                if preserve_guillemets:
                    out.append(ch)
                i += 1
                continue
            if ch == "'":
                char_end = _match_char_literal_end(text, i)
                if char_end is not None:
                    out.append(
                        " " * (char_end - i)
                        if strip_strings
                        else text[i:char_end]
                    )
                    i = char_end
                    continue
            if ch == '"':
                modes.append(("str", False, None))
                out.append(" " if strip_strings else '"')
                i += 1
            elif ch == "/" and i + 1 < n and text[i + 1] == "-":
                depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and text[i + 1] == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "{" and len(modes) >= 2:
                modes[-1] = ("code", int(modes[-1][1]) + 1, None)
                out.append(ch)
                i += 1
            elif ch == "}" and len(modes) >= 2:
                bdepth = int(modes[-1][1])
                if bdepth > 0:
                    modes[-1] = ("code", bdepth - 1, None)
                    out.append(ch)
                else:
                    modes.pop()
                    out.append(" " if strip_strings else "}")
                i += 1
            else:
                out.append(ch)
                i += 1

    if fail_unterminated:
        if depth > 0:
            raise ValueError("unterminated Lean block comment at EOF")
        for kind, _, str_raw in reversed(modes):
            if kind == "str":
                if str_raw is not None:
                    raise ValueError("unterminated Lean raw string literal at EOF")
                raise ValueError("unterminated Lean string literal at EOF")
    return "".join(out)


def _is_allowed_canary_import(
    mod_name: str,
    allowed_prefixes: Sequence[str] = ALLOWED_IMPORT_PREFIXES,
    exact_imports: Sequence[str] = ALLOWED_EXACT_IMPORTS,
    forbidden_prefixes: Sequence[str] = FORBIDDEN_IMPORT_PREFIXES,
) -> bool:
    for bad_prefix in forbidden_prefixes:
        if mod_name == bad_prefix or mod_name.startswith(f"{bad_prefix}."):
            return False
    if mod_name in exact_imports:
        return True
    return any(
        mod_name.startswith(pref)
        if pref.endswith(".")
        else (mod_name == pref or mod_name.startswith(f"{pref}."))
        for pref in allowed_prefixes
    )


def _check_canary_source_hygiene(
    rel: str, text: str, errors: list[str]
) -> None:
    try:
        raw_stripped = strip_lean_comments_and_strings(
            text,
            preserve_guillemets=True,
            fail_unterminated=True,
            fail_interpolated=True,
        )
        stripped = strip_lean_comments_and_strings(
            text,
            preserve_guillemets=False,
            fail_unterminated=True,
            fail_interpolated=True,
        )
    except ValueError as exc:
        errors.append(f"ci/fixtures/canaries/{rel}: {exc}")
        return
    if "«" in raw_stripped or "»" in raw_stripped:
        errors.append(
            f"ci/fixtures/canaries/{rel}: guillemet identifiers are forbidden"
        )
    leading_header = "\n".join(stripped.splitlines()[:30])
    if not re.search(r"(?:^|\s)prelude(?:\s|$)", leading_header):
        errors.append(f"ci/fixtures/canaries/{rel}: missing explicit `prelude`")

    for m in LEAN_IMPORT_FULL_RE.finditer(stripped):
        vis = (m.group(1) or "").strip()
        rest = m.group(2).strip()
        if vis:
            errors.append(
                f"ci/fixtures/canaries/{rel}: import modifier {vis!r} is forbidden"
            )
        imp_m = re.match(r"^(?:(all)\s+)?([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)$", rest)
        if imp_m is None or imp_m.group(1):
            errors.append(f"ci/fixtures/canaries/{rel}: disallowed import `{rest}`")
            continue
        mod = imp_m.group(2)
        if not _is_allowed_canary_import(mod):
            errors.append(f"ci/fixtures/canaries/{rel}: disallowed import {mod!r}")

    if "@[" in stripped:
        errors.append(
            f"ci/fixtures/canaries/{rel}: attribute annotations `@[...]` are forbidden"
        )
    if re.search(r"#[A-Za-z_]", stripped):
        errors.append(f"ci/fixtures/canaries/{rel}: hash command `#...` is forbidden")
    for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_!']*", stripped):
        if "!" in ident:
            errors.append(
                f"ci/fixtures/canaries/{rel}: forbidden identifier/bang syntax {ident!r}"
            )

    qual_tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", stripped))
    for bad_q in sorted(FORBIDDEN_QUALIFIED_TOKENS & qual_tokens):
        errors.append(f"ci/fixtures/canaries/{rel}: forbidden token {bad_q!r}")

    bare_words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", stripped))
    for bad_w in sorted(BARE_FORBIDDEN_WORDS & bare_words):
        errors.append(f"ci/fixtures/canaries/{rel}: forbidden identifier {bad_w!r}")


def _walk_regular_files(root: Path, base_rel: str, errors: list[str]) -> list[Path]:
    out: list[Path] = []
    if root.is_symlink():
        errors.append(f"{base_rel}: expected a regular non-symlink directory")
        return out
    if not root.exists():
        return out
    if not root.is_dir():
        errors.append(f"{base_rel}: expected a regular non-symlink directory")
        return out
    for cur_dir, dirs, files in os.walk(root, followlinks=False):
        cur_path = Path(cur_dir)
        kept_dirs: list[str] = []
        for d in sorted(dirs):
            dp = cur_path / d
            if dp.is_symlink():
                errors.append(
                    f"{dp.relative_to(root.parent)}: forbidden symlink directory"
                )
            else:
                kept_dirs.append(d)
        dirs[:] = kept_dirs
        for f in sorted(files):
            fp = cur_path / f
            if fp.is_symlink() or not fp.is_file():
                errors.append(f"{fp}: forbidden symlink or non-regular file")
            else:
                out.append(fp)
    return out


def _check_text_hygiene(rel: str, text: str, errors: list[str]) -> None:
    for cp in BIDI_CODEPOINTS:
        if cp in text:
            errors.append(f"{rel}: forbidden bidi codepoint U+{ord(cp):04X}")
            break
    head = "\n".join(text.splitlines()[:20])
    if not HEADER_RE.search(head):
        errors.append(f"{rel}: missing Fuchsia copyright/license header")
    for label, pat in INTERNAL_PATTERNS:
        m = pat.search(text)
        if m:
            errors.append(f"{rel}: forbidden public-sink pattern ({label}: {m.group(0)!r})")


def check_static_invariants(
    repo_root: Path, *, check_wiring: bool = True
) -> list[str]:
    """Validate layout, token purity, TCB isolation, claims, and CI wiring."""
    errors: list[str] = []
    canaries_dir = repo_root / "ci/fixtures/canaries"
    if canaries_dir.is_symlink() or not canaries_dir.is_dir():
        errors.append("ci/fixtures/canaries: missing regular directory")
        return errors

    found_files = _walk_regular_files(canaries_dir, "ci/fixtures/canaries", errors)
    found_rel = {p.relative_to(canaries_dir).as_posix(): p for p in found_files}
    expected_rel = set(CANARY_MODULE_FILES)
    for rel in sorted(found_rel):
        if any(rel.endswith(suf) for suf in COMPILED_SUFFIXES):
            errors.append(
                f"ci/fixtures/canaries/{rel}: compiled artifact forbidden in git tree"
            )
        elif rel not in expected_rel:
            errors.append(
                f"ci/fixtures/canaries/{rel}: unexpected file under ci/fixtures/canaries/"
            )
    for rel in sorted(expected_rel - set(found_rel)):
        errors.append(f"ci/fixtures/canaries/{rel}: missing required canary file")

    canary_texts: dict[str, str] = {}
    for rel in CANARY_MODULE_FILES:
        fp = found_rel.get(rel)
        if fp is None:
            continue
        try:
            text = fp.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            errors.append(f"ci/fixtures/canaries/{rel}: unreadable UTF-8: {exc}")
            continue
        canary_texts[rel] = text
        _check_text_hygiene(f"ci/fixtures/canaries/{rel}", text, errors)
        if len(text.splitlines()) > 3500:
            errors.append(f"ci/fixtures/canaries/{rel}: exceeds 3,500 lines")
        _check_canary_source_hygiene(rel, text, errors)

    # Confirm all 15 claim defs exist statically in Pass2CanaryClaims.lean and
    # all 15 canary + 6 witness theorems exist statically in
    # Pass2CanaryProofs.lean.
    claims_stripped = strip_lean_comments_and_strings(
        canary_texts.get("Pass2CanaryClaims.lean", "")
    )
    proofs_stripped = strip_lean_comments_and_strings(
        canary_texts.get("Pass2CanaryProofs.lean", "")
    )
    for claim_fqn, proof_fqn, _ in CANARY_SPECS:
        short_claim = claim_fqn.rsplit(".", 1)[-1]
        short_proof = proof_fqn.rsplit(".", 1)[-1]
        if not re.search(
            rf"(?<![A-Za-z0-9_])def\s+{re.escape(short_claim)}\s*:\s*Prop\b",
            claims_stripped,
        ):
            errors.append(
                f"ci/fixtures/canaries/Pass2CanaryClaims.lean: missing `def {short_claim} : Prop`"
            )
        if not re.search(
            rf"(?<![A-Za-z0-9_])theorem\s+{re.escape(short_proof)}\s*:",
            proofs_stripped,
        ):
            errors.append(
                f"ci/fixtures/canaries/Pass2CanaryProofs.lean: missing `theorem {short_proof}`"
            )
    for witness_fqn in WITNESS_THEOREMS:
        short_witness = witness_fqn.rsplit(".", 1)[-1]
        if not re.search(
            rf"(?<![A-Za-z0-9_])theorem\s+{re.escape(short_witness)}\b",
            proofs_stripped,
        ):
            errors.append(
                f"ci/fixtures/canaries/Pass2CanaryProofs.lean: missing `theorem {short_witness}`"
            )

    # Enforce strict one-way isolation: no production/proof Lean file may
    # import Pass2Canary* or define relocated canary fixtures inside TCB.
    canary_mod_stems = {Path(f).stem for f in CANARY_MODULE_FILES}
    seen_other_mods: set[str] = set()
    for tree_rel in ("trusted/lean", "trusted/correspondence", "theory", "correspondence", "vendor/lean-miri"):
        tree_root = repo_root / tree_rel
        for fp in _walk_regular_files(tree_root, tree_rel, errors):
            if fp.suffix != ".lean":
                continue
            mod_name = ".".join(fp.relative_to(tree_root).with_suffix("").parts)
            seen_other_mods.add(mod_name)
            try:
                src = fp.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                errors.append(f"{fp.relative_to(repo_root)}: unreadable UTF-8: {exc}")
                continue
            try:
                stripped = strip_lean_comments_and_strings(src, fail_unterminated=True)
                no_comments = strip_lean_comments_and_strings(
                    src, strip_strings=False, fail_unterminated=True
                )
            except ValueError as exc:
                errors.append(f"{fp.relative_to(repo_root)}: {exc}")
                continue
            for imp in LEAN_IMPORT_RE.findall(stripped):
                top = imp.split(".")[0]
                if top in canary_mod_stems or imp.startswith("Anneal.Pass2Canaries"):
                    errors.append(
                        f"{fp.relative_to(repo_root)}: forbidden back-import of relocated canary module {imp!r}"
                    )
            if "ci/fixtures/canaries" in no_comments:
                errors.append(
                    f"{fp.relative_to(repo_root)}: forbidden reference to ci/fixtures/canaries in Lean code"
                )
            if tree_rel == "trusted/correspondence":
                if re.search(r"\bCanaryD\d+", stripped) or "CanaryFixtures" in stripped:
                    errors.append(
                        f"{fp.relative_to(repo_root)}: legacy Pass 2 canary reference remains in trusted/correspondence/"
                    )

    for stem in sorted(canary_mod_stems):
        if stem in seen_other_mods:
            errors.append(f"ci/fixtures/canaries/{stem}.lean: module name collides with TCB/theory/vendor")

    legacy_fixture = repo_root / "trusted/correspondence/Trusted/Correspondence/CanaryFixtures.lean"
    if legacy_fixture.exists() or legacy_fixture.is_symlink():
        errors.append("trusted/correspondence/Trusted/Correspondence/CanaryFixtures.lean must remain removed")
    legacy_canaries = repo_root / "correspondence/Anneal/MirCorrespondence/Canaries.lean"
    if legacy_canaries.exists() or legacy_canaries.is_symlink():
        errors.append("correspondence/Anneal/MirCorrespondence/Canaries.lean must remain removed")

    # Enforce anti-drift CI wiring across ci/checks.toml and
    # ci/run_anneal_check.sh when running on a full repo checkout.
    if check_wiring:
        _check_ci_wiring(repo_root, errors)
    return errors


def _glob_matches_path(rel_path: str, pattern: str) -> bool:
    """Return True if POSIX path `rel_path` matches CI glob `pattern`."""
    p_parts = [p for p in pattern.split("/") if p]
    r_parts = [p for p in rel_path.split("/") if p]
    return _glob_match_parts(r_parts, 0, p_parts, 0)


def _glob_match_parts(
    r_parts: list[str], ri: int, p_parts: list[str], pi: int
) -> bool:
    while pi < len(p_parts):
        pat = p_parts[pi]
        if pat == "**":
            while pi + 1 < len(p_parts) and p_parts[pi + 1] == "**":
                pi += 1
            if pi + 1 == len(p_parts):
                return True
            for k in range(ri, len(r_parts) + 1):
                if _glob_match_parts(r_parts, k, p_parts, pi + 1):
                    return True
            return False
        if ri >= len(r_parts) or not fnmatch.fnmatchcase(r_parts[ri], pat):
            return False
        ri += 1
        pi += 1
    return ri == len(r_parts)


def _strip_shell_comments(block: str) -> str:
    """Drop `#` comment lines, trailing `#` comments, and join `\\` lines."""
    lines: list[str] = []
    for line in block.splitlines():
        if line.lstrip().startswith("#"):
            continue
        lines.append(re.sub(r"\s+#.*$", "", line))
    return "\n".join(lines).replace("\\\n", " ")


def _check_ci_wiring(repo_root: Path, errors: list[str]) -> None:
    checks_path = repo_root / "ci/checks.toml"
    run_sh_path = repo_root / "ci/run_anneal_check.sh"
    if (
        checks_path.is_symlink()
        or not checks_path.is_file()
        or run_sh_path.is_symlink()
        or not run_sh_path.is_file()
    ):
        errors.append("missing ci/checks.toml or ci/run_anneal_check.sh")
        return
    try:
        checks_cfg = tomllib.loads(checks_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        errors.append(f"ci/checks.toml: cannot parse TOML: {exc}")
        return
    if checks_cfg.get("schema_version") == 2 and isinstance(checks_cfg.get("checks"), dict):
        v2_checks = checks_cfg["checks"]
        audit_p2 = v2_checks.get("audit-pass2")
        if not isinstance(audit_p2, dict):
            errors.append("ci/checks.toml: missing check 'audit-pass2'")
        else:
            p2_inputs = set(audit_p2.get("input_paths", []))
            for req in (
                "ci/fixtures/canaries/**",
                "ci/check_pass2_canaries.py",
                "ci/checks/audit.py",
            ):
                if req not in p2_inputs:
                    errors.append(f"ci/checks.toml: audit-pass2 missing input {req!r}")
        lint_chk = v2_checks.get("lint-and-tools")
        if not isinstance(lint_chk, dict):
            errors.append("ci/checks.toml: missing check 'lint-and-tools'")
        else:
            lint_inputs = set(lint_chk.get("input_paths", []))
            if "ci/**" not in lint_inputs and not {
                "ci/check_pass2_canaries.py",
                "ci/fixtures/canaries/**",
            }.issubset(lint_inputs):
                errors.append("ci/checks.toml: lint-and-tools missing ci/ coverage")
        audit_py = repo_root / "ci/checks/audit.py"
        if not audit_py.is_file() or "check_pass2_canaries.py" not in audit_py.read_text(encoding="utf-8"):
            errors.append("ci/checks/audit.py must invoke check_pass2_canaries.py")
        lint_py = repo_root / "ci/checks/_lint_helpers.py"
        if not lint_py.is_file() or "--check-static" not in lint_py.read_text(encoding="utf-8"):
            errors.append("ci/checks/_lint_helpers.py must invoke check_pass2_canaries.py --check-static")
        return
    checks = {c["id"]: c for c in checks_cfg.get("checks", []) if "id" in c}
    canary_paths = (
        "ci/check_pass2_canaries.py",
        "ci/run_anneal_check.sh",
        "ci/fixtures/canaries/Pass2CanaryFixtures.lean",
        "ci/fixtures/canaries/Pass2CanaryClaims.lean",
        "ci/fixtures/canaries/Pass2CanaryProofs.lean",
    )
    audit_chk = checks.get("anneal-audit")
    audit_matrix_sharded = False
    if not isinstance(audit_chk, dict):
        errors.append("ci/checks.toml: missing check 'anneal-audit'")
    else:
        includes = {
            pat
            for inp in audit_chk.get("inputs", [])
            if inp.get("kind") == "glob"
            for pat in inp.get("include", [])
        }
        for req in (
            "ci/fixtures/canaries/**",
            "ci/check_pass2_canaries.py",
            "ci/run_anneal_check.sh",
        ):
            if req not in includes:
                errors.append(f"ci/checks.toml: anneal-audit missing input {req!r}")
        for inp in audit_chk.get("inputs", []):
            if inp.get("kind") != "glob":
                continue
            inc_pats = inp.get("include", [])
            exc_pats = inp.get("exclude", [])
            for req_path in canary_paths:
                if any(_glob_matches_path(req_path, p) for p in inc_pats) and any(
                    _glob_matches_path(req_path, e) for e in exc_pats
                ):
                    errors.append(
                        f"ci/checks.toml: anneal-audit exclude masks {req_path!r}"
                    )
        audit_matrix = audit_chk.get("matrix")
        if audit_matrix is not None:
            audit_matrix_sharded = True
            shards = (
                audit_matrix.get("shard")
                if isinstance(audit_matrix, dict)
                else None
            )
            if not isinstance(shards, list) or "pass2-canaries" not in shards:
                errors.append(
                    "ci/checks.toml: anneal-audit matrix.shard must include "
                    "'pass2-canaries'"
                )
            audit_env = audit_chk.get("env")
            if (
                not isinstance(audit_env, dict)
                or audit_env.get("AUDIT_SHARD") != "${matrix.shard}"
            ):
                errors.append(
                    "ci/checks.toml: anneal-audit matrix check must set "
                    'env.AUDIT_SHARD = "${matrix.shard}"'
                )

    ci_tests = checks.get("anneal-ci-tests")
    if not isinstance(ci_tests, dict):
        errors.append("ci/checks.toml: missing check 'anneal-ci-tests'")
    else:
        ci_includes = {
            pat
            for inp in ci_tests.get("inputs", [])
            if inp.get("kind") == "glob"
            for pat in inp.get("include", [])
        }
        if "ci/**" not in ci_includes and not {
            "ci/check_pass2_canaries.py",
            "ci/fixtures/canaries/**",
            "ci/test_check_pass2_canaries.py",
        }.issubset(ci_includes):
            errors.append("ci/checks.toml: anneal-ci-tests missing ci/ coverage")
        for inp in ci_tests.get("inputs", []):
            if inp.get("kind") != "glob":
                continue
            inc_pats = inp.get("include", [])
            exc_pats = inp.get("exclude", [])
            for req_path in (
                *canary_paths,
                "ci/test_check_pass2_canaries.py",
            ):
                if any(_glob_matches_path(req_path, p) for p in inc_pats) and any(
                    _glob_matches_path(req_path, e) for e in exc_pats
                ):
                    errors.append(
                        f"ci/checks.toml: anneal-ci-tests exclude masks {req_path!r}"
                    )

    run_text = run_sh_path.read_text(encoding="utf-8")
    helper_m = re.search(
        r"^\s*run_pass2_canaries_check\(\)\s*\{(.*?)^\s*\}",
        run_text,
        re.M | re.S,
    )
    helper_body = _strip_shell_comments(helper_m.group(1)) if helper_m else ""
    if (
        "check_pass2_canaries.py" not in helper_body
        or '"$@"' not in helper_body
        or "--allow-unsandboxed" in helper_body
    ):
        errors.append(
            "ci/run_anneal_check.sh: run_pass2_canaries_check() must invoke "
            "check_pass2_canaries.py with \"$@\" and without --allow-unsandboxed"
        )

    ci_tests_m = re.search(r"^\s*ci-tests\)\n(.*?)^\s*;;", run_text, re.M | re.S)
    ci_tests_body = _strip_shell_comments(ci_tests_m.group(1)) if ci_tests_m else ""
    if (
        not re.search(
            r"(?:check_pass2_canaries\.py|run_pass2_canaries_check)\b[^\n]*"
            r"--check-static\b",
            ci_tests_body,
        )
        or "--allow-unsandboxed" in ci_tests_body
    ):
        errors.append(
            "ci/run_anneal_check.sh: ci-tests) must invoke "
            "check_pass2_canaries.py --check-static without --allow-unsandboxed"
        )

    audit_m = re.search(r"^\s*audit\)\n(.*?)^\s*;;", run_text, re.M | re.S)
    audit_body = _strip_shell_comments(audit_m.group(1)) if audit_m else ""
    canary_invocations = re.findall(
        r"(?:check_pass2_canaries\.py|run_pass2_canaries_check)\b[^\n]*",
        audit_body,
    )
    if (
        not canary_invocations
        or any(not re.search(r"--lean\b", inv) for inv in canary_invocations)
        or "--allow-unsandboxed" in audit_body
    ):
        errors.append(
            "ci/run_anneal_check.sh: audit) must invoke Pass 2 canary "
            "verification with --lean and without --allow-unsandboxed"
        )
    elif audit_matrix_sharded:
        for branch_name in ("all", "pass2-canaries"):
            br_m = re.search(
                rf'(?:if|elif)\s+\[\[\s*"\$AUDIT_RUN_KIND"\s*==\s*"{branch_name}"'
                r'\s*\]\];\s*then\n(.*?)(?=\n\s*(?:elif\b|else\b|fi\b))',
                audit_body,
                re.S,
            )
            br_body = br_m.group(1) if br_m else ""
            if not re.search(
                r"(?:check_pass2_canaries\.py|run_pass2_canaries_check)\b"
                r"[^\n]*--lean\b",
                br_body,
            ):
                errors.append(
                    f"ci/run_anneal_check.sh: audit) branch {branch_name!r} "
                    "must invoke Pass 2 canary verification with --lean"
                )


_BWRAP_CANDIDATES = (Path("/usr/bin/bwrap"), Path("/bin/bwrap"))
_BWRAP_BASE_MOUNTS = (
    "--tmpfs",
    "/",
    "--dev",
    "/dev",
    "--proc",
    "/proc",
    "--tmpfs",
    "/tmp",
    # Omit top-level `/usr` so developer trees under `/usr/local` stay masked.
    "--ro-bind-try",
    "/usr/lib",
    "/usr/lib",
    "--ro-bind-try",
    "/usr/lib64",
    "/usr/lib64",
    "--ro-bind",
    "/usr/bin",
    "/usr/bin",
    "--ro-bind-try",
    "/bin",
    "/bin",
    "--ro-bind-try",
    "/lib",
    "/lib",
    "--ro-bind-try",
    "/lib64",
    "/lib64",
    "--ro-bind-try",
    "/etc/ld.so.cache",
    "/etc/ld.so.cache",
    "--ro-bind-try",
    "/nix/store",
    "/nix/store",
    "--ro-bind-try",
    "/opt/anneal-nix",
    "/opt/anneal-nix",
)

FORBIDDEN_CANARY_DECL_ROOTS = frozenset(
    {
        # Repo & verification trust boundaries
        "Trusted",
        "Miri",
        "Expected",
        "Captured",
        "Proof",
        "IncorrectnessCheck",
        "IncorrectnessExpected",
        "Spec",
        "Specs",
        "SpecPreflight",
        "TrustedBoundary",
        # Reserved / kernel-accelerated / sysroot roots
        # (matches `TrustedBoundary.reservedKernelRoots`)
        "Nat",
        "String",
        "Char",
        "Bool",
        "Int",
        "Int8",
        "Int16",
        "Int32",
        "Int64",
        "ISize",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "BitVec",
        "Float",
        "Float32",
        "ByteArray",
        "Subarray",
        "Array",
        "List",
        "Option",
        "Sum",
        "Prod",
        "Fin",
        "Subtype",
        "Eq",
        "HEq",
        "Quot",
        "Classical",
        "Lean",
        "Init",
        "Std",
        "Lake",
        "LakeMain",
        "LeanChecker",
        "LeanExport",
        "LeanIR",
        "Leanc",
        "System",
        "IO",
        "BaseIO",
        "EIO",
        "EST",
        "ST",
        "Task",
        "Thunk",
        "Unit",
        "PUnit",
        "Empty",
        "PEmpty",
        "True",
        "False",
        "And",
        "Or",
        "Not",
        "Iff",
        "Exists",
        "Sigma",
        "PSigma",
        "Decidable",
        "Nonempty",
        "Ordering",
        "Rat",
        "Except",
        "EStateM",
        "StateM",
    }
)


def _lean_str(value: str) -> str:
    """Encode a Python string as a Lean string literal."""
    escaped = value.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def _lean_subprocess_env(
    lean_sysroot: Path,
    lean_paths: Sequence[Path],
    *,
    home_dir: str = "/tmp",
    tmp_dir: str = "/tmp",
    xdg_cache_home: str = "/tmp/xdg-cache",
) -> dict[str, str]:
    """Return a minimal allowlisted environment for Lean subprocesses."""
    env = {
        "PATH": f"{lean_sysroot / 'bin'}:/usr/bin:/bin",
        "HOME": home_dir,
        "TMPDIR": tmp_dir,
        "XDG_CACHE_HOME": xdg_cache_home,
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
        "LEAN_SYSROOT": str(lean_sysroot),
    }
    if lean_paths:
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in lean_paths)
    return env


@dataclass(frozen=True)
class _LeanSandbox:
    """Hardened `bwrap` jail for Lean preflight, build, and kernel replay."""

    bwrap: Path
    disable_userns: bool = True

    def argv(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
    ) -> list[str]:
        args = [str(self.bwrap), "--unshare-all"]
        if self.disable_userns:
            args += ["--unshare-user", "--disable-userns"]
        args += [
            "--die-with-parent",
            "--new-session",
            "--clearenv",
            "--cap-drop",
            "ALL",
            *_BWRAP_BASE_MOUNTS,
        ]
        rw_paths = list(dict.fromkeys(Path(p) for p in rw))
        rw_set = set(rw_paths)
        ro_paths = [
            Path(p) for p in dict.fromkeys(ro) if Path(p) not in rw_set
        ]
        binds = [(p, False) for p in ro_paths] + [(p, True) for p in rw_paths]
        for path, writable in sorted(binds, key=lambda b: len(b[0].parts)):
            if not path.is_absolute():
                raise ValueError(f"sandbox bind must be absolute: {path}")
            args += ["--bind" if writable else "--ro-bind", str(path), str(path)]
        args += ["--chdir", str(cwd)]
        for key, val in sorted(env.items()):
            args += ["--setenv", key, val]
        return [*args, "--", *cmd]

    def run(
        self,
        cmd: Sequence[str],
        *,
        ro: Sequence[Path],
        rw: Sequence[Path],
        cwd: Path,
        env: dict[str, str],
        timeout: float = 600.0,
    ) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            self.argv(cmd, ro=ro, rw=rw, cwd=cwd, env=env),
            cwd="/",
            env={},
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )

    @classmethod
    def probe(cls, candidates: Sequence[Path] = _BWRAP_CANDIDATES) -> "_LeanSandbox":
        """Locate a usable canonical `bwrap` binary with `--disable-userns` or fail closed."""
        true_bin = (
            "/usr/bin/true" if Path("/usr/bin/true").exists() else "/bin/true"
        )
        errors: list[str] = []
        for cand in candidates:
            try:
                if not cand.is_file():
                    continue
            except OSError:
                continue
            sb = cls(cand, disable_userns=True)
            try:
                proc = sb.run(
                    [true_bin],
                    ro=(),
                    rw=(),
                    cwd=Path("/"),
                    env={},
                    timeout=30.0,
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                errors.append(f"{cand}: {exc}")
                continue
            if proc.returncode == 0:
                return sb
            errors.append(
                f"{cand} (disable_userns=True): "
                f"{proc.stderr.strip()[:200]}"
            )
        raise RuntimeError(
            "Pass 2 canary Lean verification requires a working bubblewrap "
            "with --unshare-user --disable-userns at /usr/bin/bwrap or "
            "/bin/bwrap (pass --allow-unsandboxed only for local debugging "
            "outside ANNEAL_CI_STRICT): "
            + ("; ".join(errors) or "not found")
        )


def _run_lean_command(
    cmd: Sequence[str],
    *,
    sandbox: _LeanSandbox | None,
    lean_sysroot: Path,
    lean_paths: Sequence[Path],
    ro: Sequence[Path],
    rw: Sequence[Path],
    host_tmp_root: Path,
    timeout: float = 600.0,
) -> subprocess.CompletedProcess[str]:
    """Execute Lean in `bwrap` (default) or allowlisted unsandboxed env."""
    if sandbox is not None:
        env = _lean_subprocess_env(lean_sysroot, lean_paths)
        return sandbox.run(
            cmd,
            ro=ro,
            rw=rw,
            cwd=Path("/"),
            env=env,
            timeout=timeout,
        )
    sub_tmp = host_tmp_root / "unsandboxed-home"
    sub_xdg = sub_tmp / "xdg-cache"
    sub_tmp.mkdir(parents=True, exist_ok=True)
    sub_xdg.mkdir(parents=True, exist_ok=True)
    env = _lean_subprocess_env(
        lean_sysroot,
        lean_paths,
        home_dir=str(sub_tmp),
        tmp_dir=str(host_tmp_root),
        xdg_cache_home=str(sub_xdg),
    )
    return subprocess.run(
        list(cmd),
        cwd=str(host_tmp_root),
        env=env,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        check=False,
    )


def _discover_modules(root: Path, *, allow_prefix: str | None = None) -> dict[str, Path]:
    mods: dict[str, Path] = {}
    if not root.is_dir():
        return mods
    for fp in sorted(root.rglob("*.lean")):
        if fp.is_symlink() or not fp.is_file():
            continue
        mod = ".".join(fp.relative_to(root).with_suffix("").parts)
        if allow_prefix and not (mod == allow_prefix or mod.startswith(f"{allow_prefix}.")):
            continue
        mods[mod] = fp
    return mods


def _parse_imports(path: Path) -> tuple[bool, list[str]]:
    src = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(src)
    has_prelude = any(
        line.strip() == "prelude" for line in stripped.splitlines()[:30]
    )
    imps = LEAN_IMPORT_RE.findall(stripped)
    return has_prelude, imps


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _has_symlink_ancestor(root: Path, rel_path: Path) -> bool:
    """Return True if any directory component under `root` up to `rel_path` is a symlink."""
    cur = root
    for part in rel_path.parent.parts:
        if part in ("", "."):
            continue
        cur = cur / part
        if cur.is_symlink() or not cur.is_dir():
            return True
    return False


def _copy_regular_nofollow(src: Path, dst: Path) -> bool:
    """Copy a regular non-symlink file `src` to private `dst`; False on reject."""
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
    )
    try:
        fd = os.open(src, flags)
    except OSError:
        return False
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return False
        dst.parent.mkdir(parents=True, exist_ok=True)
        with os.fdopen(fd, "rb") as src_fh:
            fd = -1
            with dst.open("wb") as dst_fh:
                shutil.copyfileobj(src_fh, dst_fh, length=65536)
        return True
    except OSError:
        dst.unlink(missing_ok=True)
        return False
    finally:
        if fd >= 0:
            os.close(fd)


def _stage_verified_miri_cache(
    pin_json_path: Path | None,
    miri_lib: Path,
    miri_cache_dir: Path | None,
    *,
    imports_map: dict[str, list[str]] | None = None,
    repo_root: Path | None = None,
) -> set[str]:
    """Copy pinned `Miri.*` `.olean`s matching `UPSTREAM_PIN.json` digests.

    Rejects symlinked cache roots, intermediate symlink directories, and any
    cache path inside `repo_root`. Copies candidate files into a private
    staging directory before computing SHA-256 to eliminate TOCTOU races, and
    propagates partial cache misses to transitive dependents before admission.
    """
    if miri_cache_dir is None or pin_json_path is None:
        return set()
    if miri_cache_dir.is_symlink():
        raise RuntimeError(f"refusing symlinked miri cache root: {miri_cache_dir}")
    if repo_root is not None:
        cache_resolved = miri_cache_dir.resolve()
        repo_resolved = repo_root.resolve()
        if cache_resolved == repo_resolved or cache_resolved.is_relative_to(repo_resolved):
            raise RuntimeError(
                f"refusing miri cache inside repo root: {miri_cache_dir}"
            )
    if not miri_cache_dir.is_dir():
        return set()
    pin = json.loads(pin_json_path.read_text(encoding="utf-8"))
    entries = pin.get("execution_machine_closure", [])
    closure_mods: set[str] = set()
    with tempfile.TemporaryDirectory(
        prefix="miri-cache-stage-", dir=miri_lib.parent
    ) as stage_tmp:
        stage_root = Path(stage_tmp)
        verified_files: dict[str, list[tuple[str, Path]]] = {}
        for entry in entries:
            mod = entry["module"]
            closure_mods.add(mod)
            rel_stem = mod.replace(".", "/")
            rel_path = Path(f"{rel_stem}.olean")
            if _has_symlink_ancestor(miri_cache_dir, rel_path):
                continue
            parts = [
                (".olean", entry["olean_sha256"]),
                (".olean.server", entry.get("olean_server_sha256")),
                (".olean.private", entry.get("olean_private_sha256")),
            ]
            ok = True
            staged_parts: list[tuple[str, Path]] = []
            for ext, expected_sha in parts:
                rel_part = f"{rel_stem}{ext}"
                src_p = miri_cache_dir / rel_part
                if expected_sha is None:
                    if src_p.exists() or src_p.is_symlink():
                        ok = False
                        break
                else:
                    if src_p.is_symlink():
                        ok = False
                        break
                    staged_p = stage_root / rel_part
                    if not _copy_regular_nofollow(src_p, staged_p):
                        ok = False
                        break
                    if _sha256_file(staged_p).lower() != expected_sha.lower():
                        staged_p.unlink(missing_ok=True)
                        ok = False
                        break
                    staged_parts.append((rel_part, staged_p))
            if ok:
                verified_files[mod] = staged_parts
            else:
                for _, staged_p in staged_parts:
                    staged_p.unlink(missing_ok=True)

        missed = closure_mods - set(verified_files)
        if missed:
            if imports_map is None:
                # Without a dependency graph, require an all-or-nothing hit.
                return set()
            rev_deps: dict[str, list[str]] = {}
            for mod, imps in imports_map.items():
                for imp in imps:
                    rev_deps.setdefault(imp, []).append(mod)
            invalidated: set[str] = set(missed)
            queue = list(missed)
            while queue:
                cur = queue.pop()
                for dep in rev_deps.get(cur, ()):
                    if dep not in invalidated:
                        invalidated.add(dep)
                        queue.append(dep)
            for bad_mod in invalidated:
                verified_files.pop(bad_mod, None)

        staged: set[str] = set()
        for mod, staged_parts in verified_files.items():
            for rel_part, staged_p in staged_parts:
                dst_p = miri_lib / rel_part
                dst_p.parent.mkdir(parents=True, exist_ok=True)
                os.replace(staged_p, dst_p)
            staged.add(mod)
        return staged


_PROMOTE_LOCK = threading.Lock()


def _compile_lean_module(
    lean_bin: Path,
    lean_sysroot: Path,
    src_root: Path,
    out_lib: Path,
    lean_paths: list[Path],
    module: str,
    src_path: Path,
    mem_mb: int,
    warning_as_error: bool,
    sandbox: _LeanSandbox | None,
    host_tmp_root: Path,
) -> None:
    rel_stem = module.replace(".", "/")
    warn_flag = (
        "-DwarningAsError=true" if warning_as_error else "-DwarningAsError=false"
    )
    stage_dir = Path(
        tempfile.mkdtemp(prefix="stage-", dir=host_tmp_root)
    ).resolve()
    try:
        stage_olean = stage_dir / f"{rel_stem}.olean"
        stage_olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            str(lean_bin),
            "-j1",
            f"-M{mem_mb}",
            "-t0",
            "-DElab.async=false",
            "-Ddebug.skipKernelTC=false",
            warn_flag,
            "-R",
            str(src_root),
            "-o",
            str(stage_olean),
            str(src_path),
        ]
        # Mount ALL previously compiled dependency/target lib dirs strictly RO;
        # only this single module's fresh `stage_dir` is writable.
        ro_dirs = [lean_sysroot, src_root, *lean_paths]
        res = _run_lean_command(
            cmd,
            sandbox=sandbox,
            lean_sysroot=lean_sysroot,
            lean_paths=lean_paths,
            ro=ro_dirs,
            rw=[stage_dir],
            host_tmp_root=host_tmp_root,
            timeout=600.0,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"Lean failed compiling {module} (rc={res.returncode}):\n"
                f"{res.stdout}\n{res.stderr}"
            )
        with _PROMOTE_LOCK:
            for ext in PROMOTED_OLEAN_SUFFIXES:
                rel_art = Path(f"{rel_stem}{ext}")
                src_art = stage_dir / rel_art
                if _has_symlink_ancestor(stage_dir, rel_art):
                    raise RuntimeError(
                        "Lean compilation produced symlinked or non-directory "
                        f"artifact ancestor: {src_art}"
                    )
                if src_art.is_symlink():
                    raise RuntimeError(
                        f"Lean compilation produced symlink artifact: {src_art}"
                    )
                if not src_art.exists():
                    if ext == ".olean":
                        raise RuntimeError(
                            f"Lean compilation of {module} produced no .olean"
                        )
                    continue
                dst_art = out_lib / rel_art
                if not _copy_regular_nofollow(src_art, dst_art):
                    raise RuntimeError(
                        f"cannot promote non-regular artifact: {src_art}"
                    )
    finally:
        shutil.rmtree(stage_dir, ignore_errors=True)


def _topo_levels(
    needed_mods: set[str], imports_map: dict[str, list[str]]
) -> list[list[str]]:
    in_deg: dict[str, int] = {m: 0 for m in needed_mods}
    rev: dict[str, list[str]] = {m: [] for m in needed_mods}
    for m in sorted(needed_mods):
        for imp in imports_map[m]:
            if imp in needed_mods:
                in_deg[m] += 1
                rev[imp].append(m)
    ready = sorted(m for m, d in in_deg.items() if d == 0)
    levels: list[list[str]] = []
    seen = 0
    while ready:
        levels.append(ready)
        seen += len(ready)
        nxt: list[str] = []
        for m in ready:
            for dep in rev[m]:
                in_deg[dep] -= 1
                if in_deg[dep] == 0:
                    nxt.append(dep)
        ready = sorted(nxt)
    if seen != len(needed_mods):
        raise RuntimeError("cycle in Pass 2 canary Lean dependency graph")
    return levels


def _compile_levels(
    levels: list[list[str]],
    *,
    lean_bin: Path,
    lean_sysroot: Path,
    roles: dict[str, tuple[str, Path, Path, Path, list[Path], int, bool]],
    skip_compiled: set[str],
    workers: int,
    sandbox: _LeanSandbox | None,
    host_tmp_root: Path,
) -> None:
    for lvl in levels:
        batch = [m for m in lvl if m not in skip_compiled]
        if not batch:
            continue
        max_w = max(1, min(workers, len(batch)))
        with ThreadPoolExecutor(max_workers=max_w) as pool:
            futs = []
            for mod in batch:
                (
                    _role,
                    src_root,
                    src_path,
                    out_lib,
                    lean_paths,
                    mem_mb,
                    warn_err,
                ) = roles[mod]
                futs.append(
                    pool.submit(
                        _compile_lean_module,
                        lean_bin,
                        lean_sysroot,
                        src_root,
                        out_lib,
                        lean_paths,
                        mod,
                        src_path,
                        mem_mb,
                        warn_err,
                        sandbox,
                        host_tmp_root,
                    )
                )
            for fut in as_completed(futs):
                fut.result()


def _build_parser_preflight_lean_source(
    allowed_import_prefixes: Sequence[str] = ALLOWED_IMPORT_PREFIXES,
    allowed_exact_imports: Sequence[str] = ALLOWED_EXACT_IMPORTS,
    forbidden_import_prefixes: Sequence[str] = FORBIDDEN_IMPORT_PREFIXES,
    *,
    use_header_imports: bool = False,
) -> str:
    """Build Lean parser preflight script enforcing a closed AST allowlist.

    When `use_header_imports=True`, loads each inspected canary's exact
    validated header imports (compiled Stage-1 dependencies + prior Stage-2
    canary modules) via `importModules` with `loadExts := true`, tracks
    lexical `namespace`/`open`/`end` scopes, rejects activating any namespace
    present in `collectScopedExtensionNamespaces env`, checks per-command
    `hasErrors || recovering` and `pos > previous`, and terminates strictly on
    `Lean.Parser.Command.eoi`.
    """
    allow_list = ", ".join(_lean_str(p) for p in allowed_import_prefixes)
    exact_list = ", ".join(_lean_str(p) for p in allowed_exact_imports)
    forbid_list = ", ".join(_lean_str(p) for p in forbidden_import_prefixes)
    forbidden_roots = ", ".join(f"`{r}" for r in sorted(FORBIDDEN_CANARY_DECL_ROOTS))
    use_hdr_lean = "true" if use_header_imports else "false"
    return f"""import Lean.Parser
import Lean.ScopedEnvExtension

open Lean

private def allowedPrefixes : List String := [{allow_list}]
private def exactAllowedImports : List String := [{exact_list}]
private def forbiddenPrefixes : List String := [{forbid_list}]
private def forbiddenDeclRoots : List Name := [{forbidden_roots}]
private def useHeaderImports : Bool := {use_hdr_lean}

private def isAllowedImport (mod : Name) : Bool :=
  let s := mod.toString
  let bad := forbiddenPrefixes.any (fun p => s == p || s.startsWith (p ++ "."))
  let exactOk := exactAllowedImports.contains s
  let prefOk := allowedPrefixes.any fun p =>
    if p.endsWith "." then s.startsWith p
    else s == p || s.startsWith (p ++ ".")
  !bad && (exactOk || prefOk)

private def allowedCanarySyntaxKinds : NameSet := .ofList [
  `null,
  ``Lean.Parser.Command.declaration,
  ``Lean.Parser.Command.definition,
  ``Lean.Parser.Command.theorem,
  ``Lean.Parser.Command.declModifiers,
  ``Lean.Parser.Command.declId,
  ``Lean.Parser.Command.optDeclSig,
  ``Lean.Parser.Command.declSig,
  ``Lean.Parser.Command.declValSimple,
  ``Lean.Parser.Command.declValEqns,
  ``Lean.Parser.Command.whereStructInst,
  ``Lean.Parser.Command.docComment,
  ``Lean.Parser.Command.private,
  ``Lean.Parser.Command.noncomputable,
  ``Lean.Parser.Command.open,
  ``Lean.Parser.Command.openSimple,
  ``Lean.Parser.Command.namespace,
  ``Lean.Parser.Command.end,
  ``Lean.Parser.Command.moduleDoc,
  ``Lean.Parser.Termination.suffix,
  ``Lean.binderIdent,
  ``Lean.explicitBinders,
  ``Lean.bracketedExplicitBinders,
  ``Lean.unbracketedExplicitBinders,
  ``Lean.Parser.Term.anonymousCtor,
  ``Lean.Parser.Term.app,
  ``Lean.Parser.Term.arrow,
  ``Lean.Parser.Term.basicFun,
  ``Lean.Parser.Term.binderDefault,
  ``Lean.Parser.Term.cdot,
  ``Lean.Parser.Term.dotIdent,
  ``Lean.Parser.Term.explicit,
  ``Lean.Parser.Term.explicitBinder,
  ``Lean.Parser.Term.forall,
  ``Lean.Parser.Term.fromTerm,
  ``Lean.Parser.Term.fun,
  ``Lean.Parser.Term.have,
  `Lean.Parser.Term.haveDecl,
  `Lean.Parser.Term.haveId,
  `Lean.Parser.Term.haveIdDecl,
  `Lean.Parser.Term.haveIdLhs,
  ``Lean.Parser.Term.hole,
  ``Lean.Parser.Term.hygienicLParen,
  ``Lean.Parser.Term.implicitBinder,
  ``Lean.Parser.Term.instBinder,
  ``Lean.Parser.Term.let,
  ``Lean.Parser.Term.letConfig,
  ``Lean.Parser.Term.letDecl,
  ``Lean.Parser.Term.letId,
  ``Lean.Parser.Term.letIdDecl,
  ``Lean.Parser.Term.letPatDecl,
  ``Lean.Parser.Term.match,
  ``Lean.Parser.Term.matchAlt,
  ``Lean.Parser.Term.matchAlts,
  ``Lean.Parser.Term.matchAltsWhereDecls,
  ``Lean.Parser.Term.matchDiscr,
  ``Lean.Parser.Term.namedArgument,
  ``Lean.Parser.Term.nomatch,
  ``Lean.Parser.Term.optEllipsis,
  ``Lean.Parser.Term.paren,
  ``Lean.Parser.Term.proj,
  ``Lean.Parser.Term.prop,
  ``Lean.Parser.Term.show,
  ``Lean.Parser.Term.sort,
  ``Lean.Parser.Term.strictImplicitBinder,
  ``Lean.Parser.Term.structInst,
  ``Lean.Parser.Term.structInstField,
  ``Lean.Parser.Term.structInstFieldDef,
  ``Lean.Parser.Term.structInstFieldEqns,
  ``Lean.Parser.Term.structInstFields,
  ``Lean.Parser.Term.structInstLVal,
  ``Lean.Parser.Term.subst,
  ``Lean.Parser.Term.syntheticHole,
  ``Lean.Parser.Term.tuple,
  ``Lean.Parser.Term.type,
  ``Lean.Parser.Term.typeAscription,
  ``Lean.Parser.Term.typeSpec,
  `fieldIdx, `group, `hygieneInfo, `num, `str, `char, `scientific,
  `term!_, `termIfThenElse, `termDepIfThenElse, `«term[_]»,
  `«term_&&_», `«term_||_», `«term_+_», `«term_-_», `«term_*_»,
  `«term_::_», `«term_++_», `«term_<_», `«term_≤_», `«term_>_»,
  `«term_≥_», `«term_==_», `«term_!=_», `«term_=_», `«term_≠_»,
  `«term__[_]_?», `«term_×_», `«term_↔_», `«term_∈_», `«term_∧_»,
  `«term_∨_», `«term¬_», `«term∃_,_», `«term‹_›», `Lean.cdot, `Lean.cdotTk,
  ``Lean.Parser.Term.byTactic,
  `Lean.Parser.Tactic.apply, `Lean.Parser.Tactic.cases,
  `Lean.Parser.Tactic.change, `Lean.Parser.Tactic.constructor,
  `Lean.Parser.Tactic.decide, `Lean.Parser.Tactic.dsimp,
  `Lean.Parser.Tactic.elimTarget, `Lean.Parser.Tactic.exact,
  `Lean.Parser.Tactic.first, `Lean.Parser.Tactic.induction,
  `Lean.Parser.Tactic.inductionAlt, `Lean.Parser.Tactic.inductionAltLHS,
  `Lean.Parser.Tactic.inductionAlts, `Lean.Parser.Tactic.injection,
  `Lean.Parser.Tactic.intro, `Lean.Parser.Tactic.left,
  `Lean.Parser.Tactic.location, `Lean.Parser.Tactic.locationHyp,
  `Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.paren,
  `Lean.Parser.Tactic.refine, `Lean.Parser.Tactic.revert,
  `Lean.Parser.Tactic.right, `Lean.Parser.Tactic.rwRule,
  `Lean.Parser.Tactic.rwRuleSeq, `Lean.Parser.Tactic.rwSeq,
  `Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpLemma,
  `Lean.Parser.Tactic.subst, `Lean.Parser.Tactic.tacticHave__,
  `Lean.Parser.Tactic.tacticLet__, `Lean.Parser.Tactic.«tacticNomatch_,,»,
  `Lean.Parser.Tactic.tacticRepeat_, `Lean.Parser.Tactic.tacticRfl,
  `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
  `Lean.Parser.Tactic.«tactic_<;>_», `Lean.Parser.Tactic.unfold,
  `tacticFunext___
]

private def forbiddenRootNamespaces : List Name := [
  `Lean, `Lake, `LakeMain, `LeanChecker, `Leanc, `LeanIR, `LeanExport,
  `System, `IO, `BaseIO, `EIO, `EST, `ST, `Task
]

private def forbiddenPureIdents : List Name := [
  `sorryAx, `debug.skipKernelTC, `autoParam, `_unsafe_rec,
  `dbgTrace, `dbgTraceVal, `dbgTraceIfShared,
  `dbgStackTrace, `dbgStackTraceIf, `dbgSleep,
  `lean_dbg_trace, `lean_dbg_trace_if_shared,
  `lean_dbg_stack_trace, `lean_dbg_sleep,
  `withPtrAddr, `withPtrEq, `withPtrEqDecEq,
  `ptrAddrUnsafe, `withPtrAddrUnsafe, `withPtrEqUnsafe,
  `ptrEq, `ptrEqList, `isExclusiveUnsafe,
  `lean_ptr_addr, `lean_is_exclusive_obj,
  `loadDynlib, `loadPlugin,
  `lean_load_dynlib, `lean_load_plugin,
  `lean_dynlib_load, `lean_dynlib_get, `lean_dynlib_symbol_run_as_init,
  `includeStr,
  `panic, `panicCore, `panicWithPos, `panicWithPosWithDecl,
  `outOfBounds, `mkPanicMessage, `mkPanicMessageWithDecl
]

private partial def stripRootPrefix (n : Name) : Name :=
  if n == `_root_ then .anonymous
  else if (`_root_).isPrefixOf n then
    stripRootPrefix (n.replacePrefix `_root_ .anonymous)
  else n

/-- Whether any component of `n` is `_root_` or a `_private` marker. -/
private def hasReservedComponent (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s == "_root_" || s.startsWith "_private"

private def forbiddenIdentPrefixes : List Name := [
  `Init.System, `Init.Meta, `Std.Sync, `Std.Internal.UV, `Std.Uv
]

private def isForbiddenIdent (val : Name) : Bool :=
  let u := stripRootPrefix val
  let r := u.getRoot
  if forbiddenRootNamespaces.contains r || forbiddenPureIdents.contains u then
    true
  else if forbiddenIdentPrefixes.any (fun p => p.isPrefixOf u) then
    true
  else if u.components.any (fun c => c.toString.contains '!') then
    true
  else
    let badParts : List String := [
      "Lean", "Lake", "LakeMain", "LeanChecker", "Leanc", "LeanIR", "LeanExport",
      "System", "IO", "BaseIO", "EIO", "EST", "ST", "Task",
      "sorry", "sorryAx", "admit", "skipKernelTC",
      "ofReduceBool", "ofReduceNat", "trustCompiler",
      "reduceBool", "reduceNat", "autoParam", "_unsafe_rec",
      "dbgTrace", "dbgTraceVal", "dbgTraceIfShared",
      "dbgStackTrace", "dbgStackTraceIf", "dbgSleep",
      "withPtrAddr", "withPtrEq", "withPtrEqDecEq",
      "ptrAddrUnsafe", "withPtrAddrUnsafe", "withPtrEqUnsafe",
      "ptrEq", "ptrEqList", "isExclusiveUnsafe",
      "loadDynlib", "loadPlugin", "includeStr",
      "panic", "panicCore", "panicWithPos", "panicWithPosWithDecl",
      "outOfBounds", "mkPanicMessage", "mkPanicMessageWithDecl"
    ]
    u.components.any fun c =>
      let s := c.toString
      badParts.contains s || s.startsWith "lean_"

private def candidateOpenNamespaces (currNs : Name) (openDecls : List OpenDecl)
    (id : Name) : List Name :=
  let rec scopeCandidates : Name → List Name
    | .anonymous => [id.replacePrefix `_root_ .anonymous]
    | ns@(.str p _) => (ns ++ id) :: scopeCandidates p
    | _ => []
  let baseCands := scopeCandidates currNs
  let simpleCands := openDecls.filterMap fun
    | OpenDecl.simple ns _ => some (ns ++ id)
    | _ => none
  (baseCands ++ simpleCands).eraseDups

private partial def checkSyntaxTree (modName : String) (currNs : Name)
    (openDecls : List OpenDecl) (stx : Syntax) : IO Unit := do
  match stx with
  | .missing =>
    throw <| IO.userError s!"{{modName}}: syntax error (.missing node) in AST"
  | .atom _ _ => pure ()
  | .ident _ _ val _ =>
    if isForbiddenIdent val then
      throw <| IO.userError s!"{{modName}}: forbidden identifier `{{val}}` in AST"
    for cand in candidateOpenNamespaces currNs openDecls val do
      if isForbiddenIdent cand then
        throw <| IO.userError s!"{{modName}}: forbidden identifier `{{val}}` (resolves to `{{cand}}`) in AST"
  | .node _ k args =>
    unless allowedCanarySyntaxKinds.contains k do
      throw <| IO.userError s!"{{modName}}: disallowed AST node kind `{{k}}`"
    if k == ``Lean.Parser.Termination.suffix then
      for child in args do
        unless child.isOfKind `null && child.getArgs.isEmpty do
          throw <| IO.userError s!"{{modName}}: termination/decreasing clauses forbidden"
    for child in args do
      checkSyntaxTree modName currNs openDecls child

private def checkHeader (modName : String) (hdr : TSyntax `Lean.Parser.Module.header) : IO (Array Import) := do
  let raw := hdr.raw
  unless raw.isOfKind ``Lean.Parser.Module.header && raw.getArgs.size == 3 do
    throw <| IO.userError s!"{{modName}}: malformed module header AST"
  unless raw[0]!.getArgs.isEmpty do
    throw <| IO.userError s!"{{modName}}: `module` header is forbidden in canaries"
  if raw[1]!.getArgs.isEmpty then
    throw <| IO.userError s!"{{modName}}: missing explicit `prelude`"
  let mut imps : Array Import := #[]
  for imp in raw[2]!.getArgs do
    unless imp.isOfKind ``Lean.Parser.Module.import && imp.getArgs.size == 6 do
      throw <| IO.userError s!"{{modName}}: malformed import AST"
    unless imp[0]!.getArgs.isEmpty && imp[1]!.getArgs.isEmpty &&
        imp[3]!.getArgs.isEmpty && imp[5]!.getArgs.isEmpty do
      throw <| IO.userError s!"{{modName}}: import modifiers (`public`/`meta`/`all`) are forbidden"
    match imp[4]! with
    | .ident _ _ impMod _ =>
      unless isAllowedImport impMod do
        throw <| IO.userError s!"{{modName}}: disallowed import `{{impMod}}`"
      imps := imps.push {{ module := impMod }}
    | _ =>
      throw <| IO.userError s!"{{modName}}: non-identifier import node"
  return imps

private def isAllowedCanaryDeclModifierKind (k : Name) : Bool :=
  k == ``Lean.Parser.Command.docComment ||
  k == ``Lean.Parser.Command.private ||
  k == ``Lean.Parser.Command.noncomputable

private def rejectDisallowedDeclModifier (modName : String) (k : Name) : IO Unit := do
  if k == ``Lean.Parser.Term.attributes then
    throw <| IO.userError s!"{{modName}}: `@[...]` attributes are forbidden in canaries"
  else if k == ``Lean.Parser.Command.unsafe then
    throw <| IO.userError s!"{{modName}}: `unsafe` declaration modifier is forbidden"
  else if k == ``Lean.Parser.Command.partial then
    throw <| IO.userError s!"{{modName}}: `partial` declaration modifier is forbidden"
  else if k == ``Lean.Parser.Command.meta then
    throw <| IO.userError s!"{{modName}}: `meta` declaration modifier is forbidden"
  else
    throw <| IO.userError s!"{{modName}}: unsupported declaration modifier `{{k}}`"

private def checkDeclModifiers (modName : String) (mods : Syntax) : IO Unit := do
  unless mods.isOfKind ``Lean.Parser.Command.declModifiers do
    throw <| IO.userError s!"{{modName}}: malformed declModifiers AST"
  for child in mods.getArgs do
    unless child.isOfKind `null && child.getArgs.isEmpty do
      let ck := child.getKind
      if ck == `null then
        for inner in child.getArgs do
          unless isAllowedCanaryDeclModifierKind inner.getKind do
            rejectDisallowedDeclModifier modName inner.getKind
      else
        unless isAllowedCanaryDeclModifierKind ck do
          rejectDisallowedDeclModifier modName ck

private def collectScopedExtensionNamespaces (env : Environment) : IO NameSet := do
  let exts ← scopedEnvExtensionsRef.get
  let mut acc : NameSet := {{}}
  for ext in exts do
    for (ns, _) in (ext.ext.getState env).scopedEntries.map do
      acc := acc.insert ns
  return acc

private def collectScopedNamespacePrefixes (scopedNamespaces : NameSet) : NameSet :=
  let rec insertPrefixes (acc : NameSet) : Name → NameSet
    | .anonymous => acc
    | ns@(.str p _) => insertPrefixes (acc.insert ns) p
    | _ => acc
  scopedNamespaces.foldl (init := {{}}) fun acc ns =>
    match ns with
    | .str p _ => insertPrefixes acc p
    | _ => acc

private structure ParseScope where
  header : String
  currNamespace : Name
  openDecls : List OpenDecl
  deriving Inhabited

private def nameOfParseScopes : List ParseScope → Nat → Name
  | _, 0 => .anonymous
  | [], _ => .anonymous
  | s :: ss, n + 1 =>
    if s.header == "" then .anonymous
    else .str (nameOfParseScopes ss n) s.header

private def isForbiddenNamespace (ns : Name) : Bool :=
  let u := stripRootPrefix ns
  forbiddenRootNamespaces.contains u.getRoot ||
    forbiddenIdentPrefixes.any (fun p => p.isPrefixOf u)

private def rejectScopedNamespace (modName : String) (scopedNamespaces : NameSet)
    (how : String) (ns : Name) : IO Unit := do
  let u := stripRootPrefix ns
  if scopedNamespaces.contains ns || scopedNamespaces.contains u then
    throw <| IO.userError s!"{{modName}}: cannot {{how}} namespace `{{ns}}` with scoped syntax or extensions"
  if isForbiddenNamespace ns then
    throw <| IO.userError s!"{{modName}}: cannot {{how}} forbidden namespace `{{ns}}`"

private def pushParseScopes (modName : String) (scopedNamespaces : NameSet)
    (header : Name) (parserEnv : Environment) (scopes : List ParseScope) :
    IO (Environment × List ParseScope) := do
  match header with
  | .anonymous => return (parserEnv, scopes)
  | .str p seg =>
    if seg == "_root_" || seg.startsWith "_private" then
      throw <| IO.userError s!"{{modName}}: `{{seg}}` is forbidden in namespace headers (`{{header}}`)"
    let (parserEnv, scopes) ← pushParseScopes modName scopedNamespaces p parserEnv scopes
    let top := scopes.head!
    let newNs := Name.mkStr top.currNamespace seg
    rejectScopedNamespace modName scopedNamespaces "enter" newNs
    if forbiddenDeclRoots.contains newNs.getRoot then
      throw <| IO.userError s!"{{modName}}: cannot enter forbidden declaration namespace `{{newNs}}`"
    let parserEnv := parserEnv.registerNamespace newNs
    let parserEnv := Parser.parserExtension.pushScope parserEnv
    let newScope : ParseScope := {{ top with header := seg, currNamespace := newNs }}
    return (parserEnv, newScope :: scopes)
  | _ => throw <| IO.userError s!"{{modName}}: invalid namespace `{{header}}`"

private def checkDeclNamespacePrefixes (modName : String)
    (scopedNamespaces : NameSet) (currNs : Name) (id : Name)
    (parserEnv : Environment) : IO Environment := do
  let (baseNs, relId) :=
    if (`_root_).isPrefixOf id then (.anonymous, stripRootPrefix id)
    else (currNs, id)
  let rec walkPrefix (ns : Name) (env : Environment) : IO (Name × Environment) := do
    match ns with
    | .anonymous => return (baseNs, env)
    | .str p seg =>
      let (base, env) ← walkPrefix p env
      let full := Name.mkStr base seg
      rejectScopedNamespace modName scopedNamespaces "declare in" full
      return (full, env.registerNamespace full)
    | _ => throw <| IO.userError s!"{{modName}}: invalid declaration namespace `{{id}}`"
  match relId with
  | .str .anonymous _ => return parserEnv
  | .str pre _ =>
    let (_, env) ← walkPrefix pre parserEnv
    return env
  | _ => return parserEnv

private def applyCommandScope (modName : String)
    (scopedNamespaces scopedPrefixes : NameSet) (parserEnv : Environment)
    (scopes : List ParseScope) (stx : Syntax) :
    IO (Environment × List ParseScope) := do
  let k := stx.getKind
  if k == ``Lean.Parser.Command.namespace then
    pushParseScopes modName scopedNamespaces stx[1].getId parserEnv scopes
  else if k == ``Lean.Parser.Command.end then
    let header? := if stx[1].isNone then none else some stx[1][0].getId
    let endSize := match header? with
      | none => 1
      | some n => n.getNumParts
    if scopes.length <= 1 then
      throw <| IO.userError s!"{{modName}}: unexpected `end` with no active scope"
    match header? with
    | none =>
      if scopes.head!.header != "" then
        throw <| IO.userError s!"{{modName}}: missing scope name `{{scopes.head!.header}}` after `end`"
    | some header =>
      if endSize >= scopes.length then
        throw <| IO.userError s!"{{modName}}: `end {{header}}` closes more scopes than open"
      let expected := nameOfParseScopes scopes endSize
      if expected != header then
        throw <| IO.userError s!"{{modName}}: mismatched `end {{header}}` (expected `{{expected}}`)"
    let mut env := parserEnv
    for _ in [:endSize] do
      env := Parser.parserExtension.popScope env
    return (env, scopes.drop endSize)
  else if k == ``Lean.Parser.Command.open then
    let top := scopes.head!
    let mut openDecls := top.openDecls
    let openDecl := stx[1]
    unless openDecl.isOfKind ``Lean.Parser.Command.openSimple do
      throw <| IO.userError s!"{{modName}}: unsupported open form `{{openDecl.getKind}}`"
    let hasOpenDecl (ods : List OpenDecl) (ns : Name) : Bool :=
      ods.any fun
        | OpenDecl.simple existing _ => existing == ns
        | _ => false
    for idStx in openDecl[0].getArgs do
      let id := idStx.getId
      let candidates := candidateOpenNamespaces top.currNamespace openDecls id
      let mut added := false
      for ns in candidates do
        rejectScopedNamespace modName scopedNamespaces "open" ns
        if parserEnv.isNamespace ns || scopedPrefixes.contains ns then
          if !hasOpenDecl openDecls ns then
            openDecls := OpenDecl.simple ns [] :: openDecls
          added := true
      if !added then
        let stripped := id.replacePrefix `_root_ .anonymous
        rejectScopedNamespace modName scopedNamespaces "open" stripped
        if !hasOpenDecl openDecls stripped then
          openDecls := OpenDecl.simple stripped [] :: openDecls
    return (parserEnv, {{ top with openDecls := openDecls }} :: scopes.tail!)
  else if k == ``Lean.Parser.Command.declaration then
    let currNs := scopes.head!.currNamespace
    let idNode := stx[1][1][0]
    unless idNode.isIdent do
      throw <| IO.userError s!"{{modName}}: non-identifier declaration name"
    let id := idNode.getId
    let full :=
      if (`_root_).isPrefixOf id then stripRootPrefix id
      else currNs ++ id
    if hasReservedComponent full then
      throw <| IO.userError s!"{{modName}}: reserved `_root_`/`_private` component in declaration name `{{full}}`"
    if forbiddenDeclRoots.contains full.getRoot then
      throw <| IO.userError s!"{{modName}}: cannot declare in forbidden namespace `{{full.getRoot}}`"
    let env ← checkDeclNamespacePrefixes modName scopedNamespaces currNs id parserEnv
    return (env, scopes)
  else
    return (parserEnv, scopes)

private def checkTopCommand (modName : String) (currNs : Name)
    (openDecls : List OpenDecl) (cmd : Syntax) : IO Unit := do
  let k := cmd.getKind
  if k == ``Lean.Parser.Command.declaration then
    unless cmd.getArgs.size == 2 do
      throw <| IO.userError s!"{{modName}}: malformed declaration AST"
    checkDeclModifiers modName cmd[0]!
    let inner := cmd[1]!
    unless inner.isOfKind ``Lean.Parser.Command.definition ||
        inner.isOfKind ``Lean.Parser.Command.theorem do
      throw <| IO.userError s!"{{modName}}: only `def` and `theorem` allowed, got `{{inner.getKind}}`"
  else unless k == ``Lean.Parser.Command.moduleDoc ||
      k == ``Lean.Parser.Command.namespace ||
      k == ``Lean.Parser.Command.end ||
      k == ``Lean.Parser.Command.open do
    throw <| IO.userError s!"{{modName}}: disallowed top-level command `{{k}}`"
  checkSyntaxTree modName currNs openDecls cmd

private partial def parseAndInspectCommands (modName : String)
    (ictx : Parser.InputContext) (scopedNamespaces scopedPrefixes : NameSet)
    (parserEnv : Environment) (scopes : List ParseScope)
    (state : Parser.ModuleParserState) (messages : MessageLog) : IO Unit := do
  let previous := state.pos
  let top := scopes.head!
  let pmctx : Parser.ParserModuleContext := {{
    env := parserEnv
    options := {{}}
    currNamespace := top.currNamespace
    openDecls := top.openDecls
  }}
  let (stx, nextState, nextMessages) :=
    Parser.parseCommand ictx pmctx state messages
  if nextMessages.hasErrors || nextState.recovering then
    let mut errText := ""
    for m in nextMessages.toList do
      errText := errText ++ (← m.toString) ++ "\\n"
    throw <| IO.userError s!"{{modName}}: parseCommand error or recovery:\\n{{errText}}"
  if stx.isOfKind ``Lean.Parser.Command.eoi then
    return ()
  if nextState.pos <= previous then
    throw <| IO.userError s!"{{modName}}: parser made no progress"
  checkTopCommand modName top.currNamespace top.openDecls stx
  let (nextEnv, nextScopes) ←
    applyCommandScope modName scopedNamespaces scopedPrefixes parserEnv scopes stx
  parseAndInspectCommands modName ictx scopedNamespaces scopedPrefixes
    nextEnv nextScopes nextState nextMessages

private def checkOneFile (defaultEnv? : Option Environment) (modName : String)
    (path : System.FilePath) : IO Unit := do
  let src ← IO.FS.readFile path
  let ictx := Parser.mkInputContext src modName
  let (hdr, st, msgs) ← Parser.parseHeader ictx
  if msgs.hasErrors || st.recovering then
    let mut errText := ""
    for m in msgs.toList do
      errText := errText ++ (← m.toString) ++ "\\n"
    throw <| IO.userError s!"{{modName}}: parseHeader errors:\\n{{errText}}"
  let headerImports ← checkHeader modName hdr
  let env ← match defaultEnv? with
    | some e => pure e
    | none =>
      let imps := if headerImports.isEmpty then #[{{ module := `Init.Prelude }}] else headerImports
      importModules imps {{}} (trustLevel := 0) (plugins := #[]) (loadExts := true)
  let scopedNamespaces ← collectScopedExtensionNamespaces env
  let scopedPrefixes := collectScopedNamespacePrefixes scopedNamespaces
  let initScopes : List ParseScope := [{{ header := "", currNamespace := .anonymous, openDecls := [] }}]
  parseAndInspectCommands modName ictx scopedNamespaces scopedPrefixes env initScopes st msgs

private partial def checkPairs (defaultEnv? : Option Environment) : List String → IO Unit
  | [] => pure ()
  | modName :: pathStr :: rest => do
    checkOneFile defaultEnv? modName (System.FilePath.mk pathStr)
    checkPairs defaultEnv? rest
  | _ => throw <| IO.userError "odd argument count in parser preflight"

private def splitArgs (args : List String) : List String × List String :=
  let rec go (acc : List String) : List String → List String × List String
    | [] => ([], acc.reverse)
    | "--" :: rest => (acc.reverse, rest)
    | x :: xs => go (x :: acc) xs
  go [] args

def main (args : List String) : IO Unit := do
  let (spArgs, pairArgs) := splitArgs args
  if pairArgs.isEmpty then
    throw <| IO.userError "no files provided to parser preflight"
  if spArgs.isEmpty then
    let sysroot ← Lean.findSysroot
    Lean.initSearchPath sysroot
  else
    searchPathRef.set (spArgs.map System.FilePath.mk)
  unsafe Lean.enableInitializersExecution
  let defaultEnv? ← if useHeaderImports then
      pure none
    else
      some <$> importModules #[{{ module := `Init }}] {{}} (trustLevel := 0) (plugins := #[]) (loadExts := true)
  checkPairs defaultEnv? pairArgs
  IO.println "PASS: Lean parser preflight passed"
"""


def _run_parser_preflight(
    *,
    lean_bin: Path,
    lean_sysroot: Path,
    canary_sources: dict[str, Path],
    allowed_import_prefixes: Sequence[str],
    allowed_exact_imports: Sequence[str],
    forbidden_import_prefixes: Sequence[str],
    sandbox: _LeanSandbox | None,
    host_tmp_root: Path,
    search_paths: Sequence[Path] = (),
    use_header_imports: bool = False,
) -> None:
    """Parse every canary source through Lean's parser inside sandbox."""
    preflight_path = host_tmp_root / "preflight_pass2_canaries.lean"
    preflight_path.write_text(
        _build_parser_preflight_lean_source(
            allowed_import_prefixes=allowed_import_prefixes,
            allowed_exact_imports=allowed_exact_imports,
            forbidden_import_prefixes=forbidden_import_prefixes,
            use_header_imports=use_header_imports,
        ),
        encoding="utf-8",
    )
    pair_args: list[str] = []
    sysroot_lean_lib = lean_sysroot / "lib/lean"
    full_search_paths = [sysroot_lean_lib, *dict.fromkeys(search_paths)]
    ro_dirs: list[Path] = [lean_sysroot, preflight_path.parent, *search_paths]
    for mod in sorted(canary_sources):
        sp = canary_sources[mod]
        pair_args.extend((mod, str(sp)))
        ro_dirs.append(sp.parent)
    cli_args = [
        str(lean_bin),
        "-M8192" if use_header_imports else "-M2048",
        "--run",
        str(preflight_path),
        *[str(p) for p in full_search_paths],
        "--",
        *pair_args,
    ]
    res = _run_lean_command(
        cli_args,
        sandbox=sandbox,
        lean_sysroot=lean_sysroot,
        lean_paths=full_search_paths,
        ro=ro_dirs,
        rw=[],
        host_tmp_root=host_tmp_root,
        timeout=300.0,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Lean parser preflight failed (rc={res.returncode}):\n"
            f"{res.stdout}\n{res.stderr}"
        )


def _build_kernel_probe_lean_source(
    *,
    canary_specs: Sequence[tuple[str, str, Sequence[str]]] = CANARY_SPECS,
    witness_specs: Sequence[tuple[str, Sequence[str]]] = WITNESS_SPECS,
    claim_module: str = "Pass2CanaryClaims",
    proof_module: str = "Pass2CanaryProofs",
    canary_modules: Sequence[str] = tuple(Path(f).stem for f in CANARY_MODULE_FILES),
    base_imports: Sequence[str] = (),
    allowed_import_prefixes: Sequence[str] = ALLOWED_IMPORT_PREFIXES,
    allowed_exact_imports: Sequence[str] = ALLOWED_EXACT_IMPORTS,
    forbidden_import_prefixes: Sequence[str] = FORBIDDEN_IMPORT_PREFIXES,
) -> str:
    """Build Stage-3 kernel replay and constant-cone verification script."""
    specs_lean = []
    for claim, thm, reqs in canary_specs:
        reqs_lean = ", ".join(f"`{r}" for r in reqs)
        specs_lean.append(f"  (`{claim}, `{thm}, [{reqs_lean}])")
    specs_block = ",\n".join(specs_lean)
    witness_lean = []
    for w_name, w_reqs in witness_specs:
        w_reqs_lean = ", ".join(f"`{r}" for r in w_reqs)
        witness_lean.append(f"  (`{w_name}, [{w_reqs_lean}])")
    witness_block = ",\n".join(witness_lean)
    canary_mods_block = ", ".join(f"`{m}" for m in canary_modules)
    base_imps_block = ", ".join(f"{{ module := `{m} }}" for m in base_imports)
    canary_imps_block = ", ".join(f"{{ module := `{m} }}" for m in canary_modules)
    allow_list = ", ".join(_lean_str(p) for p in allowed_import_prefixes)
    exact_list = ", ".join(_lean_str(p) for p in allowed_exact_imports)
    forbid_list = ", ".join(_lean_str(p) for p in forbidden_import_prefixes)
    forbidden_roots = ", ".join(f"`{r}" for r in sorted(FORBIDDEN_CANARY_DECL_ROOTS))
    return f"""import Lean.Environment
import Lean.Replay

open Lean

private def allowedPrefixes : List String := [{allow_list}]
private def exactAllowedImports : List String := [{exact_list}]
private def forbiddenPrefixes : List String := [{forbid_list}]
private def forbiddenDeclRoots : List Name := [{forbidden_roots}]

private def isAllowedImport (mod : Name) : Bool :=
  let s := mod.toString
  let bad := forbiddenPrefixes.any (fun p => s == p || s.startsWith (p ++ "."))
  let exactOk := exactAllowedImports.contains s
  let prefOk := allowedPrefixes.any fun p =>
    if p.endsWith "." then s.startsWith p
    else s == p || s.startsWith (p ++ ".")
  !bad && (exactOk || prefOk)

private def isApprovedAxiom (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some modIdx =>
    let orig := env.header.moduleNames[modIdx]!
    (n == ``propext && orig == `Init.Core) ||
    ((n == ``Classical.choice || n == ``Quot.sound) && orig == `Init.Prelude)
  | none => false

private partial def collectExprConsts (pending : List Expr)
    (seen : Std.HashSet Expr := {{}}) (acc : NameSet := {{}}) : NameSet :=
  match pending with
  | [] => acc
  | x :: rest =>
    if seen.contains x then
      collectExprConsts rest seen acc
    else
      let seen := seen.insert x
      match x with
      | .const n _ => collectExprConsts rest seen (acc.insert n)
      | .lit (.natVal _) => collectExprConsts rest seen (acc.insert `Nat)
      | .lit (.strVal _) => collectExprConsts rest seen (acc.insert `String)
      | .app a b | .forallE _ a b _ | .lam _ a b _ =>
        collectExprConsts (a :: b :: rest) seen acc
      | .letE _ t v b _ =>
        collectExprConsts (t :: v :: b :: rest) seen acc
      | .proj s _ b =>
        collectExprConsts (b :: rest) seen (acc.insert s)
      | .mdata _ b =>
        collectExprConsts (b :: rest) seen acc
      | .bvar _ | .fvar _ | .mvar _ | .sort _ =>
        collectExprConsts rest seen acc

private def expressionEdges (e : Expr) : IO NameSet := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then
    throw <| IO.userError "open expression in stored declaration"
  return collectExprConsts [e]

private def declarationEdges (ci : ConstantInfo) : IO NameSet := do
  let typeEdges ← expressionEdges ci.type
  let valEdges ← match ci.value? (allowOpaque := true) with
    | some v => expressionEdges v
    | none => pure {{}}
  let baseEdges := typeEdges ++ valEdges ++ .ofList ci.all
  match ci with
  | .inductInfo v => return baseEdges ++ .ofList v.ctors
  | .ctorInfo v => return baseEdges.insert v.induct
  | .recInfo v =>
    v.rules.foldlM (init := baseEdges ++ .ofList v.all) fun acc rule => do
      return (acc.insert rule.ctor) ++ (← expressionEdges rule.rhs)
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .quotInfo _ =>
    return baseEdges

private partial def stripRootPrefix (n : Name) : Name :=
  if n == `_root_ then .anonymous
  else if (`_root_).isPrefixOf n then
    stripRootPrefix (n.replacePrefix `_root_ .anonymous)
  else n

/-- Iteratively strip leading `_root_` and `_private.<mod>.<idx>` prefixes. -/
private partial def stripRootAndPrivatePrefixes (n : Name) : Name :=
  let n' := stripRootPrefix (Lean.privateToUserName n)
  if n' == n then n else stripRootAndPrivatePrefixes n'

/-- Whether any component of `n` is `_root_` or a `_private` marker. -/
private def hasReservedComponent (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s == "_root_" || s.startsWith "_private"

private def validateAndCollectCanaryReplay
    (baseEnv fullEnv : Environment) (canaryMods : NameSet) :
    IO (Std.HashMap Name ConstantInfo × Std.HashMap Name Name) := do
  unless fullEnv.header.moduleNames.size == fullEnv.header.moduleData.size do
    throw <| IO.userError "moduleNames/moduleData length mismatch"
  let mut baseMods : NameSet := {{}}
  for m in baseEnv.header.moduleNames do
    baseMods := baseMods.insert m
  let mut seenCanaries : NameSet := {{}}
  let mut replayMap : Std.HashMap Name ConstantInfo := {{}}
  let mut canaryOrigins : Std.HashMap Name Name := {{}}
  for i in [:fullEnv.header.moduleNames.size] do
    let modName := fullEnv.header.moduleNames[i]!
    let modData := fullEnv.header.moduleData[i]!
    unless modData.constNames == modData.constants.map ConstantInfo.name do
      throw <| IO.userError s!"constant inventory mismatch in {{modName}}"
    if canaryMods.contains modName then
      if modData.isModule then
        throw <| IO.userError s!"canary {{modName}} cannot set isModule"
      seenCanaries := seenCanaries.insert modName
      for imp in modData.imports do
        unless imp.isExported && !imp.importAll && !imp.isMeta do
          throw <| IO.userError s!"disallowed import flags on {{imp.module}} in {{modName}}"
        unless isAllowedImport imp.module do
          throw <| IO.userError s!"disallowed import {{imp.module}} in {{modName}}"
      let mut modConsts : NameSet := {{}}
      for ci in modData.constants do
        if ci.name.isAnonymous then
          throw <| IO.userError s!"anonymous constant in {{modName}}"
        if modConsts.contains ci.name then
          throw <| IO.userError s!"duplicate constant {{ci.name}} in {{modName}}"
        modConsts := modConsts.insert ci.name
        if baseEnv.contains ci.name then
          throw <| IO.userError s!"canary constant {{ci.name}} collides with base environment"
        if replayMap.contains ci.name then
          throw <| IO.userError s!"duplicate canary constant {{ci.name}}"
        if ci.isUnsafe then
          throw <| IO.userError s!"unsafe constant forbidden in {{modName}}: {{ci.name}}"
        if ci.isPartial then
          throw <| IO.userError s!"partial constant forbidden in {{modName}}: {{ci.name}}"
        if ci matches .axiomInfo _ || ci matches .opaqueInfo _ || ci matches .quotInfo _ then
          throw <| IO.userError s!"axiom/opaque/quot forbidden in {{modName}}: {{ci.name}}"
        if ci.hasValue true && (ci.value? true).isNone then
          throw <| IO.userError s!"missing body in {{modName}}: {{ci.name}}"
        let userDeclName := stripRootAndPrivatePrefixes ci.name
        if userDeclName.isAnonymous || hasReservedComponent userDeclName then
          throw <| IO.userError s!"canary {{modName}} declares malformed `_root_`/`_private` name: {{ci.name}}"
        let declRoot := userDeclName.getRoot
        if forbiddenDeclRoots.contains declRoot || forbiddenDeclRoots.contains ci.name.getRoot then
          throw <| IO.userError s!"canary {{modName}} declares in forbidden namespace: {{ci.name}}"
        replayMap := replayMap.insert ci.name ci
        canaryOrigins := canaryOrigins.insert ci.name modName
      for extraName in modData.extraConstNames do
        if !modConsts.contains extraName then
          if (fullEnv.constants.find? extraName).isSome ||
              baseEnv.contains extraName || replayMap.contains extraName then
            throw <| IO.userError s!"unexpected extraConstName {{extraName}} in canary {{modName}}"
    else
      unless baseMods.contains modName do
        throw <| IO.userError s!"unexpected non-base module {{modName}} loaded by canary closure"
  for c in canaryMods.toList do
    unless seenCanaries.contains c do
      throw <| IO.userError s!"missing canary module {{c}} from loaded environment"
  let unexpected : Option String := fullEnv.constants.fold (init := none) fun acc k _ =>
    match acc with
    | some _ => acc
    | none =>
      if replayMap.contains k || baseEnv.contains k then
        none
      else
        some s!"unexpected extra constant in fullEnv: {{k}}"
  if let some err := unexpected then
    throw <| IO.userError err
  return (replayMap, canaryOrigins)

private def checkConstantTree (originEnv : Environment)
    (replayed : Kernel.Environment) (roots : List Name)
    (vendorMods : NameSet) : IO NameSet := do
  let mut visited : NameSet := {{}}
  let mut foundAxioms : NameSet := {{}}
  let mut pending : List Name := roots
  while !pending.isEmpty do
    let n :: rest := pending | break
    pending := rest
    if visited.contains n then
      continue
    visited := visited.insert n
    let some ci := replayed.find? n
      | throw <| IO.userError s!"missing constant in replayed kernel env: {{n}}"
    if n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.ofReduceNat ||
        n == `Lean.trustCompiler || n == `Lean.reduceBool || n == `Lean.reduceNat then
      throw <| IO.userError s!"forbidden constant in canary cone: {{n}}"
    if ci.isUnsafe then
      throw <| IO.userError s!"unsafe constant forbidden in canary cone: {{n}}"
    if ci.isPartial then
      throw <| IO.userError s!"partial constant forbidden in canary cone: {{n}}"
    let some modIdx := originEnv.getModuleIdxFor? n
      | throw <| IO.userError s!"missing module origin for constant in canary cone: {{n}}"
    let modName := originEnv.header.moduleNames[modIdx]!
    if ci matches .axiomInfo _ then
      unless isApprovedAxiom originEnv n do
        throw <| IO.userError s!"forbidden axiom {{n}} in canary cone"
      foundAxioms := foundAxioms.insert n
    let isSys := modName == `Init || (`Init).isPrefixOf modName ||
      modName == `Std || (`Std).isPrefixOf modName
    if !isSys && (ci matches .opaqueInfo _) then
      let kindLabel := if vendorMods.contains modName then "opaque vendor Miri" else "opaque/partial non-sysroot"
      throw <| IO.userError s!"{{kindLabel}} constant forbidden in canary cone: {{n}}"
    for edge in ← declarationEdges ci do
      unless visited.contains edge do
        pending := edge :: pending
  return foundAxioms

private def verifyCanary (originEnv : Environment)
    (canaryOrigins : Std.HashMap Name Name)
    (replayed : Kernel.Environment)
    (claimName proofName : Name) (reqConsts : List Name) : IO Unit := do
  if reqConsts.isEmpty then
    throw <| IO.userError s!"empty required constants list for {{claimName}}"
  let some claimCi := replayed.find? claimName
    | throw <| IO.userError s!"missing required canary claim {{claimName}}"
  unless claimCi matches .defnInfo _ do
    throw <| IO.userError s!"expected {{claimName}} to be a definition"
  unless claimCi.levelParams.isEmpty do
    throw <| IO.userError s!"claim {{claimName}} must have no universe parameters"
  unless canaryOrigins.get? claimName == some `{claim_module} do
    throw <| IO.userError s!"expected {{claimName}} in {claim_module}"
  let some claimModIdx := originEnv.getModuleIdxFor? claimName
    | throw <| IO.userError s!"missing module origin for {{claimName}}"
  let claimMod := originEnv.header.moduleNames[claimModIdx]!
  unless claimMod == `{claim_module} do
    throw <| IO.userError s!"expected {{claimName}} in {claim_module}, got {{claimMod}}"
  unless claimCi.type == .sort .zero do
    throw <| IO.userError s!"expected {{claimName}} to have type Prop"
  let some claimVal := claimCi.value? true
    | throw <| IO.userError s!"missing body for {{claimName}}"
  let bodyConsts := collectExprConsts [claimVal]
  for req in reqConsts do
    unless bodyConsts.contains req do
      throw <| IO.userError s!"claim {{claimName}} body must reference {{req}}"
  let some proofCi := replayed.find? proofName
    | throw <| IO.userError s!"missing required canary theorem {{proofName}}"
  unless proofCi matches .thmInfo _ do
    throw <| IO.userError s!"expected {{proofName}} to be a theorem"
  unless proofCi.levelParams.isEmpty do
    throw <| IO.userError s!"theorem {{proofName}} must have no universe parameters"
  unless canaryOrigins.get? proofName == some `{proof_module} do
    throw <| IO.userError s!"expected {{proofName}} in {proof_module}"
  let some proofModIdx := originEnv.getModuleIdxFor? proofName
    | throw <| IO.userError s!"missing module origin for {{proofName}}"
  let proofMod := originEnv.header.moduleNames[proofModIdx]!
  unless proofMod == `{proof_module} do
    throw <| IO.userError s!"expected {{proofName}} in {proof_module}, got {{proofMod}}"
  unless proofCi.type == .const claimName [] do
    throw <| IO.userError s!"theorem {{proofName}} must prove {{claimName}} directly"

private def verifyWitness (originEnv : Environment)
    (canaryOrigins : Std.HashMap Name Name)
    (replayed : Kernel.Environment)
    (witnessName : Name) (reqConsts : List Name) : IO Unit := do
  if reqConsts.isEmpty then
    throw <| IO.userError s!"empty required constants list for witness {{witnessName}}"
  let some ci := replayed.find? witnessName
    | throw <| IO.userError s!"missing refinement witness theorem {{witnessName}}"
  unless ci matches .thmInfo _ do
    throw <| IO.userError s!"expected {{witnessName}} to be a theorem"
  unless ci.levelParams.isEmpty do
    throw <| IO.userError s!"witness {{witnessName}} must have no universe parameters"
  unless canaryOrigins.get? witnessName == some `{proof_module} do
    throw <| IO.userError s!"expected {{witnessName}} in {proof_module}"
  let some wModIdx := originEnv.getModuleIdxFor? witnessName
    | throw <| IO.userError s!"missing module origin for {{witnessName}}"
  let wMod := originEnv.header.moduleNames[wModIdx]!
  unless wMod == `{proof_module} do
    throw <| IO.userError s!"expected {{witnessName}} in {proof_module}, got {{wMod}}"
  let typeConsts := collectExprConsts [ci.type]
  for req in reqConsts do
    unless typeConsts.contains req do
      throw <| IO.userError s!"witness {{witnessName}} type must reference {{req}}"

def main (args : List String) : IO Unit := do
  let sp : SearchPath := args.map System.FilePath.mk
  searchPathRef.set sp
  let baseImports : Array Import := #[{base_imps_block}]
  let baseEnv ←
    if baseImports.isEmpty then
      mkEmptyEnvironment
    else
      importModules baseImports {{}} (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let canaryImports : Array Import := #[{canary_imps_block}]
  let fullEnv ← importModules canaryImports {{}} (trustLevel := 0) (plugins := #[]) (loadExts := false) (level := .private)
  let mut canaryMods : NameSet := {{}}
  for cm in [{canary_mods_block}] do
    canaryMods := canaryMods.insert cm
  let (replayMap, canaryOrigins) ← validateAndCollectCanaryReplay baseEnv fullEnv canaryMods
  let replayedKernel ← Lean.Kernel.Environment.replay replayMap baseEnv.toKernelEnv
  for (name, _) in replayMap.toList do
    unless (replayedKernel.find? name).isSome do
      throw <| IO.userError s!"kernel replay omitted declaration {{name}}"
  let specs : List (Name × Name × List Name) := [
{specs_block}
  ]
  let mut roots : List Name := []
  for (claimName, proofName, reqConsts) in specs do
    verifyCanary fullEnv canaryOrigins replayedKernel claimName proofName reqConsts
    roots := claimName :: proofName :: roots
  let witnesses : List (Name × List Name) := [
{witness_block}
  ]
  for (wName, wReqs) in witnesses do
    verifyWitness fullEnv canaryOrigins replayedKernel wName wReqs
    roots := wName :: roots
  let mut vendorMods : NameSet := {{}}
  for m in fullEnv.header.moduleNames do
    if (`Miri).isPrefixOf m then
      vendorMods := vendorMods.insert m
  let allAxioms ← checkConstantTree fullEnv replayedKernel roots vendorMods
  IO.println s!"PASS: replayed and verified {{specs.length}} Pass 2 canary claims/proofs and {{witnesses.length}} refinement witnesses (axioms={{allAxioms.toList}})"
"""


def _run_kernel_probe(
    *,
    lean_bin: Path,
    lean_sysroot: Path,
    search_paths: Sequence[Path],
    canary_specs: Sequence[tuple[str, str, Sequence[str]]],
    witness_specs: Sequence[tuple[str, Sequence[str]]],
    claim_module: str,
    proof_module: str,
    canary_modules: Sequence[str],
    base_imports: Sequence[str],
    allowed_import_prefixes: Sequence[str],
    allowed_exact_imports: Sequence[str],
    forbidden_import_prefixes: Sequence[str],
    sandbox: _LeanSandbox | None,
    host_tmp_root: Path,
) -> str:
    """Execute Stage-3 fresh kernel replay and constant-cone probe."""
    probe_dir = (host_tmp_root / "probe").resolve()
    probe_dir.mkdir(parents=True, exist_ok=True)
    probe_path = probe_dir / "verify_pass2_canaries.lean"
    probe_path.write_text(
        _build_kernel_probe_lean_source(
            canary_specs=canary_specs,
            witness_specs=witness_specs,
            claim_module=claim_module,
            proof_module=proof_module,
            canary_modules=canary_modules,
            base_imports=base_imports,
            allowed_import_prefixes=allowed_import_prefixes,
            allowed_exact_imports=allowed_exact_imports,
            forbidden_import_prefixes=forbidden_import_prefixes,
        ),
        encoding="utf-8",
    )
    sysroot_lean_lib = lean_sysroot / "lib/lean"
    full_search_paths = [sysroot_lean_lib, *dict.fromkeys(search_paths)]
    res = _run_lean_command(
        [
            str(lean_bin),
            "-M8192",
            "--run",
            str(probe_path),
            *[str(p) for p in full_search_paths],
        ],
        sandbox=sandbox,
        lean_sysroot=lean_sysroot,
        lean_paths=full_search_paths,
        ro=[lean_sysroot, probe_dir, *search_paths],
        rw=[],
        host_tmp_root=host_tmp_root,
        timeout=600.0,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"Lean kernel canary probe failed (rc={res.returncode}):\n"
            f"{res.stdout}\n{res.stderr}"
        )
    return res.stdout.strip()


def verify_canary_closure_with_lean(
    *,
    lean_bin: Path,
    canary_sources: dict[str, tuple[Path, Path]],
    dep_sources: dict[str, tuple[str, Path, Path]],
    canary_specs: Sequence[tuple[str, str, Sequence[str]]] = CANARY_SPECS,
    witness_specs: Sequence[tuple[str, Sequence[str]]] = WITNESS_SPECS,
    claim_module: str = "Pass2CanaryClaims",
    proof_module: str = "Pass2CanaryProofs",
    allowed_import_prefixes: Sequence[str] = ALLOWED_IMPORT_PREFIXES,
    allowed_exact_imports: Sequence[str] = ALLOWED_EXACT_IMPORTS,
    forbidden_import_prefixes: Sequence[str] = FORBIDDEN_IMPORT_PREFIXES,
    miri_cache_dir: Path | None = None,
    pin_json_path: Path | None = None,
    repo_root: Path | None = None,
    jobs: int = 1,
    allow_unsandboxed: bool = False,
) -> str:
    """Run sandboxed compile-environment preflight, build, kernel replay, and cone check."""
    if allow_unsandboxed and os.environ.get("ANNEAL_CI_STRICT") == "1":
        raise RuntimeError("--allow-unsandboxed is forbidden under ANNEAL_CI_STRICT=1")
    lean_bin_resolved = lean_bin.resolve()
    lean_sysroot = lean_bin_resolved.parent.parent
    sandbox = None if allow_unsandboxed else _LeanSandbox.probe()

    all_sources: dict[str, tuple[str, Path, Path]] = {
        mod: (role, src_root.resolve(), fp.resolve())
        for mod, (role, src_root, fp) in dep_sources.items()
    }
    for mod, (src_root, fp) in canary_sources.items():
        if mod in all_sources:
            raise RuntimeError(f"duplicate module {mod} across source trees")
        all_sources[mod] = ("canaries", src_root.resolve(), fp.resolve())

    needed: set[str] = set()
    imports_map: dict[str, list[str]] = {}
    stack = sorted(canary_sources)
    while stack:
        mod = stack.pop()
        if mod in needed or mod not in all_sources:
            continue
        needed.add(mod)
        _role, _src_root, fp = all_sources[mod]
        _has_pre, imps = _parse_imports(fp)
        imports_map[mod] = imps
        for imp in imps:
            if imp in all_sources and imp not in needed:
                stack.append(imp)

    canary_mods_ordered = sorted(canary_sources)
    for m in canary_mods_ordered:
        for imp in imports_map.get(m, []):
            if not _is_allowed_canary_import(
                imp,
                allowed_prefixes=allowed_import_prefixes,
                exact_imports=allowed_exact_imports,
                forbidden_prefixes=forbidden_import_prefixes,
            ):
                raise RuntimeError(f"{m}: disallowed import `{imp}`")
    base_imports = sorted(
        {
            imp
            for m in canary_mods_ordered
            for imp in imports_map.get(m, [])
            if imp not in canary_sources
        }
    )

    with tempfile.TemporaryDirectory(prefix="anneal-pass2-canaries-") as tmp:
        tmp_path = Path(tmp).resolve()
        trusted_lib = tmp_path / "trusted-lib"
        miri_lib = tmp_path / "miri-lib"
        theory_lib = tmp_path / "theory-lib"
        canaries_lib = tmp_path / "canaries-lib"
        for d in (trusted_lib, miri_lib, theory_lib, canaries_lib):
            d.mkdir(parents=True, exist_ok=True)

        skip_compiled = _stage_verified_miri_cache(
            pin_json_path,
            miri_lib,
            miri_cache_dir,
            imports_map=imports_map,
            repo_root=repo_root,
        )

        roles_cfg: dict[str, tuple[str, Path, Path, Path, list[Path], int, bool]] = {}
        for mod in needed:
            role, src_root, src_path = all_sources[mod]
            if role == "trusted":
                roles_cfg[mod] = (
                    role, src_root, src_path, trusted_lib, [trusted_lib], 2048, True
                )
            elif role == "vendor":
                roles_cfg[mod] = (
                    role, src_root, src_path, miri_lib, [miri_lib], 2048, False
                )
            elif role == "corr_trusted":
                roles_cfg[mod] = (
                    role,
                    src_root,
                    src_path,
                    trusted_lib,
                    [trusted_lib, miri_lib],
                    4096,
                    False,
                )
            elif role == "theory":
                roles_cfg[mod] = (
                    role,
                    src_root,
                    src_path,
                    theory_lib,
                    [trusted_lib, theory_lib],
                    2048,
                    True,
                )
            elif role == "corr_theory":
                roles_cfg[mod] = (
                    role,
                    src_root,
                    src_path,
                    theory_lib,
                    [trusted_lib, miri_lib, theory_lib],
                    4096,
                    True,
                )
            else:  # canaries
                roles_cfg[mod] = (
                    role,
                    src_root,
                    src_path,
                    canaries_lib,
                    [trusted_lib, miri_lib, theory_lib, canaries_lib],
                    4096,
                    True,
                )

        # Stage 1: compile dependency closure (CLI defaults --jobs <= 3 for
        # 16 GiB hosts; callers on larger runners may pass a higher bounded
        # --jobs value).
        dep_mods = {m for m in needed if roles_cfg[m][0] != "canaries"}
        dep_levels = _topo_levels(dep_mods, imports_map)
        pass2_workers = max(1, jobs)
        _compile_levels(
            dep_levels,
            lean_bin=lean_bin_resolved,
            lean_sysroot=lean_sysroot,
            roles=roles_cfg,
            skip_compiled=skip_compiled,
            workers=pass2_workers,
            sandbox=sandbox,
            host_tmp_root=tmp_path,
        )

        # Stage 2: per-level compile-environment parser preflight (with full
        # compiled dep_mods + prior canary `.olean`s, lexical scope tracking,
        # and scoped-extension rejection) immediately before compiling each
        # relocated canary module.
        canary_only_mods = {m for m in needed if roles_cfg[m][0] == "canaries"}
        canary_levels = _topo_levels(canary_only_mods, imports_map)
        canary_search_paths = [trusted_lib, miri_lib, theory_lib, canaries_lib]
        for level in canary_levels:
            _run_parser_preflight(
                lean_bin=lean_bin_resolved,
                lean_sysroot=lean_sysroot,
                canary_sources={m: canary_sources[m][1].resolve() for m in level},
                allowed_import_prefixes=allowed_import_prefixes,
                allowed_exact_imports=allowed_exact_imports,
                forbidden_import_prefixes=forbidden_import_prefixes,
                sandbox=sandbox,
                host_tmp_root=tmp_path,
                search_paths=canary_search_paths,
                use_header_imports=True,
            )
            _compile_levels(
                [level],
                lean_bin=lean_bin_resolved,
                lean_sysroot=lean_sysroot,
                roles=roles_cfg,
                skip_compiled=set(),
                workers=1,
                sandbox=sandbox,
                host_tmp_root=tmp_path,
            )

        # Stage 3: load `.olean`s at trustLevel=0, replay, and audit cone.
        return _run_kernel_probe(
            lean_bin=lean_bin_resolved,
            lean_sysroot=lean_sysroot,
            search_paths=[trusted_lib, miri_lib, theory_lib, canaries_lib],
            canary_specs=canary_specs,
            witness_specs=witness_specs,
            claim_module=claim_module,
            proof_module=proof_module,
            canary_modules=canary_mods_ordered,
            base_imports=base_imports,
            allowed_import_prefixes=allowed_import_prefixes,
            allowed_exact_imports=allowed_exact_imports,
            forbidden_import_prefixes=forbidden_import_prefixes,
            sandbox=sandbox,
            host_tmp_root=tmp_path,
        )


def run_lean_verification(
    repo_root: Path,
    lean_bin: Path,
    miri_cache_dir: Path | None,
    jobs: int,
    *,
    allow_unsandboxed: bool = False,
) -> str:
    """Compile minimal Pass 2 canary closure and verify kernel proofs/axioms."""
    repo_root = repo_root.resolve()
    trusted_root = repo_root / "trusted/lean"
    corr_trusted_root = repo_root / "trusted/correspondence"
    theory_root = repo_root / "theory"
    corr_theory_root = repo_root / "correspondence"
    vendor_root = repo_root / "vendor/lean-miri"
    canaries_root = repo_root / "ci/fixtures/canaries"

    dep_sources: dict[str, tuple[str, Path, Path]] = {}
    for role, root_dir, allow_prefix in (
        ("trusted", trusted_root, None),
        ("corr_trusted", corr_trusted_root, None),
        ("theory", theory_root, None),
        ("corr_theory", corr_theory_root, None),
        ("vendor", vendor_root, "Miri"),
    ):
        for mod, fp in _discover_modules(root_dir, allow_prefix=allow_prefix).items():
            if mod in dep_sources:
                raise RuntimeError(f"duplicate module {mod} across source trees")
            dep_sources[mod] = (role, root_dir, fp)

    canary_sources = {
        mod: (canaries_root, fp)
        for mod, fp in _discover_modules(canaries_root).items()
    }
    return verify_canary_closure_with_lean(
        lean_bin=lean_bin,
        canary_sources=canary_sources,
        dep_sources=dep_sources,
        miri_cache_dir=miri_cache_dir,
        pin_json_path=repo_root / "vendor/lean-miri/UPSTREAM_PIN.json",
        repo_root=repo_root,
        jobs=jobs,
        allow_unsandboxed=allow_unsandboxed,
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to the Anneal repository root.",
    )
    ap.add_argument(
        "--check-static",
        action="store_true",
        help="Run static hygiene, anti-drift, and CI wiring checks.",
    )
    ap.add_argument(
        "--lean",
        type=Path,
        default=None,
        help="Path to the pinned Lean binary for full compile and kernel verification.",
    )
    ap.add_argument(
        "--miri-cache-dir",
        type=Path,
        default=None,
        help="Optional prebuilt vendor/lean-miri .olean cache verified against UPSTREAM_PIN.json.",
    )
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(3, os.cpu_count() or 1),
        help="Maximum parallel Lean workers for dependency compilation.",
    )
    ap.add_argument(
        "--allow-unsandboxed",
        action="store_true",
        help="Allow running Lean without bubblewrap (local debug only).",
    )
    args = ap.parse_args(argv)
    repo_root = args.repo_root.resolve()

    check_wiring = bool(args.check_static or args.lean is None)
    errors = check_static_invariants(repo_root, check_wiring=check_wiring)
    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    mode_desc = "and CI wiring" if check_wiring else "(closure mode)"
    print(
        f"PASS (static): verified {len(CANARY_SPECS)} Pass 2 canary specs, "
        f"{len(WITNESS_THEOREMS)} witness theorems, TCB isolation {mode_desc}"
    )

    if args.lean is not None:
        if not args.lean.is_file():
            print(f"ERROR: Lean binary not found: {args.lean}", file=sys.stderr)
            return 1
        try:
            summary = run_lean_verification(
                repo_root,
                args.lean,
                args.miri_cache_dir,
                args.jobs,
                allow_unsandboxed=args.allow_unsandboxed,
            )
        except Exception as exc:  # noqa: BLE001
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        print(summary)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
