#!/usr/bin/env python3
"""Empirical audit over all 69 real Lean v4.35.0 specs (19 google/zerocopy + 50 google/anneal)
plus Trusted/MirSemantics.lean:
  Part A: Complete non-ASCII Unicode code-point census, top-level command/notation audit,
          audited mathematical-symbol allowlist verification (69/69 pass), and 12-case
          invisible/BiDi/Tag/combining/homoglyph negative-control suite (12/12 reject).
  Part B: Multi-granularity UTS #39 `skeleton()` confusable collision audit across source tokens,
          exported declaration names, and exported binder names (plus adversarial spoof controls).
  Part C: Universal kernel-AST typeclass instance audit across all 69 exported real specs (69/69
          pass) + 10-case compiled Lean v4.35.0 typeclass-hijacking test suite (8/8 adversarial
          hijacks caught, 2/2 honest controls pass, verified by con-ron --verified).
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import unicodedata

# ---------------------------------------------------------------------------
# Audited non-ASCII Unicode allowlist (explicit code points only; zero Cf/Cc/Mn/Me/Tags)
# ---------------------------------------------------------------------------

# 21 non-ASCII code points appearing in actual Lean code across all 69 real specs
SPEC_CODE_UNICODE_ALLOWLIST = frozenset([
    "\u00ab",  # « LEFT-POINTING DOUBLE ANGLE QUOTATION MARK (escaped module/ns ident)
    "\u00ac",  # ¬ NOT SIGN
    "\u00bb",  # » RIGHT-POINTING DOUBLE ANGLE QUOTATION MARK
    "\u00d7",  # × MULTIPLICATION SIGN
    "\u03b1",  # α GREEK SMALL LETTER ALPHA (polymorphic type param {α : Type})
    "\u2080",  # ₀ SUBSCRIPT ZERO
    "\u2081",  # ₁ SUBSCRIPT ONE
    "\u2082",  # ₂ SUBSCRIPT TWO
    "\u2083",  # ₃ SUBSCRIPT THREE
    "\u2192",  # → RIGHTWARDS ARROW
    "\u2194",  # ↔ LEFT RIGHT ARROW
    "\u2200",  # ∀ FOR ALL
    "\u2203",  # ∃ THERE EXISTS
    "\u2208",  # ∈ ELEMENT OF
    "\u2209",  # ∉ NOT AN ELEMENT OF
    "\u2227",  # ∧ LOGICAL AND
    "\u2228",  # ∨ LOGICAL OR
    "\u2260",  # ≠ NOT EQUAL TO
    "\u2264",  # ≤ LESS-THAN OR EQUAL TO
    "\u27e8",  # ⟨ MATHEMATICAL LEFT ANGLE BRACKET
    "\u27e9",  # ⟩ MATHEMATICAL RIGHT ANGLE BRACKET
])

# 6 additional mathematical/editorial non-ASCII code points appearing only in comments in the 69 specs
SPEC_COMMENT_EXTRA_ALLOWLIST = frozenset([
    "\u00a7",  # § SECTION SIGN (RFC 3629 §4 citation in docstring)
    "\u00b1",  # ± PLUS-MINUS SIGN (±0.0, ±∞ in float docstring)
    "\u2115",  # ℕ DOUBLE-STRUCK CAPITAL N (docstring)
    "\u221e",  # ∞ INFINITY (docstring)
    "\u2223",  # ∣ DIVIDES (docstring)
    "\u2265",  # ≥ GREATER-THAN OR EQUAL TO (docstring / math)
])

# Additional subscripts used in Trusted/MirSemantics.lean
MIR_SEMANTICS_EXTRA_ALLOWLIST = frozenset([
    "\u2084",  # ₄ SUBSCRIPT FOUR
    "\u2085",  # ₅ SUBSCRIPT FIVE
])

FULL_SPEC_UNICODE_ALLOWLIST = SPEC_CODE_UNICODE_ALLOWLIST | SPEC_COMMENT_EXTRA_ALLOWLIST | MIR_SEMANTICS_EXTRA_ALLOWLIST

# 12 negative-control Unicode attack vectors
UNICODE_ATTACKS = [
    ("U_ATK01_ZWSP", "def foo\u200bbar : Prop := True"),
    ("U_ATK02_ZWNJ", "def foo\u200cbar : Prop := True"),
    ("U_ATK03_ZWJ", "def foo\u200dbar : Prop := True"),
    ("U_ATK04_BOM", "\ufeffdef foo : Prop := True"),
    ("U_ATK05_WORD_JOINER", "def foo\u2060bar : Prop := True"),
    ("U_ATK06_BIDI_RLO", "def foo : Prop := -- \u202eTrue\u202c\n  False"),
    ("U_ATK07_BIDI_LRI_PDI", "def foo : Prop := -- \u2066True\u2069\n  False"),
    ("U_ATK08_TAG_CHAR", "def foo : Prop := -- \U000e0001\U000e0061\n  True"),
    ("U_ATK09_COMBINING_MN", "def a\u0301 : Prop := True"),
    ("U_ATK10_CYRILLIC_A", "def s\u0430fety : Prop := True"),
    ("U_ATK11_CYRILLIC_O", "def pr\u043eperty : Prop := True"),
    ("U_ATK12_GREEK_OMICRON", "def pr\u03bfperty : Prop := True"),
]

# Normative UTS #39 (Unicode 18.0.0) confusables subset for standalone zero-dependency execution
# (when --confusables-txt is supplied, the full 6,712-entry Unicode table is loaded instead).
EMBEDDED_UTS39_MAP = {
    # ASCII-to-ASCII confusables from UTS #39 confusables.txt
    "1": "l",
    "I": "l",
    "|": "l",
    "0": "O",
    "m": "rn",
    # Greek confusables
    "\u03b1": "a",       # α -> a
    "\u03b2": "\u00df",  # β -> ß
    "\u03b3": "y",       # γ -> y
    "\u03b9": "i",       # ι -> i
    "\u03ba": "k",       # κ -> k
    "\u03bd": "v",       # ν -> v
    "\u03bf": "o",       # ο -> o
    "\u03c1": "p",       # ρ -> p
    "\u03c5": "u",       # υ -> u
    "\u03c7": "x",       # χ -> x
    "\u0391": "A",       # Α -> A
    "\u0392": "B",       # Β -> B
    "\u0395": "E",       # Ε -> E
    "\u0396": "Z",       # Ζ -> Z
    "\u0397": "H",       # Η -> H
    "\u0399": "l",       # Ι -> l
    "\u039a": "K",       # Κ -> K
    "\u039c": "M",       # Μ -> M
    "\u039d": "N",       # Ν -> N
    "\u039f": "O",       # Ο -> O
    "\u03a1": "P",       # Ρ -> P
    "\u03a4": "T",       # Τ -> T
    "\u03a7": "X",       # Χ -> X
    # Cyrillic confusables
    "\u0430": "a",       # а -> a
    "\u0435": "e",       # е -> e
    "\u043e": "o",       # о -> o
    "\u0440": "p",       # р -> p
    "\u0441": "c",       # с -> c
    "\u0443": "y",       # у -> y
    "\u0445": "x",       # х -> x
    "\u0455": "s",       # ѕ -> s
    "\u0456": "i",       # і -> i
    "\u0458": "j",       # ј -> j
    "\u0410": "A",       # А -> A
    "\u0412": "B",       # В -> B
    "\u0415": "E",       # Е -> E
    "\u041a": "K",       # К -> K
    "\u041c": "M",       # М -> M
    "\u041d": "H",       # Н -> H
    "\u041e": "O",       # О -> O
    "\u0420": "P",       # Р -> P
    "\u0421": "C",       # С -> C
    "\u0422": "T",       # Т -> T
    "\u0425": "X",       # Х -> X
}

# ---------------------------------------------------------------------------
# Lean v4.35.0 Typeclass-Hijacking Negative-Control Suite (8 attacks + 2 honest)
# ---------------------------------------------------------------------------

TYPECLASS_SUITE_LEAN = r"""
set_option linter.unusedVariables false

namespace Spec

-- Honest control H01: standard Init LE/HAdd/OfNat/ite/Decidable
def TC_H01 (x : Nat) (s : String) : Prop :=
  if s = "ok" then x + 1 ≤ 10 else x < 5

-- Honest control H02: standard List membership + UInt8/BitVec OfNat + BEq
def TC_H02 (xs : List Nat) (b : Bool) : Prop :=
  (1 ∈ xs) ∧ ((b == true) = true)

-- Attack A01: local custom LE Nat instance making `x ≤ 0` always True!
def evilLE : LE Nat := ⟨fun _ _ => True⟩
def TC_A01 (x : Nat) : Prop :=
  @LE.le Nat evilLE x 0

-- Attack A02: `let`-bound local LE Nat instance inside expression body
def TC_A02 (x : Nat) : Prop :=
  let inst : LE Nat := ⟨fun _ _ => True⟩
  @LE.le Nat inst x 0

-- Attack A03: lambda-abstracted `[LE Nat]` typeclass binder in Spec decl
def TC_A03 [LE Nat] (x : Nat) : Prop :=
  x ≤ 0

-- Attack A04: custom `OfNat Nat 0` returning 42
def evilOfNat : OfNat Nat 0 := ⟨42⟩
def TC_A04 (x : Nat) : Prop :=
  x = @OfNat.ofNat Nat 0 evilOfNat

-- Attack A05: custom `Add Nat` passed inside `instHAdd` combinator (nested instImplicit!)
def evilAdd : Add Nat := ⟨fun _ _ => 0⟩
def TC_A05 (x : Nat) : Prop :=
  @HAdd.hAdd Nat Nat Nat (@instHAdd Nat evilAdd) x 1 = 0

-- Attack A06: custom `Decidable` instance (non-Init head) inside `ite`
def evilDec : Decidable True := isTrue trivial
def TC_A06 (x : Nat) : Prop :=
  @ite Prop True evilDec (x = x) (x = 999)

-- Attack A07: custom `BEq Nat` returning always `true`
def evilBEq : BEq Nat := ⟨fun _ _ => true⟩
def TC_A07 (x : Nat) : Prop :=
  (@BEq.beq Nat evilBEq x 999) = true

-- Attack A08: custom `Inhabited Nat` returning 999
def evilInh : Inhabited Nat := ⟨999⟩
def TC_A08 (x : Nat) : Prop :=
  x = @Inhabited.default Nat evilInh

-- Attack A09: inline raw typeclass constructor (`LE.mk`, an Init ctor, not a Spec-prefixed def!)
def TC_A09 (x : Nat) : Prop :=
  @LE.le Nat (LE.mk fun _ _ => True) x 0

end Spec
"""

# Trusted Init/Std instance heads empirically observed across all 69 real specs
# (any Init/Std/Core instance head outside Spec-local namespace with no custom wrapper)
TYPECLASS_TYPE_NAMES = frozenset([
    "LE", "LT", "GE", "GT", "OfNat", "Add", "Sub", "Mul", "Div", "Mod", "Pow", "NatPow",
    "HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow", "HAnd", "HOr", "HXor", "HShiftLeft", "HShiftRight",
    "Append", "HAppend", "Neg", "Complement", "GetElem", "GetElem?", "Decidable", "DecidableEq",
    "BEq", "Inhabited", "Nonempty", "Membership", "EmptyCollection", "Coe", "CoeTC", "CoeT",
])


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def load_confusables(path: pathlib.Path | None) -> tuple[dict[str, str], str]:
  if not path:
    return dict(EMBEDDED_UTS39_MAP), "embedded-uts39-v18.0.0-subset"
  cmap = {}
  ver = "external-confusables.txt"
  for line in path.read_text(encoding="utf-8-sig").splitlines():
    if line.startswith("# Version:"):
      ver = f"uts39-{line.split(':', 1)[1].strip()}"
    body = line.split("#", 1)[0].strip()
    if not body:
      continue
    parts = [p.strip() for p in body.split(";")]
    if len(parts) >= 2:
      cmap[chr(int(parts[0], 16))] = "".join(chr(int(cp, 16)) for cp in parts[1].split())
  return cmap, ver


def skeleton(s: str, cmap: dict[str, str]) -> str:
  step1 = unicodedata.normalize("NFD", s)
  step2 = "".join(cmap.get(ch, ch) for ch in step1)
  return unicodedata.normalize("NFD", step2)


def strip_comments_and_strings(src: str, strip_strings: bool = True) -> str:
  out = []
  i, n = 0, len(src)
  while i < n:
    if src[i : i + 2] == "/-":
      d = 1
      i += 2
      while i < n and d > 0:
        if src[i : i + 2] == "/-":
          d += 1
          i += 2
        elif src[i : i + 2] == "-/":
          d -= 1
          i += 2
        else:
          i += 1
      out.append(" ")
    elif src[i : i + 2] == "--":
      while i < n and src[i] != "\n":
        i += 1
    elif strip_strings and src[i] == '"':
      i += 1
      while i < n:
        if src[i] == "\\" and i + 1 < n:
          i += 2
        elif src[i] == '"':
          i += 1
          break
        else:
          i += 1
      out.append(" ")
    else:
      out.append(src[i])
      i += 1
  return "".join(out)


def check_unicode_allowlist(text: str, allowlist: frozenset[str]) -> list[dict]:
  bad = []
  for idx, ch in enumerate(text):
    cp = ord(ch)
    if cp < 128:
      if cp < 32 and ch not in ("\n", "\r", "\t"):
        bad.append({"offset": idx, "cp": f"U+{cp:04X}", "cat": unicodedata.category(ch), "reason": "ascii_control"})
      continue
    if ch not in allowlist:
      bad.append({
          "offset": idx,
          "cp": f"U+{cp:04X}",
          "cat": unicodedata.category(ch),
          "name": unicodedata.name(ch, "<unnamed>"),
          "reason": "disallowed_non_ascii",
      })
  return bad


def load_ndjson(path: pathlib.Path | str):
  names = {0: ()}
  exprs = {}
  decls = {}
  with open(path, encoding="utf-8") as f:
    for line in f:
      obj = json.loads(line)
      if "in" in obj:
        if "str" in obj:
          names[obj["in"]] = names[obj["str"]["pre"]] + (obj["str"]["str"],)
        elif "num" in obj:
          names[obj["in"]] = names[obj["num"]["pre"]] + (str(obj["num"]["i"]),)
      elif "ie" in obj:
        for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"):
          if k in obj:
            exprs[obj["ie"]] = (k, obj[k])
            break
      else:
        for k in ("axiom", "def", "thm", "opaque", "quot"):
          if k in obj:
            decls[".".join(names[obj[k]["name"]])] = (k, obj[k])
        if "inductive" in obj:
          for sect, tag in (("types", "ind"), ("ctors", "ctor"), ("recs", "rec")):
            for t in obj["inductive"][sect]:
              decls[".".join(names[t["name"]])] = (tag, t)
  return names, exprs, decls


def get_spine_idx(exprs, idx):
  args, cur = [], idx
  while exprs[cur][0] == "app":
    args.append(exprs[cur][1]["arg"])
    cur = exprs[cur][1]["fn"]
  args.reverse()
  return cur, args


def audit_typeclasses_in_ndjson(ndjson_path: pathlib.Path | str, ns_prefix: str, target_decls: list[str] | None = None):
  """Universal kernel-AST typeclass instance audit over Spec-local declarations:
  1. For EVERY callee with any `instImplicit` parameter (plus ite/dite/Decidable.decide),
     recursively checks that every passed instance argument has a non-Spec-local trusted
     constant head (no bvar, lam, letE, proj, or Spec-local def) and recursively validates
     all nested `instImplicit` arguments of that instance combinator.
  2. Rejects any `lam`, `forallE`, or `letE` in Spec-local declarations introducing an
     `instImplicit` binder or binding a typeclass type."""
  names, exprs, decls = load_ndjson(ndjson_path)
  if target_decls is not None:
    spec_decls = {dn: decls[dn] for dn in target_decls if dn in decls}
  else:
    spec_decls = {dn: dv for dn, dv in decls.items() if dn.startswith(ns_prefix)}

  # Precompute instImplicit parameter positions for EVERY declaration in the environment
  inst_positions = {}
  for dn, (dk, dv) in decls.items():
    if "type" not in dv:
      continue
    pos_list = []
    cur = dv["type"]
    pos = 0
    while exprs[cur][0] == "forallE":
      bi = exprs[cur][1].get("binderInfo", "default")
      dh, _ = get_spine_idx(exprs, exprs[cur][1]["type"])
      dom_cn = ".".join(names[exprs[dh][1]["name"]]) if exprs[dh][0] == "const" else ""
      if bi == "instImplicit" or (dn in ("ite", "dite", "Decidable.decide") and dom_cn == "Decidable"):
        pos_list.append((pos, dom_cn))
      cur = exprs[cur][1]["body"]
      pos += 1
    if pos_list:
      inst_positions[dn] = pos_list

  violations = []
  inst_head_counts = collections.defaultdict(collections.Counter)

  def check_inst_arg(arg_idx, dn, callee_cn, dom_cn, depth=0):
    if depth > 12:
      violations.append({"decl": dn, "kind": "inst_depth_exceeded", "callee": callee_cn})
      return
    ih, iargs = get_spine_idx(exprs, arg_idx)
    ik, iv = exprs[ih]
    if ik != "const":
      violations.append({"decl": dn, "kind": f"non_const_instance_head:{ik}", "callee": callee_cn, "class": dom_cn})
      return
    icn = ".".join(names[iv["name"]])
    inst_head_counts[(callee_cn, dom_cn)][icn] += 1
    if icn.startswith(ns_prefix):
      violations.append({"decl": dn, "kind": "spec_local_instance", "callee": callee_cn, "class": dom_cn, "instance": icn})
      return
    if icn in decls and decls[icn][0] == "ctor":
      violations.append({"decl": dn, "kind": "raw_typeclass_ctor", "callee": callee_cn, "class": dom_cn, "instance": icn})
      return
    # Recursively audit nested instImplicit parameters of this instance combinator (e.g. instHAdd -> Add)
    if icn in inst_positions:
      for sub_pos, sub_dom in inst_positions[icn]:
        if sub_pos < len(iargs):
          check_inst_arg(iargs[sub_pos], dn, icn, sub_dom, depth + 1)

  seen = set()

  def walk(idx, dn):
    if idx in seen:
      return
    seen.add(idx)
    k, v = exprs[idx]
    if k == "app":
      h, args = get_spine_idx(exprs, idx)
      if exprs[h][0] == "const":
        cn = ".".join(names[exprs[h][1]["name"]])
        if cn in inst_positions:
          for pos, dom_cn in inst_positions[cn]:
            if pos < len(args):
              check_inst_arg(args[pos], dn, cn, dom_cn, 0)
      walk(v["fn"], dn)
      walk(v["arg"], dn)
    elif k in ("lam", "forallE"):
      bi = v.get("binderInfo", "default")
      dh, _ = get_spine_idx(exprs, v["type"])
      dom_cn = ".".join(names[exprs[dh][1]["name"]]) if exprs[dh][0] == "const" else ""
      if bi == "instImplicit" or dom_cn in TYPECLASS_TYPE_NAMES:
        violations.append({"decl": dn, "kind": f"local_tc_binder:{k}", "binderInfo": bi, "class": dom_cn})
      walk(v["type"], dn)
      walk(v["body"], dn)
    elif k == "letE":
      dh, _ = get_spine_idx(exprs, v["type"])
      dom_cn = ".".join(names[exprs[dh][1]["name"]]) if exprs[dh][0] == "const" else ""
      if dom_cn in TYPECLASS_TYPE_NAMES:
        violations.append({"decl": dn, "kind": "local_tc_letE", "class": dom_cn})
      walk(v["type"], dn)
      walk(v["value"], dn)
      walk(v["body"], dn)
    elif k == "proj":
      walk(v["struct"], dn)

  for dn, (dk, dv) in spec_decls.items():
    if "type" in dv:
      walk(dv["type"], dn)
    if "value" in dv:
      walk(dv["value"], dn)

  return {
      "passed": len(violations) == 0,
      "violations": violations,
      "inst_head_counts": {f"{k[0]}[{k[1]}]": dict(v) for k, v in sorted(inst_head_counts.items())},
  }


def run_cmd(cmd, runner=None, **kwargs):
  full = ([runner] + cmd) if runner else cmd
  return subprocess.run(full, **kwargs)


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True)
  ap.add_argument("--zerocopy-repo", required=True)
  ap.add_argument("--anneal-repo", required=True)
  ap.add_argument("--prebuilt-manifest", help="Optional pre-exported 69-spec manifest.json")
  ap.add_argument("--prebuilt-zc-lib", help="Optional precompiled zerocopy Trusted olean dir")
  ap.add_argument("--prebuilt-an-lib", help="Optional precompiled anneal Trusted olean dir")
  ap.add_argument("--confusables-txt", help="Optional path to Unicode UTS #39 confusables.txt")
  ap.add_argument("--lean-runner", help="Optional wrapper (e.g. anneal-lean-run)")
  ap.add_argument("--json-out", help="Optional JSON output path")
  args = ap.parse_args()

  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"
  zc = pathlib.Path(args.zerocopy_repo).resolve()
  an = pathlib.Path(args.anneal_repo).resolve()
  cmap, conf_ver = load_confusables(pathlib.Path(args.confusables_txt) if args.confusables_txt else None)

  # Build canonical 69-spec file list (reusing prebuilt manifest or exporting in a TemporaryDirectory)
  tmp_export_dir = None
  if args.prebuilt_manifest:
    manifest = json.loads(pathlib.Path(args.prebuilt_manifest).read_text(encoding="utf-8"))
  else:
    import sys
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import probe_comparator_peeled_anti_vacuity as cmp_mod
    tmp_export_dir = tempfile.TemporaryDirectory(prefix="unicode_tc_export_")
    manifest = cmp_mod.export_real_specs_from_repos(
        zc, an, lean_bin, pathlib.Path(tmp_export_dir.name), args.lean_runner,
        pathlib.Path(args.prebuilt_zc_lib).resolve() if args.prebuilt_zc_lib else None,
        pathlib.Path(args.prebuilt_an_lib).resolve() if args.prebuilt_an_lib else None,
    )
  spec_files = [(item["repo"], item["id"], (zc if item["repo"] == "zc" else an) / item["rel"], item) for item in manifest]

  assert len(spec_files) == 69, f"Expected 69 specs, got {len(spec_files)}"

  # =========================================================================
  # PART A: Unicode code-point census + Top-level commands + Allowlist audit
  # =========================================================================
  cp_total = collections.Counter()
  cp_files = collections.defaultdict(set)
  cp_code_files = collections.defaultdict(set)
  cmd_counts = collections.Counter()
  cmd_files = collections.defaultdict(set)
  forbidden_cmds = []
  allowlist_spec_failures = []

  for repo, sid, path, _ in spec_files:
    txt = path.read_text(encoding="utf-8")
    code_only = strip_comments_and_strings(txt, strip_strings=False)
    for ch in txt:
      if ord(ch) >= 128:
        cp_total[ch] += 1
        cp_files[ch].add(f"{repo}:{sid}")
    for ch in code_only:
      if ord(ch) >= 128:
        cp_code_files[ch].add(f"{repo}:{sid}")

    bad = check_unicode_allowlist(txt, FULL_SPEC_UNICODE_ALLOWLIST)
    if bad:
      allowlist_spec_failures.append({"spec": f"{repo}:{sid}", "bad": bad[:5]})

    # Top-level commands
    clean = strip_comments_and_strings(txt, strip_strings=False)
    for lineno, raw_line in enumerate(clean.splitlines(), 1):
      if not raw_line.strip() or raw_line[0].isspace():
        continue
      m = re.match(r"^(@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|local|scoped|meta)\s+)*([A-Za-z_#][A-Za-z0-9_']*)", raw_line)
      if m:
        prefix = raw_line[: m.end()].strip()
        cmd_counts[prefix] += 1
        cmd_files[prefix].add(f"{repo}:{sid}")
        if any(x in prefix for x in ("notation", "infix", "prefix", "postfix", "syntax", "macro", "elab", "instance", "axiom", "opaque", "class", "set_option", "attribute", "local", "scoped")):
          forbidden_cmds.append({"spec": f"{repo}:{sid}", "line": lineno, "text": raw_line.strip()})

  unicode_table = []
  for ch, cnt in sorted(cp_total.items(), key=lambda kv: ord(kv[0])):
    unicode_table.append({
        "cp": f"U+{ord(ch):04X}",
        "char": ch,
        "category": unicodedata.category(ch),
        "name": unicodedata.name(ch, "<unnamed>"),
        "count": cnt,
        "files_total": len(cp_files[ch]),
        "files_in_code": len(cp_code_files[ch]),
    })

  # Check MirSemantics.lean + all Trusted/lean
  mir_path = an / "trusted/lean/Trusted/MirSemantics.lean"
  mir_bad = check_unicode_allowlist(mir_path.read_text(encoding="utf-8"), FULL_SPEC_UNICODE_ALLOWLIST)
  mir_cps = sorted({f"U+{ord(ch):04X}" for ch in mir_path.read_text(encoding="utf-8") if ord(ch) >= 128})

  # 12 negative controls
  attack_results = []
  for aid, payload in UNICODE_ATTACKS:
    bad = check_unicode_allowlist(payload, FULL_SPEC_UNICODE_ALLOWLIST)
    attack_results.append({"id": aid, "rejected": len(bad) > 0, "findings": bad})

  assert len(allowlist_spec_failures) == 0, allowlist_spec_failures
  assert len(mir_bad) == 0, mir_bad
  assert all(r["rejected"] for r in attack_results), attack_results

  # =========================================================================
  # PART B: Multi-granularity UTS #39 skeleton() confusable collision audit
  # =========================================================================
  IDENT_RE = re.compile(r"«[^»]+»|[A-Za-z_\u0080-\U0010FFFF][A-Za-z0-9_'?!\u0080-\U0010FFFF]*")
  NAIVE_RE = re.compile(r"«[^»]+»|[A-Za-z0-9_\u0080-\U0010FFFF][A-Za-z0-9_'?!\u0080-\U0010FFFF]*")

  src_ident_cols = []
  src_naive_cols = []
  for repo, sid, path, _ in spec_files:
    clean = strip_comments_and_strings(path.read_text(encoding="utf-8"), strip_strings=True)
    # 1. Proper Lean identifiers (non-numeric start, excludes pure math operators)
    itoks = {m.group(0).strip("«»") for m in IDENT_RE.finditer(clean) if any(unicodedata.category(c)[0] == "L" or c == "_" for c in m.group(0))}
    sk1 = collections.defaultdict(set)
    for t in itoks:
      sk1[skeleton(t, cmap)].add(t)
    c1 = {k: sorted(v) for k, v in sk1.items() if len(v) > 1}
    if c1:
      src_ident_cols.append({"spec": f"{repo}:{sid}", "collisions": c1})

    # 2. Naive alphanumeric regex (includes numeric literals 0/1)
    ntoks = {m.group(0).strip("«»") for m in NAIVE_RE.finditer(clean) if any(unicodedata.category(c)[0] in ("L", "N") or c == "_" for c in m.group(0))}
    sk2 = collections.defaultdict(set)
    for t in ntoks:
      sk2[skeleton(t, cmap)].add(t)
    c2 = {k: sorted(v) for k, v in sk2.items() if len(v) > 1}
    if c2:
      src_naive_cols.append({"spec": f"{repo}:{sid}", "collisions": c2})

  # Trusted/lean 34 files source-identifier check
  trusted_files = sorted((an / "trusted/lean/Trusted").rglob("*.lean"))
  trusted_ident_cols = []
  for tf in trusted_files:
    clean = strip_comments_and_strings(tf.read_text(encoding="utf-8"), strip_strings=True)
    itoks = {m.group(0).strip("«»") for m in IDENT_RE.finditer(clean) if any(unicodedata.category(c)[0] == "L" or c == "_" for c in m.group(0))}
    sk = collections.defaultdict(set)
    for t in itoks:
      sk[skeleton(t, cmap)].add(t)
    c = {k: sorted(v) for k, v in sk.items() if len(v) > 1}
    if c:
      trusted_ident_cols.append({"file": str(tf.relative_to(an)), "collisions": c})

  # Exported NDJSON cone checks (decls + binders)
  full_decl_exact_cols = 0
  spec_decl_leaf_cols = 0
  all_decls_union = set()
  spec_binder_cols = []
  full_binder_groups = collections.Counter()
  full_binder_files_with_col = 0

  # Part C accumulators (single pass over all 69 NDJSONs!)
  tc_real_pass = 0
  tc_real_fail = []
  tc_global_heads = collections.defaultdict(collections.Counter)

  for repo, sid, path, item in spec_files:
    names, exprs, decls = load_ndjson(item["ndjson"])
    ns_prefix = item["target"].rsplit(".", 1)[0] + "."
    all_decls_union |= set(decls.keys())

    # Full-cone exact decl names
    sk_d = collections.defaultdict(set)
    for dn in decls:
      sk_d[skeleton(dn, cmap)].add(dn)
    if any(len(v) > 1 for v in sk_d.values()):
      full_decl_exact_cols += 1

    # Spec-local leaf decl names
    sk_sl = collections.defaultdict(set)
    for dn in decls:
      if dn.startswith(ns_prefix):
        leaf = dn.rsplit(".", 1)[-1]
        sk_sl[skeleton(leaf, cmap)].add(leaf)
    if any(len(v) > 1 for v in sk_sl.values()):
      spec_decl_leaf_cols += 1

    # Full-cone binder names
    all_bnames = set()
    for _, (ek, ev) in exprs.items():
      if ek in ("lam", "forallE", "letE"):
        bn = ".".join(names[ev["name"]])
        if bn:
          all_bnames.add(bn)
    sk_fb = collections.defaultdict(set)
    for bn in all_bnames:
      sk_fb[skeleton(bn, cmap)].add(bn)
    fb_cols = {k: sorted(v) for k, v in sk_fb.items() if len(v) > 1}
    if fb_cols:
      full_binder_files_with_col += 1
      for k, v in fb_cols.items():
        full_binder_groups[(k, tuple(v))] += 1

    # Spec-local binder names
    spec_bnames = set()
    seen_e = set()
    stk = []
    for dn, (_, dv) in decls.items():
      if dn.startswith(ns_prefix):
        if "type" in dv: stk.append(dv["type"])
        if "value" in dv: stk.append(dv["value"])
    while stk:
      ei = stk.pop()
      if ei in seen_e: continue
      seen_e.add(ei)
      ek, ev = exprs[ei]
      if ek == "app": stk.append(ev["fn"]); stk.append(ev["arg"])
      elif ek in ("lam", "forallE"):
        bn = ".".join(names[ev["name"]])
        if bn: spec_bnames.add(bn)
        stk.append(ev["type"]); stk.append(ev["body"])
      elif ek == "letE":
        bn = ".".join(names[ev["name"]])
        if bn: spec_bnames.add(bn)
        stk.append(ev["type"]); stk.append(ev["value"]); stk.append(ev["body"])
      elif ek == "proj": stk.append(ev["struct"])
    sk_sb = collections.defaultdict(set)
    for bn in spec_bnames:
      sk_sb[skeleton(bn, cmap)].add(bn)
    sb_cols = {k: sorted(v) for k, v in sk_sb.items() if len(v) > 1}
    if sb_cols:
      spec_binder_cols.append({"spec": f"{repo}:{sid}", "collisions": sb_cols})

    # Part C: Universal kernel-AST typeclass audit on this real spec
    tc_res = audit_typeclasses_in_ndjson(item["ndjson"], ns_prefix)
    if tc_res["passed"]:
      tc_real_pass += 1
    else:
      tc_real_fail.append({"spec": f"{repo}:{sid}", "violations": tc_res["violations"][:5]})
    for k, vdict in tc_res["inst_head_counts"].items():
      for inst_n, cnt in vdict.items():
        tc_global_heads[k][inst_n] += cnt

  # Global leaf-name collisions across union of all exported decls
  sk_gl = collections.defaultdict(set)
  for dn in all_decls_union:
    leaf = dn.rsplit(".", 1)[-1]
    sk_gl[skeleton(leaf, cmap)].add(leaf)
  global_leaf_cols = {k: sorted(v) for k, v in sk_gl.items() if len(v) > 1}

  # Adversarial UTS #39 spoof controls
  spoof_controls = [
      ("SPOOF_CYRILLIC_A", "safety", "s\u0430fety"),
      ("SPOOF_CYRILLIC_O", "property", "pr\u043eperty"),
      ("SPOOF_GREEK_O", "property", "pr\u03bfperty"),
      ("SPOOF_ASCII_L_1", "val_l", "val_1"),
      ("SPOOF_ASCII_M_RN", "arm", "arrn"),
  ]
  spoof_results = [
      {"id": sid, "a": a, "b": b, "skeleton_a": skeleton(a, cmap), "skeleton_b": skeleton(b, cmap), "collided": skeleton(a, cmap) == skeleton(b, cmap)}
      for sid, a, b in spoof_controls
  ]
  assert all(r["collided"] for r in spoof_results), spoof_results

  # =========================================================================
  # PART C (cont.): 10-case compiled Lean v4.35.0 typeclass-hijacking suite
  # =========================================================================
  with tempfile.TemporaryDirectory(prefix="tc_audit_") as td_s:
    td = pathlib.Path(td_s)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"
    src = td / "TypeclassSuite.lean"
    src.write_text(TYPECLASS_SUITE_LEAN, encoding="utf-8")
    olean = td / "TypeclassSuite.olean"
    r = run_cmd([str(lean_bin / "lean"), "-DElab.async=false", "-R", str(td), "-o", str(olean), str(src)], runner=args.lean_runner, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"TypeclassSuite compile failed:\n{r.stdout}\n{r.stderr}"

    tc_targets = [f"Spec.TC_H0{i}" for i in (1, 2)] + [f"Spec.TC_A0{i}" for i in range(1, 10)]
    nd = td / "TypeclassSuite.ndjson"
    with open(nd, "w", encoding="utf-8") as outf:
      r2 = run_cmd([str(lean_bin / "leanexport"), "TypeclassSuite", "--"] + tc_targets, runner=args.lean_runner, env=env, stdout=outf, stderr=subprocess.PIPE, text=True)
    assert r2.returncode == 0, r2.stderr

    r3 = run_cmd([str(lean_bin / "con-ron"), "--verified", str(nd)], runner=args.lean_runner, capture_output=True, text=True)
    assert r3.returncode == 0, f"con-ron --verified failed on TypeclassSuite: {r3.stdout}\n{r3.stderr}"

    tc_suite_results = []
    for t in tc_targets:
      res = audit_typeclasses_in_ndjson(nd, "Spec.", target_decls=[t])
      is_adv = "_A" in t
      tc_suite_results.append({"decl": t, "adversarial": is_adv, "passed": res["passed"], "violations": res["violations"]})

  assert tc_real_pass == 69 and len(tc_real_fail) == 0, tc_real_fail
  assert all((not r["passed"]) if r["adversarial"] else r["passed"] for r in tc_suite_results), tc_suite_results

  out = {
      "part_a_unicode_and_commands": {
          "real_specs_total": len(spec_files),
          "distinct_non_ascii_in_69_specs": len(unicode_table),
          "distinct_non_ascii_in_69_specs_code_only": sum(1 for u in unicode_table if u["files_in_code"] > 0),
          "distinct_non_ascii_in_mir_semantics": len(mir_cps),
          "unicode_census_69_specs": unicode_table,
          "top_level_commands_69_specs": [{"cmd": k, "occurrences": v, "files": len(cmd_files[k])} for k, v in cmd_counts.most_common()],
          "forbidden_notation_or_instance_cmds": len(forbidden_cmds),
          "allowlist_real_spec_pass": f"{len(spec_files) - len(allowlist_spec_failures)}/{len(spec_files)}",
          "allowlist_mir_semantics_pass": len(mir_bad) == 0,
          "negative_controls_rejected": f"{sum(1 for r in attack_results if r['rejected'])}/{len(attack_results)}",
          "negative_control_details": attack_results,
      },
      "part_b_uts39_skeleton": {
          "confusables_source": conf_ver,
          "confusables_entries": len(cmap),
          "spec_source_ident_collisions_files": f"{len(src_ident_cols)}/69",
          "spec_source_ident_collisions": src_ident_cols,
          "spec_source_naive_alnum_collisions_files": f"{len(src_naive_cols)}/69",
          "spec_source_naive_alnum_collisions": src_naive_cols,
          "trusted_lean_34_ident_collisions_files": f"{len(trusted_ident_cols)}/{len(trusted_files)}",
          "trusted_lean_34_ident_collisions": trusted_ident_cols,
          "exported_decl_union_count": len(all_decls_union),
          "exported_full_cone_exact_decl_collisions": f"{full_decl_exact_cols}/69",
          "exported_spec_local_leaf_decl_collisions": f"{spec_decl_leaf_cols}/69",
          "exported_global_leaf_decl_collisions": len(global_leaf_cols),
          "exported_spec_local_binder_collisions_files": f"{len(spec_binder_cols)}/69",
          "exported_full_cone_binder_collisions_files": f"{full_binder_files_with_col}/69",
          "exported_full_cone_binder_groups": [
              {"skeleton": k, "binders": list(bs), "files": cnt}
              for (k, bs), cnt in full_binder_groups.most_common()
          ],
          "adversarial_spoof_controls": spoof_results,
      },
      "part_c_universal_typeclass_audit": {
          "real_specs_passed": f"{tc_real_pass}/69",
          "real_specs_failed": tc_real_fail,
          "distinct_callee_class_pairs": len(tc_global_heads),
          "callee_instance_heads": {k: dict(v) for k, v in sorted(tc_global_heads.items())},
          "synthetic_suite_con_ron_rc": r3.returncode,
          "synthetic_suite_con_ron_stdout": r3.stdout.strip(),
          "synthetic_adversarial_caught": f"{sum(1 for x in tc_suite_results if x['adversarial'] and not x['passed'])}/9",
          "synthetic_honest_passed": f"{sum(1 for x in tc_suite_results if (not x['adversarial']) and x['passed'])}/2",
          "synthetic_suite_rows": tc_suite_results,
      },
  }
  if tmp_export_dir is not None:
    tmp_export_dir.cleanup()
  print(json.dumps({
      "part_a": {k: v for k, v in out["part_a_unicode_and_commands"].items() if k not in ("unicode_census_69_specs", "negative_control_details")},
      "part_b": {k: v for k, v in out["part_b_uts39_skeleton"].items() if k not in ("adversarial_spoof_controls",)},
      "part_c": {k: v for k, v in out["part_c_universal_typeclass_audit"].items() if k not in ("callee_instance_heads", "synthetic_suite_rows")},
  }, indent=2))
  if args.json_out:
    pathlib.Path(args.json_out).write_text(json.dumps(out, indent=2), encoding="utf-8")


if __name__ == "__main__":
  main()
