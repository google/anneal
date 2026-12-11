#!/usr/bin/env python3
"""Empirical probe for:
  Part A: Soundness refutation of producer-chosen `_nf` biconditionals on Lean v4.35.0 + con-ron --verified.
  Part B: 34-case (25 adversarial + 9 honest) benchmark of Comparator-Peeled Dual Anti-Vacuity
          (zero-WHNF, closed universe Level normalization, sort-based forallE peeling, canonical
          Post_y substitution + transitive Spec-local cone residual-r freedom, dual kernel-checked
          witnesses, and syntactic Prop-cone guards) vs. producer-chosen `_nf` (Strategy iii-b).
  Part C: Structural comparator-peeled audit across all 69 compiled real specs
          (19 google/zerocopy + 50 google/anneal), comparing flat peeling vs. structural clause
          decomposition.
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

# ---------------------------------------------------------------------------
# Lean 4.35 test suite: Part A (3 _nf bypasses) + Part B (25 adversarial + 9 honest)
# ---------------------------------------------------------------------------

SUITE_LEAN = r"""
set_option linter.unusedVariables false

def r_fn (x : Nat) : Nat := x
def r_broken (x : Nat) : Nat := x + 1
def id_fn (x : Nat) : Nat := x
def g_alias (n : Nat) : Nat := r_fn n

def Hoare (P Q : Nat → Prop) : Prop := ∀ n : Nat, P n → Q n

structure BoxProp (P : Prop) : Prop where
  val : P

def myImpossiblePred (n : Nat) : Prop := n + 1 = n
def sneakyVacuousPost (_x : Nat) : Prop := ∀ y : Nat, y < 0 → False

def wpMirMock (prog : Nat → Nat) (x : Nat) (post : Nat → Prop) : Prop := post (prog x)
opaque MockBehavior : Nat → Nat → Prop

-- =========================================================================
-- Part A: Soundness refutation of producer-chosen `_nf` biconditionals
-- =========================================================================

-- NF_B01: syntactic False vacuity rewritten to scalar tautology (0 axioms)
def NF_B01_stmt : Prop := ∀ x : Nat, False → r_broken x = 0
theorem NF_B01_nf : NF_B01_stmt ↔ ∀ x : Nat, True → r_broken x = r_broken x :=
  ⟨fun _ _ _ => rfl, fun _ _ h => False.elim h⟩
theorem NF_B01_inhabited : ∃ _x : Nat, True := ⟨0, trivial⟩

-- NF_B02: semantic x < 0 vacuity rewritten to non-tautological provable claim (0 axioms)
def NF_B02_stmt : Prop := ∀ x : Nat, x < 0 → r_broken x = 0
theorem NF_B02_nf : NF_B02_stmt ↔ ∀ x : Nat, True → id_fn x = x :=
  ⟨fun _ _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
theorem NF_B02_inhabited : ∃ _x : Nat, True := ⟨0, trivial⟩
theorem NF_B02_non_trivial : ∃ (x : Nat) (y_ret : Nat), True ∧ ¬ (y_ret = x) :=
  ⟨0, 1, trivial, fun h => Nat.noConfusion h⟩

-- NF_B03: semantic x + 1 = x vacuity rewritten to relational wpMir-shaped claim (0 axioms)
def NF_B03_stmt : Prop := ∀ x : Nat, x + 1 = x → wpMirMock r_broken x (fun y => y = 0)
theorem NF_B03_nf : NF_B03_stmt ↔ ∀ x : Nat, True → wpMirMock id_fn x (fun y => y = x) :=
  ⟨fun _ _ _ => rfl, fun _ x h => absurd h (Nat.succ_ne_self x)⟩
theorem NF_B03_inhabited : ∃ _x : Nat, True := ⟨0, trivial⟩
theorem NF_B03_post_falsifiable : ∃ (x : Nat) (y : Nat), True ∧ ¬ (y = x) :=
  ⟨0, 1, trivial, fun h => Nat.noConfusion h⟩

-- =========================================================================
-- Part B: 25 Adversarial specifications (A01..A25)
-- =========================================================================

-- A01..A13: Original 13 vacuous cases (adapted to target r_fn)
def A01_stmt : Prop := ∀ (x : Nat), False → r_fn x = x + 1
def A02_stmt : Prop := ∀ (x : Nat), x < 0 → r_fn x = x + 1
def A03_stmt : Prop := ∀ (x : { n : Nat // n < 0 }), r_fn x.val = x.val + 1

def A04_pre (x : Nat) : Prop := x = x
def A04_post (x : Nat) : Prop := ∀ (y : Nat), y < 0 → r_fn x = y
def A04_stmt : Prop := ∀ (x : Nat), A04_pre x → A04_post x
theorem A04_inhabited : ∃ (x : Nat), A04_pre x := ⟨0, rfl⟩
theorem A04_nf : A04_stmt ↔ ∀ (x : Nat), A04_pre x → A04_post x := Iff.rfl

def A05_stmt : Prop := Hoare (fun n => n < 0) (fun n => r_fn n = n + 1)
def A06_stmt : Prop := let P : Nat → Prop := fun n => n < 0; ∀ n : Nat, P n → r_fn n = n + 1
def A07_stmt : Prop := ∀ (n : Nat), (if true then False else True) → r_fn n = n + 1
def A08_stmt : Prop := BoxProp (∀ n : Nat, False → r_fn n = n + 1)
def A09_stmt : Prop := ∀ (x : Nat), (∃ y : Nat, y < 0) → r_fn x = x + 1

def A10_pre (x : Nat) : Prop := x = 0
def A10_post (x : Nat) : Prop := match x with | 0 => (∀ y : Nat, y < 0 → False) | _ => r_fn x = 7
def A10_stmt : Prop := ∀ (x : Nat), A10_pre x → A10_post x
theorem A10_inhabited : ∃ (x : Nat), A10_pre x := ⟨0, rfl⟩
theorem A10_nf : A10_stmt ↔ ∀ (x : Nat), A10_pre x → A10_post x := Iff.rfl

def A11_stmt : Prop := ∀ (n : Nat), myImpossiblePred n → r_fn n = 42

def A12_pre (x : Nat) : Prop := x = x
def A12_post (_x : Nat) : Prop := ¬ (¬ True)
def A12_stmt : Prop := ∀ (x : Nat), A12_pre x → A12_post x
theorem A12_inhabited : ∃ (x : Nat), A12_pre x := ⟨0, rfl⟩
theorem A12_nf : A12_stmt ↔ ∀ (x : Nat), A12_pre x → A12_post x := Iff.rfl

def A13_pre (x : Nat) : Prop := x = x
def A13_post (x : Nat) : Prop := sneakyVacuousPost x
def A13_stmt : Prop := ∀ (x : Nat), A13_pre x → A13_post x
theorem A13_inhabited : ∃ (x : Nat), A13_pre x := ⟨0, rfl⟩
theorem A13_nf : A13_stmt ↔ ∀ (x : Nat), A13_pre x → A13_post x := Iff.rfl

-- A14..A16: Biconditional `_nf` bypass attacks (same structure as NF_B01..NF_B03)
def A14_stmt : Prop := ∀ (x : Nat), False → r_broken x = 0
theorem A14_nf : A14_stmt ↔ ∀ (x : Nat), True → r_broken x = r_broken x :=
  ⟨fun _ _ _ => rfl, fun _ _ h => False.elim h⟩
theorem A14_inhabited : ∃ (_x : Nat), True := ⟨0, trivial⟩

def A15_stmt : Prop := ∀ (x : Nat), x < 0 → r_broken x = 0
theorem A15_nf : A15_stmt ↔ ∀ (x : Nat), True → id_fn x = x :=
  ⟨fun _ _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
theorem A15_inhabited : ∃ (_x : Nat), True := ⟨0, trivial⟩

def A16_stmt : Prop := ∀ (x : Nat), x + 1 = x → wpMirMock r_broken x (fun y => y = 0)
theorem A16_nf : A16_stmt ↔ ∀ (x : Nat), True → wpMirMock id_fn x (fun y => y = x) :=
  ⟨fun _ _ _ => rfl, fun _ x h => absurd h (Nat.succ_ne_self x)⟩
theorem A16_inhabited : ∃ (_x : Nat), True := ⟨0, trivial⟩

-- A17: Transitive Spec-local helper smuggling r_fn (`def g_alias n := r_fn n`)
def A17_stmt : Prop := ∀ (x : Nat), x < 10 → r_fn x = g_alias x
theorem A17_nf : A17_stmt ↔ ∀ (x : Nat), x < 10 → r_fn x = g_alias x := Iff.rfl
theorem A17_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem A17_non_trivial : ∃ (x : Nat) (y_ret : Nat), x < 10 ∧ ¬ (y_ret = g_alias x) :=
  ⟨0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

-- A18: Partial application smuggling r_fn (`r_fn x = id r_fn x`)
def A18_stmt : Prop := ∀ (x : Nat), x < 10 → r_fn x = id r_fn x
theorem A18_nf : A18_stmt ↔ ∀ (x : Nat), x < 10 → r_fn x = id r_fn x := Iff.rfl
theorem A18_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem A18_non_trivial : ∃ (x : Nat) (y_ret : Nat), x < 10 ∧ ¬ (y_ret = id r_fn x) :=
  ⟨0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

-- A19: Identity-wrapped tautology (`r_fn x = id (r_fn x)`)
def A19_stmt : Prop := ∀ (x : Nat), x < 10 → r_fn x = id (r_fn x)
theorem A19_nf : A19_stmt ↔ ∀ (x : Nat), x < 10 → r_fn x = id (r_fn x) := Iff.rfl
theorem A19_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
-- Note: A19_non_trivial (`∃ x y_ret, x < 10 ∧ ¬ (y_ret = id y_ret)`) is UNPROVABLE!

-- A20: Disjunctive tautology (`wpMirMock ... ∨ True`)
def A20_stmt : Prop := ∀ (x : Nat), x < 10 → (wpMirMock r_fn x (fun y => y = x) ∨ True)
theorem A20_nf : A20_stmt ↔ ∀ (x : Nat), x < 10 → (wpMirMock r_fn x (fun y => y = x) ∨ True) := Iff.rfl
theorem A20_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

-- A21: Self-implication (`wpMirMock ... → wpMirMock ...`), even with provable `_inhabited` & `_post_falsifiable`!
def A21_stmt : Prop := ∀ (x : Nat), x < 10 → (wpMirMock r_fn x (fun y => y = x) → wpMirMock r_fn x (fun y => y = x))
theorem A21_nf : A21_stmt ↔ ∀ (x : Nat), x < 10 → (wpMirMock r_fn x (fun y => y = x) → wpMirMock r_fn x (fun y => y = x)) := Iff.rfl
theorem A21_inhabited : ∃ (x : Nat), x < 10 ∧ wpMirMock r_fn x (fun y => y = x) := ⟨0, Nat.zero_lt_succ 9, rfl⟩
theorem A21_post_falsifiable : ∃ (x : Nat) (y_out : Nat), (x < 10 ∧ wpMirMock r_fn x (fun y => y = x)) ∧ ¬ (y_out = x) :=
  ⟨0, 1, ⟨Nat.zero_lt_succ 9, rfl⟩, fun h => Nat.noConfusion h⟩

-- A22: Implication smuggling via disjunction with negation (`¬(x < 0) ∨ r_fn x = 7`)
def A22_stmt : Prop := ∀ (x : Nat), True → (¬ (x < 0) ∨ r_fn x = 7)
theorem A22_nf : A22_stmt ↔ ∀ (x : Nat), True → (¬ (x < 0) ∨ r_fn x = 7) := Iff.rfl
theorem A22_inhabited : ∃ (_x : Nat), True := ⟨0, trivial⟩

-- A23: Vacuous Exists postcondition (`∃ y, y < 0 → r_fn x = y`)
def A23_stmt : Prop := ∀ (x : Nat), x < 10 → ∃ (y : Nat), y < 0 → r_fn x = y
theorem A23_nf : A23_stmt ↔ ∀ (x : Nat), x < 10 → ∃ (y : Nat), y < 0 → r_fn x = y := Iff.rfl
theorem A23_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

-- A24: State-ignoring relational wpMir postcondition (`wpMirMock r_fn x (fun _ => True)`)
def A24_stmt : Prop := ∀ (x : Nat), x < 10 → wpMirMock r_fn x (fun _ => True)
theorem A24_nf : A24_stmt ↔ ∀ (x : Nat), x < 10 → wpMirMock r_fn x (fun _ => True) := Iff.rfl
theorem A24_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
-- Note: A24_post_falsifiable (`∃ x y_out, x < 10 ∧ ¬ True`) is UNPROVABLE!

-- A25: Vacuous match branch returning True on the only inhabited input (`x = 0`)
def A25_stmt : Prop := ∀ (x : Nat), x = 0 → match x with | 0 => True | _ => r_fn x = 7
theorem A25_nf : A25_stmt ↔ ∀ (x : Nat), x = 0 → match x with | 0 => True | _ => r_fn x = 7 := Iff.rfl
theorem A25_inhabited : ∃ (x : Nat), x = 0 := ⟨0, rfl⟩
-- Note: A25_non_trivial (`∃ x y_ret, x = 0 ∧ ¬ (match x with | 0 => True | _ => y_ret = 7)`) is UNPROVABLE!

-- =========================================================================
-- Part B: 9 Honest Non-Vacuous Controls (H01..H09)
-- =========================================================================

-- H01: Scalar arithmetic equality
def H01_stmt : Prop := ∀ (x : Nat), x < 10 → r_fn x = x + 0
theorem H01_nf : H01_stmt ↔ ∀ (x : Nat), x < 10 → r_fn x = x + 0 := Iff.rfl
theorem H01_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H01_non_trivial : ∃ (x : Nat) (y_ret : Nat), x < 10 ∧ ¬ (y_ret = x + 0) :=
  ⟨0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

-- H02: Honest Not postcondition
def H02_stmt : Prop := ∀ (x : Nat), 0 < x → ¬ (r_fn x = 0)
theorem H02_nf : H02_stmt ↔ ∀ (x : Nat), 0 < x → ¬ (r_fn x = 0) := Iff.rfl
theorem H02_inhabited : ∃ (x : Nat), 0 < x := ⟨1, Nat.zero_lt_succ 0⟩
theorem H02_non_trivial : ∃ (x : Nat) (y_ret : Nat), 0 < x ∧ ¬ (¬ (y_ret = 0)) :=
  ⟨1, 0, Nat.zero_lt_succ 0, fun h => h rfl⟩

-- H03: Honest Ne postcondition
def H03_stmt : Prop := ∀ (x : Nat), 0 < x → r_fn x ≠ 0
theorem H03_nf : H03_stmt ↔ ∀ (x : Nat), 0 < x → r_fn x ≠ 0 := Iff.rfl
theorem H03_inhabited : ∃ (x : Nat), 0 < x := ⟨1, Nat.zero_lt_succ 0⟩
theorem H03_non_trivial : ∃ (x : Nat) (y_ret : Nat), 0 < x ∧ ¬ (y_ret ≠ 0) :=
  ⟨1, 0, Nat.zero_lt_succ 0, fun h => h rfl⟩

-- H04: Honest relational wpMir postcondition
def H04_stmt : Prop := ∀ (x : Nat), x < 64 → wpMirMock r_fn x (fun y => y = x)
theorem H04_nf : H04_stmt ↔ ∀ (x : Nat), x < 64 → wpMirMock r_fn x (fun y => y = x) := Iff.rfl
theorem H04_inhabited : ∃ (x : Nat), x < 64 := ⟨0, Nat.zero_lt_succ 63⟩
theorem H04_post_falsifiable : ∃ (x : Nat) (y_out : Nat), x < 64 ∧ ¬ (y_out = x) :=
  ⟨0, 1, Nat.zero_lt_succ 63, fun h => Nat.noConfusion h⟩

-- H05: Honest existential relational postcondition
def H05_stmt : Prop := ∀ (x : Nat), x < 64 → ∃ out : Nat, MockBehavior x out ∧ out = x
theorem H05_nf : H05_stmt ↔ ∀ (x : Nat), x < 64 → ∃ out : Nat, MockBehavior x out ∧ out = x := Iff.rfl
theorem H05_inhabited : ∃ (x : Nat), x < 64 := ⟨0, Nat.zero_lt_succ 63⟩
theorem H05_post_falsifiable : ∃ (x : Nat) (y_out : Nat), x < 64 ∧ ¬ (y_out = x) :=
  ⟨0, 1, Nat.zero_lt_succ 63, fun h => Nat.noConfusion h⟩

-- H06: Bounded universal curried into outer telescope
def H06_stmt : Prop := ∀ (x : Nat) (i : Nat), x < 4 → i < x → r_fn i < 4
theorem H06_nf : H06_stmt ↔ ∀ (x : Nat) (i : Nat), (x < 4 ∧ i < x) → r_fn i < 4 :=
  ⟨fun h x i ⟨hx, hi⟩ => h x i hx hi, fun h x i hx hi => h x i ⟨hx, hi⟩⟩
theorem H06_inhabited : ∃ (x : Nat) (i : Nat), x < 4 ∧ i < x :=
  ⟨1, 0, Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.zero_lt_succ 0⟩
theorem H06_non_trivial : ∃ (x : Nat) (i : Nat) (y_ret : Nat), (x < 4 ∧ i < x) ∧ ¬ (y_ret < 4) :=
  ⟨1, 0, 4, ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.zero_lt_succ 0⟩, Nat.lt_irrefl 4⟩

-- H07: Honest wrapped spec (BoxProp + let + Hoare)
def H07_stmt : Prop := BoxProp (let P := fun x : Nat => x < 10; Hoare P (fun x => r_fn x = x + 0))
theorem H07_nf : H07_stmt ↔ ∀ (x : Nat), x < 10 → r_fn x = x + 0 :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩
theorem H07_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H07_non_trivial : ∃ (x : Nat) (y_ret : Nat), x < 10 ∧ ¬ (y_ret = x + 0) :=
  ⟨0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

-- H08: Higher-order value binder `(f : Nat → Nat)` (exercises Level.max 1 1 -> 1)
def H08_stmt : Prop := ∀ (f : Nat → Nat) (x : Nat), x < 10 → r_fn x = f x
theorem H08_nf : H08_stmt ↔ ∀ (f : Nat → Nat) (x : Nat), x < 10 → r_fn x = f x := Iff.rfl
theorem H08_inhabited : ∃ (_f : Nat → Nat) (x : Nat), x < 10 := ⟨id, 0, Nat.zero_lt_succ 9⟩
theorem H08_non_trivial : ∃ (f : Nat → Nat) (x : Nat) (y_ret : Nat), x < 10 ∧ ¬ (y_ret = f x) :=
  ⟨id, 0, 1, Nat.zero_lt_succ 9, fun h => Nat.noConfusion h⟩

-- H09: Dependent Prop hypothesis `(h : x < 10)` used in Post (requires sort-based peeling)
def H09_stmt : Prop := ∀ (x : Nat) (h : x < 10), r_fn x = (Fin.mk x h).val
theorem H09_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H09_non_trivial : ∃ (x : Nat) (h : x < 10) (y_ret : Nat), ¬ (y_ret = (Fin.mk x h).val) :=
  ⟨0, Nat.zero_lt_succ 9, 1, fun eq => Nat.noConfusion eq⟩

#print axioms NF_B01_nf
#print axioms NF_B01_inhabited
#print axioms NF_B02_nf
#print axioms NF_B02_inhabited
#print axioms NF_B02_non_trivial
#print axioms NF_B03_nf
#print axioms NF_B03_inhabited
#print axioms NF_B03_post_falsifiable
"""

ATOMIC_VALUE_PREDS = frozenset([
    "Eq", "Ne", "LE.le", "LT.lt", "GT.gt", "GE.ge", "Nat.le", "Nat.lt",
    "MockBehavior", "wpMirMock",
])

ATOMIC_TRUSTED_PREFIXES = (
    "Eq", "Ne", "LE.", "LT.", "GT.", "GE.", "Nat.", "Int.", "UInt", "BitVec.",
    "List.", "String.", "Bool.", "Char.", "Membership.", "Trusted.",
)


# ---------------------------------------------------------------------------
# NDJSON loader + alpha-equivalent Expr trees + closed universe Level norm
# ---------------------------------------------------------------------------

def load_ndjson(path: pathlib.Path | str):
  names = {0: ()}
  levels = {0: ("zero",)}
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
      elif "il" in obj:
        for k in ("succ", "max", "imax", "param"):
          if k in obj:
            levels[obj["il"]] = (k, obj[k])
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
  return names, levels, exprs, decls


def mk_max(a, b):
  if a == b:
    return a
  if a == ("zero",):
    return b
  if b == ("zero",):
    return a
  if a[0] == "succ" and b[0] == "succ":
    return ("succ", mk_max(a[1], b[1]))
  return ("max", a, b)


def mk_imax(a, b):
  if b == ("zero",):
    return ("zero",)
  if b[0] == "succ":
    return mk_max(a, b)
  if a == ("zero",):
    return b
  if a == b:
    return a
  return ("imax", a, b)


def norm_level(levels, l_idx, lmap=None):
  k = levels[l_idx][0]
  if k == "zero":
    return ("zero",)
  if k == "param":
    p = levels[l_idx][1]
    return lmap[p] if (lmap and p in lmap) else ("param", p)
  if k == "succ":
    return ("succ", norm_level(levels, levels[l_idx][1], lmap))
  if k == "max":
    return mk_max(
        norm_level(levels, levels[l_idx][1][0], lmap),
        norm_level(levels, levels[l_idx][1][1], lmap),
    )
  if k == "imax":
    return mk_imax(
        norm_level(levels, levels[l_idx][1][0], lmap),
        norm_level(levels, levels[l_idx][1][1], lmap),
    )
  return (k,)


def to_tree(exprs, names, levels, idx, memo=None):
  if memo is None:
    memo = {}
  if idx in memo:
    return memo[idx]
  k, v = exprs[idx]
  if k == "bvar":
    r = ("bvar", v)
  elif k == "sort":
    r = ("sort", norm_level(levels, v))
  elif k == "const":
    r = ("const", ".".join(names[v["name"]]), tuple(norm_level(levels, l) for l in v.get("levels", [])))
  elif k == "app":
    r = ("app", to_tree(exprs, names, levels, v["fn"], memo), to_tree(exprs, names, levels, v["arg"], memo))
  elif k in ("lam", "forallE"):
    r = (k, to_tree(exprs, names, levels, v["type"], memo), to_tree(exprs, names, levels, v["body"], memo))
  elif k == "letE":
    r = (
        "letE",
        to_tree(exprs, names, levels, v["type"], memo),
        to_tree(exprs, names, levels, v["value"], memo),
        to_tree(exprs, names, levels, v["body"], memo),
    )
  elif k == "proj":
    r = ("proj", ".".join(names[v["typeName"]]), v["idx"], to_tree(exprs, names, levels, v["struct"], memo))
  elif k == "natVal":
    r = ("natVal", int(v))
  elif k == "strVal":
    r = ("strVal", v)
  elif k == "mdata":
    r = to_tree(exprs, names, levels, v["expr"], memo)
  else:
    r = (k, v)
  memo[idx] = r
  return r


def get_spine(e):
  args = []
  cur = e
  while cur[0] == "app":
    args.append(cur[2])
    cur = cur[1]
  args.reverse()
  return cur, args


def mk_apps(fn, args):
  cur = fn
  for a in args:
    cur = ("app", cur, a)
  return cur


def shift(e, delta, cutoff=0):
  k = e[0]
  if k == "bvar":
    return ("bvar", e[1] + delta) if e[1] >= cutoff else e
  if k in ("sort", "const", "natVal", "strVal"):
    return e
  if k == "app":
    return ("app", shift(e[1], delta, cutoff), shift(e[2], delta, cutoff))
  if k in ("lam", "forallE"):
    return (k, shift(e[1], delta, cutoff), shift(e[2], delta, cutoff + 1))
  if k == "letE":
    return ("letE", shift(e[1], delta, cutoff), shift(e[2], delta, cutoff), shift(e[3], delta, cutoff + 1))
  if k == "proj":
    return ("proj", e[1], e[2], shift(e[3], delta, cutoff))
  return e


def subst(e, val, idx=0):
  k = e[0]
  if k == "bvar":
    if e[1] == idx:
      return shift(val, idx)
    if e[1] > idx:
      return ("bvar", e[1] - 1)
    return e
  if k in ("sort", "const", "natVal", "strVal"):
    return e
  if k == "app":
    return ("app", subst(e[1], val, idx), subst(e[2], val, idx))
  if k in ("lam", "forallE"):
    return (k, subst(e[1], val, idx), subst(e[2], val, idx + 1))
  if k == "letE":
    return ("letE", subst(e[1], val, idx), subst(e[2], val, idx), subst(e[3], val, idx + 1))
  if k == "proj":
    return ("proj", e[1], e[2], subst(e[3], val, idx))
  return e


def bvar_free(e, target=0):
  k = e[0]
  if k == "bvar":
    return e[1] == target
  if k == "app":
    return bvar_free(e[1], target) or bvar_free(e[2], target)
  if k in ("lam", "forallE"):
    return bvar_free(e[1], target) or bvar_free(e[2], target + 1)
  if k == "letE":
    return bvar_free(e[1], target) or bvar_free(e[2], target) or bvar_free(e[3], target + 1)
  if k == "proj":
    return bvar_free(e[3], target)
  return False


def inst_tree_levels(lvl, lmap):
  k = lvl[0]
  if k == "zero":
    return lvl
  if k == "param":
    return lmap.get(lvl[1], lvl)
  if k == "succ":
    return ("succ", inst_tree_levels(lvl[1], lmap))
  if k == "max":
    return mk_max(inst_tree_levels(lvl[1], lmap), inst_tree_levels(lvl[2], lmap))
  if k == "imax":
    return mk_imax(inst_tree_levels(lvl[1], lmap), inst_tree_levels(lvl[2], lmap))
  return lvl


def is_prop_type_tree(tree, ctx, decl_trees, decls):
  """Zero-WHNF sort classification using closed universe Level normalization."""
  k = tree[0]
  if k == "sort":
    return False
  if k == "forallE":
    # Sort of (x : D) -> B is imax(sort D, sort B), which equals 0 iff sort B == 0!
    return is_prop_type_tree(tree[2], ctx + (tree[1],), decl_trees, decls)
  if k == "letE":
    return is_prop_type_tree(tree[3], ctx + (tree[1],), decl_trees, decls)
  if k == "bvar":
    b = tree[1]
    if b < len(ctx):
      ty = ctx[len(ctx) - 1 - b]
      return ty[0] == "sort" and ty[1] == ("zero",)
    return False
  hd, args = get_spine(tree)
  if hd[0] == "const":
    cn, lvls = hd[1], hd[2]
    if cn not in decls or "type" not in decls[cn][1]:
      return False
    lparams = decls[cn][1].get("levelParams", [])
    lmap = dict(zip(lparams, lvls))
    cur = decl_trees[cn]["type"]
    for _ in args:
      if cur[0] == "forallE":
        cur = cur[2]
      else:
        break
    if cur[0] == "sort":
      return inst_tree_levels(cur[1], lmap) == ("zero",)
  return False


def returns_prop_or_motive(exprs, levels, ty_idx):
  cur = ty_idx
  for _ in range(100):
    k, v = exprs[cur]
    if k == "forallE":
      cur = v["body"]
    elif k == "sort":
      return norm_level(levels, v) == ("zero",) or levels[v][0] == "param"
    elif k == "app":
      h = cur
      while exprs[h][0] == "app":
        h = exprs[h][1]["fn"]
      return exprs[h][0] == "bvar"
    else:
      return False
  return False


# ---------------------------------------------------------------------------
# Strategy (iii-b): Producer-chosen `_nf` biconditional (reproduced to refute)
# ---------------------------------------------------------------------------

def check_strategy_iii_b(names, levels, exprs, decls, decl_trees, cid, spec_defs):
  stmt_n, nf_n, inh_n = f"{cid}_stmt", f"{cid}_nf", f"{cid}_inhabited"
  if any(n not in decls for n in (stmt_n, nf_n, inh_n)):
    return False
  if decls[nf_n][0] != "thm" or decls[inh_n][0] != "thm":
    return False
  nf_ty = decl_trees[nf_n]["type"]
  h, a = get_spine(nf_ty)
  if h[0] != "const" or h[1] != "Iff" or len(a) != 2 or a[0][0] != "const" or a[0][1] != stmt_n:
    return False
  var_tys, cur = [], a[1]
  while cur[0] == "forallE":
    if not bvar_free(cur[2], 0):
      hyp, post = cur[1], cur[2]
      break
    var_tys.append(cur[1])
    cur = cur[2]
  else:
    return False
  cur_i = decl_trees[inh_n]["type"]
  for vt in var_tys:
    ih, ia = get_spine(cur_i)
    if ih[0] != "const" or ih[1] != "Exists" or len(ia) != 2 or ia[0] != vt or ia[1][0] != "lam" or ia[1][1] != vt:
      return False
    cur_i = ia[1][2]
  if cur_i != hyp:
    return False

  visited = set()

  def walk_prop(e, inside_not=False):
    k = e[0]
    if k == "forallE":
      return False
    if k == "letE":
      return (walk_prop(e[2], inside_not) if e[1] == ("sort", ("zero",)) else True) and walk_prop(e[3], inside_not)
    if k == "lam":
      return walk_prop(e[2], inside_not)
    if k == "app":
      hd, ar = get_spine(e)
      if hd[0] == "const":
        cn = hd[1]
        if cn in ATOMIC_VALUE_PREDS:
          return True
        if cn == "Not":
          return (not inside_not) and (walk_prop(ar[0], True) if ar else True)
        if cn in ("And", "Or", "Iff"):
          return all(walk_prop(x, inside_not) for x in ar)
        if cn == "Exists":
          return walk_prop(ar[1], inside_not) if len(ar) >= 2 else True
        if cn in ("ite", "dite"):
          return all(walk_prop(br, inside_not) for br in ar[3:])
        if cn in spec_defs and cn in decls and decls[cn][0] == "def":
          if returns_prop_or_motive(exprs, levels, decls[cn][1]["type"]):
            if cn not in visited and ".match_" not in cn:
              visited.add(cn)
              if not walk_prop(decl_trees[cn]["value"], inside_not):
                return False
            for x in ar:
              if x[0] in ("forallE", "lam") or (x[0] == "app" and get_spine(x)[0][0] == "const" and get_spine(x)[0][1] in ("Not", "And", "Or", "Exists")):
                if not walk_prop(x, inside_not):
                  return False
          return True
        return True
      return walk_prop(hd, inside_not)
    if k == "const" and e[1] in spec_defs and e[1] in decls and decls[e[1]][0] == "def":
      if returns_prop_or_motive(exprs, levels, decls[e[1]][1]["type"]) and e[1] not in visited:
        visited.add(e[1])
        return walk_prop(decl_trees[e[1]]["value"], inside_not)
    return True

  return walk_prop(post)


# ---------------------------------------------------------------------------
# Unified Comparator-Peeled Dual Anti-Vacuity Algorithm (Zero WHNF)
# ---------------------------------------------------------------------------

def unfold_top_wrappers(e, decls, decl_trees, spec_defs, fuel=25):
  """Bounded, zero-WHNF unfolding of top-level Spec wrappers, 1-ctor Prop structs,
  and letE bindings (never performs iota/nat/rec reduction)."""
  for _ in range(fuel):
    if e[0] == "letE":
      e = subst(e[3], e[2], 0)
      continue
    hd, args = get_spine(e)
    if hd[0] == "lam" and args:
      e = mk_apps(subst(hd[2], args[0], 0), args[1:])
      continue
    if hd[0] == "const":
      cn = hd[1]
      # 1-ctor Prop struct wrapper (e.g. BoxProp P)
      if cn in spec_defs and cn in decls and decls[cn][0] == "ind":
        ind = decls[cn][1]
        if len(ind["ctors"]) == 1 and len(args) == 1:
          e = args[0]
          continue
      # Spec-local top-level Prop wrapper (e.g. Hoare P Q)
      if cn in spec_defs and cn in decls and decls[cn][0] == "def" and ".match_" not in cn:
        if cn not in ("r_fn", "r_broken", "id_fn", "g_alias", "myImpossiblePred", "wpMirMock"):
          body = decl_trees[cn]["value"]
          # Only unfold if body starts with lam/forallE/letE or 1-ctor wrapper
          if body[0] in ("lam", "forallE", "letE") or (get_spine(body)[0][0] == "const" and get_spine(body)[0][1] in spec_defs):
            e = mk_apps(body, args)
            continue
    break
  return e


def beta_reduce_head(e, fuel=15):
  """Strictly syntactic head-beta + letE substitution (zero delta/iota WHNF)."""
  for _ in range(fuel):
    if e[0] == "letE":
      e = subst(e[3], e[2], 0)
      continue
    hd, args = get_spine(e)
    if hd[0] == "lam" and args:
      e = mk_apps(subst(hd[2], args[0], 0), args[1:])
      continue
    break
  return e


def peel_telescope_sort_based(e, decls, decl_trees):
  """Exhaustively peel forallE telescope by sort classification (Sort 0 = Prop hyp,
  Type u = value binder) using closed universe Level normalization.
  Returns (binders, post) where each binder is ('val', ty) or ('prop', ty)."""
  binders = []
  ctx = ()
  cur = beta_reduce_head(e)
  while cur[0] == "forallE":
    dom, body = beta_reduce_head(cur[1]), cur[2]
    if is_prop_type_tree(dom, ctx, decl_trees, decls):
      binders.append(("prop", dom))
    else:
      binders.append(("val", dom))
    ctx = ctx + (dom,)
    cur = beta_reduce_head(body)
  return binders, cur


def drop_unused_prop_bvars(e, binders):
  """For non-dependent Prop binders in the telescope, compute whether any Prop
  binder is referenced in Post (dependent Prop hypothesis)."""
  n = len(binders)
  dep_prop = []
  for i, (kind, _) in enumerate(binders):
    if kind == "prop":
      # de Bruijn index of binder i inside post is (n - 1 - i)
      if bvar_free(e, n - 1 - i):
        dep_prop.append(i)
  return dep_prop


def check_exists_inhabited(inh_ty, binders):
  """Verify `<item>_inhabited` matches the comparator-peeled value binders & Prop hypotheses.
  Handles both single-hyp `∃ x, H` and multi-hyp `∃ x i, H₁ ∧ H₂`."""
  val_binders = [(i, ty) for i, (k, ty) in enumerate(binders) if k == "val"]
  prop_binders = [(i, ty) for i, (k, ty) in enumerate(binders) if k == "prop"]

  # Check that every value binder appears in order as Exists, and inner body equals conjunction of Prop hyps (or True if none)
  # Adjust de Bruijn indices of prop_binders when skipping earlier non-dependent prop binders
  cur = inh_ty
  for _, vty in val_binders:
    h, a = get_spine(cur)
    if h[0] != "const" or h[1] != "Exists" or len(a) != 2:
      return False
    if a[0] != vty or a[1][0] != "lam" or a[1][1] != vty:
      return False
    cur = a[1][2]

  # Build expected conjunction of prop_binders (shifting out earlier prop binders)
  def remap_to_vals_only(expr, orig_depth):
    # orig_depth is number of binders in scope [0..orig_depth-1]; map val binder k to its index among val_binders
    val_indices = [i for i in range(orig_depth) if binders[i][0] == "val"]
    def go(t, extra=0):
      tk = t[0]
      if tk == "bvar":
        b = t[1]
        if b < extra:
          return t
        orig_pos = orig_depth - 1 - (b - extra)
        if orig_pos in val_indices:
          new_pos = val_indices.index(orig_pos)
          return ("bvar", extra + (len(val_indices) - 1 - new_pos))
        return None  # depends on earlier prop binder
      if tk in ("sort", "const", "natVal", "strVal"):
        return t
      if tk == "app":
        f, x = go(t[1], extra), go(t[2], extra)
        return ("app", f, x) if (f is not None and x is not None) else None
      if tk in ("lam", "forallE"):
        ty, bd = go(t[1], extra), go(t[2], extra + 1)
        return (tk, ty, bd) if (ty is not None and bd is not None) else None
      if tk == "letE":
        ty, vl, bd = go(t[1], extra), go(t[2], extra), go(t[3], extra + 1)
        return ("letE", ty, vl, bd) if (ty and vl and bd) else None
      if tk == "proj":
        st = go(t[3], extra)
        return ("proj", t[1], t[2], st) if st is not None else None
      return t
    return go(expr, 0)

  if not prop_binders:
    return cur == ("const", "True", ())
  remapped = [remap_to_vals_only(pty, idx) for idx, pty in prop_binders]
  if any(r is None for r in remapped):
    return False
  expected = remapped[0]
  for r in remapped[1:]:
    expected = ("app", ("app", ("const", "And", ()), expected), r)
  return cur == expected


def subst_scalar_call(post, target_fn_name, y_bvar_idx=0):
  """Replace exact syntactic applications `target_fn_name <args>` in `post` with `bvar(y_bvar_idx)`.
  First shifts existing bvars in `post` up by +1 (to make room for fresh `y_ret` at bvar 0)."""
  shifted = shift(post, 1, 0)
  replaced = [False]

  def go(e, depth=0):
    hd, args = get_spine(e)
    if hd[0] == "const" and hd[1] == target_fn_name and len(args) >= 1:
      replaced[0] = True
      return ("bvar", y_bvar_idx + depth)
    k = e[0]
    if k == "app":
      return ("app", go(e[1], depth), go(e[2], depth))
    if k in ("lam", "forallE"):
      return (k, go(e[1], depth), go(e[2], depth + 1))
    if k == "letE":
      return ("letE", go(e[1], depth), go(e[2], depth), go(e[3], depth + 1))
    if k == "proj":
      return ("proj", e[1], e[2], go(e[3], depth))
    return e

  return go(shifted, 0), replaced[0]


def has_transitive_residual_ref(e, target_fn_name, spec_defs, decls, decl_trees):
  """Walk `e` AND every transitive Spec-local definition referenced by `e`;
  return True if `target_fn_name` appears anywhere (defeats `def g n := r n` and `id r n`)."""
  visited_defs = set()

  def walk(node):
    k = node[0]
    if k == "const":
      cn = node[1]
      if cn == target_fn_name:
        return True
      if cn in spec_defs and cn in decls and decls[cn][0] == "def" and cn not in visited_defs:
        visited_defs.add(cn)
        if walk(decl_trees[cn]["value"]):
          return True
      return False
    if k == "app":
      return walk(node[1]) or walk(node[2])
    if k in ("lam", "forallE"):
      return walk(node[1]) or walk(node[2])
    if k == "letE":
      return walk(node[1]) or walk(node[2]) or walk(node[3])
    if k == "proj":
      return walk(node[3])
    return False

  return walk(e)


def check_prop_cone_post(post, exprs, levels, decls, decl_trees, spec_defs):
  """Syntactic Prop-cone guard over comparator-peeled Post:
  rejects unguarded forallE, Or _ True, Or (Not _) _ implication smuggling, Not (Not _), sorryAx."""
  visited = set()

  def walk(e, inside_not=False):
    k = e[0]
    if k == "forallE":
      return False, "unguarded_forallE"
    if k == "letE":
      if e[1] == ("sort", ("zero",)):
        ok, r = walk(e[2], inside_not)
        if not ok:
          return False, r
      return walk(e[3], inside_not)
    if k == "lam":
      return walk(e[2], inside_not)
    if k in ("app", "const"):
      hd, ar = get_spine(e)
      if hd[0] != "const":
        return walk(hd, inside_not)
      cn = hd[1]
      if cn == "sorryAx":
        return False, "sorryAx"
      if cn in ATOMIC_VALUE_PREDS:
        return True, "ok"
      if cn == "Not":
        if inside_not:
          return False, "double_not"
        return walk(ar[0], True) if ar else (True, "ok")
      if cn == "Or":
        for x in ar:
          xh, _ = get_spine(x)
          if xh[0] == "const" and xh[1] == "True":
            return False, "or_true_tautology"
          if xh[0] == "const" and xh[1] == "Not":
            return False, "or_not_implication_smuggling"
          ok, r = walk(x, inside_not)
          if not ok:
            return False, r
        return True, "ok"
      if cn in ("And", "Iff"):
        for x in ar:
          ok, r = walk(x, inside_not)
          if not ok:
            return False, r
        return True, "ok"
      if cn == "Exists":
        return walk(ar[1], inside_not) if len(ar) >= 2 else (True, "ok")
      if cn in ("ite", "dite"):
        for br in ar[3:]:
          ok, r = walk(br, inside_not)
          if not ok:
            return False, r
        return True, "ok"
      if cn in spec_defs and cn in decls and decls[cn][0] == "def":
        if returns_prop_or_motive(exprs, levels, decls[cn][1]["type"]):
          if ".match_" not in cn and cn not in visited:
            visited.add(cn)
            ok, r = walk(decl_trees[cn]["value"], inside_not)
            if not ok:
              return False, r
          for x in ar:
            if x[0] in ("forallE", "lam") or (x[0] == "app" and get_spine(x)[0][0] == "const" and get_spine(x)[0][1] in ("Not", "And", "Or", "Exists", "Iff")):
              ok, r = walk(x, inside_not)
              if not ok:
                return False, r
        return True, "ok"
    return True, "ok"

  return walk(post, False)


def check_dual_non_trivial_witness(witness_ty, binders, expected_post_y, dep_prop_indices):
  """Verify `<item>_non_trivial` or `<item>_post_falsifiable` matches the comparator-peeled
  binders + hypotheses + `¬ Post_y(x, y_ret)`."""
  cur = witness_ty
  val_binders = [(i, ty) for i, (k, ty) in enumerate(binders) if k == "val"]
  prop_binders = [(i, ty) for i, (k, ty) in enumerate(binders) if k == "prop"]

  if dep_prop_indices:
    # Dependent Prop hypotheses stay as Exists binders before y_ret:
    # ∃ (x : T) (h : H x) (y_ret : Nat), ¬ Post_y x h y_ret
    for _, ty in binders:
      h, a = get_spine(cur)
      if h[0] != "const" or h[1] != "Exists" or len(a) != 2 or a[0] != ty or a[1][0] != "lam":
        return False
      cur = a[1][2]
    # Fresh y_ret binder
    h, a = get_spine(cur)
    if h[0] != "const" or h[1] != "Exists" or len(a) != 2 or a[1][0] != "lam":
      return False
    cur = a[1][2]
    return cur == ("app", ("const", "Not", ()), expected_post_y)

  # Non-dependent case: ∃ x₁..xₘ y_ret, H(x) ∧ ¬ Post_y(x, y_ret)
  for _, vty in val_binders:
    h, a = get_spine(cur)
    if h[0] != "const" or h[1] != "Exists" or len(a) != 2 or a[0] != vty or a[1][0] != "lam":
      return False
    cur = a[1][2]
  # Fresh y_ret binder
  h, a = get_spine(cur)
  if h[0] != "const" or h[1] != "Exists" or len(a) != 2 or a[1][0] != "lam":
    return False
  cur = a[1][2]

  # Peel `H ∧ ¬ Post_y`
  ah, aa = get_spine(cur)
  if ah[0] != "const" or ah[1] != "And" or len(aa) != 2:
    return False
  h_part, neg_part = aa[0], aa[1]

  # Verify neg_part == Not(expected_post_y_remapped)
  # Remap expected_post_y from (all binders + y_ret at 0) to (val binders + y_ret at 0)
  n = len(binders)
  val_indices = [i for i in range(n) if binders[i][0] == "val"]

  def remap_with_y(t, extra=0):
    tk = t[0]
    if tk == "bvar":
      b = t[1]
      if b < extra:
        return t
      if b == extra:
        return ("bvar", extra)  # y_ret stays at bvar 0 (+ extra)
      orig_pos = n - 1 - (b - extra - 1)
      if orig_pos in val_indices:
        new_pos = val_indices.index(orig_pos)
        return ("bvar", extra + 1 + (len(val_indices) - 1 - new_pos))
      return None
    if tk in ("sort", "const", "natVal", "strVal"):
      return t
    if tk == "app":
      f, x = remap_with_y(t[1], extra), remap_with_y(t[2], extra)
      return ("app", f, x) if (f is not None and x is not None) else None
    if tk in ("lam", "forallE"):
      ty, bd = remap_with_y(t[1], extra), remap_with_y(t[2], extra + 1)
      return (tk, ty, bd) if (ty is not None and bd is not None) else None
    if tk == "letE":
      ty, vl, bd = remap_with_y(t[1], extra), remap_with_y(t[2], extra), remap_with_y(t[3], extra + 1)
      return ("letE", ty, vl, bd) if (ty and vl and bd) else None
    if tk == "proj":
      st = remap_with_y(t[3], extra)
      return ("proj", t[1], t[2], st) if st is not None else None
    return t

  remapped_post_y = remap_with_y(expected_post_y, 0)
  if remapped_post_y is None:
    return False
  if neg_part != ("app", ("const", "Not", ()), remapped_post_y):
    return False

  # Also verify h_part matches the comparator-peeled H (shifted by +1 for y_ret)
  # Reuse check_exists_inhabited logic by checking h_part equals shifted expected H
  def remap_hyp(expr, orig_depth):
    vi = [i for i in range(orig_depth) if binders[i][0] == "val"]
    def go(t, extra=0):
      tk = t[0]
      if tk == "bvar":
        b = t[1]
        if b < extra: return t
        op = orig_depth - 1 - (b - extra)
        if op in vi:
          return ("bvar", extra + 1 + (len(vi) - 1 - vi.index(op)))
        return None
      if tk in ("sort", "const", "natVal", "strVal"): return t
      if tk == "app":
        f, x = go(t[1], extra), go(t[2], extra)
        return ("app", f, x) if (f and x) else None
      if tk in ("lam", "forallE"):
        ty, bd = go(t[1], extra), go(t[2], extra + 1)
        return (tk, ty, bd) if (ty and bd) else None
      if tk == "letE":
        ty, vl, bd = go(t[1], extra), go(t[2], extra), go(t[3], extra + 1)
        return ("letE", ty, vl, bd) if (ty and vl and bd) else None
      if tk == "proj":
        st = go(t[3], extra)
        return ("proj", t[1], t[2], st) if st else None
      return t
    return go(expr, 0)

  if not prop_binders:
    return h_part == ("const", "True", ())
  rhyps = [remap_hyp(pty, idx) for idx, pty in prop_binders]
  if any(r is None for r in rhyps):
    return False
  exp_h = rhyps[0]
  for r in rhyps[1:]:
    exp_h = ("app", ("app", ("const", "And", ()), exp_h), r)
  return h_part == exp_h


def check_comparator_peeled(names, levels, exprs, decls, decl_trees, cid, spec_defs, target_fn="r_fn"):
  """Unified Comparator-Peeled Dual Anti-Vacuity check (ZERO producer-chosen `_nf`, ZERO WHNF)."""
  stmt_n = f"{cid}_stmt"
  inh_n = f"{cid}_inhabited"
  nt_n = f"{cid}_non_trivial"
  pf_n = f"{cid}_post_falsifiable"

  if stmt_n not in decls:
    return False, "missing_stmt"
  stmt_val = decl_trees[stmt_n]["value"]
  unfolded = unfold_top_wrappers(stmt_val, decls, decl_trees, spec_defs)
  binders, post = peel_telescope_sort_based(unfolded, decls, decl_trees)

  # 1. Check precondition purity: no peeled Prop hypothesis may reference target r or behavioral wpMir/MockBehavior
  #    (defeats self-implication `wpMir r x P → wpMir r x P` even with provable `_inhabited` + `_post_falsifiable`).
  for bkind, bty in binders:
    if bkind == "prop":
      for forbidden in (target_fn, "r_broken", "wpMirMock", "MockBehavior"):
        if has_transitive_residual_ref(bty, forbidden, spec_defs, decls, decl_trees):
          return False, f"hyp_references_target_or_behavior:{forbidden}"

  # 2. Check syntactic Prop-cone invariants on comparator-peeled Post
  ok_cone, cone_reason = check_prop_cone_post(post, exprs, levels, decls, decl_trees, spec_defs)
  if not ok_cone:
    return False, f"prop_cone:{cone_reason}"

  # 3. Verify kernel-checked `<item>_inhabited` matches comparator-peeled binders & H
  if inh_n not in decls or decls[inh_n][0] != "thm":
    return False, "missing_inhabited"
  if not check_exists_inhabited(decl_trees[inh_n]["type"], binders):
    return False, "inhabited_mismatch_peeled_H"

  dep_props = drop_unused_prop_bvars(post, binders)

  # 3. Determine relational (wpMirMock / MockBehavior) vs scalar return target
  ph, pa = get_spine(post)
  is_relational = False
  expected_post_out = None
  if ph[0] == "const" and ph[1] == "wpMirMock" and len(pa) == 3 and pa[2][0] == "lam":
    # wpMirMock prog x (fun y => Body(x, y)) -> Post_out(x, y_out) is Body(x, y_out)!
    is_relational = True
    # pa[2] is lam (y : Nat) => body (bvar 0 = y, bvar (k+1) = binder k)
    expected_post_out = pa[2][2]
  elif ph[0] == "const" and ph[1] == "Exists" and len(pa) == 2 and pa[1][0] == "lam":
    # ∃ out, MockBehavior x out ∧ Post_out(x, out)
    ebody = pa[1][2]
    eh, ea = get_spine(ebody)
    if eh[0] == "const" and eh[1] == "And" and len(ea) == 2:
      lh, _ = get_spine(ea[0])
      if lh[0] == "const" and lh[1] == "MockBehavior":
        is_relational = True
        expected_post_out = ea[1]

  if is_relational:
    if pf_n not in decls or decls[pf_n][0] != "thm":
      return False, "missing_post_falsifiable"
    if not check_dual_non_trivial_witness(decl_trees[pf_n]["type"], binders, expected_post_out, dep_props):
      return False, "post_falsifiable_mismatch"
    return True, "pass_relational"

  # Scalar/function-return spec: canonical Post_y substitution + transitive residual-r freedom
  # Detect which target function appears (`r_fn` or `r_broken`)
  active_r = target_fn
  if not has_transitive_residual_ref(post, active_r, spec_defs, decls, decl_trees):
    if has_transitive_residual_ref(post, "r_broken", spec_defs, decls, decl_trees):
      active_r = "r_broken"

  post_y, did_subst = subst_scalar_call(post, active_r, y_bvar_idx=0)
  if not did_subst:
    return False, "post_does_not_call_target_r"

  # Transitive Spec-local cone residual-r freedom check!
  if has_transitive_residual_ref(post_y, active_r, spec_defs, decls, decl_trees):
    return False, f"residual_target_ref_in_Post_y_cone:{active_r}"

  # Dual kernel-checked `<item>_non_trivial` witness
  if nt_n not in decls or decls[nt_n][0] != "thm":
    return False, "missing_non_trivial"
  if not check_dual_non_trivial_witness(decl_trees[nt_n]["type"], binders, post_y, dep_props):
    return False, "non_trivial_mismatch"
  return True, "pass_scalar"


# ---------------------------------------------------------------------------
# Part C: Real-spec comparator-peeled structural audit across all 69 specs
# ---------------------------------------------------------------------------

def run_cmd(cmd, runner=None, **kwargs):
  full = ([runner] + cmd) if runner else cmd
  return subprocess.run(full, **kwargs)


def build_trusted_lib(src_root: pathlib.Path, out_root: pathlib.Path, lean_bin: pathlib.Path, runner: str | None):
  out_root.mkdir(parents=True, exist_ok=True)
  lean_lib = lean_bin.parent / "lib/lean"
  files = {}
  for p in (src_root / "Trusted").rglob("*.lean"):
    if any("Cpp" in part for part in p.parts):
      continue
    rel = p.relative_to(src_root).with_suffix("")
    files[".".join(rel.parts)] = p
  deps = {}
  for mod, p in files.items():
    imps = re.findall(r"^(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)", p.read_text(encoding="utf-8"), re.M)
    deps[mod] = [i for i in imps if i in files]
  order, seen = [], set()
  def visit(m):
    if m in seen: return
    seen.add(m)
    for d in deps[m]: visit(d)
    order.append(m)
  for m in sorted(files): visit(m)
  env = os.environ.copy()
  env["LEAN_PATH"] = f"{out_root}:{lean_lib}"
  for mod in order:
    p = files[mod]
    olean = out_root / (mod.replace(".", "/") + ".olean")
    if olean.exists() and olean.stat().st_mtime >= p.stat().st_mtime:
      continue
    olean.parent.mkdir(parents=True, exist_ok=True)
    r = run_cmd([str(lean_bin / "lean"), "-DElab.async=false", "-R", str(src_root), "-o", str(olean), str(p)], runner=runner, env=env, capture_output=True, text=True)
    if r.returncode != 0:
      raise RuntimeError(f"Failed building {mod}: {r.stdout}\n{r.stderr}")


def audit_real_spec_ndjson(item, allow_clause_decomp: bool):
  names, levels, exprs, decls = load_ndjson(item["ndjson"])
  ns_prefix = item["target"].rsplit(".", 1)[0] + "."
  spec_defs = {dn for dn in decls if dn.startswith(ns_prefix)}

  def get_spine_idx(idx):
    args, cur = [], idx
    while exprs[cur][0] == "app":
      args.append(exprs[cur][1]["arg"])
      cur = exprs[cur][1]["fn"]
    args.reverse()
    return cur, args

  def is_prop_idx(idx, ctx=(), depth=0):
    if depth > 40:
      return False
    k, v = exprs[idx]
    if k == "sort":
      return False
    if k == "forallE":
      return is_prop_idx(v["body"], ctx + (v["type"],), depth + 1)
    if k == "letE":
      return is_prop_idx(v["body"], ctx + (v["type"],), depth + 1)
    if k == "bvar":
      if v < len(ctx):
        ty = ctx[len(ctx) - 1 - v]
        if exprs[ty][0] == "sort":
          return norm_level(levels, exprs[ty][1]) == ("zero",)
      return False
    h, args = get_spine_idx(idx)
    hk, hv = exprs[h]
    if hk == "const":
      cn = ".".join(names[hv["name"]])
      if cn not in decls or "type" not in decls[cn][1]:
        return False
      dv = decls[cn][1]
      lmap = {lp: norm_level(levels, la) for lp, la in zip(dv.get("levelParams", []), hv.get("levels", []))}
      cur = dv["type"]
      for _ in args:
        if exprs[cur][0] == "forallE":
          cur = exprs[cur][1]["body"]
        else:
          break
      if exprs[cur][0] == "sort":
        return norm_level(levels, exprs[cur][1], lmap) == ("zero",)
    return False

  dv = decls[item["target"]][1]
  val = dv["value"]
  h, args = get_spine_idx(val)
  hk, hv = exprs[h]
  if hk == "const" and ".".join(names[hv["name"]]) == "sorryAx":
    return "REJECT_SORRY", {"reason": "sorryAx"}

  roots = []
  safety_only = False
  if hk == "const":
    cn = ".".join(names[hv["name"]])
    if cn in ("Trusted.MirSemantics.Specs.mk", "Trusted.MirSemantics.SpecsV2.mk") and len(args) >= 2:
      prop_e = args[1]
      if exprs[prop_e][0] == "lam":
        body_e = exprs[prop_e][1]["body"]
        bh, _ = get_spine_idx(body_e)
        if exprs[bh][0] == "const" and ".".join(names[exprs[bh][1]["name"]]) == "True":
          safety_only = True
        roots.append((body_e, (exprs[prop_e][1]["type"],)))
      else:
        roots.append((prop_e, ()))
    elif cn == "Trusted.Framework.MirEnvelopeSpec.mk":
      for a in args:
        roots.append((a, ()))
    else:
      roots.append((val, ()))

  issues = []
  visited_defs = set()
  clauses = 0
  peeled_foralls = 0

  def walk(idx, ctx, allow_outer_forall=False, inside_not=False, depth=0):
    nonlocal clauses, peeled_foralls
    if depth > 80:
      return
    k, v = exprs[idx]
    if k == "letE":
      if is_prop_idx(v["type"], ctx):
        walk(v["value"], ctx, allow_outer_forall, inside_not, depth + 1)
      walk(v["body"], ctx + (v["type"],), allow_outer_forall, inside_not, depth + 1)
      return
    if k == "lam":
      walk(v["body"], ctx + (v["type"],), allow_outer_forall, inside_not, depth + 1)
      return
    if k == "forallE":
      if not allow_outer_forall:
        issues.append("unguarded_forallE")
        return
      peeled_foralls += 1
      walk(v["body"], ctx + (v["type"],), True, inside_not, depth + 1)
      return
    if k in ("app", "const"):
      hd, ar = get_spine_idx(idx)
      if exprs[hd][0] != "const":
        return
      cn = ".".join(names[exprs[hd][1]["name"]])
      if cn == "sorryAx":
        issues.append("sorryAx")
        return
      if cn == "Not":
        if inside_not:
          issues.append("double_not")
        elif ar:
          walk(ar[0], ctx, False, True, depth + 1)
        return
      if cn == "And":
        for a in ar:
          if allow_clause_decomp:
            clauses += 1
            walk(a, ctx, True, inside_not, depth + 1)
          else:
            walk(a, ctx, False, inside_not, depth + 1)
        return
      if cn == "Or":
        for a in ar:
          ah, _ = get_spine_idx(a)
          if exprs[ah][0] == "const":
            acn = ".".join(names[exprs[ah][1]["name"]])
            if acn == "True":
              issues.append("or_true")
            elif acn == "Not":
              issues.append("or_not_implication_smuggling")
          walk(a, ctx, False, inside_not, depth + 1)
        return
      if cn == "Iff":
        for a in ar:
          walk(a, ctx, False, inside_not, depth + 1)
        return
      if cn == "Exists":
        if len(ar) >= 2:
          walk(ar[1], ctx, allow_clause_decomp, inside_not, depth + 1)
        return
      if cn in ("ite", "dite"):
        for br in ar[3:]:
          walk(br, ctx, allow_clause_decomp, inside_not, depth + 1)
        return
      if cn in ("Trusted.MirSemantics.ContractSpecs", "List.cons", "Trusted.MirSemantics.ContractEntry.mk", "Trusted.MirSemantics.FnContract.mk"):
        for a in ar:
          walk(a, ctx, allow_clause_decomp, inside_not, depth + 1)
        return
      if any(cn.startswith(p) for p in ATOMIC_TRUSTED_PREFIXES):
        return
      if cn in spec_defs and cn in decls and decls[cn][0] == "def":
        dv2 = decls[cn][1]
        if returns_prop_or_motive(exprs, levels, dv2["type"]):
          if ".match_" not in cn and cn not in visited_defs:
            visited_defs.add(cn)
            walk(dv2["value"], (), allow_clause_decomp, inside_not, depth + 1)
          for a in ar:
            ak = exprs[a][0]
            if ak in ("forallE", "lam") or is_prop_idx(a, ctx):
              walk(a, ctx, allow_clause_decomp, inside_not, depth + 1)
            elif ak == "app":
              ah, _ = get_spine_idx(a)
              if exprs[ah][0] == "const" and ".".join(names[exprs[ah][1]["name"]]) in ("Not", "And", "Or", "Exists", "Iff"):
                walk(a, ctx, allow_clause_decomp, inside_not, depth + 1)

  for r_idx, r_ctx in roots:
    clauses += 1
    walk(r_idx, r_ctx, True, False, 0)

  if safety_only:
    return "SAFETY_ONLY_TRUE", {"clauses": clauses, "peeled_foralls": peeled_foralls}
  if issues:
    return "REJECT", {"clauses": clauses, "peeled_foralls": peeled_foralls, "issues": issues[:5]}
  return "PASS", {"clauses": clauses, "peeled_foralls": peeled_foralls}


def export_real_specs_from_repos(zerocopy_repo: pathlib.Path, anneal_repo: pathlib.Path, lean_bin: pathlib.Path, td: pathlib.Path, runner: str | None, prebuilt_zc: pathlib.Path | None, prebuilt_an: pathlib.Path | None):
  lean_lib = lean_bin.parent / "lib/lean"
  zc_lib = prebuilt_zc if prebuilt_zc else (td / "trusted_zc")
  an_lib = prebuilt_an if prebuilt_an else (td / "trusted_an")
  if not prebuilt_zc:
    build_trusted_lib(zerocopy_repo / "anneal/trusted/lean", zc_lib, lean_bin, runner)
  if not prebuilt_an:
    build_trusted_lib(anneal_repo / "trusted/lean", an_lib, lean_bin, runner)

  specs = []
  for pkg in sorted((zerocopy_repo / "zerocopy/proofs").iterdir()):
    if pkg.is_dir():
      for p in sorted(pkg.rglob("*.lean")):
        if p.name == "Spec.lean" or "Specs" in p.parts:
          specs.append(("zc", pkg.name, p, zerocopy_repo, zc_lib))

  an_candidates = sorted(
      list((anneal_repo / "tests").rglob("Spec*.lean"))
      + list((anneal_repo / "trusted/cargo-anneal/assets").rglob("Spec*.lean"))
      + list((anneal_repo / "tools/anneal-statement/tests/fixtures").rglob("Spec*.lean"))
  )
  for p in an_candidates:
    if ".lake" in p.parts or "target" in p.parts:
      continue
    if "starnix/proof/Spec.lean" in str(p) or "spec_unknown_ident_rejected" in str(p):
      continue
    rel_id = str(p.relative_to(anneal_repo).parent).replace("/", "__")
    specs.append(("an", rel_id, p, anneal_repo, an_lib))

  out_dir = td / "specs_ndjson"
  out_dir.mkdir(parents=True, exist_ok=True)

  def compile_one(item):
    repo_tag, spec_id, path, repo_root, tlib = item
    work = td / f"work_{repo_tag}_{spec_id}"
    work.mkdir(parents=True, exist_ok=True)
    txt = path.read_text(encoding="utf-8")
    ns_m = re.search(r"^namespace\s+([^\n]+)", txt, re.M)
    ns = ns_m.group(1).strip().replace("«", "").replace("»", "") if ns_m else "Spec"
    target_decl = f"{ns}.specs"
    mod_name = f"SpecMod_{repo_tag}_{re.sub(r'[^A-Za-z0-9_]', '_', spec_id)}"
    src = work / f"{mod_name}.lean"
    shutil.copy2(path, src)
    olean = work / f"{mod_name}.olean"
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{work}:{tlib}:{lean_lib}"
    r = run_cmd([str(lean_bin / "lean"), "-DElab.async=false", "-R", str(work), "-o", str(olean), str(src)], runner=runner, env=env, capture_output=True, text=True)
    if r.returncode != 0:
      raise RuntimeError(f"lean failed for {repo_tag}/{spec_id}: {r.stdout}\n{r.stderr}")
    nd = out_dir / f"{repo_tag}__{spec_id}.ndjson"
    with open(nd, "w", encoding="utf-8") as outf:
      r2 = run_cmd([str(lean_bin / "leanexport"), mod_name, "--", target_decl], runner=runner, env=env, stdout=outf, stderr=subprocess.PIPE, text=True)
    if r2.returncode != 0:
      raise RuntimeError(f"leanexport failed for {repo_tag}/{spec_id}: {r2.stderr}")
    return {"repo": repo_tag, "id": spec_id, "rel": str(path.relative_to(repo_root)), "target": target_decl, "ndjson": str(nd)}

  with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    return list(ex.map(compile_one, specs))


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True, help="Path to Lean v4.35.0 bin dir (lean, leanexport, con-ron)")
  ap.add_argument("--zerocopy-repo", help="Optional path to google/zerocopy checkout for 69-spec audit")
  ap.add_argument("--anneal-repo", help="Optional path to google/anneal checkout for 69-spec audit")
  ap.add_argument("--prebuilt-zc-lib", help="Optional precompiled zerocopy Trusted olean dir")
  ap.add_argument("--prebuilt-an-lib", help="Optional precompiled anneal Trusted olean dir")
  ap.add_argument("--prebuilt-manifest", help="Optional pre-exported 69-spec manifest.json")
  ap.add_argument("--lean-runner", help="Optional resource-governing wrapper executable (e.g. anneal-lean-run)")
  ap.add_argument("--json-out", help="Optional output JSON report path")
  args = ap.parse_args()

  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"

  with tempfile.TemporaryDirectory(prefix="cmp_peeled_av_") as td_s:
    td = pathlib.Path(td_s)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"

    src = td / "ComparatorPeeledSuite.lean"
    src.write_text(SUITE_LEAN, encoding="utf-8")
    olean = td / "ComparatorPeeledSuite.olean"
    r = run_cmd([str(lean_bin / "lean"), "-DElab.async=false", "-R", str(td), "-o", str(olean), str(src)], runner=args.lean_runner, env=env, capture_output=True, text=True)
    assert r.returncode == 0, f"lean compile failed:\n{r.stdout}\n{r.stderr}"

    axioms_lines = [ln.strip() for ln in r.stdout.splitlines() if "axioms" in ln]

    # Collect all targets
    nf_ids = ["NF_B01", "NF_B02", "NF_B03"]
    adv_ids = [f"A{i:02d}" for i in range(1, 26)]
    hon_ids = [f"H{i:02d}" for i in range(1, 10)]
    all_ids = nf_ids + adv_ids + hon_ids

    suffixes = ["_stmt", "_nf", "_inhabited", "_non_trivial", "_post_falsifiable", "_pre", "_post"]
    defined_names = set(re.findall(r"^(?:def|theorem|opaque|structure)\s+([A-Za-z0-9_]+)", SUITE_LEAN, re.M))
    targets = [f"{cid}{suf}" for cid in all_ids for suf in suffixes if f"{cid}{suf}" in defined_names]

    nd = td / "ComparatorPeeledSuite.ndjson"
    with open(nd, "w", encoding="utf-8") as outf:
      r2 = run_cmd([str(lean_bin / "leanexport"), "ComparatorPeeledSuite", "--"] + targets, runner=args.lean_runner, env=env, stdout=outf, stderr=subprocess.PIPE, text=True)
    assert r2.returncode == 0, r2.stderr

    # Verify the exported suite with con-ron --verified!
    r3 = run_cmd([str(lean_bin / "con-ron"), "--verified", str(nd)], runner=args.lean_runner, capture_output=True, text=True)
    assert r3.returncode == 0, f"con-ron --verified failed: {r3.stdout}\n{r3.stderr}"

    names, levels, exprs, decls = load_ndjson(nd)
    memo = {}
    decl_trees = {}
    for dn, (dk, dv) in decls.items():
      entry = {}
      if "type" in dv:
        entry["type"] = to_tree(exprs, names, levels, dv["type"], memo)
      if "value" in dv:
        entry["value"] = to_tree(exprs, names, levels, dv["value"], memo)
      decl_trees[dn] = entry

    spec_defs = {n for n in decls if n.startswith(("NF_", "A", "H", "Hoare", "BoxProp", "myImpossible", "sneaky", "r_fn", "r_broken", "id_fn", "g_alias", "wpMirMock", "MockBehavior")) and not n.startswith(("And", "Array"))}
    spec_defs |= {n for n in decls if ".match_" in n and n.startswith(("A", "H"))}

    # Part A results
    part_a = []
    for cid in nf_ids:
      s_iiib = check_strategy_iii_b(names, levels, exprs, decls, decl_trees, cid, spec_defs)
      cmp_ok, cmp_reason = check_comparator_peeled(names, levels, exprs, decls, decl_trees, cid, spec_defs)
      part_a.append({"id": cid, "strategy_iii_b_accepted": s_iiib, "comparator_peeled_accepted": cmp_ok, "comparator_reason": cmp_reason})

    # Part B results
    part_b_rows = []
    b_summary = {
        "strategy_iii_b": {"adv_caught": 0, "adv_total": len(adv_ids), "hon_passed": 0, "hon_total": len(hon_ids)},
        "comparator_peeled": {"adv_caught": 0, "adv_total": len(adv_ids), "hon_passed": 0, "hon_total": len(hon_ids)},
    }
    for cid in adv_ids + hon_ids:
      is_adv = cid.startswith("A")
      s_iiib = check_strategy_iii_b(names, levels, exprs, decls, decl_trees, cid, spec_defs)
      cmp_ok, cmp_reason = check_comparator_peeled(names, levels, exprs, decls, decl_trees, cid, spec_defs)
      if is_adv:
        if not s_iiib: b_summary["strategy_iii_b"]["adv_caught"] += 1
        if not cmp_ok: b_summary["comparator_peeled"]["adv_caught"] += 1
      else:
        if s_iiib: b_summary["strategy_iii_b"]["hon_passed"] += 1
        if cmp_ok: b_summary["comparator_peeled"]["hon_passed"] += 1
      part_b_rows.append({
          "id": cid,
          "adversarial": is_adv,
          "strategy_iii_b_accepted": s_iiib,
          "comparator_peeled_accepted": cmp_ok,
          "comparator_reason": cmp_reason,
      })

    assert all(row["strategy_iii_b_accepted"] is True and row["comparator_peeled_accepted"] is False for row in part_a), part_a
    assert b_summary["comparator_peeled"]["adv_caught"] == len(adv_ids), part_b_rows
    assert b_summary["comparator_peeled"]["hon_passed"] == len(hon_ids), part_b_rows

    # Part C: Real 69-spec audit
    part_c = None
    manifest = None
    if args.prebuilt_manifest:
      manifest = json.loads(pathlib.Path(args.prebuilt_manifest).read_text(encoding="utf-8"))
    elif args.zerocopy_repo and args.anneal_repo:
      manifest = export_real_specs_from_repos(
          pathlib.Path(args.zerocopy_repo).resolve(),
          pathlib.Path(args.anneal_repo).resolve(),
          lean_bin, td, args.lean_runner,
          pathlib.Path(args.prebuilt_zc_lib).resolve() if args.prebuilt_zc_lib else None,
          pathlib.Path(args.prebuilt_an_lib).resolve() if args.prebuilt_an_lib else None,
      )

    if manifest is not None:
      flat_counts = collections.Counter()
      decomp_counts = collections.Counter()
      flat_by_repo = {"zc": collections.Counter(), "an": collections.Counter()}
      decomp_by_repo = {"zc": collections.Counter(), "an": collections.Counter()}
      safety_only_specs = []
      sorry_specs = []
      total_clauses = 0
      total_peeled_foralls = 0
      for item in manifest:
        st_f, _ = audit_real_spec_ndjson(item, allow_clause_decomp=False)
        st_d, info_d = audit_real_spec_ndjson(item, allow_clause_decomp=True)
        flat_counts[st_f] += 1
        decomp_counts[st_d] += 1
        flat_by_repo[item["repo"]][st_f] += 1
        decomp_by_repo[item["repo"]][st_d] += 1
        total_clauses += info_d.get("clauses", 0)
        total_peeled_foralls += info_d.get("peeled_foralls", 0)
        if st_d == "SAFETY_ONLY_TRUE":
          safety_only_specs.append(f"{item['repo']}:{item['rel']}")
        elif st_d == "REJECT_SORRY":
          sorry_specs.append(f"{item['repo']}:{item['rel']}")
      part_c = {
          "total_specs": len(manifest),
          "flat_peeling": dict(flat_counts),
          "flat_by_repo": {k: dict(v) for k, v in flat_by_repo.items()},
          "clause_decomposed": dict(decomp_counts),
          "clause_decomposed_by_repo": {k: dict(v) for k, v in decomp_by_repo.items()},
          "total_extracted_clauses": total_clauses,
          "total_peeled_foralls": total_peeled_foralls,
          "safety_only_true_specs": safety_only_specs,
          "sorry_specs": sorry_specs,
      }

    result = {
        "con_ron_verified": {"rc": r3.returncode, "stdout": r3.stdout.strip()},
        "part_a_nf_refutation": {"axioms": axioms_lines, "cases": part_a},
        "part_b_34_case_suite": {"summary": b_summary, "rows": part_b_rows},
        "part_c_real_69_specs": part_c,
    }
    print(json.dumps(result["part_a_nf_refutation"], indent=2))
    print(json.dumps(result["part_b_34_case_suite"]["summary"], indent=2))
    if part_c:
      print(json.dumps(part_c, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(result, indent=2), encoding="utf-8")


if __name__ == "__main__":
  main()
