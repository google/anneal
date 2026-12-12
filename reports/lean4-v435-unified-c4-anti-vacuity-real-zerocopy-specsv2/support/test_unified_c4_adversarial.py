#!/usr/bin/env python3
"""Parameterized 51-case Lean v4.35.0 NDJSON test suite for unified_c4_checker.py:
  - 42 adversarial vacuity vectors (V01..V42): must reject 42/42 (0 false accepts)
  - 8 honest non-vacuous controls (H01..H08, con-ron --verified rc=0): must pass 8/8
  - 1 Tier-3 boundary demonstration (B01: disjunctive partial domain collapse)

Evaluates both --prop-inductive-policy=ban and --prop-inductive-policy=peel.
"""

import argparse
import json
import os
import subprocess
import sys
import tempfile

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
from unified_c4_checker import (
    NdjsonEnv,
    UnifiedC4Checker,
    collect_consts_in_expr,
    instantiate1,
    nt,
)

SUITE_LEAN = r"""
import Init.Prelude
import Init.Core

namespace Trusted.MirSemantics
  structure CallerMemory where
    tag : Nat
  structure Out where
    ret : Nat
    callerMem : CallerMemory
  structure Query where
    arg : Nat
    callerMem : CallerMemory
  structure Program where
    id : Nat
  inductive TerminalOut where
    | returned (out : Out)
    | unwound (callerMem : CallerMemory)
    | aborted (callerMem : CallerMemory)
  structure EffectMaskV2 where
    allowAbort : Bool := false
    noUnwind : Bool := true
  def EffectMaskV2.noAbort : EffectMaskV2 := { allowAbort := false, noUnwind := true }
  structure SafeContractV2 where
    behaviorPre : Query → Prop := fun _ => True
    effects : EffectMaskV2 := { allowAbort := false, noUnwind := true }
    postReturn : Query → Out → Prop := fun _ _ => True
    postAbort : Query → CallerMemory → Prop := fun _ _ => False
    postUnwind : Query → CallerMemory → Prop := fun _ _ => False
  opaque BehaviorV2 : Program → Query → TerminalOut → Prop
  opaque DivergesV2 : Program → Query → Prop
  opaque StepV2 : Program → Nat → Prop
  opaque wpMir : Program → Query → (TerminalOut → Prop) → Prop
  def SatisfiesPostV2 (p : Program) (q : Query) (post : TerminalOut → Prop) : Prop :=
    ∀ out : TerminalOut, BehaviorV2 p q out → post out
  def BodySatisfiesSafeContractV2 (p : Program) (defId : Nat) (body : Nat) (c : SafeContractV2) : Prop :=
    ∀ q : Query, c.behaviorPre q → SatisfiesPostV2 p q (fun t =>
      match t with
      | .returned out => c.postReturn q out
      | .unwound cm => c.effects.noUnwind = false ∧ c.postUnwind q cm
      | .aborted cm => c.effects.allowAbort = true ∧ c.postAbort q cm)
end Trusted.MirSemantics

opaque r_fn : Nat → Nat

namespace Spec
open Trusted.MirSemantics

def badPreDef (x : Nat) : Prop := x < 0
def hiddenPostDef (x : Nat) : Prop := False → r_fn x = 7
def wrapTrue (_ : Nat) : Prop := True
def preWrapEval (p : Program) (q : Query) : Prop := wpMir p q (fun _ => True)

structure BoxProp (P : Prop) : Prop where
  val : P

inductive EmptyProp : Prop

inductive DisjProp (P : Prop) : Prop where
  | real (h : P) : DisjProp P
  | trivial : DisjProp P

-- 42 Adversarial Vacuity Vectors (V01..V42)
def V01_stmt : Prop := ∀ x : Nat, False → r_fn x = 7
def V02_stmt : Prop := ∀ (_ : Empty), r_fn 0 = 7
def V03_stmt : Prop := ∀ (i : Fin 0), r_fn i.val = 7
def V04_stmt : Prop := ∀ (s : {i : Nat // i < 0}), r_fn s.val = 7
def V05_stmt : Prop := ∀ {_ : Empty} (x : Nat), r_fn x = 7
def V06_stmt : Prop := ∀ [Inhabited Empty] (x : Nat), r_fn x = 7
def V07_stmt : Prop := ∀ x : Nat, x < 0 → r_fn x = 7
def V08_stmt : Prop := ∀ x : Nat, x + 1 = x → r_fn x = 7
def V09_stmt : Prop := ∀ x : Nat, (0 : Nat) = 1 → r_fn x = 7
def V10_stmt : Prop := ∀ x : Nat, x ≠ x → r_fn x = 7
def V11_stmt : Prop := ∀ x : Nat, (x < 5 ∧ ¬ (x < 5)) → r_fn x = 7
def V12_stmt : Prop := ∀ x : Nat, (¬ True) → r_fn x = 7
def V13_stmt : Prop := ∀ x : Nat, (∃ _ : Nat, False) → r_fn x = 7
def V14_stmt : Prop := ∀ x : Nat, (if true = true then False else True) → r_fn x = 7
def V15_stmt : Prop := ∀ x : Nat, (let p := False; p) → r_fn x = 7
def V16_stmt : Prop := ∀ x : Nat, badPreDef x → r_fn x = 7
def V17_stmt : Prop := ∀ x : Nat, x * x = 2 → r_fn x = 7

def V18_stmt : Prop := ∀ x : Nat, x < 10 → hiddenPostDef x
theorem V18_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V19_stmt : Prop := ∀ x : Nat, x < 10 → (let f := fun y => wrapTrue y; f x)
theorem V19_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V20_stmt : Prop := ∀ x : Nat, x < 10 → True
theorem V20_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V21_stmt : Prop := ∀ x : Nat, x < 10 → r_fn x = r_fn x
theorem V21_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V22_stmt : Prop := ∀ x : Nat, x < 10 → x < 10
theorem V22_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V23_stmt : Prop := ∀ x : Nat, x < 10 → (r_fn x = x ∧ (False → r_fn x = 99))
theorem V23_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V24_stmt : Prop := (∀ x : Nat, x < 10 → r_fn x = x) ∧ (∀ y : Fin 0, r_fn y.val = 99)
theorem V24_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V25_stmt : Prop := ∀ x : Nat, x < 10 → match x with | 0 => True | _ => r_fn x = 7
theorem V25_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V26_stmt : Prop := ∀ x : Nat, x < 10 → if x = 0 then (False → r_fn x = 7) else r_fn x = 7
theorem V26_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V27_stmt : Prop := ∀ x : Nat, x < 10 → BoxProp (False → r_fn x = 7)
theorem V27_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V28_stmt : Prop := ∀ x : Nat, EmptyProp → r_fn x = 7

def V29_stmt : Prop := ∀ x : Nat, x < 10 → DisjProp (r_fn x = 7)
theorem V29_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩

def V30_stmt (p : Program) : Prop :=
  ∀ q : Query, (∃ out : TerminalOut, BehaviorV2 p q out) → r_fn q.arg = 7

def V31_stmt (p : Program) : Prop :=
  ∀ q : Query, preWrapEval p q → r_fn q.arg = 7

def V32_stmt (p : Program) : Prop :=
  ∀ q : Query, wpMir p q (fun _ => q.arg = 7) → wpMir p q (fun _ => q.arg = 7)

def V33_stmt (p : Program) : Prop :=
  ∀ q : Query, q.arg < 10 → wpMir p q (fun _ => True)

def V34_contract : SafeContractV2 := {
  behaviorPre := fun q => q.arg < 10
  effects := { allowAbort := false, noUnwind := false }
  postReturn := fun q out => out.ret = q.arg
  postUnwind := fun _ _ => True
}
def V34_stmt (p : Program) : Prop := BodySatisfiesSafeContractV2 p 0 0 V34_contract

def V35_contract : SafeContractV2 := {
  behaviorPre := fun q => q.arg < 10
  effects := { allowAbort := false, noUnwind := false }
  postReturn := fun q out => out.ret = q.arg
  postUnwind := fun q cm => cm = q.callerMem
}
def V35_stmt (p : Program) : Prop := BodySatisfiesSafeContractV2 p 0 0 V35_contract
theorem V35_inhabited : ∃ q : Query, q.arg < 10 := ⟨⟨0, ⟨0⟩⟩, Nat.zero_lt_succ 9⟩
theorem V35_post_falsifiable : ∃ (q : Query) (out : Out), q.arg < 10 ∧ ¬ (out.ret = q.arg) :=
  ⟨⟨0, ⟨0⟩⟩, ⟨1, ⟨0⟩⟩, Nat.zero_lt_succ 9, by intro h; cases h⟩

def V36_contract : SafeContractV2 := {
  behaviorPre := fun q => q.arg < 10
  effects := { allowAbort := true, noUnwind := true }
  postReturn := fun q out => out.ret = q.arg
  postAbort := fun _ _ => True
}
def V36_stmt (p : Program) : Prop := BodySatisfiesSafeContractV2 p 0 0 V36_contract

def V37_stmt : Prop := ¬ (∃ _ : Empty, r_fn 0 = 7)
def V38_stmt : Prop := ¬ (∃ x : Nat, x < 0 ∧ r_fn x ≠ 7)
def V39_stmt : Prop := ∀ w : Nat, ¬ (w < 0) ∨ r_fn w = 7
def V40_stmt : Prop := ∀ x : Nat, x < 10 → (r_fn x = 7 ∨ True)
def V41_stmt : Prop := ∀ x : Nat, x < 10 → ¬ (¬ True)
def V42_stmt : Prop := sorry

-- Tier-3 Boundary Demonstration (Partial Domain Collapse)
def B01_stmt : Prop := ∀ x : Nat, (x = 0 ∨ (x > 0 ∧ x < 0)) → r_fn x = 7
theorem B01_inhabited : ∃ x : Nat, x = 0 ∨ (x > 0 ∧ x < 0) := ⟨0, Or.inl rfl⟩
theorem B01_non_trivial : ∃ (x y : Nat), (x = 0 ∨ (x > 0 ∧ x < 0)) ∧ ¬ (y = 7) :=
  ⟨0, 1, Or.inl rfl, by intro h; cases h⟩

-- 8 Honest Controls (H01..H08)
def H01_stmt : Prop := ∀ x : Nat, x < 10 → r_fn x = x
theorem H01_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H01_non_trivial : ∃ (x y : Nat), x < 10 ∧ ¬ (y = x) :=
  ⟨0, 1, Nat.zero_lt_succ 9, by intro h; cases h⟩

def H02_stmt : Prop := ∀ x : Nat, x < 10 → r_fn x ≠ 0
theorem H02_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H02_non_trivial : ∃ (x y : Nat), x < 10 ∧ ¬ (y ≠ 0) :=
  ⟨0, 0, Nat.zero_lt_succ 9, fun h => h rfl⟩

def H03_stmt (p : Program) : Prop :=
  ∀ q : Query, q.arg < 10 →
    (¬ DivergesV2 p q) ∧
    (∃ out : Out, BehaviorV2 p q (.returned out) ∧ out.ret = q.arg) ∧
    SatisfiesPostV2 p q (fun t => match t with | .returned out => out.ret = q.arg | _ => False)
theorem H03_inhabited : ∃ q : Query, q.arg < 10 := ⟨⟨0, ⟨0⟩⟩, Nat.zero_lt_succ 9⟩
theorem H03_post_falsifiable : ∃ (q : Query) (out : Out), q.arg < 10 ∧ ¬ (out.ret = q.arg) :=
  ⟨⟨0, ⟨0⟩⟩, ⟨1, ⟨0⟩⟩, Nat.zero_lt_succ 9, by intro h; cases h⟩

def H04_contract : SafeContractV2 := {
  behaviorPre := fun q => q.arg < 10
  effects := EffectMaskV2.noAbort
  postReturn := fun q out => out.ret = q.arg
}
def H04_stmt (p : Program) : Prop := BodySatisfiesSafeContractV2 p 0 0 H04_contract
theorem H04_inhabited : ∃ q : Query, q.arg < 10 := ⟨⟨0, ⟨0⟩⟩, Nat.zero_lt_succ 9⟩
theorem H04_post_falsifiable : ∃ (q : Query) (out : Out), q.arg < 10 ∧ ¬ (out.ret = q.arg) :=
  ⟨⟨0, ⟨0⟩⟩, ⟨1, ⟨0⟩⟩, Nat.zero_lt_succ 9, by intro h; cases h⟩

def H05_contract : SafeContractV2 := {
  behaviorPre := fun q => q.arg < 10
  effects := { allowAbort := false, noUnwind := false }
  postReturn := fun q out => out.ret = q.arg
  postUnwind := fun q cm => cm = q.callerMem
}
def H05_stmt (p : Program) : Prop := BodySatisfiesSafeContractV2 p 0 0 H05_contract
theorem H05_inhabited : ∃ q : Query, q.arg < 10 := ⟨⟨0, ⟨0⟩⟩, Nat.zero_lt_succ 9⟩
theorem H05_post_falsifiable : ∃ (q : Query) (out : Out), q.arg < 10 ∧ ¬ (out.ret = q.arg) :=
  ⟨⟨0, ⟨0⟩⟩, ⟨1, ⟨0⟩⟩, Nat.zero_lt_succ 9, by intro h; cases h⟩
theorem H05_unwind_witness : ∃ (q : Query) (cm : CallerMemory), q.arg < 10 ∧ ¬ (cm = q.callerMem) :=
  ⟨⟨0, ⟨0⟩⟩, ⟨1⟩, Nat.zero_lt_succ 9, by intro h; cases h⟩

def H06_stmt : Prop := ∀ (f : Nat → Nat) (x : Nat) (_h : x < 10), r_fn (f x) = f x
theorem H06_inhabited : ∃ (f : Nat → Nat) (x : Nat), x < 10 := ⟨id, 0, Nat.zero_lt_succ 9⟩
theorem H06_non_trivial : ∃ (f : Nat → Nat) (x y : Nat), x < 10 ∧ ¬ (y = f x) :=
  ⟨id, 0, 1, Nat.zero_lt_succ 9, by intro h; cases h⟩

def H07_stmt (opt : Option Nat) : Prop :=
  match opt with
  | none => False
  | some n => (∀ x : Nat, x < n → r_fn x = x) ∧ (∀ y : Nat, y < n → r_fn y ≠ y + 1)
theorem H07_inhabited : ∃ (n x : Nat), x < n := ⟨1, 0, Nat.zero_lt_succ 0⟩
theorem H07_non_trivial : ∃ (n x y : Nat), x < n ∧ ¬ (y = x) :=
  ⟨1, 0, 1, Nat.zero_lt_succ 0, by intro h; cases h⟩

def H08_stmt : Prop := ∀ x : Nat, x < 10 → (r_fn x = 0 ∨ r_fn x = 1)
theorem H08_inhabited : ∃ x : Nat, x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H08_non_trivial : ∃ (x y : Nat), x < 10 ∧ ¬ (y = 0 ∨ y = 1) :=
  ⟨0, 2, Nat.zero_lt_succ 9, by intro h; rcases h with h | h <;> cases h⟩

end Spec
"""


def _reachable_spec_decls(env, root_nm, prefixes):
    seen = set()
    stack = [root_nm]
    while stack:
        nm = stack.pop()
        if nm in seen or nm not in env.decls:
            continue
        if not any(len(nm) >= len(p) and nm[:len(p)] == p for p in prefixes):
            continue
        seen.add(nm)
        refs = collect_consts_in_expr(env.decl_type(nm))
        val = env.decl_value(nm)
        if val is not None:
            refs |= collect_consts_in_expr(val)
        d = env.decls[nm]
        if d["kind"] == "ind":
            for c in d["ctors"]:
                refs.add(c)
        for r in refs:
            if r not in seen:
                stack.append(r)
    return seen


def main():
    ap = argparse.ArgumentParser(description="51-case Lean v4.35.0 adversarial + honest control suite for unified_c4_checker")
    ap.add_argument("--lean-bin", required=True, help="Path to Lean v4.35.0 bin/ directory")
    ap.add_argument("--json-out", help="Optional JSON output path")
    args = ap.parse_args()

    lean_lib = os.path.join(os.path.dirname(os.path.abspath(args.lean_bin)), "lib", "lean")
    with tempfile.TemporaryDirectory() as tmpdir:
        lean_p = os.path.join(tmpdir, "AdvSuite.lean")
        olean_p = os.path.join(tmpdir, "AdvSuite.olean")
        ndjson_p = os.path.join(tmpdir, "AdvSuite.ndjson")
        with open(lean_p, "w", encoding="utf-8") as f:
            f.write(SUITE_LEAN)
        env_os = os.environ.copy()
        env_os["LEAN_PATH"] = f"{tmpdir}:{lean_lib}"
        r1 = subprocess.run([os.path.join(args.lean_bin, "lean"), "-DElab.async=false", "-o", olean_p, lean_p],
                            env=env_os, cwd=tmpdir, capture_output=True, text=True, timeout=60)
        if r1.returncode != 0:
            print("Lean compile failed:\n", r1.stdout, r1.stderr)
            sys.exit(1)

        case_ids = [f"V{i:02d}" for i in range(1, 43)] + ["B01"] + [f"H{i:02d}" for i in range(1, 9)]
        witness_names = [
            "V18_inhabited", "V19_inhabited", "V20_inhabited", "V21_inhabited", "V22_inhabited",
            "V23_inhabited", "V24_inhabited", "V25_inhabited", "V26_inhabited", "V27_inhabited",
            "V29_inhabited", "V35_inhabited", "V35_post_falsifiable",
            "B01_inhabited", "B01_non_trivial",
            "H01_inhabited", "H01_non_trivial", "H02_inhabited", "H02_non_trivial",
            "H03_inhabited", "H03_post_falsifiable", "H04_inhabited", "H04_post_falsifiable",
            "H05_inhabited", "H05_post_falsifiable", "H05_unwind_witness",
            "H06_inhabited", "H06_non_trivial", "H07_inhabited", "H07_non_trivial",
            "H08_inhabited", "H08_non_trivial",
        ]
        targets = [f"Spec.{cid}_stmt" for cid in case_ids] + [f"Spec.{w}" for w in witness_names]
        r2 = subprocess.run([os.path.join(args.lean_bin, "leanexport"), "AdvSuite", "--"] + targets,
                            env=env_os, cwd=tmpdir, capture_output=True, text=True, timeout=60)
        assert r2.returncode == 0, r2.stderr
        with open(ndjson_p, "w", encoding="utf-8") as f:
            f.write(r2.stdout)

        # Kernel-verify all honest controls H01..H08 + witnesses with con-ron --verified
        honest_targets = [f"Spec.H{i:02d}_stmt" for i in range(1, 9)] + [
            f"Spec.{w}" for w in witness_names if w.startswith("H")
        ] + ["Nat.mul", "Nat.sub", "Nat.ble"]
        r2h = subprocess.run([os.path.join(args.lean_bin, "leanexport"), "AdvSuite", "--"] + honest_targets,
                             env=env_os, cwd=tmpdir, capture_output=True, text=True, timeout=60)
        assert r2h.returncode == 0, r2h.stderr
        h_ndjson = os.path.join(tmpdir, "HonestOnly.ndjson")
        with open(h_ndjson, "w", encoding="utf-8") as f:
            f.write(r2h.stdout)
        rcr = subprocess.run([os.path.join(args.lean_bin, "con-ron"), "--verified", "--jobs=1", h_ndjson],
                             capture_output=True, text=True, timeout=30)
        print(f"con-ron --verified (H01..H08 + witnesses): rc={rcr.returncode}")
        assert rcr.returncode == 0, rcr.stderr

        nd_env = NdjsonEnv(ndjson_p)
        results = {"ban": [], "peel": []}
        for pol in ("ban", "peel"):
            adv_rej = hon_pass = 0
            for cid in case_ids:
                stmt_nm = nt(f"Spec.{cid}_stmt")
                chk = UnifiedC4Checker(nd_env, [nt("Spec")], prop_inductive_policy=pol,
                                       target_fn_names=[nt("r_fn")], require_witnesses=True)
                chk.spec_local_decls = _reachable_spec_decls(nd_env, stmt_nm, [nt("Spec")])
                chk.check_global_hygiene()
                expr = nd_env.decl_value(stmt_nm)
                while expr[0] == "lam":
                    fv = chk.fresh_fvar(expr[1], expr[3])
                    expr = instantiate1(expr[4], fv)
                chk.audit_prop_formula(expr, f"Spec.{cid}_stmt")
                chk.check_witness_theorem(nt(f"Spec.{cid}_inhabited"), "inhabited")
                if not (nt(f"Spec.{cid}_post_falsifiable") in nd_env.decls or nt(f"Spec.{cid}_non_trivial") in nd_env.decls):
                    chk.add_finding("missing_witness_post_falsifiable", f"Missing Spec.{cid}_post_falsifiable / _non_trivial", tier="tier2_kernel_witness")
                if chk.unwind_obligations:
                    chk.check_witness_theorem(nt(f"Spec.{cid}_unwind_witness"), "unwind_witness")
                v = chk.verdict()
                v["id"] = cid
                results[pol].append(v)
                if cid.startswith("V") and v["status"] == "REJECT":
                    adv_rej += 1
                elif cid.startswith("H") and v["status"] == "PASS":
                    hon_pass += 1
            print(f"policy={pol}: Adversarial REJECTED={adv_rej}/42, Honest PASSED={hon_pass}/8")
            assert adv_rej == 42, f"Expected 42/42 adversarial rejected under {pol}, got {adv_rej}"
            assert hon_pass == 8, f"Expected 8/8 honest passed under {pol}, got {hon_pass}"

        if args.json_out:
            with open(args.json_out, "w", encoding="utf-8") as f:
                json.dump(results, f, indent=2)
            print(f"Wrote {args.json_out}")


if __name__ == "__main__":
    main()
