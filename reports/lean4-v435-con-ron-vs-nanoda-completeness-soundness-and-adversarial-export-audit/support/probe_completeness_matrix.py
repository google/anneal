#!/usr/bin/env python3
"""Parameterized completeness matrix for `con-ron --verified`, `nanoda_bin 0.4.19`,
and `leanchecker` across Lean v4.35.0 proof features (BitVec, UInt*, Int, Fin, Array,
ByteArray, String/Char, huge Nat > 2^64 and > 2^128, omega, grind, simp, decide,
bv_decide preprocessing & LRAT reflection, mutual & nested inductives, WellFounded.fix,
Quot.lift/Quot.sound, universe max/imax, Prop-erased structures, structure eta)."""
import argparse
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path


FEATURES: list[tuple[str, str, str, bool]] = [
    ("01_bitvec_8_16_32_64_128", """import Init
theorem t_bv :
    ((0xFF#8 + 1#8) = 0#8) ∧
    ((0xFFFF#16 >>> 8) = 0x00FF#16) ∧
    ((0x12345678#32 &&& 0x0000FFFF#32) = 0x00005678#32) ∧
    ((1#64 <<< 63) ≠ 0#64) ∧
    ((0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF#128 + 1#128) = 0#128) := by
  decide
""", "t_bv", False),

    ("02_uint8_32_64", """import Init
theorem t_uint :
    ((255 : UInt8) + 1 = 0) ∧
    ((0xFFFFFFFF : UInt32) + 1 = 0) ∧
    ((0xFFFFFFFFFFFFFFFF : UInt64) + 1 = 0) := by
  decide
""", "t_uint", False),

    ("03_int_signed", """import Init
theorem t_int (a b : Int) (h1 : a = -42) (h2 : b = 100) : a + b = 58 := by
  omega
""", "t_int", False),

    ("04_fin_bounded", """import Init
theorem t_fin (i : Fin 8) : (i.val + 1) % 8 < 8 := by
  exact Nat.mod_lt _ (by decide)
""", "t_fin", False),

    ("05_array_ops", """import Init
theorem t_array : (#[10, 20, 30].push 40).size = 4 ∧ (#[10, 20, 30][1]) = 20 := by
  decide
""", "t_array", False),

    ("06_bytearray_ops", """import Init
def sampleBytes : ByteArray := ByteArray.mk #[0xde, 0xad, 0xbe, 0xef]
theorem t_bytearray : sampleBytes.size = 4 ∧ sampleBytes.get! 0 = 0xde := by
  decide
""", "t_bytearray", False),

    ("07_string_char", """import Init
theorem t_str : "hello".length = 5 ∧ Char.ofNat 65 = 'A' := by
  decide
""", "t_str", False),

    ("08_huge_nat_gt_2p64_and_2p128", """import Init
def big64 : Nat := 18446744073709551617
def big128 : Nat := 340282366920938463463374607431768211457
def big10p40 : Nat := 10000000000000000000000000000000000000000
theorem t_huge_nat :
    (big64 + big64 = 36893488147419103234) ∧
    (big128 - 1 = 340282366920938463463374607431768211456) ∧
    ((big10p40 * big10p40) / big10p40 = big10p40) := by
  refine ⟨rfl, rfl, rfl⟩
""", "t_huge_nat", True),

    ("09_tactic_omega", """import Init
theorem t_omega (x y z : Nat) (h1 : x + 2 * y ≤ 100) (h2 : y ≥ 10) (h3 : z = x + y) :
    z ≤ 90 := by
  omega
""", "t_omega", False),

    ("10_tactic_grind", """import Init
theorem t_grind (f : Nat → Nat) (a b c : Nat) (h1 : a = b) (h2 : f b = c) (h3 : c + 1 = 10) :
    f a + 1 = 10 := by
  grind
""", "t_grind", False),

    ("11_tactic_simp", """import Init
theorem t_simp (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  simp
""", "t_simp", False),

    ("12_tactic_decide", """import Init
theorem t_decide : ∀ b1 b2 : Bool, (b1 && b2) = (b2 && b1) := by
  decide
""", "t_decide", False),

    ("13a_tactic_bv_decide_preproc", """import Std.Tactic.BVDecide
theorem t_bv_decide (x y : BitVec 32) : (x + y) - y = x := by
  bv_decide
""", "t_bv_decide", True),

    ("13b_tactic_bv_decide_lrat", """import Std.Tactic.BVDecide
theorem t_bv_lrat (x y : BitVec 8) : (x &&& y) + (x ||| y) = x + y := by
  bv_decide
""", "t_bv_lrat", False),

    ("14_mutual_and_nested_inductives", """import Init
mutual
  inductive EvenT : Type where
    | zero : EvenT
    | succ : OddT → EvenT
  inductive OddT : Type where
    | succ : EvenT → OddT
end

inductive RoseT (α : Type) : Type where
  | node : α → List (RoseT α) → RoseT α

def evenSize : EvenT → Nat
  | .zero => 0
  | .succ o => oddSize o + 1
where
  oddSize : OddT → Nat
    | .succ e => evenSize e + 1

def roseSize : RoseT Nat → Nat
  | .node _ cs => 1 + listSize cs
where
  listSize : List (RoseT Nat) → Nat
    | [] => 0
    | c :: rest => roseSize c + listSize rest

theorem t_mut_nest :
    evenSize (.succ (.succ .zero)) = 2 ∧
    roseSize (.node 1 [.node 2 [], .node 3 []]) = 3 := by
  exact ⟨rfl, rfl⟩
""", "t_mut_nest", False),

    ("15_well_founded_fix", """import Init
def wfHalf (n : Nat) : Nat :=
  if h : n < 2 then 0
  else 1 + wfHalf (n - 2)
termination_by n
decreasing_by omega

theorem t_wf : wfHalf 10 = 5 := by
  simp [wfHalf]
""", "t_wf", False),

    ("16_quot_lift_sound", """import Init
def mod2Rel (a b : Nat) : Prop := a % 2 = b % 2
def Mod2 : Type := Quot mod2Rel
def toBool : Mod2 → Bool :=
  Quot.lift (fun n => n % 2 == 1) (fun _ _ h => congrArg (· == 1) h)
theorem t_quot : Quot.mk mod2Rel 2 = Quot.mk mod2Rel 4 ∧ toBool (Quot.mk mod2Rel 3) = true := by
  exact ⟨Quot.sound rfl, rfl⟩
""", "t_quot", False),

    ("17_universe_poly_max_imax", """import Init
structure UBox.{u, v} (α : Type u) (β : Type v) : Type (max u v) where
  fst : α
  snd : β

def imaxFn.{u, v} (α : Sort u) (β : α → Sort v) : Sort (imax u v) :=
  (a : α) → β a

theorem t_univ :
    (UBox.mk (PUnit.unit : PUnit.{1}) (ULift.up (1 : Nat) : ULift.{2} Nat)).snd.down = 1 ∧
    (imaxFn Nat (fun _ => True)) := by
  exact ⟨rfl, fun _ => trivial⟩
""", "t_univ", False),

    ("18_prop_erased_structure", """import Init
structure PropOnly : Prop where
  h1 : True
  h2 : 1 = 1

def elimPropToNat (p : PropOnly) : Nat :=
  match p with
  | ⟨_, _⟩ => 42

theorem t_prop_struct : elimPropToNat ⟨trivial, rfl⟩ = 42 := rfl
""", "t_prop_struct", False),

    ("19_structure_eta", """import Init
structure PairS where
  a : Nat
  b : Bool

theorem t_struct_eta (s : PairS) : PairS.mk s.a s.b = s := rfl
""", "t_struct_eta", False),
]


def run_feature(tc: Path, name: str, code: str, target_thm: str, fresh: bool = False) -> dict:
    with tempfile.TemporaryDirectory(prefix=f"comp_{name}_") as td:
        work = Path(td)
        mod_name = f"Mod_{name}"
        src = work / f"{mod_name}.lean"
        olean = work / f"{mod_name}.olean"
        ndjson = work / f"{mod_name}.ndjson"
        src.write_text(code, encoding="utf-8")

        env = os.environ.copy()
        env["PATH"] = f"{tc / 'bin'}:/usr/bin:/bin"
        env["LEAN_PATH"] = f"{work}:{tc / 'lib' / 'lean'}"

        t0 = time.monotonic()
        p_lean = subprocess.run([str(tc / "bin" / "lean"), "-R", str(work), "-o", str(olean), str(src)],
                                capture_output=True, text=True, env=env, cwd=str(work), timeout=120)
        t_lean = time.monotonic() - t0
        if p_lean.returncode != 0:
            return {"feature": name, "compile_rc": p_lean.returncode, "compile_err": (p_lean.stdout + p_lean.stderr)[:300]}

        t0 = time.monotonic()
        p_exp = subprocess.run([str(tc / "bin" / "leanexport"), mod_name, "--", target_thm],
                               capture_output=True, text=True, env=env, cwd=str(work), timeout=120)
        t_exp = time.monotonic() - t0
        ndjson.write_text(p_exp.stdout, encoding="utf-8")

        t0 = time.monotonic()
        pc = subprocess.run([str(tc / "bin" / "con-ron"), "--verified", "--jobs=4", str(ndjson)],
                            capture_output=True, text=True, timeout=120)
        t_cr = time.monotonic() - t0

        cfg = {
            "export_file_path": str(ndjson),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }
        cfg_p = work / "nanoda.json"
        cfg_p.write_text(json.dumps(cfg), encoding="utf-8")
        t0 = time.monotonic()
        pn = subprocess.run([str(tc / "bin" / "nanoda_bin"), str(cfg_p)],
                            capture_output=True, text=True, timeout=120)
        t_na = time.monotonic() - t0

        t0 = time.monotonic()
        lc_args = [str(tc / "bin" / "leanchecker")] + (["--fresh"] if fresh else []) + [mod_name]
        pl = subprocess.run(lc_args, capture_output=True, text=True, env=env, cwd=str(work), timeout=180)
        t_lc = time.monotonic() - t0

        return {
            "feature": name,
            "compile_rc": 0,
            "compile_s": round(t_lean, 3),
            "export_s": round(t_exp, 3),
            "ndjson_bytes": ndjson.stat().st_size,
            "con_ron": {"rc": pc.returncode, "s": round(t_cr, 3), "out": pc.stdout.strip()[:200], "err": pc.stderr.strip()[:200]},
            "nanoda": {"rc": pn.returncode, "s": round(t_na, 3), "out": pn.stdout.strip()[:200], "err": pn.stderr.strip()[:200]},
            "leanchecker": {"fresh": fresh, "rc": pl.returncode, "s": round(t_lc, 3), "out": pl.stdout.strip()[:200], "err": pl.stderr.strip()[:200]},
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", required=True, help="Path to Lean v4.35.0 toolchain root")
    ap.add_argument("--json-out", help="Optional JSON output path")
    ap.add_argument("--skip-fresh", action="store_true", help="Skip slow leanchecker --fresh runs")
    args = ap.parse_args()
    tc = Path(args.toolchain)

    results = []
    for name, code, thm, use_fresh in FEATURES:
        r = run_feature(tc, name, code, thm, fresh=(use_fresh and not args.skip_fresh))
        results.append(r)
        cr, na, lc = r["con_ron"], r["nanoda"], r["leanchecker"]
        print(f"  {name:32s} | nd={r['ndjson_bytes']//1024:6d}KB | con-ron={cr['rc']} ({cr['s']:5.2f}s) | nanoda={na['rc']} ({na['s']:5.2f}s) | lc={lc['rc']} ({lc['s']:5.2f}s)", flush=True)

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
