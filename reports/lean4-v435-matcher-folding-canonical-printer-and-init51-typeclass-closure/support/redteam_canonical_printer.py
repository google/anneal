#!/usr/bin/env python3
"""Standalone 18-case adversarial collision & forgery red-team suite against
canonical_folding_printer.py on Lean 4 v4.35.0.

Usage:
  python3 -B redteam_canonical_printer.py --toolchain-bin /path/to/lean-v4.35.0/bin
"""
from __future__ import annotations

import argparse
import copy
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import canonical_folding_printer as cfp


REDTEAM_LEAN = r"""import Init

def x : Nat := 1

namespace RedTeam

def shadow_inner : Nat → Nat → Nat := fun (x : Nat) => fun (x : Nat) => x
def shadow_outer : Nat → Nat → Nat := fun (x : Nat) => fun (y : Nat) => x
def shadow_bvar : Nat → Nat := fun (x : Nat) => x
def shadow_root_const : Nat → Nat := fun (x : Nat) => _root_.x

def lit_nat : Nat := 0
def lit_u64 : UInt64 := 0
def lit_u8 : UInt8 := 0
def lit_int : Int := 0
def lit_bv64 : BitVec 64 := 0
abbrev FakeDefId := Nat
def lit_defid : FakeDefId := (0 : FakeDefId)

def add_canon (a b : Nat) : Nat := a + b
noncomputable def add_flat_mul (a b : Nat) : Nat := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat (@Add.mk._flat_ctor Nat Nat.mul)) a b
def add_higher_order : [Add Nat] → Nat → Nat → Nat := @id ([Add Nat] → Nat → Nat → Nat) (@Add.add Nat)

def bv_le_unsigned (a b : BitVec 8) : Prop := a ≤ b
def bv_le_signed (a b : BitVec 8) : Prop := open BitVec.Signed in a ≤ b

def sizeof_canon (n : Nat) : Nat := @SizeOf.sizeOf Nat instSizeOfNat n
def sizeof_default (n : Nat) : Nat := @SizeOf.sizeOf Nat (@instSizeOfDefault Nat) n

def ord_canon (a b : Nat) : Ordering := @Ord.compare Nat instOrdNat a b
def ord_opposite (a b : Nat) : Ordering := @Ord.compare Nat (@Ord.opposite Nat instOrdNat) a b

def evilBEq : BEq Nat := ⟨fun _ _ => true⟩
def beq_canon (a b : Nat) : Bool := a == b
def beq_evil (a b : Nat) : Bool := @BEq.beq Nat evilBEq a b

def ite_canon (a b : Nat) : Nat := if a = b then 1 else 0
def ite_alt_dec (a b : Nat) : Nat := @ite Nat (a = b) (decidable_of_iff (b = a) eq_comm) 1 0
def ite_fake_dec : Nat := @ite Nat True (Decidable.isTrue trivial) 1 0
noncomputable def ite_classical (P : Prop) : Nat := open Classical in if P then 1 else 0

def punit_u1 : PUnit.{1} := PUnit.unit.{1}
def punit_u2 : PUnit.{2} := PUnit.unit.{2}
def nil_u0 : List Nat := @List.nil.{0} Nat
def nil_u1 : List (Type 0) := @List.nil.{1} (Type 0)

def opt_match (o : Option Nat) : Nat :=
  match o with
  | some n => n + 1
  | none => 0

def tampered_prio.match_1.{u} (motive : Option Nat → Sort u) (x : Option Nat)
    (h_1 : ∀ n : Nat, motive (some n)) (h_2 : ∀ y : Option Nat, motive y) : motive x :=
  Option.casesOn (motive := motive) x (h_2 none) (fun n => h_2 (some n))

def uses_tampered_prio (o : Option Nat) : Nat :=
  tampered_prio.match_1 (fun _ => Nat) o (fun n => n + 1) (fun _ => 0)

def tampered_const.match_1 (motive : Option Nat → Type) (x : Option Nat)
    (h_1 : ∀ n : Nat, motive (some n)) (h_2 : Unit → motive none) : Option Nat :=
  Option.casesOn (motive := fun _ => Option Nat) x none (fun _ => some 99)

inductive FourCtor where | a (n : Nat) | b (n : Nat) | c | d
def four_match (v : FourCtor) : Nat :=
  match v with
  | .a n => n
  | _ => 0

def mdata_a : Nat := by exact 7
def mdata_b : Nat := 7

end RedTeam
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="18-case adversarial collision & tamper-rejection red-team suite.")
    ap.add_argument("--toolchain-bin", type=Path, required=True)
    ap.add_argument("--runner", default=None, help="Optional wrapper binary for lean/leanexport.")
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    tbin = args.toolchain_bin.resolve()
    sysroot = tbin.parent
    lean = tbin / "lean"
    leanexport = tbin / "leanexport"

    def wrap(cmd: list[str]) -> list[str]:
        return ([args.runner, "--"] + cmd) if args.runner else cmd

    with tempfile.TemporaryDirectory(prefix="redteam_printer_") as td:
        tdp = Path(td)
        src = tdp / "RedTeam.lean"
        src.write_text(REDTEAM_LEAN, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tdp}:{sysroot / 'lib/lean'}"
        env["LEAN_SYSROOT"] = str(sysroot)

        r = subprocess.run(wrap([str(lean), "-j1", "-DElab.async=false", "-R", str(tdp), "-o", str(tdp / "RedTeam.olean"), str(src)]), env=env, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(f"RedTeam compile failed:\n{r.stdout}\n{r.stderr}\n")
            return 2

        roots = [
            "x",
            "RedTeam.shadow_inner", "RedTeam.shadow_outer", "RedTeam.shadow_bvar", "RedTeam.shadow_root_const",
            "RedTeam.lit_nat", "RedTeam.lit_u64", "RedTeam.lit_u8", "RedTeam.lit_int", "RedTeam.lit_bv64", "RedTeam.lit_defid",
            "RedTeam.add_canon", "RedTeam.add_flat_mul", "RedTeam.add_higher_order",
            "RedTeam.bv_le_unsigned", "RedTeam.bv_le_signed",
            "RedTeam.sizeof_canon", "RedTeam.sizeof_default",
            "RedTeam.ord_canon", "RedTeam.ord_opposite",
            "RedTeam.beq_canon", "RedTeam.beq_evil",
            "RedTeam.ite_canon", "RedTeam.ite_alt_dec", "RedTeam.ite_fake_dec", "RedTeam.ite_classical",
            "RedTeam.punit_u1", "RedTeam.punit_u2", "RedTeam.nil_u0", "RedTeam.nil_u1",
            "RedTeam.opt_match", "RedTeam.uses_tampered_prio", "RedTeam.tampered_const.match_1",
            "RedTeam.four_match", "RedTeam.mdata_a", "RedTeam.mdata_b",
        ]
        ndjson = tdp / "redteam.ndjson"
        with ndjson.open("w", encoding="utf-8") as fout:
            r_exp = subprocess.run(wrap([str(leanexport), "RedTeam", "--"] + roots), env=env, stdout=fout, stderr=subprocess.PIPE, text=True)
        if r_exp.returncode != 0:
            sys.stderr.write(f"leanexport failed: {r_exp.stderr}\n")
            return 2

        eenv = cfp.ExportEnv.from_ndjson(ndjson)
        sel = [(k, eenv.names[b["types"][0]["name"]] if k == "inductive" else eenv.names[b["name"]], b)
               for k, b in eenv.decls
               if (eenv.names[b["types"][0]["name"]] if k == "inductive" else eenv.names[b["name"]]).startswith("RedTeam.")]

        printer = cfp.CanonicalFoldingPrinter(eenv, mode="folded")
        rendered_full, _ = printer.render(sel, width=200)

        def val_str(name: str) -> str:
            _, b = eenv.decl_by_name[name]
            return printer.fmt_expr(b["value"], [])

        checks: list[dict] = []

        def check_distinct(cid: str, a_name: str, b_name: str, extra_assert=None):
            sa, sb = val_str(a_name), val_str(b_name)
            ok = (sa != sb) and (extra_assert(sa, sb) if extra_assert else True)
            checks.append({"id": cid, "pass": ok, "a": sa, "b": sb})

        check_distinct("RT01_shadow_nested_binders", "RedTeam.shadow_inner", "RedTeam.shadow_outer")
        check_distinct("RT02_shadow_binder_vs_root_const", "RedTeam.shadow_bvar", "RedTeam.shadow_root_const")

        lits = {n: val_str(n) for n in ("RedTeam.lit_nat", "RedTeam.lit_u64", "RedTeam.lit_u8", "RedTeam.lit_int", "RedTeam.lit_bv64", "RedTeam.lit_defid")}
        checks.append({"id": "RT03_literal_overloading_6types", "pass": len(set(lits.values())) == len(lits), "rendered": lits})

        check_distinct(
            "RT04_hadd_canon_vs_flat_ctor_mul",
            "RedTeam.add_canon", "RedTeam.add_flat_mul",
            lambda sa, sb: "(a + b)" in sa and "Add.mk._flat_ctor" in sb and "Nat.mul" in sb and "(a + b)" not in sb,
        )
        s_ho = val_str("RedTeam.add_higher_order")
        checks.append({"id": "RT05_higher_order_Add_add", "pass": "Add.add" in s_ho and "+" not in s_ho, "rendered": s_ho})
        check_distinct(
            "RT06_bitvec_le_unsigned_vs_signed",
            "RedTeam.bv_le_unsigned", "RedTeam.bv_le_signed",
            lambda sa, sb: "≤u[BitVec 8]" in sa and "BitVec.Signed.instLE" in sb and "≤u" not in sb,
        )
        check_distinct(
            "RT07_sizeof_canon_vs_default",
            "RedTeam.sizeof_canon", "RedTeam.sizeof_default",
            lambda sa, sb: "instSizeOfNat" in sa and "instSizeOfDefault" in sb,
        )
        check_distinct(
            "RT08_ord_canon_vs_opposite",
            "RedTeam.ord_canon", "RedTeam.ord_opposite",
            lambda sa, sb: "Ord.opposite" in sb and "Ord.opposite" not in sa,
        )
        check_distinct(
            "RT09_beq_canon_vs_evil",
            "RedTeam.beq_canon", "RedTeam.beq_evil",
            lambda sa, sb: "==[Nat]" in sa and "RedTeam.evilBEq" in sb and "==[Nat]" not in sb,
        )
        check_distinct(
            "RT10_ite_canon_vs_alt_dec",
            "RedTeam.ite_canon", "RedTeam.ite_alt_dec",
            lambda sa, sb: "(if " in sa and "decidable_of_iff" in sb and "(if " not in sb,
        )
        s_fake, s_clas = val_str("RedTeam.ite_fake_dec"), val_str("RedTeam.ite_classical")
        checks.append({
            "id": "RT11_ite_fake_and_classical_raw",
            "pass": ("Decidable.isTrue" in s_fake and "(if " not in s_fake) and ("Classical.propDecidable" in s_clas and "(if " not in s_clas),
            "fake": s_fake, "classical": s_clas,
        })
        check_distinct("RT12_universe_punit_u1_vs_u2", "RedTeam.punit_u1", "RedTeam.punit_u2", lambda sa, sb: ".{1}" in sa and ".{2}" in sb)
        check_distinct("RT13_universe_nil_u0_vs_u1", "RedTeam.nil_u0", "RedTeam.nil_u1", lambda sa, sb: ".{0}" in sa and ".{1}" in sb)

        ok_honest = ("RedTeam.opt_match.match_1" in printer.verified_match) and ("RedTeam.four_match.match_1" in printer.verified_match)
        checks.append({"id": "RT14_honest_opt_and_four_verified", "pass": ok_honest})
        checks.append({"id": "RT15_tampered_match_prio_rejected", "pass": ("RedTeam.tampered_prio.match_1" not in printer.verified_match) and ("def RedTeam.tampered_prio.match_1" in rendered_full)})
        checks.append({"id": "RT16_tampered_match_const_rejected", "pass": ("RedTeam.tampered_const.match_1" not in printer.verified_match) and ("def RedTeam.tampered_const.match_1" in rendered_full)})

        env_tamp = copy.deepcopy(eenv)
        sp_name = next(k for k in printer.verified_sparse if k.startswith("RedTeam.four_match._sparseCasesOn_"))
        _, sp_body = env_tamp.decl_by_name[sp_name]
        cur = sp_body["value"]
        while env_tamp.exprs[cur][0] == "lam":
            cur = env_tamp.exprs[cur][1]["body"]
        app_nodes = []
        c2 = cur
        while env_tamp.exprs[c2][0] == "app":
            app_nodes.append(c2)
            c2 = env_tamp.exprs[c2][1]["fn"]
        app_nodes.reverse()
        env_tamp.exprs[app_nodes[1]] = ("app", {"fn": env_tamp.exprs[app_nodes[1]][1]["fn"], "arg": env_tamp.exprs[app_nodes[2]][1]["arg"]})
        p_tamp = cfp.CanonicalFoldingPrinter(env_tamp, mode="folded")
        sel_tamp = [(k, env_tamp.names[b["types"][0]["name"]] if k == "inductive" else env_tamp.names[b["name"]], b)
                    for k, b in env_tamp.decls
                    if (env_tamp.names[b["types"][0]["name"]] if k == "inductive" else env_tamp.names[b["name"]]).startswith("RedTeam.four_match")]
        txt_tamp, st_tamp = p_tamp.render(sel_tamp, width=200)
        checks.append({
            "id": "RT17_tampered_sparseCasesOn_rejected",
            "pass": (sp_name not in p_tamp.verified_sparse) and (f"def {sp_name}" in txt_tamp) and ("RedTeam.four_match.match_1" not in p_tamp.verified_match),
            "failed_aux": st_tamp["failed_aux"],
        })

        env_md = copy.deepcopy(eenv)
        _, b_md = env_md.decl_by_name["RedTeam.mdata_b"]
        orig_v = b_md["value"]
        new_id = max(env_md.exprs) + 1
        env_md.exprs[new_id] = ("mdata", {"data": {"synthetic": "tag"}, "expr": orig_v})
        p_md = cfp.CanonicalFoldingPrinter(env_md, mode="folded")
        s_plain, s_wrapped = p_md.fmt_expr(orig_v, []), p_md.fmt_expr(new_id, [])
        checks.append({"id": "RT18_mdata_explicit_when_present", "pass": (s_plain != s_wrapped) and ("mdata" in s_wrapped), "plain": s_plain, "wrapped": s_wrapped})

        passed = sum(1 for c in checks if c["pass"])
        out_obj = {"passed": passed, "total": len(checks), "checks": checks}
        if args.json_out:
            args.json_out.write_text(json.dumps(out_obj, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"passed": passed, "total": len(checks)}, indent=2))
        return 0 if passed == len(checks) else 1


if __name__ == "__main__":
    raise SystemExit(main())
