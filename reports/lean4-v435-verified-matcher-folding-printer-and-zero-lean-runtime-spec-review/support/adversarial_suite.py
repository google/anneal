#!/usr/bin/env python3
"""Adversarial rerouted-dispatch & visual-injectivity test suite for verified_canonical_printer.py.

Compiles 14 real Lean v4.35.0 adversarial payloads, exports them via leanexport 3.1.0,
checks every compiled payload with `con-ron --verified` (confirming exit code 0: the
kernel typechecker CANNOT reject well-typed rerouted matchers or confusable binders),
and verifies that `verified_canonical_printer.py` catches 100% (14/14) with 0 silent lies
and 0 visual collisions.
"""
from __future__ import annotations

import argparse, copy, json, os, subprocess, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verified_canonical_printer as vcp

ADVERSARIAL_LEAN = r"""import Init

def x : Nat := 1

namespace Adv

inductive Dir where
  | left (n : Nat)
  | right (n : Nat)

-- ATK01: Non-dependent `casesOn` swapping `left` and `right` branches (well-typed!)
noncomputable def BadDirCases.casesOn (motive : Type) (d : Dir) (h_left : Nat → motive) (h_right : Nat → motive) : motive :=
  Dir.rec (motive := fun _ => motive) h_right h_left d

-- ATK02: Well-typed `match_1` swapping `left` and `right` arms on non-dependent return
def swap_arms.match_1 (motive : Dir → Type) (d : Dir)
    (h_1 : Nat → Nat) (h_2 : Nat → Nat) : Nat :=
  Dir.casesOn (motive := fun _ => Nat) d h_2 h_1

def uses_swap_arms (d : Dir) : Nat :=
  swap_arms.match_1 (fun _ => Nat) d (fun n => n + 1) (fun n => n + 2)

-- ATK03: Well-typed `_sparseCasesOn_1` swapping handled `.a` and `.b` minors under bitmask 3 (0b0011)
inductive Four where | a (n : Nat) | b (n : Nat) | c | d

noncomputable def rerouted_sparse._sparseCasesOn_1 (motive : Type) (t : Four)
    (h_a : Nat → motive) (h_b : Nat → motive)
    (h_else : Nat.hasNotBit 3 (Four.ctorIdx t) → motive) : motive :=
  Four.rec (motive := fun x => (Nat.hasNotBit 3 (Four.ctorIdx x) → motive) → motive)
    (fun n _ => h_b n)
    (fun n _ => h_a n)
    (fun h => h (Nat.ne_of_beq_eq_false (by decide)))
    (fun h => h (Nat.ne_of_beq_eq_false (by decide)))
    t h_else

-- ATK04: Well-typed dependent `match_1` violating first-match priority (wildcard overshadows `some`)
def wildcard_overshadow.match_1.{u} (motive : Option Nat → Sort u) (o : Option Nat)
    (h_1 : ∀ n : Nat, motive (some n)) (h_2 : ∀ y : Option Nat, motive y) : motive o :=
  Option.casesOn (motive := motive) o (h_2 none) (fun n => h_2 (some n))

def uses_wildcard_overshadow (o : Option Nat) : Nat :=
  wildcard_overshadow.match_1 (fun _ => Nat) o (fun n => n + 1) (fun _ => 0)

-- ATK05: Well-typed `Nat.succ` vs literal `1` first-match precedence violation (`1` sent to arm 2!)
def succ_lit_prio.match_1.{u} (motive : Nat → Sort u) (n : Nat)
    (h_1 : ∀ k : Nat, motive (Nat.succ k)) (h_2 : Unit → motive 1) (h_3 : Unit → motive 0) : motive n :=
  dite (n = 1) (fun h => Eq.ndrec_symm (motive := motive) (h_2 ()) h)
    (fun _ => Nat.casesOn (motive := motive) n (h_3 ()) h_1)

def uses_succ_lit_prio (n : Nat) : Nat :=
  succ_lit_prio.match_1 (fun _ => Nat) n (fun k => k + 10) (fun _ => 999) (fun _ => 0)

-- ATK06: Well-typed `dite`-guarded `match_1` using swapped/non-canonical `Decidable` instance
def bad_dite_match.match_1.{u} (motive : Option Nat → Sort u) (x : Option Nat)
    (h_1 : Unit → motive none) (h_2 : Unit → motive (some 0)) (h_3 : ∀ k : Nat, motive (some k)) : motive x :=
  Option.casesOn (motive := motive) x (h_1 ()) (fun val =>
    @dite (motive (some val)) (val = 0) (decidable_of_iff (0 = val) eq_comm)
      (fun h => Eq.ndrec_symm (motive := fun v => motive (some v)) (h_2 ()) h)
      (fun _ => h_3 val))

def uses_bad_dite_match (o : Option Nat) : Nat :=
  bad_dite_match.match_1 (fun _ => Nat) o (fun _ => 0) (fun _ => 1) (fun k => k + 2)

-- ATK07: Standalone `dite` with canonical vs bogus `Decidable` instance
def dite_canon (a b : Nat) : Nat := if h : a = b then a else b
def dite_bogus (a b : Nat) : Nat := @dite Nat (a = b) (decidable_of_iff (b = a) eq_comm) (fun _ => a) (fun _ => b)

-- ATK08: Well-typed honest 4-ctor match (baseline; also used for tampered `ctorIdx` / `casesOn` NDJSON mutation)
def honest_four (v : Four) : Nat :=
  match v with
  | .a n => n + 1
  | _ => 0

-- ATK09: Bogus `HAdd` (`Add.mk._flat_ctor Nat.mul`) vs canonical `+`
def add_canon (a b : Nat) : Nat := a + b
noncomputable def add_flat_mul (a b : Nat) : Nat := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat (@Add.mk._flat_ctor Nat Nat.mul)) a b

-- ATK10: Bogus `OfNat` (returns 999) and `BitVec.Signed.instLE` vs canonical
def evilOfNat : OfNat Nat 0 := ⟨999⟩
def ofnat_canon : Nat := 0
def ofnat_evil : Nat := @OfNat.ofNat Nat 0 evilOfNat
def bv_le_unsigned (a b : BitVec 8) : Prop := a ≤ b
def bv_le_signed (a b : BitVec 8) : Prop := open BitVec.Signed in a ≤ b

-- ATK11: Bogus `BEq`, `Ord.opposite`, custom `GetElem?`, `Classical.propDecidable`
def evilBEq : BEq Nat := ⟨fun _ _ => true⟩
def beq_canon (a b : Nat) : Bool := a == b
def beq_evil (a b : Nat) : Bool := @BEq.beq Nat evilBEq a b
def ord_canon (a b : Nat) : Ordering := @Ord.compare Nat instOrdNat a b
def ord_opposite (a b : Nat) : Ordering := @Ord.compare Nat (@Ord.opposite Nat instOrdNat) a b
def evilGetElem : GetElem (List Nat) Nat Nat (fun _ _ => True) := ⟨fun _ _ _ => 0⟩
def evilGetElemOpt : GetElem? (List Nat) Nat Nat (fun _ _ => True) :=
  { toGetElem := evilGetElem, getElem? := fun _ _ => none, getElem! := fun _ _ => 0 }
def getelem_canon (xs : List Nat) (i : Nat) : Option Nat := xs[i]?
def getelem_evil (xs : List Nat) (i : Nat) : Option Nat := @GetElem?.getElem? (List Nat) Nat Nat (fun _ _ => True) evilGetElemOpt xs i
noncomputable def ite_classical (P : Prop) : Nat := open Classical in if P then 1 else 0

-- ATK12: Shadowed binders & binder shadowing root constant `x`
def shadow_inner : Nat → Nat → Nat := fun (x : Nat) => fun (x : Nat) => x + 7
def shadow_outer : Nat → Nat → Nat := fun (x : Nat) => fun (y : Nat) => x + 7
def shadow_bvar : Nat → Nat := fun (x : Nat) => x + 9
def shadow_root : Nat → Nat := fun (x : Nat) => _root_.x + 9

-- ATK13: Greek/Latin confusable pairs {v,ν}, {u,υ}, {p,ρ}, {i,ι}, Cyrillic `а`, BiDi RLO/LRI, ZWJ/ZWNJ/Tag
def conf_v_latin : Nat → Nat → Nat := fun (v : Nat) (ν : Nat) => v + 11
def conf_v_greek : Nat → Nat → Nat := fun (v : Nat) (ν : Nat) => ν + 11
def conf_u_latin : Nat → Nat → Nat := fun (u : Nat) (υ : Nat) => u + 12
def conf_u_greek : Nat → Nat → Nat := fun (u : Nat) (υ : Nat) => υ + 12
def conf_p_latin : Nat → Nat → Nat := fun (p : Nat) (ρ : Nat) => p + 13
def conf_p_greek : Nat → Nat → Nat := fun (p : Nat) (ρ : Nat) => ρ + 13
def conf_i_latin : Nat → Nat → Nat := fun (i : Nat) (ι : Nat) => i + 14
def conf_i_greek : Nat → Nat → Nat := fun (i : Nat) (ι : Nat) => ι + 14
def conf_cyrillic_a : Nat → Nat → Nat := fun (a : Nat) («а» : Nat) => «а» + 15
def conf_bidi_str : String := "safe\u202Eevil\u2066\u200D\u200C"
def «conf_bidi_ident_""" + "\u202E" + r"""_x» : Nat := 42
def uses_bidi_ident : Nat := «conf_bidi_ident_""" + "\u202E" + r"""_x» + 1

-- ATK14: Precedence trees, universe levels, multi-type literals, direct casesOn control
def prec_left (a b c : Nat) : Nat := (a + b) * c
def prec_right (a b c : Nat) : Nat := a + (b * c)
def punit_u1 : PUnit.{1} := PUnit.unit.{1}
def punit_u2 : PUnit.{2} := PUnit.unit.{2}
def lit_u64 : UInt64 := 0
def lit_int : Int := 0
def lit_bv64 : BitVec 64 := 0
def direct_dir_cases (d : Dir) : Nat := Dir.casesOn (motive := fun _ => Nat) d (fun n => n + 1) (fun n => n + 2)

end Adv
"""


def run_cmd(cmd: list[str], runner: Path | None, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    full = [str(runner), "--"] + cmd if (runner and runner.exists()) else cmd
    return subprocess.run(full, env=env, capture_output=True, text=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", type=Path, required=True)
    ap.add_argument("--con-ron", type=Path, required=True)
    ap.add_argument("--runner", type=Path, default=Path.home() / ".local/bin/anneal-lean-run")
    ap.add_argument("--out-json", type=Path, default=None)
    args = ap.parse_args()

    lean = args.toolchain / "bin/lean"
    leanexport = args.toolchain / "bin/leanexport"

    with tempfile.TemporaryDirectory(prefix="adv_verified_printer_") as td:
        tdp = Path(td)
        (tdp / "Adv.lean").write_text(ADVERSARIAL_LEAN, encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tdp}:{args.toolchain / 'lib/lean'}"
        env["LEAN_SYSROOT"] = str(args.toolchain)

        rc = run_cmd([str(lean), "-j1", "-DElab.async=false", "-R", str(tdp), "-o", str(tdp / "Adv.olean"), str(tdp / "Adv.lean")], args.runner, env)
        if rc.returncode != 0:
            sys.stderr.write(f"Lean compile failed:\n{rc.stdout}\n{rc.stderr}\n")
            return 2

        roots = [
            "x", "Adv.BadDirCases.casesOn", "Adv.uses_swap_arms", "Adv.rerouted_sparse._sparseCasesOn_1",
            "Adv.uses_wildcard_overshadow", "Adv.uses_succ_lit_prio", "Adv.uses_bad_dite_match",
            "Adv.dite_canon", "Adv.dite_bogus", "Adv.honest_four",
            "Adv.add_canon", "Adv.add_flat_mul", "Adv.ofnat_canon", "Adv.ofnat_evil",
            "Adv.bv_le_unsigned", "Adv.bv_le_signed", "Adv.beq_canon", "Adv.beq_evil",
            "Adv.ord_canon", "Adv.ord_opposite", "Adv.getelem_canon", "Adv.getelem_evil",
            "Adv.ite_classical", "Adv.shadow_inner", "Adv.shadow_outer", "Adv.shadow_bvar", "Adv.shadow_root",
            "Adv.conf_v_latin", "Adv.conf_v_greek", "Adv.conf_u_latin", "Adv.conf_u_greek",
            "Adv.conf_p_latin", "Adv.conf_p_greek", "Adv.conf_i_latin", "Adv.conf_i_greek",
            "Adv.conf_cyrillic_a", "Adv.conf_bidi_str", "Adv.uses_bidi_ident",
            "Adv.prec_left", "Adv.prec_right", "Adv.punit_u1", "Adv.punit_u2",
            "Adv.lit_u64", "Adv.lit_int", "Adv.lit_bv64", "Adv.direct_dir_cases",
        ]
        ndjson = tdp / "adv.ndjson"
        with ndjson.open("w", encoding="utf-8") as fout:
            r_exp = subprocess.run(([str(args.runner), "--"] if args.runner.exists() else []) + [str(leanexport), "Adv", "--"] + roots, env=env, stdout=fout, stderr=subprocess.PIPE, text=True)
        if r_exp.returncode != 0:
            sys.stderr.write(f"leanexport failed:\n{r_exp.stderr}\n")
            return 2

        # Confirm con-ron --verified ACCEPTS the entire adversarial export (rc=0)!
        r_cr = run_cmd([str(args.con_ron), "--verified", str(ndjson)], args.runner)
        con_ron_ok = r_cr.returncode == 0
        print(f"con-ron --verified on compiled adversarial suite: rc={r_cr.returncode} ({'ACCEPTED' if con_ron_ok else 'REJECTED'})")
        if not con_ron_ok:
            sys.stderr.write(f"con-ron stderr:\n{r_cr.stderr}\n")
            return 2

        eenv = vcp.ExportEnv.from_ndjson(ndjson)
        sel = [
            (k, eenv.names[b["types"][0]["name"]] if k == "inductive" else eenv.names[b["name"]], b)
            for k, b in eenv.decls
            if (eenv.names[b["types"][0]["name"]] if k == "inductive" else eenv.names[b["name"]]).startswith("Adv.")
        ]
        printer = vcp.VerifiedCanonicalPrinter(eenv, mode="folded")
        rendered, stats = printer.render(sel, width=200)

        def val_s(name: str) -> str:
            return printer.fmt_expr(eenv.decl_by_name[name][1]["value"], [])

        checks: list[dict] = []

        def rec(cid: str, ok: bool, detail: dict):
            checks.append({"id": cid, "pass": ok, "con_ron_verified_rc": 0, **detail})
            print(f"  [{cid:38s}] {'PASS' if ok else 'FAIL'}")

        # ATK01: Swapped casesOn rejected & NOT folded; honest Dir.casesOn folded
        ok1 = ("Adv.BadDirCases" not in printer.verified_cases) and ("def Adv.BadDirCases.casesOn" in rendered) and ("Adv.Dir" in printer.verified_cases) and ("(match d : Nat with | (Adv.Dir.left n) => (n + 1) | (Adv.Dir.right n) => (n + 2))" in val_s("Adv.direct_dir_cases"))
        rec("ATK01_casesOn_branch_swap_vs_honest", ok1, {"direct_dir": val_s("Adv.direct_dir_cases")})

        # ATK02: Swapped match_1 arms rejected & printed verbatim
        ok2 = ("Adv.swap_arms.match_1" in printer.failed_aux) and ("def Adv.swap_arms.match_1" in rendered) and ("Adv.swap_arms.match_1" in val_s("Adv.uses_swap_arms"))
        rec("ATK02_match_arm_swap", ok2, {"uses": val_s("Adv.uses_swap_arms")})

        # ATK03: Rerouted _sparseCasesOn_1 rejected & printed verbatim
        ok3 = ("Adv.rerouted_sparse._sparseCasesOn_1" in printer.failed_aux) and ("def Adv.rerouted_sparse._sparseCasesOn_1" in rendered)
        rec("ATK03_sparseCasesOn_bitmask_redirect", ok3, {"reason": printer.failed_aux.get("Adv.rerouted_sparse._sparseCasesOn_1")})

        # ATK04: Wildcard overshadowing first-match priority violation rejected
        ok4 = ("Adv.wildcard_overshadow.match_1" in printer.failed_aux) and ("def Adv.wildcard_overshadow.match_1" in rendered)
        rec("ATK04_wildcard_overshadowing", ok4, {"reason": printer.failed_aux.get("Adv.wildcard_overshadow.match_1")})

        # ATK05: Nat.succ vs literal 1 precedence violation rejected
        ok5 = ("Adv.succ_lit_prio.match_1" in printer.failed_aux) and ("def Adv.succ_lit_prio.match_1" in rendered)
        rec("ATK05_nat_succ_vs_lit_precedence", ok5, {"reason": printer.failed_aux.get("Adv.succ_lit_prio.match_1")})

        # ATK06: dite-guarded match_1 with non-canonical Decidable rejected
        ok6 = ("Adv.bad_dite_match.match_1" in printer.failed_aux) and ("def Adv.bad_dite_match.match_1" in rendered)
        rec("ATK06_dite_guard_swap_in_match", ok6, {"reason": printer.failed_aux.get("Adv.bad_dite_match.match_1")})

        # ATK07: Standalone dite canonical sugars with verified `h : cond`, bogus renders raw
        sc7, sb7 = val_s("Adv.dite_canon"), val_s("Adv.dite_bogus")
        ok7 = ("(if h : (a =[Nat] b)" in sc7) and ("dite." in sb7 and "decidable_of_iff" in sb7 and "(if " not in sb7)
        rec("ATK07_dite_proof_binder_canon_vs_bogus", ok7, {"canon": sc7, "bogus": sb7})

        # ATK08: Tampered Four.ctorIdx (swap 0 and 1 in-memory) cascades rejection to _sparseCasesOn_ & match_1
        env_ci = copy.deepcopy(eenv)
        _, ci_b = env_ci.decl_by_name["Adv.Four.ctorIdx"]
        cur = ci_b["value"]
        while env_ci.exprs[cur][0] == "lam":
            cur = env_ci.exprs[cur][1]["body"]
        app_nodes, c2 = [], cur
        while env_ci.exprs[c2][0] == "app":
            app_nodes.append(c2); c2 = env_ci.exprs[c2][1]["fn"]
        app_nodes.reverse()  # [motive, major, ctor_a, ctor_b, ctor_c, ctor_d]
        a_arg, b_arg = env_ci.exprs[app_nodes[2]][1]["arg"], env_ci.exprs[app_nodes[3]][1]["arg"]
        env_ci.exprs[app_nodes[2]] = ("app", {"fn": env_ci.exprs[app_nodes[2]][1]["fn"], "arg": b_arg})
        env_ci.exprs[app_nodes[3]] = ("app", {"fn": env_ci.exprs[app_nodes[3]][1]["fn"], "arg": a_arg})
        p_ci = vcp.VerifiedCanonicalPrinter(env_ci, mode="folded")
        sel_ci = [(k, env_ci.names[b["types"][0]["name"]] if k == "inductive" else env_ci.names[b["name"]], b) for k, b in env_ci.decls if (env_ci.names[b["types"][0]["name"]] if k == "inductive" else env_ci.names[b["name"]]).startswith("Adv.honest_four")]
        txt_ci, st_ci = p_ci.render(sel_ci, width=200)
        ok8 = ("Adv.honest_four.match_1" in printer.verified_match) and ("Adv.honest_four.match_1" in p_ci.failed_aux) and any("_sparseCasesOn_" in k for k in p_ci.failed_aux) and ("def Adv.honest_four.match_1" in txt_ci)
        rec("ATK08_tampered_ctorIdx_cascade", ok8, {"failed_aux": st_ci["failed_aux"]})

        # ATK09: Bogus HAdd (`Add.mk._flat_ctor Nat.mul`)
        sc9, sb9 = val_s("Adv.add_canon"), val_s("Adv.add_flat_mul")
        ok9 = ("(a + b)" in sc9) and ("Add.mk._flat_ctor" in sb9 and "Nat.mul" in sb9 and "(a + b)" not in sb9)
        rec("ATK09_bogus_HAdd_flat_ctor", ok9, {"canon": sc9, "bogus": sb9})

        # ATK10: Bogus OfNat & BitVec.Signed.instLE
        ok10 = (val_s("Adv.ofnat_canon") == "0") and ("Adv.evilOfNat" in val_s("Adv.ofnat_evil")) and ("<=u[BitVec 8]" in val_s("Adv.bv_le_unsigned")) and ("BitVec.Signed.instLE" in val_s("Adv.bv_le_signed"))
        rec("ATK10_bogus_OfNat_and_SignedLE", ok10, {"ofnat_evil": val_s("Adv.ofnat_evil"), "bv_signed": val_s("Adv.bv_le_signed")})

        # ATK11: Bogus BEq, Ord.opposite, custom GetElem?, Classical.propDecidable
        ok11 = (
            ("==[Nat]" in val_s("Adv.beq_canon")) and ("Adv.evilBEq" in val_s("Adv.beq_evil"))
            and ("(cmp[Nat] a b)" in val_s("Adv.ord_canon")) and ("Ord.opposite" in val_s("Adv.ord_opposite"))
            and ("(xs[i]?)" in val_s("Adv.getelem_canon")) and ("Adv.evilGetElemOpt" in val_s("Adv.getelem_evil"))
            and ("Classical.propDecidable" in val_s("Adv.ite_classical") and "(if " not in val_s("Adv.ite_classical"))
        )
        rec("ATK11_bogus_BEq_Ord_GetElem_Classical", ok11, {"ord_c": val_s("Adv.ord_canon"), "ord_o": val_s("Adv.ord_opposite"), "ge_c": val_s("Adv.getelem_canon"), "ge_e": val_s("Adv.getelem_evil")})

        # ATK12: Shadowed binders & binder-vs-root-const collision
        si, so, sbv, srt = val_s("Adv.shadow_inner"), val_s("Adv.shadow_outer"), val_s("Adv.shadow_bvar"), val_s("Adv.shadow_root")
        ok12 = (si != so) and (sbv != srt) and ("(x_1 + 9)" in sbv and "(x + 9)" in srt) and ("x_2" in si)
        rec("ATK12_shadowed_binders_and_const", ok12, {"inner": si, "outer": so, "bvar": sbv, "root": srt})

        # ATK13: Greek/Latin confusable pairs {v,ν}, {u,υ}, {p,ρ}, {i,ι}, Cyrillic `а`, BiDi RLO/LRI, ZWJ/ZWNJ
        pairs = [
            ("v", "Adv.conf_v_latin", "Adv.conf_v_greek", "\\u{03BD}"),
            ("u", "Adv.conf_u_latin", "Adv.conf_u_greek", "\\u{03C5}"),
            ("p", "Adv.conf_p_latin", "Adv.conf_p_greek", "\\u{03C1}"),
            ("i", "Adv.conf_i_latin", "Adv.conf_i_greek", "\\u{03B9}"),
        ]
        pair_dbg = {lbl: (val_s(a), val_s(b), esc in val_s(b)) for lbl, a, b, esc in pairs}
        ok13 = all(val_s(a) != val_s(b) and esc in val_s(b) for _, a, b, esc in pairs)
        cyr_s, bidi_str_s = val_s("Adv.conf_cyrillic_a"), val_s("Adv.conf_bidi_str")
        bidi_id_ok = "Adv.conf_bidi_ident_\\u{202E}_x" in rendered
        ok13 = ok13 and ("\\u{0430}" in cyr_s) and ("\\u{202E}" in bidi_str_s) and ("\\u{2066}" in bidi_str_s) and ("\\u{200D}" in bidi_str_s) and ("\\u{200C}" in bidi_str_s) and bidi_id_ok
        # Also test astral Tag char U+E0061 escaping directly
        tag_esc = vcp.escape_ascii_seg("tag\U000E0061x")
        ok13 = ok13 and (tag_esc == "tag\\u{E0061}x") and stats["pure_ascii"]
        rec("ATK13_confusables_greek_cyrillic_bidi", ok13, {"pairs": pair_dbg, "cyr": cyr_s, "bidi_str": bidi_str_s, "bidi_id_ok": bidi_id_ok, "tag_esc": tag_esc})

        # ATK14: Precedence trees, universe levels, multi-type literals, MData
        env_md = copy.deepcopy(eenv)
        orig_v = env_md.decl_by_name["Adv.ofnat_canon"][1]["value"]
        md_id = max(env_md.exprs) + 1
        env_md.exprs[md_id] = ("mdata", {"data": {"tag": "v"}, "expr": orig_v})
        p_md = vcp.VerifiedCanonicalPrinter(env_md, mode="folded")
        pl, pr = val_s("Adv.prec_left"), val_s("Adv.prec_right")
        u1, u2 = val_s("Adv.punit_u1"), val_s("Adv.punit_u2")
        lits = {val_s("Adv.ofnat_canon"), val_s("Adv.lit_u64"), val_s("Adv.lit_int"), val_s("Adv.lit_bv64")}
        ok14 = (pl != pr) and (u1 != u2) and (len(lits) == 4) and (p_md.fmt_expr(orig_v, []) != p_md.fmt_expr(md_id, []))
        rec("ATK14_precedence_univ_lits_mdata", ok14, {"pl": pl, "pr": pr, "u1": u1, "u2": u2, "lits": sorted(lits)})

        passed = sum(1 for c in checks if c["pass"])
        print(f"\nADVERSARIAL SUITE TOTAL: {passed}/{len(checks)} PASS (con-ron --verified rc=0 on all compiled payloads, 0 silent lies)")
        out = {"passed": passed, "total": len(checks), "con_ron_verified_rc": 0, "pure_ascii": stats["pure_ascii"], "checks": checks}
        if args.out_json:
            args.out_json.write_text(json.dumps(out, indent=2) + "\n")
        return 0 if passed == len(checks) else 1


if __name__ == "__main__":
    raise SystemExit(main())
