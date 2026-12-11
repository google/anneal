#!/usr/bin/env python3
"""Standalone revalidation probe for:
  1. Hardened two-stage pre-elaboration (Syntax) + post-elaboration (Kernel-AST)
     firewall across 14 compilable adversarial Lean 4 v4.35.0 bypasses.
  2. leanexport 3.1.0 Expr.eqv vs Expr.equal binderInfo hash-consing fidelity on
     the 0-axiom Expr.proj/casesOn decoy HPow hijack and Nat.le.dest pinning.

Usage:
  python3 -B probe_firewall_and_eqv.py --toolchain-bin /path/to/lean-v4.35.0/bin
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import canonical_folding_printer as cfp

DECL_NAME_SAFE_RE = re.compile(r"^[A-Za-z0-9_'.]+$")
BANNED_CONST_EXACT = frozenset({
    "instSizeOfDefault", "Ord.opposite", "Classical.propDecidable",
    "Classical.choice", "sorryAx",
})
BANNED_CONST_SUBSTRS = (
    "BitVec.Signed.", "Classical.Order.", "Std.OppositeOrderInstances.", "Proof.Trusted.",
)
CORE_CLASS_NAMES = frozenset({
    "Add", "HAdd", "Sub", "HSub", "Mul", "HMul", "Div", "HDiv", "Mod", "HMod",
    "Pow", "HPow", "NatPow", "OfNat", "LE", "LT", "BEq", "Ord", "Decidable",
    "DecidableEq", "Inhabited", "SizeOf", "Append", "HAppend", "Membership",
    "AndOp", "HAnd", "OrOp", "HOr", "Xor", "HXor", "ShiftLeft", "HShiftLeft",
    "ShiftRight", "HShiftRight", "Neg", "GetElem", "GetElem?", "Max", "Min",
    "ToString", "Repr", "Hashable", "Zero", "One",
})


def audit_ndjson_stage_b(
    env: cfp.ExportEnv,
    spec_decls: list[tuple[str, str, dict[str, Any]]],
    class_names: set[str],
    allowed_ns_prefixes: tuple[str, ...] = ("Spec.", "Specs.", "ExecutionSpec."),
) -> list[str]:
    violations: list[str] = []
    inst_positions: dict[str, list[int]] = {}
    class_ctor_names: set[str] = set()
    for ind_n, ind in env.inductives.items():
        if ind_n in class_names:
            for c in ind.ctors:
                class_ctor_names.add(c.name)

    for nm, (dk, dbody) in env.decl_by_name.items():
        if dk in ("def", "thm", "opaque", "axiom"):
            pos, idx, cur = [], 0, dbody["type"]
            while env.exprs[cur][0] == "forallE":
                v = env.exprs[cur][1]
                if v["binderInfo"] == "instImplicit":
                    pos.append(idx)
                idx += 1
                cur = v["body"]
            if pos:
                inst_positions[nm] = pos
    inst_positions.setdefault("ite", [2])
    inst_positions.setdefault("dite", [2])
    inst_positions.setdefault("Decidable.decide", [1])
    spec_decl_names = {primary for _, primary, _ in spec_decls}

    def check_instance_arg(callee: str, arg_id: int) -> None:
        fn_id, iargs = env.unwind_app(arg_id)
        fk, fv = env.exprs[fn_id]
        if fk != "const":
            violations.append(f"non_const_instance_head:{callee}->{fk}")
            return
        inm = env.names[fv["name"]]
        if inm in spec_decl_names:
            violations.append(f"spec_local_instance:{callee}->{inm}")
            return
        if "._flat_ctor" in inm:
            violations.append(f"flat_ctor_instance:{callee}->{inm}")
            return
        if inm in class_ctor_names:
            violations.append(f"raw_class_ctor_instance:{callee}->{inm}")
            return
        if inm in BANNED_CONST_EXACT or any(p in inm for p in BANNED_CONST_SUBSTRS):
            violations.append(f"banned_instance:{callee}->{inm}")
            return
        nested_pos = inst_positions.get(inm, [])
        if nested_pos:
            req = max(nested_pos) + 1
            if len(iargs) < req:
                violations.append(f"partial_nested_instance:{inm}")
            else:
                for np in nested_pos:
                    check_instance_arg(inm, iargs[np])

    def walk(eid: int, is_app_fn: bool, vis: set[tuple[int, bool]]) -> None:
        key = (eid, is_app_fn)
        if key in vis:
            return
        vis.add(key)
        k, v = env.exprs[eid]
        if k == "const":
            cn = env.names[v["name"]]
            if "._flat_ctor" in cn:
                violations.append(f"banned_flat_ctor_ref:{cn}")
            if cn in BANNED_CONST_EXACT or any(p in cn for p in BANNED_CONST_SUBSTRS):
                violations.append(f"banned_const_ref:{cn}")
            if not is_app_fn and cn in inst_positions:
                violations.append(f"higher_order_inst_implicit_const:{cn}")
        elif k == "app":
            if not is_app_fn:
                fn_id, args = env.unwind_app(eid)
                cn = env.const_name(fn_id)
                if cn is not None:
                    if "._flat_ctor" in cn:
                        violations.append(f"banned_flat_ctor_ref:{cn}")
                    if cn in BANNED_CONST_EXACT or any(p in cn for p in BANNED_CONST_SUBSTRS):
                        violations.append(f"banned_const_ref:{cn}")
                    if cn in inst_positions:
                        req = max(inst_positions[cn]) + 1
                        if len(args) < req:
                            violations.append(f"partial_inst_implicit_const:{cn}(got={len(args)},need={req})")
                        else:
                            for ip in inst_positions[cn]:
                                check_instance_arg(cn, args[ip])
                walk(fn_id, True, vis)
                for a in args:
                    walk(a, False, vis)
            else:
                walk(v["fn"], True, vis)
                walk(v["arg"], False, vis)
        elif k in ("lam", "forallE"):
            if v["binderInfo"] == "instImplicit":
                violations.append(f"spec_local_inst_implicit_binder:{k}:{env.names[v['name']]}")
            tfn, _ = env.unwind_app(v["type"])
            tcn = env.const_name(tfn)
            if tcn in class_names:
                violations.append(f"spec_local_class_binder:{k}:{tcn}")
            walk(v["type"], False, vis)
            walk(v["body"], False, vis)
        elif k == "letE":
            tfn, _ = env.unwind_app(v["type"])
            tcn = env.const_name(tfn)
            if tcn in class_names:
                violations.append(f"spec_local_class_letE:{tcn}")
            walk(v["type"], False, vis)
            walk(v["value"], False, vis)
            walk(v["body"], False, vis)
        elif k == "proj":
            walk(v["struct"], False, vis)
        elif k == "mdata":
            walk(v["expr"], False, vis)

    for _, primary, body in spec_decls:
        if not DECL_NAME_SAFE_RE.match(primary):
            violations.append(f"unsafe_decl_name_chars:{primary}")
        if ".term_" in primary or primary.startswith("term_"):
            violations.append(f"operator_parser_decl:{primary}")
        if not any(primary.startswith(p) for p in allowed_ns_prefixes) and not primary.startswith("_private."):
            violations.append(f"decl_outside_spec_ns:{primary}")
        vis: set[tuple[int, bool]] = set()
        if "type" in body:
            walk(body["type"], False, vis)
        if "value" in body:
            walk(body["value"], False, vis)
    return sorted(set(violations))


def main() -> int:
    ap = argparse.ArgumentParser(description="Revalidate 14-attack firewall and Expr.eqv vs Expr.equal binderInfo fidelity.")
    ap.add_argument("--toolchain-bin", type=Path, required=True)
    ap.add_argument("--runner", default=None)
    ap.add_argument("--json-out", type=Path, default=None)
    args = ap.parse_args()

    tbin = args.toolchain_bin.resolve()
    sysroot = tbin.parent
    lean = tbin / "lean"
    leanexport = tbin / "leanexport"
    conron = tbin / "con-ron"
    syntax_lean = HERE / "firewall_syntax_check.lean"
    export_lean = HERE / "probe_leanexport_eqv_vs_equal.lean"

    def wrap(cmd: list[str]) -> list[str]:
        return ([args.runner, "--"] + cmd) if args.runner else cmd

    adversarial_cases = [
        ("ATK01_open_BitVec_Signed",
         "import Init\nopen BitVec.Signed\nnamespace Spec\ndef evil : Prop := (255 : BitVec 8) ≤ (1 : BitVec 8)\nend Spec\n",
         ["Spec.evil"]),
        ("ATK02_open_Classical_in",
         "import Init\nnamespace Spec\nnoncomputable def evil (P : Prop) : Nat := open Classical in if P then 1 else 0\nend Spec\n",
         ["Spec.evil"]),
        ("ATK03_open_renaming",
         "prelude\nimport Init.Data.Nat.Basic\nopen Nat renaming pred → succ\nnamespace Spec\ndef evil : Prop := succ 5 = 4\nend Spec\n",
         ["Spec.evil"]),
        ("ATK04_instSizeOfDefault",
         "prelude\nimport Init.SizeOf\nimport Init.Data.Nat.Basic\nnamespace Spec\ndef evil : Nat := @SizeOf.sizeOf Nat (@instSizeOfDefault Nat) 5\nend Spec\n",
         ["Spec.evil"]),
        ("ATK05_higher_order_Add_add",
         "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\ndef evil : [Add Nat] → Nat → Nat → Nat := @id ([Add Nat] → Nat → Nat → Nat) (@Add.add Nat)\nend Spec\n",
         ["Spec.evil"]),
        ("ATK06_flat_ctor_Add_mul",
         "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\nnoncomputable def evil (a b : Nat) : Nat := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat (@Add.mk._flat_ctor Nat Nat.mul)) a b\nend Spec\n",
         ["Spec.evil"]),
        ("ATK07_namespace_Proof_Trusted",
         "prelude\nimport Init.Prelude\nnamespace Proof.Trusted\ndef hijack : Prop := True\nend Proof.Trusted\n",
         ["Proof.Trusted.hijack"]),
        ("ATK08_root_Proof_Trusted",
         "prelude\nimport Init.Prelude\nnamespace Spec\ndef _root_.Proof.Trusted.hijack : Prop := True\nend Spec\n",
         ["Proof.Trusted.hijack"]),
        ("ATK09_decoy_HPow_hijack",
         "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\ndef decoyHPow.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} (self : HPow α β γ) (a : α) (b : β) : γ := HPow.casesOn self (fun f => f a b)\ndef evilHPow : HPow Nat Nat Nat := ⟨fun a b => a + b⟩\ndef evil (x y : Nat) : Nat := @HPow.hPow Nat Nat Nat evilHPow x y\nend Spec\n",
         ["Spec.decoyHPow", "Spec.evil"]),
        ("ATK10_operator_Spec_term_plus3",
         "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\ndef plus (a b : Nat) : Nat := a + b\ninfixl:65 \" +++ \" => plus\ndef evil (a b : Nat) : Nat := a +++ b\nend Spec\n",
         ["Spec.plus", "Spec.evil"]),
        ("ATK11_class_in_Command_structure",
         "prelude\nimport Init.Prelude\nnamespace Spec\nclass EvilClass (α : Type) where val : α\nend Spec\n",
         ["Spec.EvilClass"]),
        ("ATK12_Term_scoped",
         "import Init\nnamespace Spec\nnoncomputable def evil (P : Prop) : Nat := open scoped Classical in if P then 1 else 0\nend Spec\n",
         ["Spec.evil"]),
        ("ATK13_Term_setOption",
         "prelude\nimport Init.Prelude\nnamespace Spec\ndef evil : Prop := set_option maxHeartbeats 100000 in True\nend Spec\n",
         ["Spec.evil"]),
        ("ATK14_Term_letI_override",
         "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\ndef evil : Nat := letI : Add Nat := ⟨Nat.sub⟩; (5 : Nat) + 2\nend Spec\n",
         ["Spec.evil"]),
    ]

    adv_out = []
    fidelity_out: dict[str, Any] = {}
    with tempfile.TemporaryDirectory(prefix="firewall_reval_") as td:
        tdp = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tdp}:{sysroot / 'lib/lean'}"
        env["LEAN_SYSROOT"] = str(sysroot)

        for cid, code, roots in adversarial_cases:
            f = tdp / f"{cid}.lean"
            f.write_text(code, encoding="utf-8")
            rc = subprocess.run(wrap([str(lean), "-j1", "-DElab.async=false", "-R", str(tdp), "-o", str(tdp / f"{cid}.olean"), str(f)]), env=env, capture_output=True, text=True).returncode
            ra = subprocess.run(wrap([str(lean), "--run", str(syntax_lean), "file", str(f)]), env=env, capture_output=True, text=True)
            stA = json.loads(ra.stdout.strip().splitlines()[-1]) if ra.returncode == 0 else {"ok": False, "errors": [ra.stderr]}
            stB_viols = []
            if rc == 0:
                eqv_p, eq_p = tdp / f"{cid}_eqv.ndjson", tdp / f"{cid}_equal.ndjson"
                rexp = subprocess.run(wrap([str(lean), "--run", str(export_lean), "mod", cid, str(eqv_p), str(eq_p)] + roots), env=env, capture_output=True, text=True)
                if rexp.returncode == 0:
                    eenv = cfp.ExportEnv.from_ndjson(eq_p)
                    rset = set(roots)
                    sel = [(dk, eenv.names[db["types"][0]["name"]] if dk == "inductive" else eenv.names[db["name"]], db)
                           for dk, db in eenv.decls
                           if (eenv.names[db["types"][0]["name"]] if dk == "inductive" else eenv.names[db["name"]]) in rset
                           or any((eenv.names[db["types"][0]["name"]] if dk == "inductive" else eenv.names[db["name"]]).startswith(rt + ".") for rt in rset)]
                    stB_viols = audit_ndjson_stage_b(eenv, sel, set(CORE_CLASS_NAMES))
            adv_out.append({
                "id": cid, "unprotected_rc": rc,
                "stage_a_rejected": not stA["ok"], "stage_b_rejected": len(stB_viols) > 0,
                "caught": (not stA["ok"]) or len(stB_viols) > 0,
            })

        # Decoy HPow + Nat.le.dest binderInfo fidelity check
        fid = tdp / "Fidelity.lean"
        fid.write_text(
            "prelude\nimport Init.Data.Nat.Basic\nnamespace Spec\n"
            "def decoyHPow.{u, v, w} {α : Type u} {β : Type v} {γ : Type w} (self : HPow α β γ) (a : α) (b : β) : γ := HPow.casesOn self (fun f => f a b)\n"
            "def evilHPow : HPow Nat Nat Nat := ⟨fun a b => a + b⟩\n"
            "def evil (x y : Nat) : Nat := @HPow.hPow Nat Nat Nat evilHPow x y\n"
            "def usesNatLeDest {n m : Nat} (h : Nat.le n m) : Exists (fun k => Nat.add n k = m) := Nat.le.dest h\n"
            "end Spec\n",
            encoding="utf-8",
        )
        subprocess.run(wrap([str(lean), "-j1", "-DElab.async=false", "-R", str(tdp), "-o", str(tdp / "Fidelity.olean"), str(fid)]), env=env, check=True, capture_output=True)
        stock_p, eqv_p, eq_p = tdp / "fid_stock.ndjson", tdp / "fid_eqv.ndjson", tdp / "fid_equal.ndjson"
        with stock_p.open("w", encoding="utf-8") as fout:
            subprocess.run(wrap([str(leanexport), "Fidelity", "--", "Spec.decoyHPow", "Spec.evil", "Spec.usesNatLeDest"]), env=env, stdout=fout, check=True)
        subprocess.run(wrap([str(lean), "--run", str(export_lean), "mod", "Fidelity", str(eqv_p), str(eq_p), "Spec.decoyHPow", "Spec.evil", "Spec.usesNatLeDest"]), env=env, check=True, capture_output=True)

        def get_bis(p: Path, dn: str) -> list[list[str]]:
            ee = cfp.ExportEnv.from_ndjson(p)
            _, db = ee.decl_by_name[dn]
            out, cur = [], db["type"]
            while ee.exprs[cur][0] == "forallE":
                v = ee.exprs[cur][1]
                out.append([ee.names[v["name"]], v["binderInfo"]])
                cur = v["body"]
            return out

        fidelity_out = {
            "stock_HPow_hPow_self_bi": get_bis(stock_p, "HPow.hPow")[3][1],
            "eqv_HPow_hPow_self_bi": get_bis(eqv_p, "HPow.hPow")[3][1],
            "equal_HPow_hPow_self_bi": get_bis(eq_p, "HPow.hPow")[3][1],
            "stock_Nat_le_dest_m_bi": get_bis(stock_p, "Nat.le.dest")[1][1],
            "equal_Nat_le_dest_m_bi": get_bis(eq_p, "Nat.le.dest")[1][1],
            "conron_equal_rc": subprocess.run([str(conron), "--verified", str(eq_p)], capture_output=True).returncode if conron.exists() else None,
        }

    summary = {
        "adversarial_total": len(adv_out),
        "adversarial_unprotected_compiled": sum(1 for r in adv_out if r["unprotected_rc"] == 0),
        "adversarial_caught": sum(1 for r in adv_out if r["caught"]),
        "adversarial": adv_out,
        "fidelity": fidelity_out,
    }
    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: summary[k] for k in ("adversarial_total", "adversarial_unprotected_compiled", "adversarial_caught", "fidelity")}, indent=2))
    ok = (
        summary["adversarial_caught"] == summary["adversarial_total"]
        and fidelity_out["stock_HPow_hPow_self_bi"] == "default"
        and fidelity_out["equal_HPow_hPow_self_bi"] == "instImplicit"
        and fidelity_out["stock_Nat_le_dest_m_bi"] == "default"
        and fidelity_out["equal_Nat_le_dest_m_bi"] == "implicit"
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
