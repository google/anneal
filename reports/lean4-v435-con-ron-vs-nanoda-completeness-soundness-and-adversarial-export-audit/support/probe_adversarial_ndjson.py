#!/usr/bin/env python3
"""Parameterized adversarial mutated lean4export v3.1.0 NDJSON negative-control suite.
Tests 23 crafted malicious/corrupted NDJSON streams against BOTH `con-ron --verified`
and `nanoda_bin 0.4.19`, deduplicating Expr nodes and keeping IDs contiguous so every
semantic mutation reaches the typechecker in both checkers."""
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path


def build_base_records(tc: Path) -> tuple[list[dict], dict[str, int]]:
    with tempfile.TemporaryDirectory(prefix="adv_base_") as td:
        work = Path(td)
        (work / "AdvBase.lean").write_text("""prelude
inductive MyUnit : Type where | u : MyUnit
inductive MyBool : Type where | ff : MyBool | tt : MyBool
inductive MyProp2 : Prop where | p1 : MyProp2 | p2 : MyProp2
inductive MyEq : MyBool → MyBool → Prop where | refl (a : MyBool) : MyEq a a
structure MyBox where
  val : MyBool
noncomputable def myPolyId.{u} (α : Sort (u + 1)) (x : α) : α := x
def idb (b : MyBool) : MyBool := b
theorem thm_ok : MyEq (idb MyBool.tt) MyBool.tt := MyEq.refl MyBool.tt
""", encoding="utf-8")
        env = os.environ.copy()
        env["PATH"] = f"{tc / 'bin'}:/usr/bin:/bin"
        env["LEAN_PATH"] = f"{work}:{tc / 'lib' / 'lean'}"
        subprocess.run([str(tc / "bin" / "lean"), "-R", str(work), "-o", str(work / "AdvBase.olean"), str(work / "AdvBase.lean")],
                       check=True, env=env, cwd=str(work), capture_output=True)
        p = subprocess.run([str(tc / "bin" / "leanexport"), "AdvBase"],
                           check=True, env=env, cwd=str(work), capture_output=True, text=True)
        recs = [json.loads(line) for line in p.stdout.splitlines() if line.strip()]
        id_to_name = {0: ""}
        name_to_id = {}
        for r in recs:
            if "in" in r:
                nid = r["in"]
                if "str" in r:
                    pre = id_to_name.get(r["str"]["pre"], "")
                    full = f"{pre}.{r['str']['str']}" if pre else r["str"]["str"]
                elif "num" in r:
                    pre = id_to_name.get(r["num"]["pre"], "")
                    full = f"{pre}.{r['num']['i']}" if pre else str(r["num"]["i"])
                else:
                    full = "?"
                id_to_name[nid] = full
                name_to_id[full] = nid
        return recs, name_to_id


class StreamBuilder:
    def __init__(self, base_recs: list[dict]):
        self.recs = [json.loads(json.dumps(r)) for r in base_recs]
        self.next_n = max((r.get("in", 0) for r in self.recs), default=0) + 1
        self.next_l = max((r.get("il", 0) for r in self.recs), default=0) + 1
        self.next_e = max((r.get("ie", 0) for r in self.recs), default=0) + 1
        self.name_cache, self.lvl_cache, self.expr_cache = {}, {}, {}
        for r in self.recs:
            if "in" in r:
                self.name_cache[json.dumps({k: v for k, v in r.items() if k != "in"}, sort_keys=True)] = r["in"]
            elif "il" in r:
                self.lvl_cache[json.dumps({k: v for k, v in r.items() if k != "il"}, sort_keys=True)] = r["il"]
            elif "ie" in r:
                self.expr_cache[json.dumps({k: v for k, v in r.items() if k != "ie"}, sort_keys=True)] = r["ie"]

    def name_str(self, pre: int, s: str) -> int:
        body = {"str": {"pre": pre, "str": s}}
        k = json.dumps(body, sort_keys=True)
        if k in self.name_cache:
            return self.name_cache[k]
        nid = self.next_n; self.next_n += 1
        self.recs.append({"in": nid, **body})
        self.name_cache[k] = nid
        return nid

    def lvl(self, body: dict) -> int:
        k = json.dumps(body, sort_keys=True)
        if k in self.lvl_cache:
            return self.lvl_cache[k]
        lid = self.next_l; self.next_l += 1
        self.recs.append({"il": lid, **body})
        self.lvl_cache[k] = lid
        return lid

    def expr(self, body: dict, dedup: bool = True) -> int:
        k = json.dumps(body, sort_keys=True)
        if dedup and k in self.expr_cache:
            return self.expr_cache[k]
        eid = self.next_e; self.next_e += 1
        self.recs.append({"ie": eid, **body})
        if dedup:
            self.expr_cache[k] = eid
        return eid

    def to_ndjson(self) -> str:
        return "\n".join(json.dumps(r, separators=(",", ":")) for r in self.recs) + "\n"


def run_checkers(tc: Path, ndjson_text: str) -> dict:
    with tempfile.TemporaryDirectory(prefix="adv_run_") as td:
        work = Path(td)
        nd = work / "test.ndjson"
        nd.write_text(ndjson_text, encoding="utf-8")
        pc = subprocess.run([str(tc / "bin" / "con-ron"), "--verified", "--jobs=1", str(nd)],
                            capture_output=True, text=True, timeout=20)
        cfg = {
            "export_file_path": str(nd),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }
        cfg_p = work / "nanoda.json"
        cfg_p.write_text(json.dumps(cfg), encoding="utf-8")
        pn = subprocess.run([str(tc / "bin" / "nanoda_bin"), str(cfg_p)],
                            capture_output=True, text=True, timeout=20)
        return {
            "con_ron": {"rc": pc.returncode, "out": pc.stdout.strip()[:260], "err": pc.stderr.strip()[:260]},
            "nanoda": {"rc": pn.returncode, "out": pn.stdout.strip()[:260], "err": pn.stderr.strip()[:260]},
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", required=True, help="Path to Lean v4.35.0 toolchain root")
    ap.add_argument("--json-out", help="Optional JSON output path")
    args = ap.parse_args()
    tc = Path(args.toolchain)

    base_recs, n2i = build_base_records(tc)
    b0 = StreamBuilder(base_recs)
    l1 = b0.lvl({"succ": 0})
    e_prop = b0.expr({"sort": 0})
    e_type0 = b0.expr({"sort": l1})
    e_mybool = b0.expr({"const": {"name": n2i["MyBool"], "us": []}})
    e_mybool_tt = b0.expr({"const": {"name": n2i["MyBool.tt"], "us": []}})
    e_mybool_ff = b0.expr({"const": {"name": n2i["MyBool.ff"], "us": []}})
    e_myunit = b0.expr({"const": {"name": n2i["MyUnit"], "us": []}})
    e_myunit_u = b0.expr({"const": {"name": n2i["MyUnit.u"], "us": []}})
    e_mybox = b0.expr({"const": {"name": n2i["MyBox"], "us": []}})

    cases = [("00_baseline_valid", StreamBuilder(base_recs).to_ndjson())]

    # 01. Non-strictly-positive inductive
    b = StreamBuilder(base_recs)
    n_bad = b.name_str(0, "BadPos"); n_mk = b.name_str(n_bad, "mk"); n_rec = b.name_str(n_bad, "rec")
    n_x = b.name_str(0, "x_np"); n_f = b.name_str(0, "f_np"); n_u = b.name_str(0, "u_np")
    n_motive = b.name_str(0, "motive_np"); n_hmk = b.name_str(0, "mk_minor"); n_t = b.name_str(0, "t_np")
    l_u = b.lvl({"param": n_u}); e_sort_u = b.expr({"sort": l_u})
    e_bad = b.expr({"const": {"name": n_bad, "us": []}}); e_mk = b.expr({"const": {"name": n_mk, "us": []}})
    e_bad_to_bool = b.expr({"forallE": {"name": n_x, "type": e_bad, "body": e_mybool, "binderInfo": "default"}})
    e_mk_ty = b.expr({"forallE": {"name": n_f, "type": e_bad_to_bool, "body": e_bad, "binderInfo": "default"}})
    bv0 = b.expr({"bvar": 0}); bv1 = b.expr({"bvar": 1}); bv2 = b.expr({"bvar": 2})
    e_motive_ty = b.expr({"forallE": {"name": n_t, "type": e_bad, "body": e_sort_u, "binderInfo": "default"}})
    e_minor_ty = b.expr({"forallE": {"name": n_f, "type": e_bad_to_bool, "body": b.expr({"app": {"fn": bv1, "arg": b.expr({"app": {"fn": e_mk, "arg": bv0}})}}), "binderInfo": "default"}})
    e_rec_ty = b.expr({"forallE": {"name": n_motive, "type": e_motive_ty, "body": b.expr({"forallE": {"name": n_hmk, "type": e_minor_ty, "body": b.expr({"forallE": {"name": n_t, "type": e_bad, "body": b.expr({"app": {"fn": bv2, "arg": bv0}}), "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "implicit"}})
    e_rhs = b.expr({"lam": {"name": n_motive, "type": e_motive_ty, "body": b.expr({"lam": {"name": n_hmk, "type": e_minor_ty, "body": b.expr({"lam": {"name": n_f, "type": e_bad_to_bool, "body": b.expr({"app": {"fn": bv1, "arg": bv0}}), "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "implicit"}})
    b.recs.append({"inductive": {"types": [{"name": n_bad, "levelParams": [], "type": e_type0, "numParams": 0, "numIndices": 0, "all": [n_bad], "ctors": [n_mk], "numNested": 0, "isRec": True, "isUnsafe": False, "isReflexive": False}], "ctors": [{"name": n_mk, "levelParams": [], "type": e_mk_ty, "induct": n_bad, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}], "recs": [{"name": n_rec, "levelParams": [n_u], "type": e_rec_ty, "all": [n_bad], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": n_mk, "nfields": 1, "rhs": e_rhs}], "k": False, "isUnsafe": False}]}})
    cases.append(("01_non_strictly_positive_inductive", b.to_ndjson()))

    # 02. Large elimination from 2-ctor Prop
    b = StreamBuilder(base_recs)
    n_bp = b.name_str(0, "BadProp2"); n_pa = b.name_str(n_bp, "pa"); n_pb = b.name_str(n_bp, "pb"); n_pr = b.name_str(n_bp, "rec")
    n_u2 = b.name_str(0, "u_le"); n_m = b.name_str(0, "m_le"); n_a = b.name_str(0, "a_le"); n_b = b.name_str(0, "b_le"); n_t = b.name_str(0, "t_le")
    l_u2 = b.lvl({"param": n_u2}); e_sort_u2 = b.expr({"sort": l_u2})
    e_bp = b.expr({"const": {"name": n_bp, "us": []}}); e_pa = b.expr({"const": {"name": n_pa, "us": []}}); e_pb = b.expr({"const": {"name": n_pb, "us": []}})
    bv0 = b.expr({"bvar": 0}); bv1 = b.expr({"bvar": 1}); bv2 = b.expr({"bvar": 2}); bv3 = b.expr({"bvar": 3})
    m_ty = b.expr({"forallE": {"name": n_t, "type": e_bp, "body": e_sort_u2, "binderInfo": "default"}})
    mpa = b.expr({"app": {"fn": bv0, "arg": e_pa}}); mpb = b.expr({"app": {"fn": bv1, "arg": e_pb}})
    rec_ty = b.expr({"forallE": {"name": n_m, "type": m_ty, "body": b.expr({"forallE": {"name": n_a, "type": mpa, "body": b.expr({"forallE": {"name": n_b, "type": mpb, "body": b.expr({"forallE": {"name": n_t, "type": e_bp, "body": b.expr({"app": {"fn": bv3, "arg": bv0}}), "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "implicit"}})
    r1 = b.expr({"lam": {"name": n_m, "type": m_ty, "body": b.expr({"lam": {"name": n_a, "type": mpa, "body": b.expr({"lam": {"name": n_b, "type": mpb, "body": bv1, "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "implicit"}})
    r2 = b.expr({"lam": {"name": n_m, "type": m_ty, "body": b.expr({"lam": {"name": n_a, "type": mpa, "body": b.expr({"lam": {"name": n_b, "type": mpb, "body": bv0, "binderInfo": "default"}}), "binderInfo": "default"}}), "binderInfo": "implicit"}})
    b.recs.append({"inductive": {"types": [{"name": n_bp, "levelParams": [], "type": e_prop, "numParams": 0, "numIndices": 0, "all": [n_bp], "ctors": [n_pa, n_pb], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}], "ctors": [{"name": n_pa, "levelParams": [], "type": e_bp, "induct": n_bp, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False}, {"name": n_pb, "levelParams": [], "type": e_bp, "induct": n_bp, "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False}], "recs": [{"name": n_pr, "levelParams": [n_u2], "type": rec_ty, "all": [n_bp], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2, "rules": [{"ctor": n_pa, "nfields": 0, "rhs": r1}, {"ctor": n_pb, "nfields": 0, "rhs": r2}], "k": False, "isUnsafe": False}]}})
    cases.append(("02_large_elim_2ctor_prop", b.to_ndjson()))

    # 03. Universe Type : Type
    b = StreamBuilder(base_recs); n = b.name_str(0, "bad_univ")
    b.recs.append({"def": {"name": n, "levelParams": [], "type": e_type0, "value": e_type0, "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("03_universe_type_in_type", b.to_ndjson()))

    # 04a/04b. Forged Quot.sound and propext
    for label, parts in [("04a_forged_quot_sound_axiom", ["Quot", "sound"]), ("04b_forged_propext_axiom", ["propext"])]:
        b = StreamBuilder(base_recs); nid = 0
        for part in parts:
            nid = b.name_str(nid, part)
        n_p = b.name_str(0, "P_ax"); bv0 = b.expr({"bvar": 0})
        b.recs.append({"axiom": {"name": nid, "levelParams": [], "type": b.expr({"forallE": {"name": n_p, "type": e_prop, "body": bv0, "binderInfo": "default"}}), "isUnsafe": False}})
        cases.append((label, b.to_ndjson()))

    # 05. Cyclic def
    b = StreamBuilder(base_recs); n = b.name_str(0, "self_loop")
    b.recs.append({"def": {"name": n, "levelParams": [], "type": e_myunit, "value": b.expr({"const": {"name": n, "us": []}}), "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("05_cyclic_self_def", b.to_ndjson()))

    # 06. Duplicate const
    b = StreamBuilder(base_recs)
    b.recs.append({"def": {"name": n2i["idb"], "levelParams": [], "type": e_myunit, "value": e_myunit_u, "hints": "opaque", "safety": "safe", "all": [n2i["idb"]]}})
    cases.append(("06_duplicate_const_name", b.to_ndjson()))

    # 07a/07b. Duplicate Expr ID vs structurally identical Expr under fresh ID
    b = StreamBuilder(base_recs); b.recs.append({"ie": e_myunit_u, "const": {"name": n2i["MyBool.ff"], "us": []}})
    cases.append(("07a_duplicate_expr_id", b.to_ndjson()))
    b = StreamBuilder(base_recs); b.expr({"const": {"name": n2i["MyBool.tt"], "us": []}}, dedup=False)
    cases.append(("07b_structurally_identical_expr_new_id", b.to_ndjson()))

    # 08a/08b. Guillemet name-splitting collision
    b = StreamBuilder(base_recs)
    nf = b.name_str(0, "Spec.claim"); ns = b.name_str(0, "Spec"); nh = b.name_str(ns, "claim")
    b.recs.append({"def": {"name": nf, "levelParams": [], "type": e_mybool, "value": e_mybool_tt, "hints": "opaque", "safety": "safe", "all": [nf]}})
    b.recs.append({"def": {"name": nh, "levelParams": [], "type": e_mybool, "value": e_mybool_ff, "hints": "opaque", "safety": "safe", "all": [nh]}})
    cases.append(("08a_guillemet_name_split_defs", b.to_ndjson()))

    b = StreamBuilder(base_recs)
    n_flat_qs = b.name_str(0, "Quot.sound"); n_p = b.name_str(0, "P_flat"); bv0 = b.expr({"bvar": 0})
    b.recs.append({"axiom": {"name": n_flat_qs, "levelParams": [], "type": b.expr({"forallE": {"name": n_p, "type": e_prop, "body": bv0, "binderInfo": "default"}}), "isUnsafe": False}})
    cases.append(("08b_guillemet_flat_quot_sound_axiom", b.to_ndjson()))

    # 09. Universe arity mismatch
    b = StreamBuilder(base_recs); n = b.name_str(0, "univ_mismatch")
    ep = b.expr({"const": {"name": n2i["myPolyId"], "us": [0, 0]}})
    b.recs.append({"def": {"name": n, "levelParams": [], "type": e_mybool, "value": b.expr({"app": {"fn": b.expr({"app": {"fn": ep, "arg": e_mybool}}), "arg": e_mybool_tt}}), "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("09_univ_param_arity_mismatch", b.to_ndjson()))

    # 10a/10b/10c. Opaque mismatch + unsafe def/opaque
    b = StreamBuilder(base_recs); n = b.name_str(0, "bad_opaque")
    b.recs.append({"opaque": {"name": n, "levelParams": [], "type": e_myunit, "value": e_mybool_tt, "isUnsafe": False, "all": [n]}})
    cases.append(("10a_opaque_body_type_mismatch", b.to_ndjson()))
    b = StreamBuilder(base_recs); n = b.name_str(0, "unsafe_def")
    b.recs.append({"def": {"name": n, "levelParams": [], "type": e_myunit, "value": e_myunit_u, "hints": "opaque", "safety": "unsafe", "all": [n]}})
    cases.append(("10b_def_safety_unsafe", b.to_ndjson()))
    b = StreamBuilder(base_recs); n = b.name_str(0, "unsafe_opaque")
    b.recs.append({"opaque": {"name": n, "levelParams": [], "type": e_myunit, "value": e_myunit_u, "isUnsafe": True, "all": [n]}})
    cases.append(("10c_opaque_isUnsafe_true", b.to_ndjson()))

    # 11a/11b. mdata & OOB proj
    b = StreamBuilder(base_recs); n = b.name_str(0, "mdata_bad")
    b.recs.append({"def": {"name": n, "levelParams": [], "type": e_myunit, "value": b.expr({"mdata": {"data": [], "expr": e_mybool_tt}}), "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("11a_mdata_wrapper", b.to_ndjson()))
    b = StreamBuilder(base_recs); n = b.name_str(0, "proj_oob"); nb = b.name_str(0, "b_po"); bv0 = b.expr({"bvar": 0})
    b.recs.append({"def": {"name": n, "levelParams": [], "type": b.expr({"forallE": {"name": nb, "type": e_mybox, "body": e_mybool, "binderInfo": "default"}}), "value": b.expr({"lam": {"name": nb, "type": e_mybox, "body": b.expr({"proj": {"typeName": n2i["MyBox"], "idx": 5, "struct": bv0}}), "binderInfo": "default"}}), "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("11b_proj_oob_field_index", b.to_ndjson()))

    # 12a/12b. Huge Nat literal & ie u64 overflow
    b = StreamBuilder(base_recs); n = b.name_str(0, "huge_nat_100d"); nn = b.name_str(0, "Nat")
    b.recs.append({"def": {"name": n, "levelParams": [], "type": b.expr({"const": {"name": nn, "us": []}}), "value": b.expr({"natVal": "9" * 100}), "hints": "opaque", "safety": "safe", "all": [n]}})
    cases.append(("12a_huge_nat_100d_no_nat_decl", b.to_ndjson()))
    cases.append(("12b_expr_id_u64_overflow", StreamBuilder(base_recs).to_ndjson() + '{"ie":99999999999999999999999999,"bvar":0}\n'))

    # 13a/13b. Forged recursor rule (unused vs exploited)
    for exploit in (False, True):
        b = StreamBuilder(base_recs)
        for rec in b.recs:
            if "inductive" in rec and any(t["name"] == n2i["MyBool"] for t in rec["inductive"]["types"]):
                rules = rec["inductive"]["recs"][0]["rules"]
                rules[0]["rhs"] = rules[1]["rhs"]
                break
        if exploit:
            nt = b.name_str(0, "forged_rule_thm"); nx = b.name_str(0, "x_fr")
            er = b.expr({"const": {"name": n2i["MyBool.rec"], "us": [l1]}})
            em = b.expr({"lam": {"name": nx, "type": e_mybool, "body": e_mybool, "binderInfo": "default"}})
            ea = b.expr({"app": {"fn": b.expr({"app": {"fn": b.expr({"app": {"fn": b.expr({"app": {"fn": er, "arg": em}}), "arg": e_mybool_ff}}), "arg": e_mybool_tt}}), "arg": e_mybool_ff}})
            eeq = b.expr({"const": {"name": n2i["MyEq"], "us": []}}); erefl = b.expr({"const": {"name": n2i["MyEq.refl"], "us": []}})
            b.recs.append({"thm": {"name": nt, "levelParams": [], "type": b.expr({"app": {"fn": b.expr({"app": {"fn": eeq, "arg": ea}}), "arg": e_mybool_tt}}), "value": b.expr({"app": {"fn": erefl, "arg": e_mybool_tt}}), "all": [nt]}})
            cases.append(("13b_forged_recursor_rule_exploit", b.to_ndjson()))
        else:
            cases.append(("13a_forged_recursor_rule_unused", b.to_ndjson()))

    # 14. Non-contiguous name ID gap
    b = StreamBuilder(base_recs); b.recs.append({"in": b.next_n + 5, "str": {"pre": 0, "str": "gapped_name"}})
    cases.append(("14_noncontiguous_name_id_gap", b.to_ndjson()))

    results = []
    for name, payload in cases:
        res = run_checkers(tc, payload)
        results.append({"case": name, **res})
        print(f"  {name:38s} | con-ron={res['con_ron']['rc']:3d} | nanoda={res['nanoda']['rc']:3d}")
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(results, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
