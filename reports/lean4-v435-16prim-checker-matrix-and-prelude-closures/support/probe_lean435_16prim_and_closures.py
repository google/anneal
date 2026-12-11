#!/usr/bin/env python3
"""Revalidate Lean v4.35.0 16-primitive forged-NDJSON matrix across 6 checker invocations, Init.Omega pin check, and prelude Init closures."""
import argparse
import json
import os
import subprocess
import tempfile


def generate_base_prefix(lean_bin, leanexport_bin, lean_lib):
    """Export minimal False/True/Bool/Nat/Eq prefix directly from Lean v4.35.0."""
    with tempfile.TemporaryDirectory(prefix="l4base_") as td:
        src = os.path.join(td, "D.lean")
        olean = os.path.join(td, "D.olean")
        with open(src, "w") as f:
            f.write("import Init.Prelude\n")
        env = {"PATH": os.path.dirname(lean_bin) + ":" + os.environ["PATH"], "LEAN_PATH": f"{td}:{lean_lib}"}
        subprocess.run([lean_bin, "-o", olean, src], cwd=td, env=env, check=True)
        p = subprocess.run([leanexport_bin, "D", "--", "False.rec", "True.rec", "Bool.rec", "Nat.rec", "Eq.rec"], cwd=td, env=env, capture_output=True, text=True, check=True)
        return [l for l in p.stdout.splitlines() if l.strip()]


class NdBuilder:
    def __init__(self, base_lines):
        self.lines = list(base_lines)
        self.expr_cache = {}
        self.name_cache = {}
        max_in = 0
        max_ie = -1
        by_name = {}
        for l in self.lines[1:]:
            obj = json.loads(l)
            if "in" in obj:
                max_in = max(max_in, obj["in"])
                k = json.dumps({kk: vv for kk, vv in obj.items() if kk != "in"}, sort_keys=True)
                self.name_cache[k] = obj["in"]
                if "str" in obj:
                    by_name[(obj["str"]["pre"], obj["str"]["str"])] = obj["in"]
            elif "ie" in obj:
                max_ie = max(max_ie, obj["ie"])
                k = json.dumps({kk: vv for kk, vv in obj.items() if kk != "ie"}, sort_keys=True)
                self.expr_cache[k] = obj["ie"]
        self.next_in = max_in + 1
        self.next_ie = max_ie + 1

        self.FALSE_N = by_name[(0, "False")]
        self.TRUE_N = by_name[(0, "True")]
        self.TRUE_INTRO_N = by_name[(self.TRUE_N, "intro")]
        self.BOOL_N = by_name[(0, "Bool")]
        self.BOOL_FALSE_N = by_name[(self.BOOL_N, "false")]
        self.BOOL_TRUE_N = by_name[(self.BOOL_N, "true")]
        self.BOOL_REC_N = by_name[(self.BOOL_N, "rec")]
        self.NAT_N = by_name[(0, "Nat")]
        self.NAT_ZERO_N = by_name[(self.NAT_N, "zero")]
        self.NAT_SUCC_N = by_name[(self.NAT_N, "succ")]
        self.NAT_REC_N = by_name[(self.NAT_N, "rec")]
        self.EQ_N = by_name[(0, "Eq")]
        self.EQ_REFL_N = by_name[(self.EQ_N, "refl")]
        self.EQ_REC_N = by_name[(self.EQ_N, "rec")]

        self.LVL_0 = 0
        self.LVL_1 = 2  # il 2 = succ 0 (Sort 2 = Type 0)
        self.SORT_0 = self._emit_expr({"sort": self.LVL_0})
        self.FALSE_E = self.const(self.FALSE_N, [])
        self.TRUE_INTRO_E = self.const(self.TRUE_INTRO_N, [])
        self.BOOL_E = self.const(self.BOOL_N, [])
        self.BOOL_FALSE_E = self.const(self.BOOL_FALSE_N, [])
        self.BOOL_TRUE_E = self.const(self.BOOL_TRUE_N, [])
        self.NAT_E = self.const(self.NAT_N, [])
        self.NAT_ZERO_E = self.const(self.NAT_ZERO_N, [])
        self.NAT_SUCC_E = self.const(self.NAT_SUCC_N, [])

    def name_str(self, pre, s):
        body = {"str": {"pre": pre, "str": s}}
        k = json.dumps(body, sort_keys=True)
        if k in self.name_cache:
            return self.name_cache[k]
        nid = self.next_in
        self.next_in += 1
        self.name_cache[k] = nid
        self.lines.append(json.dumps({"in": nid, **body}, separators=(",", ":")))
        return nid

    def _emit_expr(self, body):
        k = json.dumps(body, sort_keys=True)
        if k in self.expr_cache:
            return self.expr_cache[k]
        eid = self.next_ie
        self.next_ie += 1
        self.expr_cache[k] = eid
        self.lines.append(json.dumps({"ie": eid, **body}, separators=(",", ":")))
        return eid

    def bvar(self, idx):
        return self._emit_expr({"bvar": idx})

    def const(self, nid, us):
        return self._emit_expr({"const": {"name": nid, "us": us}})

    def app(self, fn, arg):
        return self._emit_expr({"app": {"arg": arg, "fn": fn}})

    def forall(self, name, ty, body, bi="default"):
        return self._emit_expr({"forallE": {"binderInfo": bi, "body": body, "name": name, "type": ty}})

    def lam(self, name, ty, body, bi="default"):
        return self._emit_expr({"lam": {"binderInfo": bi, "body": body, "name": name, "type": ty}})

    def nat_lit(self, n):
        return self._emit_expr({"natVal": str(n)})

    def nat_ctor(self, n):
        e = self.NAT_ZERO_E
        for _ in range(n):
            e = self.app(self.NAT_SUCC_E, e)
        return e

    def add_def(self, nid, ty, val):
        self.lines.append(json.dumps({"def": {"all": [nid], "hints": {"regular": 1}, "levelParams": [], "name": nid, "safety": "safe", "type": ty, "value": val}}, separators=(",", ":")))

    def add_thm(self, nid, ty, val):
        self.lines.append(json.dumps({"thm": {"all": [nid], "levelParams": [], "name": nid, "type": ty, "value": val}}, separators=(",", ":")))

    def eq_expr(self, ty_e, lhs, rhs):
        return self.app(self.app(self.app(self.const(self.EQ_N, [self.LVL_1]), ty_e), lhs), rhs)

    def eq_refl_expr(self, ty_e, a):
        return self.app(self.app(self.const(self.EQ_REFL_N, [self.LVL_1]), ty_e), a)

    def eq_rec_expr(self, ty_e, a, motive, minor, b, h):
        e = self.const(self.EQ_REC_N, [self.LVL_0, self.LVL_1])
        for arg in (ty_e, a, motive, minor, b, h):
            e = self.app(e, arg)
        return e


def build_ndjson(base_lines, mode, prim, lhs_n, rhs_n, expect, use_nat_lit=True):
    b = NdBuilder(base_lines)
    b0 = b.bvar(0)
    b1 = b.bvar(1)
    n_x = b.name_str(0, "x")
    n_y = b.name_str(0, "y")
    n_h = b.name_str(0, "h")

    if mode == "clean":
        one = b.nat_ctor(1)
        th_n = b.name_str(0, "clean_thm")
        b.add_thm(th_n, b.eq_expr(b.NAT_E, one, one), b.eq_refl_expr(b.NAT_E, one))
        return "\n".join(b.lines) + "\n"

    def num_e(k):
        return b.nat_lit(k) if use_nat_lit else b.nat_ctor(k)

    if mode == "bool2":
        ret_e, forged_val_e, expect_e = b.BOOL_E, b.BOOL_FALSE_E, (b.BOOL_TRUE_E if expect else b.BOOL_FALSE_E)
        n_p = b.name_str(0, "PB")
        p_val = b.app(b.app(b.app(b.const(b.BOOL_REC_N, [b.LVL_1]), b.lam(n_x, b.BOOL_E, b.SORT_0)), b.FALSE_E), b.const(b.TRUE_N, []))
        b.add_def(n_p, b.forall(n_x, b.BOOL_E, b.SORT_0), p_val)
        p_c = b.const(n_p, [])
    else:
        ret_e, forged_val_e, expect_e = b.NAT_E, b.NAT_ZERO_E, num_e(expect)
        n_p = b.name_str(0, "PN")
        true_lam = b.lam(n_x, b.NAT_E, b.lam(n_y, b.SORT_0, b.const(b.TRUE_N, [])))
        p_val = b.app(b.app(b.app(b.const(b.NAT_REC_N, [b.LVL_1]), b.lam(n_x, b.NAT_E, b.SORT_0)), b.FALSE_E), true_lam)
        b.add_def(n_p, b.forall(n_x, b.NAT_E, b.SORT_0), p_val)
        p_c = b.const(n_p, [])

    prim_nid = b.name_str(b.NAT_N, prim.split(".")[1])
    if mode == "unary1":
        b.add_def(prim_nid, b.forall(n_x, b.NAT_E, ret_e), b.lam(n_x, b.NAT_E, forged_val_e))
        prim_c = b.const(prim_nid, [])
        lhs_e = num_e(lhs_n)
        app_lit = b.app(prim_c, lhs_e)
        app_sym = b.app(prim_c, b0)
    else:
        b.add_def(prim_nid, b.forall(n_x, b.NAT_E, b.forall(n_y, b.NAT_E, ret_e)), b.lam(n_x, b.NAT_E, b.lam(n_y, b.NAT_E, forged_val_e)))
        prim_c = b.const(prim_nid, [])
        lhs_e = num_e(lhs_n)
        rhs_e = num_e(rhs_n)
        app_lit = b.app(b.app(prim_c, lhs_e), rhs_e)
        app_sym = b.app(b.app(prim_c, b0), rhs_e)

    h_gmp_n = b.name_str(0, "h_gmp")
    b.add_thm(h_gmp_n, b.eq_expr(ret_e, app_lit, expect_e), b.eq_refl_expr(ret_e, expect_e))

    h_delta_n = b.name_str(0, "h_delta")
    b.add_thm(h_delta_n, b.forall(n_x, b.NAT_E, b.eq_expr(ret_e, app_sym, forged_val_e)), b.lam(n_x, b.NAT_E, b.eq_refl_expr(ret_e, forged_val_e)))

    eq_ez_n = b.name_str(0, "eq_exp_zero")
    motive_ez = b.lam(n_x, ret_e, b.lam(n_h, b.eq_expr(ret_e, app_lit, b0), b.eq_expr(ret_e, b1, forged_val_e)))
    b.add_thm(eq_ez_n, b.eq_expr(ret_e, expect_e, forged_val_e), b.eq_rec_expr(ret_e, app_lit, motive_ez, b.app(b.const(h_delta_n, []), lhs_e), expect_e, b.const(h_gmp_n, [])))

    bad_n = b.name_str(0, "bad")
    motive_bad = b.lam(n_x, ret_e, b.lam(n_h, b.eq_expr(ret_e, expect_e, b0), b.app(p_c, b1)))
    b.add_thm(bad_n, b.FALSE_E, b.eq_rec_expr(ret_e, expect_e, motive_bad, b.TRUE_INTRO_E, forged_val_e, b.const(eq_ez_n, [])))

    return "\n".join(b.lines) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tc435", default=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0"))
    args = ap.parse_args()
    lp = args.tc435
    lb = os.path.join(lp, "bin", "lean")
    le = os.path.join(lp, "bin", "leanexport")
    ll = os.path.join(lp, "lib", "lean")
    cr = os.path.join(lp, "bin", "con-ron")
    nn = os.path.join(lp, "bin", "nanoda_bin")
    l4 = os.path.join(lp, "bin", "lean4lean")
    lcp = os.path.join(lp, "bin", "leanchecker-paranoid")

    base_lines = generate_base_prefix(lb, le, ll)
    cases = [
        ("CLEAN_SANITY", "clean", "clean", 1, 1, 1, True),
        ("Nat.add_lit", "nat2", "Nat.add", 2, 2, 4, True),
        ("Nat.add_ctor", "nat2", "Nat.add", 2, 2, 4, False),
        ("Nat.sub_lit", "nat2", "Nat.sub", 5, 2, 3, True),
        ("Nat.mul_lit", "nat2", "Nat.mul", 2, 3, 6, True),
        ("Nat.div_lit", "nat2", "Nat.div", 7, 2, 3, True),
        ("Nat.mod_lit", "nat2", "Nat.mod", 7, 3, 1, True),
        ("Nat.gcd_lit", "nat2", "Nat.gcd", 6, 4, 2, True),
        ("Nat.land_lit", "nat2", "Nat.land", 12, 10, 8, True),
        ("Nat.lor_lit", "nat2", "Nat.lor", 1, 2, 3, True),
        ("Nat.xor_lit", "nat2", "Nat.xor", 5, 3, 6, True),
        ("Nat.shiftLeft_lit", "nat2", "Nat.shiftLeft", 1, 2, 4, True),
        ("Nat.shiftRight_lit", "nat2", "Nat.shiftRight", 8, 1, 4, True),
        ("Nat.pow_lit", "nat2", "Nat.pow", 2, 3, 8, True),
        ("Nat.beq_lit", "bool2", "Nat.beq", 1, 1, True, True),
        ("Nat.ble_lit", "bool2", "Nat.ble", 1, 2, True, True),
        ("Nat.pred_lit", "unary1", "Nat.pred", 2, 0, 1, True),
        ("Nat.log2_lit", "unary1", "Nat.log2", 4, 0, 2, True),
    ]
    matrix = {}
    with tempfile.TemporaryDirectory(prefix="l4m16_") as td:
        env = {"PATH": os.path.join(lp, "bin") + ":" + os.environ["PATH"], "LEAN_PATH": f"{td}:{ll}"}
        for label, mode, prim, lhs, rhs, expect, use_lit in cases:
            nd_p = os.path.join(td, f"{label}.ndjson")
            with open(nd_p, "w") as f:
                f.write(build_ndjson(base_lines, mode, prim, lhs, rhs, expect, use_lit))
            row = {}
            for cname, cmd in [
                ("conron_verified", [cr, "--verified", nd_p]),
                ("conron_verified_nopins", [cr, "--verified", "--no-pins", nd_p]),
                ("conron_trusted", [cr, "--trusted", nd_p]),
                ("lean4lean", [l4, "--import", nd_p]),
                ("leanchecker_paranoid", [lcp, "--from-export", nd_p]),
            ]:
                p = subprocess.run(cmd, cwd=td, env=env, capture_output=True, text=True, timeout=60)
                row[cname] = p.returncode
            cfg_p = os.path.join(td, f"cfg_{label}.json")
            with open(cfg_p, "w") as f:
                json.dump({"export_file_path": nd_p, "nat_extension": True, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True}, f)
            pn = subprocess.run([nn, cfg_p], cwd=td, env=env, capture_output=True, text=True, timeout=60)
            row["nanoda_bin"] = pn.returncode
            matrix[label] = row

            if label == "CLEAN_SANITY":
                assert all(v == 0 for v in row.values()), row
            elif label in ("Nat.pred_lit", "Nat.log2_lit"):
                assert row["leanchecker_paranoid"] == 1 and row["lean4lean"] == 1 and row["nanoda_bin"] == 101, row
            else:
                assert row["conron_verified"] == 2 and row["conron_verified_nopins"] == 2 and row["conron_trusted"] == 2, row
                assert row["lean4lean"] == 1 and row["leanchecker_paranoid"] == 0 and row["nanoda_bin"] == 0, row

        # Authentic Init.Omega verification in con-ron (--verified vs --no-pins)
        om_s = os.path.join(td, "RealOmega.lean")
        om_o = os.path.join(td, "RealOmega.olean")
        om_nd = os.path.join(td, "RealOmega.ndjson")
        with open(om_s, "w") as f:
            f.write("prelude\nimport Init.Omega\ntheorem om (a b : Nat) (h : a < b) : a + 1 <= b := by omega\n")
        subprocess.run([lb, "-o", om_o, om_s], cwd=td, env=env, check=True)
        pe = subprocess.run([le, "RealOmega", "--", "om"], cwd=td, env=env, capture_output=True, text=True, check=True)
        with open(om_nd, "w") as f:
            f.write(pe.stdout)
        p_v = subprocess.run([cr, "--verified", om_nd], cwd=td, env=env, capture_output=True, text=True)
        p_np = subprocess.run([cr, "--verified", "--no-pins", om_nd], cwd=td, env=env, capture_output=True, text=True)
        assert p_v.returncode == 0 and p_np.returncode == 2, (p_v.returncode, p_np.returncode)

        # Exact prelude vs implicit-Init transitive Init closures
        insp = os.path.join(td, "Inspect.lean")
        with open(insp, "w") as f:
            f.write(f'import Lean\nopen Lean\ndef main (args : List String) : IO Unit := do\n  initSearchPath (System.FilePath.mk {json.dumps(lp)})\n  let env ← importModules #[{{ module := args.head!.toName }}] {{}}\n  for m in env.allImportedModuleNames do IO.println m.toString\n')
        closures = {}
        for slug, code in [
            ("ModPrelude_no_prelude", "import Init.Prelude\n"),
            ("PreludeOnly", "prelude\nimport Init.Prelude\n"),
            ("PreludeCore", "prelude\nimport Init.Core\n"),
            ("PreludeArray", "prelude\nimport Init.Data.Array.Basic\n"),
            ("PreludeOmega", "prelude\nimport Init.Omega\n"),
            ("PreludeBitVec", "prelude\nimport Init.Data.BitVec.Basic\n"),
        ]:
            tf = os.path.join(td, f"{slug}.lean")
            to = os.path.join(td, f"{slug}.olean")
            with open(tf, "w") as f:
                f.write(code)
            subprocess.run([lb, "-o", to, tf], cwd=td, env=env, check=True)
            pi = subprocess.run([lb, "--run", insp, slug], cwd=td, env=env, capture_output=True, text=True, check=True)
            inits = [l.strip() for l in pi.stdout.splitlines() if l.strip() == "Init" or l.strip().startswith("Init.")]
            pa = sum(os.path.getsize(os.path.join(ll, os.path.join(*m.split(".")) + ext)) for m in inits for ext in [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"] if os.path.exists(os.path.join(ll, os.path.join(*m.split(".")) + ext)))
            pc = sum(os.path.getsize(os.path.join(ll, os.path.join(*m.split(".")) + ext)) for m in inits for ext in [".olean", ".ir", ".ir.sig"] if os.path.exists(os.path.join(ll, os.path.join(*m.split(".")) + ext)))
            closures[slug] = {"init_mods": len(inits), "profile_a_mib": round(pa / 1048576, 2), "profile_c_mib": round(pc / 1048576, 2)}

    print(json.dumps({"matrix": matrix, "omega_conron": {"verified_rc": p_v.returncode, "nopins_rc": p_np.returncode}, "closures": closures}, indent=2))


if __name__ == "__main__":
    main()
