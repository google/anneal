#!/usr/bin/env python3
"""Revalidate:
1. Export visibility & checker verdicts for opaque, partial, @[implemented_by],
   @[csimp], and @[extern] across leanexport 3.1.0, con-ron, nanoda_bin, leanchecker.
2. Adversarial crafted NDJSON: non-positive inductive (Bad : (Bad -> MyFalse) -> Bad),
   Prop-field projection attempting MyFalse, and 2^30..2^60 shared-DAG bombs
   (opq, red, let, zeta, beta, delta, mismatch, linear_5000).
"""
import argparse
import json
import os
import subprocess
import tempfile
import threading
import time
from pathlib import Path


def measure(argv, env=None, timeout=15):
    t0 = time.monotonic()
    p = subprocess.Popen([str(a) for a in argv], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    vm_peak_kb = 0
    vm_hwm_kb = 0
    status_path = Path(f"/proc/{p.pid}/status")
    stop_ev = threading.Event()

    def poller():
        nonlocal vm_peak_kb, vm_hwm_kb
        while not stop_ev.is_set():
            try:
                for line in status_path.read_text().splitlines():
                    if line.startswith("VmPeak:"):
                        vm_peak_kb = max(vm_peak_kb, int(line.split()[1]))
                    elif line.startswith("VmHWM:"):
                        vm_hwm_kb = max(vm_hwm_kb, int(line.split()[1]))
            except OSError:
                pass
            stop_ev.wait(0.005)

    th = threading.Thread(target=poller, daemon=True)
    th.start()
    out_c, err_c = [], []
    t_o = threading.Thread(target=lambda: out_c.append(p.stdout.read()), daemon=True)
    t_e = threading.Thread(target=lambda: err_c.append(p.stderr.read()), daemon=True)
    t_o.start()
    t_e.start()
    deadline = t0 + timeout
    rc, ru, timed_out = None, None, False
    while True:
        pid, status, rusage = os.wait4(p.pid, os.WNOHANG)
        if pid == p.pid:
            rc = os.waitstatus_to_exitcode(status)
            ru = rusage
            break
        if time.monotonic() > deadline:
            p.kill()
            os.wait4(p.pid, 0)
            timed_out = True
            rc = -1
            break
        time.sleep(0.005)
    stop_ev.set()
    th.join(timeout=1)
    t_o.join(timeout=1)
    t_e.join(timeout=1)
    rss_kb = max(ru.ru_maxrss if ru else 0, vm_hwm_kb)
    return {
        "rc": rc,
        "timeout": timed_out,
        "wall_s": round(time.monotonic() - t0, 4),
        "rss_mib": round(rss_kb / 1024.0, 2),
        "vm_peak_mib": round(vm_peak_kb / 1024.0, 2) if vm_peak_kb else None,
        "stdout": "".join(out_c).strip()[:200],
        "stderr": "".join(err_c).strip()[:200],
    }


class NdjsonBuilder:
    def __init__(self, base_text):
        self.lines = [l for l in base_text.splitlines() if l.strip()]
        self.names = {0: ""}
        self.name_to_id = {"": 0}
        self.levels = {}
        self.exprs = {}
        self.max_in = self.max_il = self.max_ie = 0
        for l in self.lines:
            obj = json.loads(l)
            if "in" in obj:
                idx = obj["in"]
                self.max_in = max(self.max_in, idx)
                if "str" in obj:
                    pre = self.names[obj["str"]["pre"]]
                    full = f"{pre}.{obj['str']['str']}" if pre else obj["str"]["str"]
                    self.names[idx] = full
                    self.name_to_id[full] = idx
                elif "num" in obj:
                    pre = self.names[obj["num"]["pre"]]
                    full = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
                    self.names[idx] = full
                    self.name_to_id[full] = idx
            elif "il" in obj:
                idx = obj["il"]
                self.max_il = max(self.max_il, idx)
                self.levels[json.dumps({k: v for k, v in obj.items() if k != "il"}, sort_keys=True)] = idx
            elif "ie" in obj:
                idx = obj["ie"]
                self.max_ie = max(self.max_ie, idx)
                self.exprs[json.dumps({k: v for k, v in obj.items() if k != "ie"}, sort_keys=True)] = idx

    def name(self, full):
        if full in self.name_to_id:
            return self.name_to_id[full]
        cur, acc = 0, ""
        for p in full.split("."):
            acc = f"{acc}.{p}" if acc else p
            if acc in self.name_to_id:
                cur = self.name_to_id[acc]
            else:
                self.max_in += 1
                self.lines.append(json.dumps({"in": self.max_in, "str": {"pre": cur, "str": p}}))
                self.names[self.max_in] = acc
                self.name_to_id[acc] = self.max_in
                cur = self.max_in
        return cur

    def level(self, body):
        k = json.dumps(body, sort_keys=True)
        if k in self.levels:
            return self.levels[k]
        self.max_il += 1
        rec = {"il": self.max_il}
        rec.update(body)
        self.lines.append(json.dumps(rec))
        self.levels[k] = self.max_il
        return self.max_il

    def expr(self, body):
        k = json.dumps(body, sort_keys=True)
        if k in self.exprs:
            return self.exprs[k]
        self.max_ie += 1
        rec = {"ie": self.max_ie}
        rec.update(body)
        self.lines.append(json.dumps(rec))
        self.exprs[k] = self.max_ie
        return self.max_ie

    def sort(self, l): return self.expr({"sort": l})
    def const(self, nm, us=None): return self.expr({"const": {"name": self.name(nm), "us": us or []}})
    def bvar(self, i): return self.expr({"bvar": i})
    def app(self, fn, arg): return self.expr({"app": {"fn": fn, "arg": arg}})
    def lam(self, nm, ty, body): return self.expr({"lam": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": "default"}})
    def forallE(self, nm, ty, body): return self.expr({"forallE": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": "default"}})
    def letE(self, nm, ty, val, body): return self.expr({"letE": {"name": self.name(nm), "type": ty, "value": val, "body": body, "nondep": False}})
    def proj(self, tnm, idx, s): return self.expr({"proj": {"typeName": self.name(tnm), "idx": idx, "struct": s}})
    def write(self, path): path.write_text("\n".join(self.lines) + "\n")


ATTR_CASES = {
    "opaque_concrete": ("opaque myOpaque : Nat := 42\ntheorem t : myOpaque = myOpaque := rfl\n", ["myOpaque", "t"]),
    "opaque_nonempty": ("opaque myOpaqueInhab : Nat\ntheorem t : myOpaqueInhab = myOpaqueInhab := rfl\n", ["myOpaqueInhab", "t"]),
    "partial_fn": ("partial def myPartial (n : Nat) : Nat := myPartial (n + 1)\ntheorem t : myPartial 0 = myPartial 0 := rfl\n", ["myPartial", "t"]),
    "implemented_by": ("def implTarget (n : Nat) : Nat := n + 1\n@[implemented_by implTarget]\ndef origFn (n : Nat) : Nat := n\ntheorem t : origFn 5 = 5 := rfl\n", ["origFn", "t"]),
    "csimp_attr": ("def f1 (n : Nat) : Nat := n + 0\ndef f2 (n : Nat) : Nat := n\n@[csimp] theorem f1_eq_f2 : @f1 = @f2 := by funext n; exact Nat.add_zero n\ntheorem t : f1 5 = 5 := rfl\n", ["f1_eq_f2", "t"]),
    "extern_attr": ("@[extern \"my_c_func\"]\ndef extFn (n : Nat) : Nat := n + 1\ntheorem t : extFn 5 = 6 := rfl\n", ["extFn", "t"]),
    "extern_opaque": ("@[extern \"my_c_opaque\"]\nopaque extOpaque (n : Nat) : Nat\ntheorem t : extOpaque 5 = extOpaque 5 := rfl\n", ["extOpaque", "t"]),
}

BASE_LEAN = """
prelude
inductive MyFalse : Prop where
inductive MyBool : Type where | ff : MyBool | tt : MyBool
inductive MyEq {α : Sort u} (a : α) : α → Prop where | refl : MyEq a a
inductive PropBox : Prop where | mk : MyBool → PropBox
def pair (a b : MyBool) : MyBool := a
opaque opqPair (a b : MyBool) : MyBool := a
def ok_id (x : MyBool) : MyBool := x
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--con-ron-alt", default="", help="Optional second con-ron binary")
    ap.add_argument("--json-out", default="")
    args = ap.parse_args()

    lean_bin = Path(args.lean_bin)
    checkers = [("con_ron", lean_bin / "con-ron")]
    if args.con_ron_alt:
        checkers.append(("con_ron_alt", Path(args.con_ron_alt)))

    with tempfile.TemporaryDirectory(prefix="con_ron_attrs_adv_") as td:
        work = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{work}:{lean_bin.parent / 'lib' / 'lean'}"

        def check_all(ndjson_path, nat_ext=False, str_ext=False, timeout=15):
            cfg = work / f"{ndjson_path.stem}_nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(ndjson_path), "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": nat_ext, "string_extension": str_ext,
            }))
            out = {}
            for label, bin_p in checkers:
                out[label] = measure([bin_p, "--verified", "--jobs=1", ndjson_path], timeout=timeout)
            out["nanoda"] = measure([lean_bin / "nanoda_bin", cfg], timeout=timeout)
            out["leanchecker"] = measure([lean_bin / "leanchecker", "--from-export", ndjson_path], timeout=timeout)
            return out

        out_all = {"attrs": {}, "adversarial": {}}
        for name, (src, targets) in ATTR_CASES.items():
            mod = f"Attr_{name}"
            lf, of, nd = work / f"{mod}.lean", work / f"{mod}.olean", work / f"{mod}.ndjson"
            lf.write_text(src)
            assert subprocess.run([lean_bin / "lean", "-R", work, "-o", of, lf], env=env).returncode == 0
            pe = subprocess.run([lean_bin / "leanexport", mod, "--"] + targets, capture_output=True, text=True, env=env)
            assert pe.returncode == 0
            nd.write_text(pe.stdout)
            leaked = [t for t in ("implemented_by", "implTarget", "csimp", "extern", "my_c_func", "my_c_opaque") if t in pe.stdout]
            v = check_all(nd, nat_ext=True, str_ext=True, timeout=30)
            out_all["attrs"][name] = {"bytes": len(pe.stdout), "leaked_tokens": leaked, "verdicts": v}
            print(f"[attr] {name:16s} leaked={leaked} rcs={{k: r['rc'] for k, r in v.items()}}".replace("{k: r['rc'] for k, r in v.items()}", str({k: r["rc"] for k, r in v.items()})))

        # Compile AdvBase
        bf, bo = work / "AdvBase.lean", work / "AdvBase.olean"
        bf.write_text(BASE_LEAN)
        assert subprocess.run([lean_bin / "lean", "-R", work, "-o", bo, bf], env=env).returncode == 0
        base_text = subprocess.run([lean_bin / "leanexport", "AdvBase"], capture_output=True, text=True, env=env, check=True).stdout

        # 1. Non-positive inductive Bad : (Bad -> MyFalse) -> Bad
        b = NdjsonBuilder(base_text)
        l1 = b.level({"succ": 0}); lu = b.level({"param": b.name("u")}); u_nm = b.name("u")
        bad_nm, bad_mk_nm, bad_rec_nm = b.name("Bad"), b.name("Bad.mk"), b.name("Bad.rec")
        bad_c, false_c = b.const("Bad"), b.const("MyFalse")
        bad_to_false = b.forallE("_", bad_c, false_c)
        mk_ty = b.forallE("f", bad_to_false, bad_c)
        motive_ty = b.forallE("t", bad_c, b.sort(lu))
        mk_case_ty = b.forallE("f", bad_to_false, b.app(b.bvar(1), b.app(b.const("Bad.mk"), b.bvar(0))))
        target_ty = b.forallE("t", bad_c, b.app(b.bvar(2), b.bvar(0)))
        rec_ty = b.forallE("motive", motive_ty, b.forallE("mk", mk_case_ty, target_ty))
        rule_rhs = b.lam("motive", motive_ty, b.lam("mk", mk_case_ty, b.lam("f", bad_to_false, b.app(b.bvar(1), b.bvar(0)))))
        b.lines.append(json.dumps({"inductive": {
            "types": [{"name": bad_nm, "levelParams": [], "type": b.sort(l1), "numParams": 0, "numIndices": 0, "all": [bad_nm], "ctors": [bad_mk_nm], "numNested": 0, "isRec": True, "isUnsafe": False, "isReflexive": True}],
            "ctors": [{"name": bad_mk_nm, "levelParams": [], "type": mk_ty, "induct": bad_nm, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}],
            "recs": [{"name": bad_rec_nm, "levelParams": [u_nm], "type": rec_ty, "all": [bad_nm], "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1, "rules": [{"ctor": bad_mk_nm, "nfields": 1, "rhs": rule_rhs}], "k": False, "isUnsafe": False}],
        }}))
        f_np = work / "nonpos.ndjson"; b.write(f_np)
        out_all["adversarial"]["nonpos_bad_to_false"] = check_all(f_np)

        # 2. Prop-field projection attempting False
        b2 = NdjsonBuilder(base_text)
        l1 = b2.level({"succ": 0}); mb = b2.const("MyBool"); tt = b2.const("MyBool.tt"); ff = b2.const("MyBool.ff")
        unm = b2.name("unpackProp")
        b2.lines.append(json.dumps({"def": {"name": unm, "levelParams": [], "type": b2.forallE("p", b2.const("PropBox"), mb), "value": b2.lam("p", b2.const("PropBox"), b2.proj("PropBox", 0, b2.bvar(0))), "hints": "abbrev", "safety": "safe", "all": [unm]}}))
        eq_c = b2.const("MyEq", [l1]); eq_refl = b2.const("MyEq.refl", [l1])
        tnm = b2.name("tt_eq_ff")
        b2.lines.append(json.dumps({"thm": {"name": tnm, "levelParams": [], "type": b2.app(b2.app(b2.app(eq_c, mb), tt), ff), "value": b2.app(b2.app(eq_refl, mb), b2.app(b2.const("unpackProp"), b2.app(b2.const("PropBox.mk"), tt))), "all": [tnm]}}))
        f_pp = work / "prop_proj.ndjson"; b2.write(f_pp)
        out_all["adversarial"]["prop_proj_false"] = check_all(f_pp)

        # 3. 2^60 shared-DAG bombs (opq, zeta, beta, delta) + 2^30 mismatch
        for label, depth in [("dag_opq_2p60", 60), ("dag_zeta_2p60", 60), ("dag_beta_2p60", 60), ("dag_delta_2p60", 60), ("dag_mismatch_2p30", 30)]:
            bx = NdjsonBuilder(base_text)
            l1 = bx.level({"succ": 0}); mb = bx.const("MyBool"); op = bx.const("opqPair")
            eq_c = bx.const("MyEq", [l1]); eq_refl = bx.const("MyEq.refl", [l1])
            cur = bx.const("MyBool.tt")
            chain = [cur]
            for _ in range(depth):
                cur = bx.app(bx.app(op, cur), cur)
                chain.append(cur)
            if label == "dag_opq_2p60":
                dnm = bx.name("dag_opq")
                bx.lines.append(json.dumps({"def": {"name": dnm, "levelParams": [], "type": mb, "value": cur, "hints": {"regular": 1}, "safety": "safe", "all": [dnm]}}))
            elif label == "dag_zeta_2p60":
                body = bx.bvar(0)
                for k in range(depth, 0, -1):
                    body = bx.letE(f"x{k}", mb, bx.app(bx.app(op, bx.bvar(0)), bx.bvar(0)), body)
                body = bx.letE("x0", mb, bx.const("MyBool.tt"), body)
                tn = bx.name("t_zeta")
                bx.lines.append(json.dumps({"thm": {"name": tn, "levelParams": [], "type": bx.app(bx.app(bx.app(eq_c, mb), body), cur), "value": bx.app(bx.app(eq_refl, mb), cur), "all": [tn]}}))
            elif label == "dag_beta_2p60":
                dbl = bx.lam("x", mb, bx.app(bx.app(op, bx.bvar(0)), bx.bvar(0)))
                lhs = bx.const("MyBool.tt")
                for _ in range(depth): lhs = bx.app(dbl, lhs)
                tn = bx.name("t_beta")
                bx.lines.append(json.dumps({"thm": {"name": tn, "levelParams": [], "type": bx.app(bx.app(bx.app(eq_c, mb), lhs), cur), "value": bx.app(bx.app(eq_refl, mb), cur), "all": [tn]}}))
            elif label == "dag_delta_2p60":
                prev = None
                for k in range(depth + 1):
                    nm_s = f"d_{k}"; nm = bx.name(nm_s)
                    val = bx.const("MyBool.tt") if k == 0 else bx.app(bx.app(op, bx.const(prev)), bx.const(prev))
                    bx.lines.append(json.dumps({"def": {"name": nm, "levelParams": [], "type": mb, "value": val, "hints": {"regular": 1}, "safety": "safe", "all": [nm]}}))
                    prev = nm_s
                tn = bx.name("t_delta")
                bx.lines.append(json.dumps({"thm": {"name": tn, "levelParams": [], "type": bx.app(bx.app(bx.app(eq_c, mb), bx.const(prev)), cur), "value": bx.app(bx.app(eq_refl, mb), cur), "all": [tn]}}))
            elif label == "dag_mismatch_2p30":
                rff = bx.const("MyBool.ff")
                for k in range(depth): rff = bx.app(bx.app(op, chain[k]), rff)
                tn = bx.name("t_mis")
                bx.lines.append(json.dumps({"thm": {"name": tn, "levelParams": [], "type": bx.app(bx.app(bx.app(eq_c, mb), chain[depth]), rff), "value": bx.app(bx.app(eq_refl, mb), chain[depth]), "all": [tn]}}))
            fx = work / f"{label}.ndjson"; bx.write(fx)
            out_all["adversarial"][label] = check_all(fx)
            print(f"[adv]  {label:18s} " + " ".join(f"{k}=rc:{v['rc']}/{v['wall_s']}s" for k, v in out_all["adversarial"][label].items()))

        if args.json_out:
            Path(args.json_out).write_text(json.dumps(out_all, indent=2))


if __name__ == "__main__":
    main()
