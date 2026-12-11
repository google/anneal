#!/usr/bin/env python3
"""Reproducible empirical probes for Lean 4 (v4.35.0) TCB & external checker gaps:
1. Nat.log2 / Nat.pred vs. Nat.add kernel reduction under direct Environment.addDeclCore shadowing.
2. Full Init vs. Init.Prelude NDJSON axiom enumeration and 1/4/8-thread checker scaling.
3. Forged Nat.bitwise with canonical BaseKernelPrims (incl. Nat.div & Nat.mod) + zero-axiom False check.
4. Deep MyNat application chains (2,000..120,000) under default 8 MiB vs. 64 MiB RLIMIT_STACK.
"""
from __future__ import annotations

import argparse
import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
import time


BKP_ROOTS = [
    "Eq", "Eq.refl", "Eq.rec", "Empty", "False", "False.rec", "True", "True.intro", "True.rec",
    "And", "And.intro", "And.rec", "Iff", "Iff.intro", "Iff.rec", "Nonempty", "Nonempty.intro", "Nonempty.rec",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "propext", "Classical.choice", "Quot.sound",
    "Bool", "Bool.false", "Bool.true", "Bool.rec", "eagerReduce",
    "Nat", "Nat.zero", "Nat.succ", "Nat.rec", "Nat.pred",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble",
    "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "List", "List.nil", "List.cons", "List.rec", "Char", "Char.mk", "Char.rec", "Char.ofNat",
    "String", "String.ofList",
]


def resolve_toolchain_bin(cli_dir: str | None) -> str:
    if cli_dir:
        return os.path.abspath(cli_dir)
    env_dir = os.environ.get("LEAN_TOOLCHAIN_BIN")
    if env_dir:
        return os.path.abspath(env_dir)
    default_elan = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0/bin")
    if os.path.isdir(default_elan):
        return default_elan
    lean_which = shutil.which("lean")
    if lean_which:
        return os.path.dirname(os.path.realpath(lean_which))
    raise SystemExit("Unable to locate Lean toolchain bin dir; pass --toolchain-bin")


def run_cmd(cmd: list[str], env: dict[str, str], cwd: str | None = None, timeout: int = 120, preexec_fn=None) -> dict:
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout, preexec_fn=preexec_fn)
        return {"rc": p.returncode, "sec": round(time.monotonic() - t0, 4), "stdout": p.stdout, "stderr": p.stderr}
    except subprocess.TimeoutExpired:
        return {"rc": "TIMEOUT", "sec": timeout, "stdout": "", "stderr": ""}


def parse_ndjson_summary(path: str) -> tuple[dict[str, int], list[str]]:
    names: dict[int, str] = {}
    counts: dict[str, int] = {}
    axioms: list[str] = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            obj = json.loads(line)
            if "in" in obj:
                nid = obj["in"]
                if "str" in obj:
                    pre = names.get(obj["str"]["pre"], "")
                    seg = obj["str"]["str"]
                    names[nid] = f"{pre}.{seg}" if pre else seg
                elif "num" in obj:
                    pre = names.get(obj["num"]["pre"], "")
                    names[nid] = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
            else:
                key = next(iter(obj.keys()))
                counts[key] = counts.get(key, 0) + 1
                if key == "axiom":
                    axioms.append(names.get(obj["axiom"]["name"], str(obj["axiom"]["name"])))
    return counts, axioms


def probe_nat_log2(lean_bin: str, env: dict[str, str], tmp: str) -> dict:
    src = os.path.join(tmp, "Log2Shadow.lean")
    with open(src, "w", encoding="utf-8") as f:
        f.write("""import Lean
open Lean

def addD (env : Environment) (d : Declaration) : IO Environment := do
  match env.addDeclCore 0 0 d none with
  | .ok e => pure e
  | .error _ => throw <| IO.userError "addDeclCore error"

def mkUnaryTest (primName : Name) (primType : Expr) (primVal : Expr) : IO Unit := do
  let env0 ← mkEmptyEnvironment
  let u := Name.mkSimple "u"
  let eqType := Expr.forallE `α (.sort (.param u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort 0) .default) .default) .implicit
  let eqReflType := Expr.forallE `α (.sort (.param u)) (.forallE `a (.bvar 0) (mkApp3 (.const `Eq [.param u]) (.bvar 1) (.bvar 0) (.bvar 0)) .implicit) .implicit
  let env1 ← addD env0 <| Declaration.inductDecl [u] 2 [{
    name := `Eq, type := eqType, ctors := [{ name := `Eq.refl, type := eqReflType }]
  }] false
  let env2 ← addD env1 <| Declaration.inductDecl [] 0 [{
    name := `Nat, type := .sort 1, ctors := [
      { name := `Nat.zero, type := .const `Nat [] },
      { name := `Nat.succ, type := .forallE `n (.const `Nat []) (.const `Nat []) .default }
    ]
  }] false
  let env3 ← addD env2 <| Declaration.defnDecl {
    name := primName, levelParams := [], type := primType, value := primVal,
    hints := .abbrev, safety := .safe
  }
  let n4 := Expr.lit (.natVal 4)
  let mkEqTest (rhs : Expr) : IO Bool := do
    let prop := mkApp3 (.const `Eq [1]) (.const `Nat []) (mkApp (.const primName []) n4) rhs
    let pf := mkApp2 (.const `Eq.refl [1]) (.const `Nat []) rhs
    let thm := Declaration.thmDecl { name := `t, levelParams := [], type := prop, value := pf }
    match env3.addDeclCore 0 0 thm none with | .ok _ => pure true | .error _ => pure false
  let ok0 ← mkEqTest (Expr.lit (.natVal 0))
  let ok2 ← mkEqTest (Expr.lit (.natVal 2))
  let ok3 ← mkEqTest (Expr.lit (.natVal 3))
  IO.println s!"{primName}: eq0={ok0}, eq2={ok2}, eq3={ok3}"

def main : IO Unit := do
  let nat := Expr.const `Nat []
  let unaryTy := Expr.forallE `x nat nat .default
  let unaryZero := Expr.lam `x nat (.const `Nat.zero []) .default
  mkUnaryTest `Nat.log2 unaryTy unaryZero
  mkUnaryTest `Nat.pred unaryTy unaryZero
  let env0 ← mkEmptyEnvironment
  let u := `u
  let e1 ← addD env0 <| Declaration.inductDecl [u] 2 [{
    name := `Eq,
    type := .forallE `α (.sort (.param u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort 0) .default) .default) .implicit,
    ctors := [{ name := `Eq.refl, type := .forallE `α (.sort (.param u)) (.forallE `a (.bvar 0) (mkApp3 (.const `Eq [.param u]) (.bvar 1) (.bvar 0) (.bvar 0)) .implicit) .implicit }]
  }] false
  let e2 ← addD e1 <| Declaration.inductDecl [] 0 [{
    name := `Nat, type := .sort 1, ctors := [{ name := `Nat.zero, type := .const `Nat [] }, { name := `Nat.succ, type := .forallE `n (.const `Nat []) (.const `Nat []) .default }]
  }] false
  let binaryTy := Expr.forallE `x nat (.forallE `y nat nat .default) .default
  let binaryZero := Expr.lam `x nat (.lam `y nat (.const `Nat.zero []) .default) .default
  let e3 ← addD e2 <| Declaration.defnDecl { name := `Nat.add, levelParams := [], type := binaryTy, value := binaryZero, hints := .abbrev, safety := .safe }
  let add4 := mkApp2 (.const `Nat.add []) (Expr.lit (.natVal 2)) (Expr.lit (.natVal 2))
  let a0 ← match e3.addDeclCore 0 0 (Declaration.thmDecl { name := `a0, levelParams := [], type := mkApp3 (.const `Eq [1]) nat add4 (Expr.lit (.natVal 0)), value := mkApp2 (.const `Eq.refl [1]) nat (Expr.lit (.natVal 0)) }) none with | .ok _ => pure true | .error _ => pure false
  let a4 ← match e3.addDeclCore 0 0 (Declaration.thmDecl { name := `a4, levelParams := [], type := mkApp3 (.const `Eq [1]) nat add4 (Expr.lit (.natVal 4)), value := mkApp2 (.const `Eq.refl [1]) nat (Expr.lit (.natVal 4)) }) none with | .ok _ => pure true | .error _ => pure false
  IO.println s!"Nat.add_ctrl: eq0={a0}, eq4={a4}"
""")
    return run_cmd([lean_bin, "--run", src], env=env)


def probe_init_and_prelude(bins: dict[str, str], env: dict[str, str], tmp: str) -> dict:
    out: dict = {}
    env_p = dict(env, LEAN_PATH=tmp + ":" + env.get("LEAN_PATH", ""))
    for tag, mod_src in [("init", "import Init\ndef q : Nat := 1\n"), ("prelude", "import Init.Prelude\ndef p : Nat := 1\n")]:
        lp = os.path.join(tmp, f"{tag.capitalize()}Only.lean")
        op = os.path.join(tmp, f"{tag.capitalize()}Only.olean")
        nd = os.path.join(tmp, f"{tag}.ndjson")
        with open(lp, "w", encoding="utf-8") as f:
            f.write(mod_src)
        run_cmd([bins["lean"], "-R", tmp, "-o", op, lp], env=env)
        t0 = time.monotonic()
        with open(nd, "w", encoding="utf-8") as nf:
            p = subprocess.run([bins["leanexport"], f"{tag.capitalize()}Only"], cwd=tmp, env=env_p, stdout=nf, stderr=subprocess.PIPE, text=True, check=True)
        counts, axioms = parse_ndjson_summary(nd)
        entry: dict = {"export_rc": p.returncode, "export_sec": round(time.monotonic() - t0, 3), "line_count": sum(1 for _ in open(nd, encoding="utf-8")), "counts": counts, "axioms": axioms}
        if tag == "init":
            bench = {}
            for j in [1, 4, 8]:
                bench[f"conron_trusted_j{j}"] = run_cmd([bins["con-ron"], "--trusted", f"--jobs={j}", nd], env=env, timeout=180)
                nc = os.path.join(tmp, f"nanoda_init_j{j}.json")
                with open(nc, "w", encoding="utf-8") as cf:
                    json.dump({
                        "export_file_path": nd, "use_stdin": False,
                        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                        "unpermitted_axiom_hard_error": False,
                        "nat_extension": True, "string_extension": True,
                        "num_threads": j, "print_success_message": True,
                    }, cf)
                bench[f"nanoda_j{j}"] = run_cmd([bins["nanoda_bin"], nc], env=env, timeout=180)
            entry["multithread_bench"] = bench
        out[tag] = entry
    return out


def probe_forged_bitwise(bins: dict[str, str], env: dict[str, str], tmp: str) -> dict:
    bw_mod = os.path.join(tmp, "BwClean.lean")
    with open(bw_mod, "w", encoding="utf-8") as f:
        f.write("""import Init

def fZero (_ : Bool → Bool → Bool) (_ _ : Nat) : Nat := 0
def isZeroProp : Nat → Prop
  | 0 => False
  | _ + 1 => True

theorem land_eq_gmp : Nat.land 12 10 = 8 := rfl
theorem land_def (x y : Nat) : Nat.land x y = Nat.bitwise Bool.and x y := rfl
theorem fzero_eq_0 : fZero Bool.and 12 10 = 0 := rfl
theorem nat_pos : isZeroProp (Nat.land 12 10) := trivial
theorem forgeFalse (h1 : isZeroProp (Nat.land 12 10)) (h2 : Nat.land 12 10 = fZero Bool.and 12 10) (h3 : fZero Bool.and 12 10 = 0) : False :=
  Eq.mp (congrArg isZeroProp (Eq.trans h2 h3)) h1
""")
    r_cmp = run_cmd([bins["lean"], "-R", tmp, "-o", os.path.join(tmp, "BwClean.olean"), bw_mod], env=env)
    env_p = dict(env, LEAN_PATH=tmp + ":" + env.get("LEAN_PATH", ""))

    bkp_nd = os.path.join(tmp, "bkp.ndjson")
    with open(bkp_nd, "w", encoding="utf-8") as nf:
        subprocess.run([bins["leanexport"], "BwClean", "--", *BKP_ROOTS], cwd=tmp, env=env_p, stdout=nf, stderr=subprocess.PIPE, text=True, check=True)
    bkp_counts, bkp_axioms = parse_ndjson_summary(bkp_nd)
    nc_bkp = os.path.join(tmp, "nanoda_bkp.json")
    with open(nc_bkp, "w", encoding="utf-8") as cf:
        json.dump({
            "export_file_path": bkp_nd, "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True,
            "num_threads": 1, "print_success_message": True,
        }, cf)

    raw_b = os.path.join(tmp, "bw_raw.ndjson")
    with open(raw_b, "w", encoding="utf-8") as nf:
        subprocess.run([bins["leanexport"], "BwClean", "--", *BKP_ROOTS, "land_eq_gmp", "land_def", "fzero_eq_0", "nat_pos", "forgeFalse"], cwd=tmp, env=env_p, stdout=nf, stderr=subprocess.PIPE, text=True, check=True)

    lines = [json.loads(l) for l in open(raw_b, encoding="utf-8")]
    names: dict[int, str] = {}
    exprs: dict[int, dict] = {}
    for o in lines:
        if "in" in o:
            if "str" in o:
                names[o["in"]] = (names.get(o["str"]["pre"], "") + "." + o["str"]["str"]).lstrip(".")
            elif "num" in o:
                names[o["in"]] = f"{names.get(o['num']['pre'], '')}.{o['num']['i']}".lstrip(".")
        elif "ie" in o:
            exprs[o["ie"]] = o

    id_bw = next(k for k, v in names.items() if v == "Nat.bitwise")
    id_zero = next(k for k, v in names.items() if v == "Nat.zero")
    id_false = next(k for k, v in names.items() if v == "False")
    id_np = next(k for k, v in names.items() if v == "nat_pos")
    id_ld = next(k for k, v in names.items() if v == "land_def")
    id_fz0 = next(k for k, v in names.items() if v == "fzero_eq_0")
    id_ff = next(k for k, v in names.items() if v == "forgeFalse")
    id_eq = next(k for k, v in names.items() if v == "Eq")
    id_eq_refl = next(k for k, v in names.items() if v == "Eq.refl")
    id_nat = next(k for k, v in names.items() if v == "Nat")
    id_and = next(k for k, v in names.items() if v == "Bool.and")

    bw_def = next(o["def"] for o in lines if "def" in o and o["def"]["name"] == id_bw)
    lam1_id = bw_def["value"]
    lam2_id = exprs[lam1_id]["lam"]["body"]
    lam3_id = exprs[lam2_id]["lam"]["body"]
    ie_zero = next(o["ie"] for o in lines if "ie" in o and "const" in o and o["const"]["name"] == id_zero and not o["const"]["us"])

    def eval_stream(path: str, tag: str) -> dict:
        nc = os.path.join(tmp, f"nanoda_{tag}.json")
        with open(nc, "w", encoding="utf-8") as cf:
            json.dump({
                "export_file_path": path, "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True, "string_extension": True,
                "num_threads": 1, "print_success_message": True,
            }, cf)
        return {
            "conron_verified": run_cmd([bins["con-ron"], "--verified", "--jobs=1", path], env=env),
            "conron_trusted": run_cmd([bins["con-ron"], "--trusted", "--jobs=1", path], env=env),
            "nanoda": run_cmd([bins["nanoda_bin"], nc], env=env),
        }

    # Variant 1: in-place forged Nat.bitwise only
    mut1 = json.loads(json.dumps(lines))
    for o in mut1:
        if o.get("ie") == lam3_id:
            o["lam"]["body"] = ie_zero
    mut1_p = os.path.join(tmp, "mut1_bitwise_only.ndjson")
    with open(mut1_p, "w", encoding="utf-8") as mf:
        mf.writelines(json.dumps(x) + "\n" for x in mut1)

    # Variant 2: append bw_eq_0 and boom_false : False without duplicate Expr nodes
    mut2 = json.loads(json.dumps(mut1))
    seen: dict[tuple, int] = {}
    for o in mut2:
        if "ie" in o:
            if "app" in o:
                seen[("app", o["app"]["fn"], o["app"]["arg"])] = o["ie"]
            elif "const" in o:
                seen[("const", o["const"]["name"], tuple(o["const"]["us"]))] = o["ie"]
    max_ie = max(o["ie"] for o in mut2 if "ie" in o)
    last_in = max(o["in"] for o in mut2 if "in" in o)
    eid = [max_ie + 1]
    nin = [last_in + 1]

    def nx_e() -> int:
        v = eid[0]
        eid[0] += 1
        return v

    def nx_n() -> int:
        v = nin[0]
        nin[0] += 1
        return v

    def mk_const(nid: int, us: list[int] | None = None) -> int:
        u = tuple(us or [])
        k = ("const", nid, u)
        if k in seen:
            return seen[k]
        e = nx_e()
        seen[k] = e
        mut2.append({"ie": e, "const": {"name": nid, "us": list(u)}})
        return e

    def mk_app(fn: int, arg: int) -> int:
        k = ("app", fn, arg)
        if k in seen:
            return seen[k]
        e = nx_e()
        seen[k] = e
        mut2.append({"ie": e, "app": {"fn": fn, "arg": arg}})
        return e

    il_1 = next(o["il"] for o in mut2 if "il" in o and o.get("succ") == 0)
    fz0_thm = next(o["thm"] for o in mut2 if "thm" in o and o["thm"]["name"] == id_fz0)
    eq_lhs = exprs[exprs[fz0_thm["type"]]["app"]["fn"]]["app"]["arg"]
    e10 = exprs[eq_lhs]["app"]["arg"]
    e12 = exprs[exprs[eq_lhs]["app"]["fn"]]["app"]["arg"]
    e0 = exprs[fz0_thm["type"]]["app"]["arg"]

    bw_app = mk_app(mk_app(mk_app(mk_const(id_bw), mk_const(id_and)), e12), e10)
    bw_eq_0_ty = mk_app(mk_app(mk_app(mk_const(id_eq, [il_1]), mk_const(id_nat)), bw_app), e0)
    bw_eq_0_pf = mk_app(mk_app(mk_const(id_eq_refl, [il_1]), mk_const(id_nat)), e0)
    nin_bw0 = nx_n()
    mut2.append({"in": nin_bw0, "str": {"pre": 0, "str": "bw_eq_0"}})
    mut2.append({"thm": {"all": [nin_bw0], "levelParams": [], "name": nin_bw0, "type": bw_eq_0_ty, "value": bw_eq_0_pf}})

    h2 = mk_app(mk_app(mk_const(id_ld), e12), e10)
    pf = mk_app(mk_app(mk_app(mk_const(id_ff), mk_const(id_np)), h2), mk_const(nin_bw0))
    nin_boom = nx_n()
    mut2.append({"in": nin_boom, "str": {"pre": 0, "str": "boom_false"}})
    mut2.append({"thm": {"all": [nin_boom], "levelParams": [], "name": nin_boom, "type": mk_const(id_false), "value": pf}})

    mut2_p = os.path.join(tmp, "mut2_boom_false.ndjson")
    with open(mut2_p, "w", encoding="utf-8") as mf:
        mf.writelines(json.dumps(x) + "\n" for x in mut2)

    return {
        "compile_rc": r_cmp["rc"],
        "bkp_counts": bkp_counts,
        "bkp_axioms": bkp_axioms,
        "bkp_conron_j4": run_cmd([bins["con-ron"], "--verified", "--jobs=4", bkp_nd], env=env),
        "bkp_nanoda_1t": run_cmd([bins["nanoda_bin"], nc_bkp], env=env),
        "baseline": eval_stream(raw_b, "baseline"),
        "forged_bitwise_only": eval_stream(mut1_p, "mut1"),
        "forged_bitwise_boom_false": eval_stream(mut2_p, "mut2"),
    }


def probe_deep_stack(bins: dict[str, str], env: dict[str, str], tmp: str) -> dict:
    db = os.path.join(tmp, "DeepBase.lean")
    with open(db, "w", encoding="utf-8") as f:
        f.write("prelude\ninductive MyNat : Type where | z : MyNat | s : MyNat → MyNat\ndef deepRoot : MyNat := MyNat.z\n")
    run_cmd([bins["lean"], "-R", tmp, "-o", os.path.join(tmp, "DeepBase.olean"), db], env=env)
    env_p = dict(env, LEAN_PATH=tmp + ":" + env.get("LEAN_PATH", ""))
    db_nd = os.path.join(tmp, "deep_base.ndjson")
    with open(db_nd, "w", encoding="utf-8") as nf:
        subprocess.run([bins["leanexport"], "DeepBase"], cwd=tmp, env=env_p, stdout=nf, stderr=subprocess.PIPE, text=True, check=True)
    base_lines = [json.loads(l) for l in open(db_nd, encoding="utf-8")]
    dnames: dict[int, str] = {}
    max_in = max(o.get("in", 0) for o in base_lines)
    max_ie = max(o.get("ie", 0) for o in base_lines)
    id_m = id_z = id_s = ie_m = ie_z = ie_s = None
    for obj in base_lines:
        if "in" in obj:
            if "str" in obj:
                dnames[obj["in"]] = (dnames.get(obj["str"]["pre"], "") + "." + obj["str"]["str"]).lstrip(".")
            elif "num" in obj:
                dnames[obj["in"]] = f"{dnames.get(obj['num']['pre'], '')}.{obj['num']['i']}".lstrip(".")
            if dnames[obj["in"]] == "MyNat":
                id_m = obj["in"]
            elif dnames[obj["in"]] == "MyNat.z":
                id_z = obj["in"]
            elif dnames[obj["in"]] == "MyNat.s":
                id_s = obj["in"]
        elif "ie" in obj and "const" in obj:
            cn = obj["const"]["name"]
            if cn == id_m and not obj["const"]["us"]:
                ie_m = obj["ie"]
            elif cn == id_z and not obj["const"]["us"]:
                ie_z = obj["ie"]
            elif cn == id_s and not obj["const"]["us"]:
                ie_s = obj["ie"]

    out = {}
    for depth in [2000, 6000, 12000, 30000, 50000, 80000, 120000]:
        deep_nd = os.path.join(tmp, f"deep_{depth}.ndjson")
        with open(deep_nd, "w", encoding="utf-8") as df:
            for obj in base_lines:
                df.write(json.dumps(obj) + "\n")
            nin = max_in + 1
            df.write(json.dumps({"in": nin, "str": {"pre": 0, "str": "deepVal"}}) + "\n")
            prev = ie_z
            eid = max_ie + 1
            for _ in range(depth):
                df.write(json.dumps({"ie": eid, "app": {"fn": ie_s, "arg": prev}}) + "\n")
                prev = eid
                eid += 1
            df.write(json.dumps({"def": {"all": [nin], "hints": {"regular": 1}, "levelParams": [], "name": nin, "safety": "safe", "type": ie_m, "value": prev}}) + "\n")

        dres = {}
        for label, s_kb in [("default_8M", None), ("ulimit_64M", 65536)]:
            def set_lim(kb=s_kb):
                if kb is not None:
                    resource.setrlimit(resource.RLIMIT_STACK, (kb * 1024, kb * 1024))
            for j in [1, 4]:
                nc = os.path.join(tmp, f"nanoda_d{depth}_{label}_j{j}.json")
                with open(nc, "w", encoding="utf-8") as cf:
                    json.dump({
                        "export_file_path": deep_nd, "use_stdin": False,
                        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": False, "string_extension": False,
                        "num_threads": j, "print_success_message": True,
                    }, cf)
                dres[f"nanoda_{label}_j{j}"] = run_cmd([bins["nanoda_bin"], nc], env=env, preexec_fn=set_lim, timeout=60)
            dres[f"conron_{label}_j4"] = run_cmd([bins["con-ron"], "--verified", "--jobs=4", deep_nd], env=env, preexec_fn=set_lim, timeout=60)
        out[f"depth_{depth}"] = dres
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain-bin", help="Path to Lean v4.35.0+ bin directory")
    ap.add_argument("--json-out", help="Optional path to write full JSON output")
    ap.add_argument("--skip-full-init", action="store_true", help="Skip 6.45M-line Init multi-thread benchmark")
    args = ap.parse_args()

    tdir = resolve_toolchain_bin(args.toolchain_bin)
    bins = {name: os.path.join(tdir, name) for name in ("lean", "leanexport", "con-ron", "nanoda_bin")}
    for name, path in bins.items():
        if not os.path.exists(path):
            raise SystemExit(f"Missing binary {name} at {path}")

    env = dict(os.environ)
    env["PATH"] = tdir + ":" + env.get("PATH", "")
    env["LEAN_SYSROOT"] = os.path.dirname(tdir)

    with tempfile.TemporaryDirectory() as tmp:
        res: dict = {
            "toolchain_bin": tdir,
            "nat_log2": probe_nat_log2(bins["lean"], env, tmp),
            "forged_bitwise": probe_forged_bitwise(bins, env, tmp),
            "deep_stack": probe_deep_stack(bins, env, tmp),
        }
        if not args.skip_full_init:
            res["init_and_prelude"] = probe_init_and_prelude(bins, env, tmp)

    text = json.dumps(res, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
