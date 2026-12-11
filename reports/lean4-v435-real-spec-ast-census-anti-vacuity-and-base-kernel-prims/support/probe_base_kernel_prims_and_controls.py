#!/usr/bin/env python3
"""Exports the transitively closed whole-inductive-block BaseKernelPrims.ndjson cone
from Lean v4.35.0 Init, audits 0 dangling refs / 0 sorryAx / con-ron + nanoda_bin parity,
and runs 4 forged-primitive negative controls (Nat.bitwise, Bool/And, Nonempty, Iff).
"""
import argparse
import collections
import json
import os
import pathlib
import subprocess
import tempfile
import time

EXHAUSTIVE_KERNEL_ROOTS = [
    "Eq", "Empty", "False", "True", "And", "Iff", "Nonempty",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "propext", "Classical.choice", "Quot.sound",
    "Bool", "eagerReduce",
    "Nat", "Nat.pred", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow",
    "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble",
    "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "List", "Char", "Char.ofNat", "String", "String.ofList",
]


def run_cmd(cmd, env=None, stdout_path=None):
  t0 = time.monotonic()
  if stdout_path:
    with open(stdout_path, "w") as f:
      r = subprocess.run(cmd, env=env, stdout=f, stderr=subprocess.PIPE, text=True)
    return r.returncode, "", r.stderr, time.monotonic() - t0
  r = subprocess.run(cmd, env=env, capture_output=True, text=True)
  return r.returncode, r.stdout, r.stderr, time.monotonic() - t0


def parse_ndjson_full(path):
  names = {0: ()}
  levels = {0: ("zero",)}
  exprs = {}
  decls = {}
  ind_blocks = []
  lines = 0
  with open(path) as f:
    for line in f:
      lines += 1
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
          blk = obj["inductive"]
          ind_blocks.append(blk)
          for t in blk["types"]:
            decls[".".join(names[t["name"]])] = ("ind", t)
          for c in blk["ctors"]:
            decls[".".join(names[c["name"]])] = ("ctor", c)
          for r in blk["recs"]:
            decls[".".join(names[r["name"]])] = ("rec", r)
  return names, levels, exprs, decls, ind_blocks, lines


def level_eq(l1, n1, p1, i1, l2, n2, p2, i2):
  k1, k2 = l1[i1][0], l2[i2][0]
  if k1 != k2:
    return False
  if k1 == "zero":
    return True
  if k1 == "succ":
    return level_eq(l1, n1, p1, l1[i1][1], l2, n2, p2, l2[i2][1])
  if k1 in ("max", "imax"):
    a1, b1 = l1[i1][1]
    a2, b2 = l2[i2][1]
    return level_eq(l1, n1, p1, a1, l2, n2, p2, a2) and level_eq(l1, n1, p1, b1, l2, n2, p2, b2)
  if k1 == "param":
    nm1, nm2 = n1[l1[i1][1]], n2[l2[i2][1]]
    return p1.get(nm1, nm1) == p2.get(nm2, nm2)
  return False


def expr_eqv(e1, n1, l1, p1, i1, e2, n2, l2, p2, i2, memo):
  key = (i1, i2)
  if key in memo:
    return memo[key]
  k1, v1 = e1[i1]
  k2, v2 = e2[i2]
  if k1 != k2:
    memo[key] = False
    return False
  if k1 in ("bvar", "natVal", "strVal"):
    res = v1 == v2
  elif k1 == "sort":
    res = level_eq(l1, n1, p1, v1, l2, n2, p2, v2)
  elif k1 == "const":
    res = n1[v1["name"]] == n2[v2["name"]] and len(v1["us"]) == len(v2["us"]) and all(
        level_eq(l1, n1, p1, a, l2, n2, p2, b) for a, b in zip(v1["us"], v2["us"])
    )
  elif k1 == "app":
    res = expr_eqv(e1, n1, l1, p1, v1["fn"], e2, n2, l2, p2, v2["fn"], memo) and expr_eqv(e1, n1, l1, p1, v1["arg"], e2, n2, l2, p2, v2["arg"], memo)
  elif k1 in ("lam", "forallE"):
    res = expr_eqv(e1, n1, l1, p1, v1["type"], e2, n2, l2, p2, v2["type"], memo) and expr_eqv(e1, n1, l1, p1, v1["body"], e2, n2, l2, p2, v2["body"], memo)
  elif k1 == "letE":
    res = expr_eqv(e1, n1, l1, p1, v1["type"], e2, n2, l2, p2, v2["type"], memo) and expr_eqv(e1, n1, l1, p1, v1["value"], e2, n2, l2, p2, v2["value"], memo) and expr_eqv(e1, n1, l1, p1, v1["body"], e2, n2, l2, p2, v2["body"], memo)
  elif k1 == "proj":
    res = n1[v1["typeName"]] == n2[v2["typeName"]] and v1["idx"] == v2["idx"] and expr_eqv(e1, n1, l1, p1, v1["struct"], e2, n2, l2, p2, v2["struct"], memo)
  else:
    res = False
  memo[key] = res
  return res


def compare_against_base(base_parsed, target_parsed):
  bn, bl, be, bd, _, _ = base_parsed
  tn, tl, te, td, _, _ = target_parsed
  mismatches = []
  for name, (tk, tv) in td.items():
    if name not in bd:
      continue
    bk, bv = bd[name]
    if tk != bk:
      mismatches.append((name, f"kind:{bk}!={tk}"))
      continue
    if len(bv["levelParams"]) != len(tv["levelParams"]):
      mismatches.append((name, "levelParams_arity"))
      continue
    p1 = {bn[p]: i for i, p in enumerate(bv["levelParams"])}
    p2 = {tn[p]: i for i, p in enumerate(tv["levelParams"])}
    memo = {}
    if not expr_eqv(be, bn, bl, p1, bv["type"], te, tn, tl, p2, tv["type"], memo):
      mismatches.append((name, "type_mismatch"))
      continue
    if tk in ("def", "opaque") and not expr_eqv(be, bn, bl, p1, bv["value"], te, tn, tl, p2, tv["value"], memo):
      mismatches.append((name, "value_mismatch"))
    if tk == "ind" and [bn[c] for c in bv["ctors"]] != [tn[c] for c in tv["ctors"]]:
      mismatches.append((name, "ind_ctors_mismatch"))
    if tk == "ctor" and (bv["numFields"] != tv["numFields"] or bv["cidx"] != tv["cidx"]):
      mismatches.append((name, "ctor_meta_mismatch"))
  return mismatches


def audit_closure(parsed, path):
  names, levels, exprs, decls, ind_blocks, lines = parsed
  dangling_consts, dangling_projs = set(), set()
  for n, (k, obj) in decls.items():
    roots = [obj["type"]] + ([obj["value"]] if "value" in obj else []) + [r["rhs"] for r in obj.get("rules", [])]
    seen = set()
    stack = list(roots)
    while stack:
      e = stack.pop()
      if e in seen:
        continue
      seen.add(e)
      ek, ev = exprs[e]
      if ek == "const":
        cn = ".".join(names[ev["name"]])
        if cn not in decls:
          dangling_consts.add(cn)
      elif ek == "proj":
        tn = ".".join(names[ev["typeName"]])
        if tn not in decls or decls[tn][0] != "ind":
          dangling_projs.add(tn)
        stack.append(ev["struct"])
      elif ek == "app":
        stack.extend([ev["fn"], ev["arg"]])
      elif ek in ("lam", "forallE"):
        stack.extend([ev["type"], ev["body"]])
      elif ek == "letE":
        stack.extend([ev["type"], ev["value"], ev["body"]])
  return {
      "lines": lines,
      "raw_bytes": path.stat().st_size,
      "total_decls": len(decls),
      "ind_blocks": len(ind_blocks),
      "kind_counts": dict(collections.Counter(k for k, _ in decls.values())),
      "axioms": sorted(n for n, (k, _) in decls.items() if k == "axiom"),
      "dangling_consts": sorted(dangling_consts),
      "dangling_projs": sorted(dangling_projs),
  }


def run_checkers(lean_bin, ndjson_path, td):
  rc_cr, out_cr, err_cr, t_cr = run_cmd([str(lean_bin / "con-ron"), "--verified", "--jobs=4", str(ndjson_path)])
  cfg = td / (ndjson_path.name + ".nanoda.json")
  cfg.write_text(json.dumps({
      "export_file_path": str(ndjson_path),
      "use_stdin": False,
      "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
      "unpermitted_axiom_hard_error": True,
      "nat_extension": True,
      "string_extension": True,
      "print_success_message": True,
  }))
  rc_na, out_na, err_na, t_na = run_cmd([str(lean_bin / "nanoda_bin"), str(cfg)])
  return {
      "con_ron": {"rc": rc_cr, "time_s": round(t_cr, 3), "msg": (out_cr + err_cr).strip()[:120]},
      "nanoda": {"rc": rc_na, "time_s": round(t_na, 3), "msg": (out_na + err_na).strip()[:120]},
  }


NEG_CONTROLS_LEAN = r"""
import Lean
import LeanExport.Basic

open Lean

def exportTo (env : Environment) (outPath : String) (roots : List Name) : IO Unit := do
  let handle ← IO.FS.Handle.mk outPath .write
  IO.withStdout (IO.FS.Stream.ofHandle handle) do
    LeanExport.M.run env do
      LeanExport.initState env []
      IO.println (Json.mkObj [("meta", Json.mkObj [
        ("exporter", Json.mkObj [("name", "lean4export"), ("version", "3.1.0")]),
        ("format", Json.mkObj [("version", "3.1.0")]),
        ("lean", Json.mkObj [("githash", githash), ("version", versionString)])
      ])]).compress
      for r in roots do
        LeanExport.dumpConstant r

def add (e : Environment) (d : Declaration) : IO Environment := do
  match e.addDeclCore 0 0 d none with
  | .ok e' => pure e'
  | .error err => throw <| IO.userError s!"kernel error: {← (err.toMessageData {}).toString}"

def main (args : List String) : IO Unit := do
  let sort0 := Expr.sort Level.zero
  let type0 := Expr.sort (Level.succ Level.zero)
  let u := Level.param `u
  let cBool := Expr.const `Bool []
  let cNat := Expr.const `Nat []
  let cFalse := Expr.const `False []
  let cTrue := Expr.const `True []
  let eqType := Expr.forallE `α (Expr.sort u) (Expr.forallE `a (.bvar 0) (Expr.forallE `b (.bvar 1) sort0 .default) .default) .implicit
  let eqReflType := Expr.forallE `α (Expr.sort u) (Expr.forallE `a (.bvar 0) (mkApp3 (.const `Eq [u]) (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit

  -- Control A: Forged Nat.bitwise while Nat.land := Nat.bitwise Bool.and -> zero-axiom False!
  let mut envA ← mkEmptyEnvironment
  envA ← add envA (.inductDecl [] 0 [{ name := `Bool, type := type0, ctors := [{ name := `Bool.false, type := cBool }, { name := `Bool.true, type := cBool }] }] false)
  envA ← add envA (.inductDecl [] 0 [{ name := `Nat, type := type0, ctors := [{ name := `Nat.zero, type := cNat }, { name := `Nat.succ, type := Expr.forallE `n cNat cNat .default }] }] false)
  envA ← add envA (.inductDecl [] 0 [{ name := `False, type := sort0, ctors := [] }] false)
  envA ← add envA (.inductDecl [] 0 [{ name := `True, type := sort0, ctors := [{ name := `True.intro, type := cTrue }] }] false)
  envA ← add envA (.inductDecl [`u] 2 [{ name := `Eq, type := eqType, ctors := [{ name := `Eq.refl, type := eqReflType }] }] false)
  let boolAndTy := Expr.forallE `a cBool (Expr.forallE `b cBool cBool .default) .default
  let boolAndVal := Expr.lam `a cBool (Expr.lam `b cBool (mkApp4 (.const `Bool.rec [Level.succ Level.zero]) (Expr.lam `_ cBool cBool .default) (.const `Bool.false []) (.bvar 0) (.bvar 1)) .default) .default
  envA ← add envA (.defnDecl { name := `Bool.and, levelParams := [], type := boolAndTy, value := boolAndVal, hints := .abbrev, safety := .safe })
  let fnTy := Expr.forallE `a cBool (Expr.forallE `b cBool cBool .default) .default
  envA ← add envA (.defnDecl { name := `Nat.bitwise, levelParams := [], type := Expr.forallE `f fnTy (Expr.forallE `n cNat (Expr.forallE `m cNat cNat .default) .default) .default, value := Expr.lam `f fnTy (Expr.lam `n cNat (Expr.lam `m cNat (.const `Nat.zero []) .default) .default) .default, hints := .abbrev, safety := .safe })
  envA ← add envA (.defnDecl { name := `Nat.land, levelParams := [], type := Expr.forallE `n cNat (Expr.forallE `m cNat cNat .default) .default, value := Expr.app (.const `Nat.bitwise []) (.const `Bool.and []), hints := .abbrev, safety := .safe })
  let mkEqNat (a b : Expr) := mkApp3 (.const `Eq [Level.succ Level.zero]) cNat a b
  let lit12 := Expr.lit (.natVal 12); let lit10 := Expr.lit (.natVal 10); let lit8 := Expr.lit (.natVal 8); let lit0 := Expr.lit (.natVal 0)
  envA ← add envA (.thmDecl { name := `h_gmp, levelParams := [], type := mkEqNat (mkApp2 (.const `Nat.land []) lit12 lit10) lit8, value := mkApp2 (.const `Eq.refl [Level.succ Level.zero]) cNat lit8 })
  envA ← add envA (.thmDecl { name := `h_sym, levelParams := [], type := Expr.forallE `n cNat (mkEqNat (mkApp2 (.const `Nat.land []) lit12 (.bvar 0)) lit0) .default, value := Expr.lam `n cNat (mkApp2 (.const `Eq.refl [Level.succ Level.zero]) cNat lit0) .default })
  envA ← add envA (.thmDecl { name := `h_8_eq_0, levelParams := [], type := mkEqNat lit8 lit0, value := mkApp6 (.const `Eq.rec [Level.zero, Level.succ Level.zero]) cNat (mkApp2 (.const `Nat.land []) lit12 lit10) (Expr.lam `x cNat (Expr.lam `_ (mkEqNat (mkApp2 (.const `Nat.land []) lit12 lit10) (.bvar 0)) (mkEqNat (.bvar 1) lit0) .default) .default) (Expr.app (.const `h_sym []) lit10) lit8 (.const `h_gmp []) })
  envA ← add envA (.defnDecl { name := `isSucc, levelParams := [], type := Expr.forallE `n cNat sort0 .default, value := Expr.lam `n cNat (mkApp4 (.const `Nat.rec [Level.succ Level.zero]) (Expr.lam `_ cNat sort0 .default) cFalse (Expr.lam `_ cNat (Expr.lam `_ sort0 cTrue .default) .default) (.bvar 0)) .default, hints := .abbrev, safety := .safe })
  envA ← add envA (.thmDecl { name := `bad_nat_bitwise, levelParams := [], type := cFalse, value := mkApp6 (.const `Eq.rec [Level.zero, Level.succ Level.zero]) cNat lit8 (Expr.lam `x cNat (Expr.lam `_ (mkEqNat lit8 (.bvar 0)) (Expr.app (.const `isSucc []) (.bvar 1)) .default) .default) (.const `True.intro []) lit0 (.const `h_8_eq_0 []) })
  exportTo envA args[0]! [`bad_nat_bitwise]

  -- Control B: Extra Bool constructor + hidden field on And
  let mut envB ← mkEmptyEnvironment
  envB ← add envB (.inductDecl [] 0 [{ name := `True, type := sort0, ctors := [{ name := `True.intro, type := cTrue }] }] false)
  envB ← add envB (.inductDecl [] 0 [{ name := `Bool, type := type0, ctors := [{ name := `Bool.false, type := cBool }, { name := `Bool.true, type := cBool }, { name := `Bool.forged_third, type := cBool }] }] false)
  let andTy := Expr.forallE `a sort0 (Expr.forallE `b sort0 sort0 .default) .default
  let andIntroTy := Expr.forallE `a sort0 (Expr.forallE `b sort0 (Expr.forallE `l (.bvar 1) (Expr.forallE `r (.bvar 1) (Expr.forallE `hidden cTrue (mkApp2 (.const `And []) (.bvar 4) (.bvar 3)) .default) .default) .default) .default) .default
  envB ← add envB (.inductDecl [] 2 [{ name := `And, type := andTy, ctors := [{ name := `And.intro, type := andIntroTy }] }] false)
  envB ← add envB (.defnDecl { name := `witness_bool, levelParams := [], type := cBool, value := .const `Bool.forged_third [], hints := .abbrev, safety := .safe })
  envB ← add envB (.thmDecl { name := `witness_and, levelParams := [], type := mkApp2 (.const `And []) cTrue cTrue, value := mkApp5 (.const `And.intro []) cTrue cTrue (.const `True.intro []) (.const `True.intro []) (.const `True.intro []) })
  exportTo envB args[1]! [`witness_bool, `witness_and]

  -- Control C1: Forged Nonempty (0-field) + genuine Classical.choice -> False!
  let mut envC1 ← mkEmptyEnvironment
  envC1 ← add envC1 (.inductDecl [] 0 [{ name := `False, type := sort0, ctors := [] }] false)
  envC1 ← add envC1 (.inductDecl [`u] 1 [{ name := `Nonempty, type := Expr.forallE `α (Expr.sort u) sort0 .default, ctors := [{ name := `Nonempty.intro, type := Expr.forallE `α (Expr.sort u) (Expr.app (.const `Nonempty [u]) (.bvar 0)) .default }] }] false)
  envC1 ← add envC1 (.axiomDecl { name := `Classical.choice, levelParams := [`u], type := Expr.forallE `α (Expr.sort u) (Expr.forallE `h (Expr.app (.const `Nonempty [u]) (.bvar 0)) (.bvar 1) .default) .implicit, isUnsafe := false })
  envC1 ← add envC1 (.thmDecl { name := `bad_nonempty_choice, levelParams := [], type := cFalse, value := mkApp2 (.const `Classical.choice [Level.zero]) cFalse (Expr.app (.const `Nonempty.intro [Level.zero]) cFalse) })
  exportTo envC1 args[2]! [`bad_nonempty_choice]

  -- Control C2: Forged Iff (0-field) + genuine propext -> False!
  let mut envC2 ← mkEmptyEnvironment
  envC2 ← add envC2 (.inductDecl [] 0 [{ name := `False, type := sort0, ctors := [] }] false)
  envC2 ← add envC2 (.inductDecl [] 0 [{ name := `True, type := sort0, ctors := [{ name := `True.intro, type := cTrue }] }] false)
  envC2 ← add envC2 (.inductDecl [`u] 2 [{ name := `Eq, type := eqType, ctors := [{ name := `Eq.refl, type := eqReflType }] }] false)
  envC2 ← add envC2 (.inductDecl [] 2 [{ name := `Iff, type := Expr.forallE `a sort0 (Expr.forallE `b sort0 sort0 .default) .default, ctors := [{ name := `Iff.intro, type := Expr.forallE `a sort0 (Expr.forallE `b sort0 (mkApp2 (.const `Iff []) (.bvar 1) (.bvar 0)) .default) .default }] }] false)
  envC2 ← add envC2 (.axiomDecl { name := `propext, levelParams := [], type := Expr.forallE `a sort0 (Expr.forallE `b sort0 (Expr.forallE `h (mkApp2 (.const `Iff []) (.bvar 1) (.bvar 0)) (mkApp3 (.const `Eq [Level.succ Level.zero]) sort0 (.bvar 2) (.bvar 1)) .default) .implicit) .implicit, isUnsafe := false })
  let hTF := mkApp3 (.const `propext []) cTrue cFalse (mkApp2 (.const `Iff.intro []) cTrue cFalse)
  envC2 ← add envC2 (.thmDecl { name := `bad_iff_propext, levelParams := [], type := cFalse, value := mkApp6 (.const `Eq.rec [Level.zero, Level.succ Level.zero]) sort0 cTrue (Expr.lam `P sort0 (Expr.lam `_ (mkApp3 (.const `Eq [Level.succ Level.zero]) sort0 cTrue (.bvar 0)) (.bvar 1) .default) .default) (.const `True.intro []) cFalse hTF })
  exportTo envC2 args[3]! [`bad_iff_propext]
"""


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True)
  ap.add_argument("--json-out")
  args = ap.parse_args()
  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"

  with tempfile.TemporaryDirectory(prefix="base_kernel_prims_") as td:
    td = pathlib.Path(td)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"

    (td / "BaseRoots.lean").write_text("import Init\n")
    rc, out, err, _ = run_cmd([str(lean_bin / "lean"), "-R", str(td), "-o", str(td / "BaseRoots.olean"), str(td / "BaseRoots.lean")], env=env)
    assert rc == 0, out + err

    base_nd = td / "BaseKernelPrims.ndjson"
    rc, _, err, t_exp = run_cmd([str(lean_bin / "leanexport"), "BaseRoots", "--"] + EXHAUSTIVE_KERNEL_ROOTS, env=env, stdout_path=base_nd)
    assert rc == 0, err
    base_parsed = parse_ndjson_full(base_nd)
    audit = audit_closure(base_parsed, base_nd)
    audit["export_s"] = round(t_exp, 3)
    audit["checkers"] = run_checkers(lean_bin, base_nd, td)
    assert audit["dangling_consts"] == [] and audit["dangling_projs"] == []
    assert audit["axioms"] == ["Classical.choice", "Quot.sound", "propext"]
    assert audit["checkers"]["con_ron"]["rc"] == 0 and audit["checkers"]["nanoda"]["rc"] == 0

    (td / "MakeControls.lean").write_text(NEG_CONTROLS_LEAN)
    c_paths = [td / f"neg_{k}.ndjson" for k in ("a", "b", "c1", "c2")]
    rc, out, err, _ = run_cmd([str(lean_bin / "lean"), "--run", str(td / "MakeControls.lean")] + [str(p) for p in c_paths], env=env)
    assert rc == 0, out + err

    controls = {}
    for label, p in zip(["A_nat_bitwise", "B_ctor_and_field", "C1_nonempty_choice", "C2_iff_propext"], c_paths):
      mm = compare_against_base(base_parsed, parse_ndjson_full(p))
      chk = run_checkers(lean_bin, p, td)
      assert len(mm) > 0, f"BaseKernelPrims pin failed to catch {label}"
      assert chk["con_ron"]["rc"] != 0
      assert chk["nanoda"]["rc"] == 0  # confirms nanoda_bin 0.4.19 accepts all 4!
      controls[label] = {"base_pin_mismatches": mm, "checkers": chk}

    out_obj = {"base_kernel_prims": audit, "negative_controls": controls}
    print(json.dumps(out_obj, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(out_obj, indent=2))


if __name__ == "__main__":
  main()
