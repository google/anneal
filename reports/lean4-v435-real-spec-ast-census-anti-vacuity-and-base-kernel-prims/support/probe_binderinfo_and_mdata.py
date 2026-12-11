#!/usr/bin/env python3
"""Standalone probe reproducing lean4export 3.1.0 BinderInfo/binderName hash-consing
divergence and Expr.mdata stripping vs. --export-mdata checker rejection.
"""
import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile


def run_cmd(cmd, env=None, stdout_path=None):
  if stdout_path:
    with open(stdout_path, "w") as f:
      r = subprocess.run(cmd, env=env, stdout=f, stderr=subprocess.PIPE, text=True)
    return r.returncode, "", r.stderr
  r = subprocess.run(cmd, env=env, capture_output=True, text=True)
  return r.returncode, r.stdout, r.stderr


def parse_ndjson(path):
  names = {0: ()}
  levels = {0: ("zero",)}
  exprs = {}
  decls = {}
  mdata_count = 0
  with open(path) as f:
    for line in f:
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
        for k in (
            "bvar",
            "sort",
            "const",
            "app",
            "lam",
            "forallE",
            "letE",
            "proj",
            "natVal",
            "strVal",
            "mdata",
        ):
          if k in obj:
            exprs[obj["ie"]] = (k, obj[k])
            if k == "mdata":
              mdata_count += 1
            break
      else:
        for k in ("axiom", "def", "thm", "opaque", "quot"):
          if k in obj:
            decls[".".join(names[obj[k]["name"]])] = (k, obj[k])
        if "inductive" in obj:
          for t in obj["inductive"]["types"]:
            decls[".".join(names[t["name"]])] = ("ind", t)
          for c in obj["inductive"]["ctors"]:
            decls[".".join(names[c["name"]])] = ("ctor", c)
          for r in obj["inductive"]["recs"]:
            decls[".".join(names[r["name"]])] = ("rec", r)
  return names, levels, exprs, decls, mdata_count


def expr_equal(e1, n1, i1, e2, n2, i2, check_bi=True, check_name=True):
  k1, v1 = e1[i1]
  k2, v2 = e2[i2]
  if k1 != k2:
    return False, f"kind mismatch: {k1} vs {k2}"
  if k1 in ("bvar", "natVal", "strVal", "sort"):
    return (v1 == v2 or k1 == "sort"), ""
  if k1 == "const":
    return (n1[v1["name"]] == n2[v2["name"]]), "const mismatch"
  if k1 == "app":
    ok, msg = expr_equal(e1, n1, v1["fn"], e2, n2, v2["fn"], check_bi, check_name)
    return (ok, msg) if not ok else expr_equal(e1, n1, v1["arg"], e2, n2, v2["arg"], check_bi, check_name)
  if k1 in ("lam", "forallE"):
    if check_bi and v1["binderInfo"] != v2["binderInfo"]:
      return False, f"binderInfo mismatch: {v1['binderInfo']} vs {v2['binderInfo']}"
    if check_name and n1[v1["name"]] != n2[v2["name"]]:
      return False, f"binderName mismatch: {n1[v1['name']]} vs {n2[v2['name']]}"
    ok, msg = expr_equal(e1, n1, v1["type"], e2, n2, v2["type"], check_bi, check_name)
    return (ok, msg) if not ok else expr_equal(e1, n1, v1["body"], e2, n2, v2["body"], check_bi, check_name)
  if k1 == "proj":
    if n1[v1["typeName"]] != n2[v2["typeName"]] or v1["idx"] != v2["idx"]:
      return False, "proj mismatch"
    return expr_equal(e1, n1, v1["struct"], e2, n2, v2["struct"], check_bi, check_name)
  return True, ""


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True, help="Path to Lean v4.35.0 bin directory")
  ap.add_argument("--json-out", help="Optional JSON output path")
  args = ap.parse_args()

  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"

  with tempfile.TemporaryDirectory(prefix="binder_mdata_probe_") as td:
    td = pathlib.Path(td)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"

    (td / "SpecMod.lean").write_text(
        """
class DummyNat where
  val : Nat

def SpecClaim : Prop := ∀ (x : Nat), x = x
def SpecInstType : Prop := ∀ (d : DummyNat), d.val = d.val
"""
    )

    (td / "ProofMod.lean").write_text(
        """
import SpecMod

theorem helper_implicit : ∀ {y : Nat}, y = y := fun {_} => rfl
theorem target_thm : ∀ (x : Nat), x = x := by
  intro x
  exact @helper_implicit x

theorem helper_inst : ∀ [inst : DummyNat], inst.val = inst.val := fun [_] => rfl
theorem target_inst : ∀ (d : DummyNat), d.val = d.val := by
  intro d
  exact @helper_inst d

theorem helper_strict : ∀ ⦃s : Nat⦄, s = s := fun ⦃_⦄ => rfl
theorem target_strict : ∀ (x : Nat), x = x := by
  intro x
  exact @helper_strict x

-- Match + cases tactic leaves Expr.mdata (`borrowed`) in the kernel environment.
def idMatch (x : Nat) : Nat := match x with | 0 => 0 | n + 1 => n + 1
theorem mdata_thm (x : Nat) : idMatch x = x := by
  cases x with
  | zero => rfl
  | succ n => simp [idMatch]
"""
    )

    for m in ("SpecMod", "ProofMod"):
      rc, out, err = run_cmd(
          [str(lean_bin / "lean"), "-R", str(td), "-o", str(td / f"{m}.olean"), str(td / f"{m}.lean")],
          env=env,
      )
      assert rc == 0, f"lean failed on {m}: {out}\n{err}"

    exports = {}
    for tag, cli in [
        ("spec", ["SpecMod", "--", "SpecClaim", "SpecInstType"]),
        ("proof_implicit", ["ProofMod", "--", "target_thm"]),
        ("proof_inst", ["ProofMod", "--", "target_inst"]),
        ("proof_strict", ["ProofMod", "--", "target_strict"]),
        ("mdata_default", ["ProofMod", "--", "mdata_thm"]),
        ("mdata_flag", ["--export-mdata", "ProofMod", "--", "mdata_thm"]),
    ]:
      p = td / f"{tag}.ndjson"
      rc, _, err = run_cmd([str(lean_bin / "leanexport")] + cli, env=env, stdout_path=p)
      assert rc == 0, f"leanexport {tag} failed: {err}"
      exports[tag] = parse_ndjson(p) + (p,)

    sn, _, se, sd, _, _ = exports["spec"]
    results = {"binder_divergence": {}, "mdata_check": {}}

    for tag, thm_name, spec_const in [
        ("proof_implicit", "target_thm", "SpecClaim"),
        ("proof_inst", "target_inst", "SpecInstType"),
        ("proof_strict", "target_strict", "SpecClaim"),
    ]:
      pn, _, pe, pd, _, _ = exports[tag]
      s_idx = sd[spec_const][1]["value"]
      p_idx = pd[thm_name][1]["type"]
      ok_strict, msg_strict = expr_equal(se, sn, s_idx, pe, pn, p_idx, True, True)
      ok_eqv, _ = expr_equal(se, sn, s_idx, pe, pn, p_idx, False, False)
      results["binder_divergence"][tag] = {
          "spec_binder_info": se[s_idx][1]["binderInfo"],
          "proof_binder_info": pe[p_idx][1]["binderInfo"],
          "spec_binder_name": ".".join(sn[se[s_idx][1]["name"]]),
          "proof_binder_name": ".".join(pn[pe[p_idx][1]["name"]]),
          "expr_equal_passes": ok_strict,
          "expr_equal_msg": msg_strict,
          "expr_eqv_passes": ok_eqv,
      }
      assert not ok_strict and ok_eqv

    for tag in ("mdata_default", "mdata_flag"):
      _, _, _, _, md_cnt, p = exports[tag]
      rc_cr, out_cr, err_cr = run_cmd([str(lean_bin / "con-ron"), "--verified", str(p)])
      cfg = td / f"{tag}.nanoda.json"
      cfg.write_text(
          json.dumps(
              {
                  "export_file_path": str(p),
                  "use_stdin": False,
                  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                  "unpermitted_axiom_hard_error": True,
                  "nat_extension": True,
                  "string_extension": True,
                  "print_success_message": True,
              }
          )
      )
      rc_na, out_na, err_na = run_cmd([str(lean_bin / "nanoda_bin"), str(cfg)])
      results["mdata_check"][tag] = {
          "mdata_records": md_cnt,
          "con_ron_rc": rc_cr,
          "con_ron_msg": (out_cr + err_cr).strip()[:120],
          "nanoda_rc": rc_na,
          "nanoda_msg": (out_na + err_na).strip()[:120],
      }

    assert results["mdata_check"]["mdata_default"]["mdata_records"] == 0
    assert results["mdata_check"]["mdata_default"]["con_ron_rc"] == 0
    assert results["mdata_check"]["mdata_default"]["nanoda_rc"] == 0
    assert results["mdata_check"]["mdata_flag"]["mdata_records"] > 0
    assert results["mdata_check"]["mdata_flag"]["con_ron_rc"] == 3
    assert results["mdata_check"]["mdata_flag"]["nanoda_rc"] == 101

    print(json.dumps(results, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
  main()
