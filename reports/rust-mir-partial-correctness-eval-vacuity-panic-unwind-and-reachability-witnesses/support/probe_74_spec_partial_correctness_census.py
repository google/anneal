#!/usr/bin/env python3
"""Standalone 74-spec partial-correctness, panic/unwind, fuel-boundedness, and
anti-vacuity closure audit across:
  - 19 google/zerocopy production specs (`zerocopy/proofs/`)
  - 55 google/anneal compilable fixture/corpus/asset specs (all 56 `*Spec*.lean`
    under `tests/`, `trusted/cargo-anneal/assets/`, and
    `tools/anneal-statement/tests/fixtures/` minus the intentional negative
    elaboration fixture `spec_unknown_ident_rejected/Spec.lean`).

Also optionally compiles and verifies `RealSafeContractDivergenceProbe.lean`
against the target `google/anneal` checkout's `Trusted.MirSemantics` using
Lean v4.35.0 (`-DElab.async=false`), `leanexport 3.1.0`, and `con-ron --verified`.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile


EVAL_CONSTS = {
    "Trusted.MirSemantics.Behavior",
    "Trusted.MirSemantics.BehaviorV2",
    "Trusted.MirSemantics.BehaviorTbWith",
    "Trusted.MirSemantics.BehaviorAtChoices",
    "Trusted.MirSemantics.ReachesResult",
    "Trusted.MirSemantics.ReachesResultV2",
    "Trusted.MirSemantics.Reaches",
    "Trusted.MirSemantics.ReachesV2",
    "Trusted.MirSemantics.Step",
    "Trusted.MirSemantics.StepV2",
    "Trusted.MirSemantics.WellFormed",
    "Trusted.MirSemantics.WellFormedV2",
    "Trusted.MirSemantics.Diverges",
    "Trusted.MirSemantics.DivergesV2",
    "Trusted.MirSemantics.SatisfiesPost",
    "Trusted.MirSemantics.SatisfiesPostV2",
    "Trusted.MirSemantics.SatisfiesSafeContractV2",
    "Trusted.MirSemantics.BodySatisfiesSafeContractV2",
    "Trusted.MirSemantics.BodyContractSatisfied",
    "Trusted.MirSemantics.evalStep",
    "Trusted.MirSemantics.evalStepV2",
    "Anneal.MirWp.wpProg",
    "Anneal.MirWp.execProg",
    "Anneal.MirWp.execProgV2",
    "Anneal.Framework.StepWp.wpStepPred",
    "Anneal.Framework.StepWp.wlpStepPred",
}


def run_cmd(cmd, runner=None, **kwargs):
  full = ([runner] + cmd) if runner else cmd
  return subprocess.run(full, **kwargs)


def build_trusted_lib(src_root: pathlib.Path, out_root: pathlib.Path, lean_bin: pathlib.Path, runner: str | None):
  out_root.mkdir(parents=True, exist_ok=True)
  lean_lib = lean_bin.parent / "lib/lean"
  files = {}
  root_trusted = src_root / "Trusted.lean"
  if root_trusted.exists():
    files["Trusted"] = root_trusted
  for p in (src_root / "Trusted").rglob("*.lean"):
    if any("Cpp" in part for part in p.parts):
      continue
    rel = p.relative_to(src_root).with_suffix("")
    files[".".join(rel.parts)] = p
  deps = {}
  for mod, p in files.items():
    imps = re.findall(
        r"^(?:public\s+|meta\s+)?import\s+([A-Za-z0-9_.]+)",
        p.read_text(encoding="utf-8"),
        re.M,
    )
    deps[mod] = [i for i in imps if i in files]
  order, seen = [], set()

  def visit(m):
    if m in seen:
      return
    seen.add(m)
    for d in deps[m]:
      visit(d)
    order.append(m)

  for m in sorted(files):
    visit(m)

  env = os.environ.copy()
  env["LEAN_PATH"] = f"{out_root}:{lean_lib}"
  for mod in order:
    p = files[mod]
    olean = out_root / (mod.replace(".", "/") + ".olean")
    if olean.exists() and olean.stat().st_mtime >= p.stat().st_mtime:
      continue
    olean.parent.mkdir(parents=True, exist_ok=True)
    r = run_cmd(
        [str(lean_bin / "lean"), "-DElab.async=false", "-R", str(src_root), "-o", str(olean), str(p)],
        runner=runner,
        env=env,
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
      raise RuntimeError(f"Failed building {mod}:\n{r.stdout}\n{r.stderr}")


def load_ndjson(path: pathlib.Path):
  names = {0: ()}
  levels = {0: ("zero",)}
  exprs = {}
  decls = {}
  with open(path, "r", encoding="utf-8") as f:
    for line in f:
      obj = json.loads(line)
      if "in" in obj:
        idx = obj["in"]
        if "str" in obj:
          names[idx] = names[obj["str"]["pre"]] + (obj["str"]["str"],)
        elif "num" in obj:
          names[idx] = names[obj["num"]["pre"]] + (str(obj["num"]["i"]),)
      elif "il" in obj:
        idx = obj["il"]
        for k in ("succ", "max", "imax", "param"):
          if k in obj:
            levels[idx] = (k, obj[k])
            break
      elif "ie" in obj:
        idx = obj["ie"]
        for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"):
          if k in obj:
            exprs[idx] = (k, obj[k])
            break
      else:
        for k in ("def", "thm", "axiom", "opaque", "quot", "inductive", "ctor", "rec"):
          if k in obj:
            val = obj[k]
            if k == "inductive":
              for it in val["types"]:
                decls[".".join(names[it["name"]])] = ("inductive", it)
              for ct in val.get("ctors", []):
                decls[".".join(names[ct["name"]])] = ("ctor", ct)
              for rc in val.get("recs", []):
                decls[".".join(names[rc["name"]])] = ("rec", rc)
            else:
              decls[".".join(names[val["name"]])] = (k, val)
            break
  return names, levels, exprs, decls


def get_spine(exprs, idx):
  args, cur = [], idx
  while exprs[cur][0] == "app":
    args.append(exprs[cur][1]["arg"])
    cur = exprs[cur][1]["fn"]
  args.reverse()
  return cur, args


def const_name(names, exprs, idx):
  if exprs[idx][0] == "const":
    return ".".join(names[exprs[idx][1]["name"]])
  return None


def find_eval_in_expr_cone(names, exprs, decls, root_idx, ns_prefix):
  found, seen_e, seen_d = set(), set(), set()

  def walk(idx):
    if idx in seen_e:
      return
    seen_e.add(idx)
    k, v = exprs[idx]
    if k == "const":
      cn = ".".join(names[v["name"]])
      if cn in EVAL_CONSTS:
        found.add(cn)
      elif cn.startswith(ns_prefix) and cn not in seen_d and cn in decls and decls[cn][0] == "def":
        seen_d.add(cn)
        walk(decls[cn][1]["value"])
    elif k == "app":
      walk(v["fn"])
      walk(v["arg"])
    elif k in ("lam", "forallE"):
      walk(v["type"])
      walk(v["body"])
    elif k == "letE":
      walk(v["type"])
      walk(v["value"])
      walk(v["body"])
    elif k == "proj":
      walk(v["struct"])
    elif k == "mdata":
      walk(v["expr"])

  walk(root_idx)
  return sorted(found)


def expr_is_behavior_atom(names, exprs, decls, idx, ns_prefix, depth=0):
  if depth > 6:
    return False
  hd, _ = get_spine(exprs, idx)
  cn = const_name(names, exprs, hd)
  if cn in ("Trusted.MirSemantics.Behavior", "Trusted.MirSemantics.BehaviorV2"):
    return True
  if cn and cn.startswith(ns_prefix) and cn in decls and decls[cn][0] == "def":
    body = decls[cn][1]["value"]
    while exprs[body][0] == "lam":
      body = exprs[body][1]["body"]
    return expr_is_behavior_atom(names, exprs, decls, body, ns_prefix, depth + 1)
  return False


def discover_and_export_74(zc_repo: pathlib.Path, an_repo: pathlib.Path, lean_bin: pathlib.Path, work_root: pathlib.Path, runner: str | None):
  zc_lib = work_root / "trusted_zc"
  an_lib = work_root / "trusted_an"
  build_trusted_lib(zc_repo / "anneal/trusted/lean", zc_lib, lean_bin, runner)
  build_trusted_lib(an_repo / "trusted/lean", an_lib, lean_bin, runner)

  specs = []
  for pkg in sorted((zc_repo / "zerocopy/proofs").iterdir()):
    if pkg.is_dir():
      for p in sorted(pkg.rglob("*.lean")):
        if p.name == "Spec.lean" or "Specs" in p.parts:
          specs.append(("zc", pkg.name, p, zc_repo, zc_lib))

  an_candidates = sorted(
      list((an_repo / "tests").rglob("*Spec*.lean"))
      + list((an_repo / "trusted/cargo-anneal/assets").rglob("*Spec*.lean"))
      + list((an_repo / "tools/anneal-statement/tests/fixtures").rglob("*Spec*.lean"))
  )
  for p in an_candidates:
    if ".lake" in p.parts or "target" in p.parts or "spec_unknown_ident_rejected" in str(p):
      continue
    rel_id = str(p.relative_to(an_repo).with_suffix("")).replace("/", "__")
    specs.append(("an", rel_id, p, an_repo, an_lib))

  lean_lib = lean_bin.parent / "lib/lean"
  out_dir = work_root / "ndjson"
  out_dir.mkdir(parents=True, exist_ok=True)

  def compile_one(item):
    repo_tag, spec_id, path, repo_root, tlib = item
    work = work_root / f"work_{repo_tag}_{spec_id}"
    work.mkdir(parents=True, exist_ok=True)
    txt = path.read_text(encoding="utf-8")
    ns_m = re.search(r"^namespace\s+([^\n]+)", txt, re.M)
    ns = ns_m.group(1).strip().replace("«", "").replace("»", "") if ns_m else "Spec"
    target_decl = f"{ns}.specs"

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{work}:{tlib}:{lean_lib}"

    if "import Endianness" in txt:
      sib = path.parent / "Endianness.lean"
      shutil.copy2(sib, work / "Endianness.lean")
      sib_olean = work / "Endianness.olean"
      if not sib_olean.exists():
        rs = run_cmd(
            [str(lean_bin / "lean"), "-DElab.async=false", "-R", str(work), "-o", str(sib_olean), str(work / "Endianness.lean")],
            runner=runner, env=env, capture_output=True, text=True,
        )
        if rs.returncode != 0:
          raise RuntimeError(f"Endianness failed:\n{rs.stdout}\n{rs.stderr}")

    mod_name = f"SpecMod_{repo_tag}_{re.sub(r'[^A-Za-z0-9_]', '_', spec_id)}"
    src = work / f"{mod_name}.lean"
    shutil.copy2(path, src)
    olean = work / f"{mod_name}.olean"
    nd = out_dir / f"{repo_tag}__{spec_id}.ndjson"

    r = run_cmd(
        [str(lean_bin / "lean"), "-DElab.async=false", "-R", str(work), "-o", str(olean), str(src)],
        runner=runner, env=env, capture_output=True, text=True,
    )
    if r.returncode != 0:
      raise RuntimeError(f"lean failed for {repo_tag}/{spec_id}:\n{r.stdout}\n{r.stderr}")
    with open(nd, "w", encoding="utf-8") as outf:
      r2 = run_cmd(
          [str(lean_bin / "leanexport"), mod_name, "--", target_decl],
          runner=runner, env=env, stdout=outf, stderr=subprocess.PIPE, text=True,
      )
    if r2.returncode != 0:
      raise RuntimeError(f"leanexport failed for {repo_tag}/{spec_id}:\n{r2.stderr}")

    return {
        "repo": repo_tag,
        "id": spec_id,
        "rel": str(path.relative_to(repo_root)),
        "path": str(path),
        "target": target_decl,
        "ndjson": str(nd),
    }

  with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    manifest = list(ex.map(compile_one, specs))
  return manifest, an_lib


def audit_spec(m_item):
  names, levels, exprs, decls = load_ndjson(pathlib.Path(m_item["ndjson"]))
  ns_prefix = m_item["target"].rsplit(".", 1)[0] + "."
  spec_decls = {dn: decls[dn] for dn in decls if dn.startswith(ns_prefix)}
  txt = pathlib.Path(m_item["path"]).read_text(encoding="utf-8")

  direct_consts, seen_c = set(), set()

  def collect_consts(idx):
    if idx in seen_c:
      return
    seen_c.add(idx)
    k, v = exprs[idx]
    if k == "const":
      direct_consts.add(".".join(names[v["name"]]))
    elif k == "app":
      collect_consts(v["fn"])
      collect_consts(v["arg"])
    elif k in ("lam", "forallE"):
      collect_consts(v["type"])
      collect_consts(v["body"])
    elif k == "letE":
      collect_consts(v["type"])
      collect_consts(v["value"])
      collect_consts(v["body"])
    elif k == "proj":
      collect_consts(v["struct"])
    elif k == "mdata":
      collect_consts(v["expr"])

  for _, dv in spec_decls.values():
    if "type" in dv:
      collect_consts(dv["type"])
    if "value" in dv:
      collect_consts(dv["value"])

  th, ta = get_spine(exprs, decls[m_item["target"]][1]["value"])
  top_head = const_name(names, exprs, th) or exprs[th][0]
  is_sorry = "sorryAx" in direct_consts
  is_safety_only = False
  if top_head in ("Trusted.MirSemantics.Specs.mk", "Trusted.MirSemantics.SpecsV2.mk") and len(ta) >= 2:
    pe = ta[1]
    if exprs[pe][0] == "lam":
      bh, _ = get_spine(exprs, exprs[pe][1]["body"])
      if const_name(names, exprs, bh) == "True":
        is_safety_only = True

  beh_patterns, seen_bp = set(), set()

  def walk_beh(idx, in_ex=False, in_not=False, depth=0):
    if depth > 60:
      return
    key = (idx, in_ex, in_not)
    if key in seen_bp:
      return
    seen_bp.add(key)
    k, v = exprs[idx]
    if k == "lam":
      walk_beh(v["body"], in_ex, in_not, depth + 1)
    elif k == "letE":
      walk_beh(v["value"], in_ex, in_not, depth + 1)
      walk_beh(v["body"], in_ex, in_not, depth + 1)
    elif k == "forallE":
      dh, _ = get_spine(exprs, v["type"])
      if const_name(names, exprs, dh) in ("Trusted.MirSemantics.Behavior", "Trusted.MirSemantics.BehaviorV2"):
        beh_patterns.add("implication_from_Behavior")
      walk_beh(v["type"], in_ex, in_not, depth + 1)
      walk_beh(v["body"], in_ex, in_not, depth + 1)
    elif k in ("app", "const"):
      hd, ar = get_spine(exprs, idx)
      cn = const_name(names, exprs, hd)
      if cn in ("Trusted.MirSemantics.Behavior", "Trusted.MirSemantics.BehaviorV2"):
        beh_patterns.add("negated_Behavior" if in_not else ("existential_Behavior" if in_ex else "direct_positive_Behavior"))
        return
      if cn == "Not" and ar:
        walk_beh(ar[0], in_ex, True, depth + 1)
        return
      if cn == "Exists" and len(ar) >= 2:
        walk_beh(ar[1], True, in_not, depth + 1)
        return
      for a in ar:
        walk_beh(a, in_ex, in_not, depth + 1)

  for _, dv in spec_decls.values():
    if "value" in dv:
      walk_beh(dv["value"])

  naive_eval_hits, hyper_eval_hits = [], []
  seen_w, seen_dw = set(), set()

  def flatten_and(idx):
    hd, ar = get_spine(exprs, idx)
    if const_name(names, exprs, hd) == "And" and len(ar) == 2:
      return flatten_and(ar[0]) + flatten_and(ar[1])
    return [idx]

  def walk_posts(idx, depth=0):
    if depth > 60 or idx in seen_w:
      return
    seen_w.add(idx)
    k, v = exprs[idx]
    if k in ("lam", "letE"):
      walk_posts(v["body"], depth + 1)
      return
    if k == "forallE":
      dh, _ = get_spine(exprs, v["type"])
      if const_name(names, exprs, dh) in ("Trusted.MirSemantics.Behavior", "Trusted.MirSemantics.BehaviorV2"):
        hits = find_eval_in_expr_cone(names, exprs, decls, v["body"], ns_prefix)
        if hits:
          naive_eval_hits.append(("imp_Behavior", hits))
          hyper_eval_hits.append(("imp_Behavior", hits))
        return
      walk_posts(v["body"], depth + 1)
      return
    hd, ar = get_spine(exprs, idx)
    cn = const_name(names, exprs, hd)
    if not cn:
      return
    if cn in ("Trusted.MirSemantics.SatisfiesPost", "Trusted.MirSemantics.SatisfiesPostV2") and len(ar) >= 3:
      hits = find_eval_in_expr_cone(names, exprs, decls, ar[2], ns_prefix)
      if hits:
        naive_eval_hits.append((cn, hits))
        hyper_eval_hits.append((cn, hits))
      return
    if cn == "Trusted.MirSemantics.SafeContractV2.mk" and len(ar) >= 5:
      for fn_name, f_idx in [("postReturn", ar[2]), ("postAbort", ar[3]), ("postUnwind", ar[4])]:
        hits = find_eval_in_expr_cone(names, exprs, decls, f_idx, ns_prefix)
        if hits:
          naive_eval_hits.append((f"SafeContractV2.{fn_name}", hits))
          hyper_eval_hits.append((f"SafeContractV2.{fn_name}", hits))
      return
    if cn == "Trusted.MirSemantics.FnContract.mk" and len(ar) >= 4:
      for fn_name, f_idx in [("postReturn", ar[2]), ("postUnwind", ar[3])]:
        hits = find_eval_in_expr_cone(names, exprs, decls, f_idx, ns_prefix)
        if hits:
          naive_eval_hits.append((f"FnContract.{fn_name}", hits))
          hyper_eval_hits.append((f"FnContract.{fn_name}", hits))
      return
    if cn == "Trusted.Framework.FnContract.mk" and len(ar) >= 5:
      for fn_name, f_idx in [("postReturn", ar[-4]), ("postUnwind", ar[-3]), ("postAbort", ar[-2])]:
        hits = find_eval_in_expr_cone(names, exprs, decls, f_idx, ns_prefix)
        if hits:
          naive_eval_hits.append((f"Framework.FnContract.{fn_name}", hits))
          hyper_eval_hits.append((f"Framework.FnContract.{fn_name}", hits))
      return
    if cn == "Exists" and len(ar) >= 2:
      cur = idx
      while True:
        eh, ea = get_spine(exprs, cur)
        if const_name(names, exprs, eh) == "Exists" and len(ea) >= 2 and exprs[ea[1]][0] == "lam":
          cur = exprs[ea[1]][1]["body"]
        else:
          break
      conjs = flatten_and(cur)
      beh_indices = [i for i, c in enumerate(conjs) if expr_is_behavior_atom(names, exprs, decls, c, ns_prefix)]
      if beh_indices:
        for j, c in enumerate(conjs):
          if j > beh_indices[0]:
            hits = find_eval_in_expr_cone(names, exprs, decls, c, ns_prefix)
            if hits:
              naive_eval_hits.append(("exists_after_first_Behavior", hits))
        for j, c in enumerate(conjs):
          if j not in beh_indices:
            ccn = const_name(names, exprs, get_spine(exprs, c)[0])
            if ccn in ("Trusted.MirSemantics.WellFormed", "Trusted.MirSemantics.WellFormedV2"):
              continue
            if ccn in ("Trusted.MirSemantics.SatisfiesPost", "Trusted.MirSemantics.SatisfiesPostV2"):
              walk_posts(c, depth + 1)
              continue
            hits = find_eval_in_expr_cone(names, exprs, decls, c, ns_prefix)
            if hits:
              hyper_eval_hits.append(("exists_post_conjunct", hits))
        return
      walk_posts(cur, depth + 1)
      return
    if cn in ("And", "Or", "Iff", "Not", "Trusted.MirSemantics.Specs.mk", "Trusted.MirSemantics.SpecsV2.mk",
              "Trusted.MirSemantics.ContractSpecs", "Trusted.MirSemantics.ContractEntry.mk",
              "Trusted.Framework.MirEnvelopeSpec.mk", "Trusted.Framework.VerifiedEntry.mk",
              "List.cons", "Option.some", "ite", "dite"):
      for a in ar:
        walk_posts(a, depth + 1)
      return
    if cn.startswith(ns_prefix) and cn in decls and decls[cn][0] == "def":
      if cn not in seen_dw:
        seen_dw.add(cn)
        walk_posts(decls[cn][1]["value"], depth + 1)
      for a in ar:
        walk_posts(a, depth + 1)
    elif ".match_" in cn:
      for a in ar:
        walk_posts(a, depth + 1)

  walk_posts(decls[m_item["target"]][1]["value"])

  has_safe_contract_v2 = "Trusted.MirSemantics.BodySatisfiesSafeContractV2" in direct_consts
  has_contract_specs = "Trusted.MirSemantics.ContractSpecs" in direct_consts
  has_envelope = top_head == "Trusted.Framework.MirEnvelopeSpec.mk"
  has_beh = any(c in direct_consts for c in ("Trusted.MirSemantics.Behavior", "Trusted.MirSemantics.BehaviorV2"))
  has_sat = any(c in direct_consts for c in ("Trusted.MirSemantics.SatisfiesPost", "Trusted.MirSemantics.SatisfiesPostV2",
                                             "Trusted.MirSemantics.BodySatisfiesSafeContractV2", "Trusted.MirSemantics.ContractSpecs"))
  has_wp = any(tok in c for c in direct_consts for tok in ("wpProg", "execProg", "wlpStep", "wpStep"))
  is_neg_beh = "negated_Behavior" in beh_patterns
  is_structural_only = (not has_beh and not has_sat and not has_envelope and not is_sorry and not is_safety_only)
  is_value_free = (m_item["rel"] == "tests/cargo-anneal/tests/fixtures/starnix/proof/ExecutionSpec.lean")

  if is_sorry:
    cat = "REJECT_SORRY"
  elif is_safety_only:
    cat = "SAFETY_ONLY_TRUE"
  elif is_structural_only:
    cat = "STRUCTURAL_ONLY"
  elif is_neg_beh:
    cat = "INTENTIONAL_DIVERGENCE"
  elif has_safe_contract_v2:
    cat = "PARTIAL_SAFE_CONTRACT_V2"
  elif is_value_free:
    cat = "TERMINATION_ONLY_NO_VALUE_POST"
  else:
    cat = "TOTAL_NORMAL_FUNCTIONAL"

  return {
      "repo": m_item["repo"],
      "rel": m_item["rel"],
      "top_head": top_head,
      "category": cat,
      "uses_wp_directly": has_wp,
      "uses_div": any(c in direct_consts for c in ("Trusted.MirSemantics.Diverges", "Trusted.MirSemantics.DivergesV2")),
      "uses_allow_abort": "allowAbort := true" in txt,
      "naive_eval_in_post_hits": naive_eval_hits,
      "hyper_eval_in_post_hits": hyper_eval_hits,
  }


def verify_real_safecontract_hole(probe_lean: pathlib.Path, an_lib: pathlib.Path, lean_bin: pathlib.Path, work_root: pathlib.Path, runner: str | None):
  lean_lib = lean_bin.parent / "lib/lean"
  env = os.environ.copy()
  env["LEAN_PATH"] = f"{work_root}:{an_lib}:{lean_lib}"
  dst = work_root / "RealSafeContractDivergenceProbe.lean"
  shutil.copy2(probe_lean, dst)
  olean = work_root / "RealSafeContractDivergenceProbe.olean"
  r = run_cmd(
      [str(lean_bin / "lean"), "-DElab.async=false", "-R", str(work_root), "-o", str(olean), str(dst)],
      runner=runner, env=env, capture_output=True, text=True,
  )
  if r.returncode != 0:
    raise RuntimeError(f"RealSafeContractDivergenceProbe failed:\n{r.stdout}\n{r.stderr}")
  axioms = [ln.strip() for ln in r.stdout.splitlines() if "axioms" in ln]
  nd = work_root / "RealSafeContractDivergenceProbe.ndjson"
  with open(nd, "w", encoding="utf-8") as outf:
    r2 = run_cmd(
        [
            str(lean_bin / "leanexport"), "RealSafeContractDivergenceProbe", "--",
            "RealSafeContractDivergenceProbe.real_BodySatisfiesSafeContractV2_vacuous_on_loop",
            "RealSafeContractDivergenceProbe.real_UnitTheoremV2_vacuous_on_loop",
        ],
        runner=runner, env=env, stdout=outf, stderr=subprocess.PIPE, text=True,
    )
  if r2.returncode != 0:
    raise RuntimeError(f"leanexport failed:\n{r2.stderr}")
  r3 = run_cmd(
      [str(lean_bin / "con-ron"), "--verified", "--jobs=4", str(nd)],
      runner=runner, capture_output=True, text=True,
  )
  if r3.returncode != 0:
    raise RuntimeError(f"con-ron --verified failed:\n{r3.stdout}\n{r3.stderr}")
  return {"axioms": axioms, "con_ron_rc": r3.returncode, "con_ron_stdout": r3.stdout.strip()}


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True)
  ap.add_argument("--zerocopy-repo", required=True)
  ap.add_argument("--anneal-repo", required=True)
  ap.add_argument("--lean-runner", default=None)
  ap.add_argument("--json-out", default=None)
  args = ap.parse_args()

  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  zc_repo = pathlib.Path(args.zerocopy_repo).resolve()
  an_repo = pathlib.Path(args.anneal_repo).resolve()
  probe_lean = pathlib.Path(__file__).resolve().parent / "RealSafeContractDivergenceProbe.lean"

  with tempfile.TemporaryDirectory(prefix="census_74_specs_") as td_s:
    td = pathlib.Path(td_s)
    manifest, an_lib = discover_and_export_74(zc_repo, an_repo, lean_bin, td, args.lean_runner)
    rows = [audit_spec(m) for m in manifest]
    real_hole = verify_real_safecontract_hole(probe_lean, an_lib, lean_bin, td, args.lean_runner)

    summary = {
        "total_specs": len(rows),
        "zc_specs": sum(1 for r in rows if r["repo"] == "zc"),
        "an_specs": sum(1 for r in rows if r["repo"] == "an"),
        "top_heads": dict(collections.Counter(r["top_head"] for r in rows)),
        "categories": dict(collections.Counter(r["category"] for r in rows)),
        "uses_wp_directly": sum(1 for r in rows if r["uses_wp_directly"]),
        "c1a_naive_eval_in_post_false_rejects": [r["rel"] for r in rows if r["naive_eval_in_post_hits"]],
        "c1b_hyper_eval_in_post_false_rejects": [r["rel"] for r in rows if r["hyper_eval_in_post_hits"]],
        "real_safecontract_v2_divergence_probe": real_hole,
        "rows": rows,
    }
    print(json.dumps({k: v for k, v in summary.items() if k != "rows"}, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
  main()
