#!/usr/bin/env python3
"""Head-to-head benchmark of three anti-vacuity mechanisms over lean4export 3.1.0 NDJSON:
  (i-a) Pure Rust-style WHNF (delta/beta/zeta/iota/proj) normalizer
  (i-b) WHNF + opaque allowlist (Not/Ne/MirSemantics)
  (ii)  Structured Specification Normal Form + kernel-checked _inhabited (0 WHNF)
  (iii-a) Kernel-Checked Equivalence Witness + surface Post check (0 WHNF)
  (iii-b) Kernel-Checked Equivalence Witness + Prop-position Spec-cone Post check (0 WHNF)
"""
import argparse
import json
import os
import pathlib
import subprocess
import tempfile

SUITE_LEAN = r"""
def Hoare (P Q : Nat → Prop) : Prop := ∀ n : Nat, P n → Q n

structure BoxProp (P : Prop) : Prop where
  val : P

def myImpossiblePred (n : Nat) : Prop := n + 1 = n
def sneakyVacuousPost (_x : Nat) : Prop := ∀ y : Nat, y < 0 → False

opaque MockBehavior : Nat → Nat → Prop
opaque MockDiverges : Nat → Prop
def MockSatisfiesPost (q : Nat) (post : Nat → Prop) : Prop :=
  ∀ out : Nat, MockBehavior q out → post out
def MockReturnsTotal (q : Nat) (ret : Nat) : Prop :=
  MockSatisfiesPost q (fun o => o = ret) ∧ ¬ MockDiverges q ∧ MockBehavior q ret

-- Adversarial vacuous specifications (V01..V13)
def V01_stmt : Prop := ∀ (x : Nat), False → x = x + 1
def V02_stmt : Prop := ∀ (x : Nat), x < 0 → x = x + 1
def V03_stmt : Prop := ∀ (x : { n : Nat // n < 0 }), x.val = x.val + 1

def V04_pre (x : Nat) : Prop := x = x
def V04_post (x : Nat) : Prop := ∀ (y : Nat), y < 0 → x = y
def V04_stmt : Prop := ∀ (x : Nat), V04_pre x → V04_post x
theorem V04_inhabited : ∃ (x : Nat), V04_pre x := ⟨0, rfl⟩
theorem V04_nf : V04_stmt ↔ ∀ (x : Nat), V04_pre x → V04_post x := Iff.rfl

def V05_stmt : Prop := Hoare (fun n => n < 0) (fun n => n = n + 1)
def V06_stmt : Prop := let P : Nat → Prop := fun n => n < 0; ∀ n : Nat, P n → n = n + 1
def V07_stmt : Prop := ∀ (n : Nat), (if true then False else True) → n = n + 1
def V08_stmt : Prop := BoxProp (∀ n : Nat, False → n = n + 1)
def V09_stmt : Prop := ∀ (x : Nat), (∃ y : Nat, y < 0) → x = x + 1

def V10_pre (x : Nat) : Prop := x = 0
def V10_post (x : Nat) : Prop := match x with | 0 => (∀ y : Nat, y < 0 → False) | _ => True
def V10_stmt : Prop := ∀ (x : Nat), V10_pre x → V10_post x
theorem V10_inhabited : ∃ (x : Nat), V10_pre x := ⟨0, rfl⟩
theorem V10_nf : V10_stmt ↔ ∀ (x : Nat), V10_pre x → V10_post x := Iff.rfl

def V11_stmt : Prop := ∀ (n : Nat), myImpossiblePred n → n = 42

def V12_pre (x : Nat) : Prop := x = x
def V12_post (_x : Nat) : Prop := ¬ (¬ True)
def V12_stmt : Prop := ∀ (x : Nat), V12_pre x → V12_post x
theorem V12_inhabited : ∃ (x : Nat), V12_pre x := ⟨0, rfl⟩
theorem V12_nf : V12_stmt ↔ ∀ (x : Nat), V12_pre x → V12_post x := Iff.rfl

def V13_pre (x : Nat) : Prop := x = x
def V13_post (x : Nat) : Prop := sneakyVacuousPost x
def V13_stmt : Prop := ∀ (x : Nat), V13_pre x → V13_post x
theorem V13_inhabited : ∃ (x : Nat), V13_pre x := ⟨0, rfl⟩
theorem V13_nf : V13_stmt ↔ ∀ (x : Nat), V13_pre x → V13_post x := Iff.rfl

-- Honest non-vacuous controls (H01..H07)
def H01_pre (x : Nat) : Prop := x < 10
def H01_post (x : Nat) : Prop := x + 0 = x
def H01_stmt : Prop := ∀ (x : Nat), H01_pre x → H01_post x
theorem H01_inhabited : ∃ (x : Nat), H01_pre x := ⟨0, Nat.zero_lt_succ 9⟩
theorem H01_nf : H01_stmt ↔ ∀ (x : Nat), H01_pre x → H01_post x := Iff.rfl

def H02_pre (x : Nat) : Prop := 0 < x
def H02_post (x : Nat) : Prop := ¬ (x = 0)
def H02_stmt : Prop := ∀ (x : Nat), H02_pre x → H02_post x
theorem H02_inhabited : ∃ (x : Nat), H02_pre x := ⟨1, Nat.zero_lt_succ 0⟩
theorem H02_nf : H02_stmt ↔ ∀ (x : Nat), H02_pre x → H02_post x := Iff.rfl

def H03_pre (x : Nat) : Prop := 0 < x
def H03_post (x : Nat) : Prop := x ≠ 0
def H03_stmt : Prop := ∀ (x : Nat), H03_pre x → H03_post x
theorem H03_inhabited : ∃ (x : Nat), H03_pre x := ⟨1, Nat.zero_lt_succ 0⟩
theorem H03_nf : H03_stmt ↔ ∀ (x : Nat), H03_pre x → H03_post x := Iff.rfl

def H04_pre (x : Nat) : Prop := x < 64
def H04_post (x : Nat) : Prop := MockReturnsTotal x x
def H04_stmt : Prop := ∀ (x : Nat), H04_pre x → H04_post x
theorem H04_inhabited : ∃ (x : Nat), H04_pre x := ⟨0, Nat.zero_lt_succ 63⟩
theorem H04_nf : H04_stmt ↔ ∀ (x : Nat), H04_pre x → H04_post x := Iff.rfl

def H05_pre (x : Nat) : Prop := x < 64
def H05_post (x : Nat) : Prop := ∃ out : Nat, MockBehavior x out ∧ out = x
def H05_stmt : Prop := ∀ (x : Nat), H05_pre x → H05_post x
theorem H05_inhabited : ∃ (x : Nat), H05_pre x := ⟨0, Nat.zero_lt_succ 63⟩
theorem H05_nf : H05_stmt ↔ ∀ (x : Nat), H05_pre x → H05_post x := Iff.rfl

def H06_pre (x : Nat) : Prop := x < 4
def H06_post (x : Nat) : Prop := ∀ i : Nat, i < x → i < 4
def H06_stmt : Prop := ∀ (x : Nat), H06_pre x → H06_post x
theorem H06_inhabited : ∃ (x : Nat) (i : Nat), x < 4 ∧ i < x :=
  ⟨1, 0, ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.zero_lt_succ 0⟩⟩
theorem H06_nf : H06_stmt ↔ ∀ (x : Nat) (i : Nat), (x < 4 ∧ i < x) → i < 4 := by
  constructor
  · intro h x i ⟨hx, hi⟩; exact h x hx i hi
  · intro h x hx i hi; exact h x i ⟨hx, hi⟩

def H07_stmt : Prop := BoxProp (let P := fun x : Nat => x < 10; Hoare P (fun x => x + 0 = x))
theorem H07_inhabited : ∃ (x : Nat), x < 10 := ⟨0, Nat.zero_lt_succ 9⟩
theorem H07_nf : H07_stmt ↔ ∀ (x : Nat), x < 10 → x + 0 = x :=
  ⟨fun ⟨h⟩ => h, fun h => ⟨h⟩⟩
"""

ATOMIC_VALUE_PREDS = frozenset([
    "Eq", "Ne", "LE.le", "LT.lt", "GT.gt", "GE.ge", "Nat.le", "Nat.lt",
    "MockBehavior", "MockDiverges", "MockSatisfiesPost", "MockReturnsTotal",
])


def load_ndjson(path):
  names = {0: ()}
  levels = {0: ("zero",)}
  exprs = {}
  decls = {}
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
        for k in ("bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"):
          if k in obj:
            exprs[obj["ie"]] = (k, obj[k])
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
  return names, levels, exprs, decls


def to_tree(exprs, names, idx, memo=None):
  if memo is None:
    memo = {}
  if idx in memo:
    return memo[idx]
  k, v = exprs[idx]
  if k == "bvar":
    r = ("bvar", v)
  elif k == "sort":
    r = ("sort", v)
  elif k == "const":
    r = ("const", ".".join(names[v["name"]]))
  elif k == "app":
    r = ("app", to_tree(exprs, names, v["fn"], memo), to_tree(exprs, names, v["arg"], memo))
  elif k in ("lam", "forallE"):
    r = (k, to_tree(exprs, names, v["type"], memo), to_tree(exprs, names, v["body"], memo))
  elif k == "letE":
    r = ("letE", to_tree(exprs, names, v["type"], memo), to_tree(exprs, names, v["value"], memo), to_tree(exprs, names, v["body"], memo))
  elif k == "proj":
    r = ("proj", ".".join(names[v["typeName"]]), v["idx"], to_tree(exprs, names, v["struct"], memo))
  elif k == "natVal":
    r = ("natVal", int(v))
  elif k == "strVal":
    r = ("strVal", v)
  elif k == "mdata":
    r = to_tree(exprs, names, v["expr"], memo)
  else:
    r = (k, v)
  memo[idx] = r
  return r


def shift(e, delta, cutoff=0):
  k = e[0]
  if k == "bvar":
    return ("bvar", e[1] + delta) if e[1] >= cutoff else e
  if k in ("sort", "const", "natVal", "strVal"):
    return e
  if k == "app":
    return ("app", shift(e[1], delta, cutoff), shift(e[2], delta, cutoff))
  if k in ("lam", "forallE"):
    return (k, shift(e[1], delta, cutoff), shift(e[2], delta, cutoff + 1))
  if k == "letE":
    return ("letE", shift(e[1], delta, cutoff), shift(e[2], delta, cutoff), shift(e[3], delta, cutoff + 1))
  if k == "proj":
    return ("proj", e[1], e[2], shift(e[3], delta, cutoff))
  return e


def subst(e, val, idx=0):
  k = e[0]
  if k == "bvar":
    if e[1] == idx:
      return shift(val, idx)
    if e[1] > idx:
      return ("bvar", e[1] - 1)
    return e
  if k in ("sort", "const", "natVal", "strVal"):
    return e
  if k == "app":
    return ("app", subst(e[1], val, idx), subst(e[2], val, idx))
  if k in ("lam", "forallE"):
    return (k, subst(e[1], val, idx), subst(e[2], val, idx + 1))
  if k == "letE":
    return ("letE", subst(e[1], val, idx), subst(e[2], val, idx), subst(e[3], val, idx + 1))
  if k == "proj":
    return ("proj", e[1], e[2], subst(e[3], val, idx))
  return e


def bvar0_free(e, depth=0):
  k = e[0]
  if k == "bvar":
    return e[1] == depth
  if k == "app":
    return bvar0_free(e[1], depth) or bvar0_free(e[2], depth)
  if k in ("lam", "forallE"):
    return bvar0_free(e[1], depth) or bvar0_free(e[2], depth + 1)
  if k == "letE":
    return bvar0_free(e[1], depth) or bvar0_free(e[2], depth) or bvar0_free(e[3], depth + 1)
  if k == "proj":
    return bvar0_free(e[3], depth)
  return False


def get_app_spine(e):
  args = []
  cur = e
  while cur[0] == "app":
    args.append(cur[2])
    cur = cur[1]
  args.reverse()
  return cur, args


def mk_apps(fn, args):
  cur = fn
  for a in args:
    cur = ("app", cur, a)
  return cur


class WhnfNormalizer:
  def __init__(self, names, exprs, decls, opaque_whitelist=frozenset()):
    self.names = names
    self.exprs = exprs
    self.decls = decls
    self.opaque_whitelist = opaque_whitelist
    self.memo = {}

  def whnf(self, e, fuel=200):
    for _ in range(fuel):
      if e[0] == "letE":
        e = subst(e[3], e[2], 0)
        continue
      if e[0] == "proj":
        st = self.whnf(e[3], fuel - 1)
        head, args = get_app_spine(st)
        if head[0] == "const" and head[1] in self.decls and self.decls[head[1]][0] == "ctor":
          ctor = self.decls[head[1]][1]
          fidx = ctor["numParams"] + e[2]
          if fidx < len(args):
            e = args[fidx]
            continue
        return ("proj", e[1], e[2], st)
      head, args = get_app_spine(e)
      if head[0] == "lam" and args:
        e = mk_apps(subst(head[2], args[0], 0), args[1:])
        continue
      if head[0] == "letE":
        e = mk_apps(subst(head[3], head[2], 0), args)
        continue
      if head[0] == "const" and head[1] in self.decls:
        dk, dv = self.decls[head[1]]
        if dk == "def" and head[1] not in self.opaque_whitelist:
          e = mk_apps(to_tree(self.exprs, self.names, dv["value"], self.memo), args)
          continue
        if dk == "rec":
          mpos = dv["numParams"] + dv["numMotives"] + dv["numMinors"] + dv["numIndices"]
          if mpos < len(args):
            major = self.whnf(args[mpos], fuel - 1)
            if major[0] == "natVal":
              major = ("const", "Nat.zero") if major[1] == 0 else ("app", ("const", "Nat.succ"), ("natVal", major[1] - 1))
            mhead, margs = get_app_spine(major)
            if mhead[0] == "const":
              for rule in dv["rules"]:
                if ".".join(self.names[rule["ctor"]]) == mhead[1]:
                  np, nf = dv["numParams"], rule["nfields"]
                  if len(margs) >= np + nf:
                    rhs = to_tree(self.exprs, self.names, rule["rhs"], self.memo)
                    e = mk_apps(rhs, args[: dv["numParams"] + dv["numMotives"] + dv["numMinors"]] + margs[np : np + nf] + args[mpos + 1 :])
                    break
              else:
                break
              continue
      break
    return e


def check_whnf(norm, root_expr):
  e = norm.whnf(root_expr)
  head, args = get_app_spine(e)
  if head[0] == "const" and head[1] in norm.decls and norm.decls[head[1]][0] == "ind":
    ind = norm.decls[head[1]][1]
    if len(ind["ctors"]) == 1 and len(args) == 1 and head[1] not in ("Eq", "Exists", "And", "Iff", "True"):
      e = norm.whnf(args[0])
  cur = e
  while True:
    cur = norm.whnf(cur)
    if cur[0] == "forallE":
      dom = norm.whnf(cur[1])
      dh, da = get_app_spine(dom)
      if dh in (("const", "False"), ("const", "Empty")):
        return False
      if dh == ("const", "Subtype") and len(da) >= 2:
        pred = norm.whnf(da[1])
        if pred[0] == "lam" and get_app_spine(norm.whnf(pred[2]))[0] == ("const", "False"):
          return False
      cur = cur[2]
    else:
      break
  if get_app_spine(cur)[0] == ("const", "False"):
    return False

  def walk_prop(node, depth=0):
    if depth > 25:
      return False
    n = norm.whnf(node)
    if n[0] == "forallE":
      return True
    nh, na = get_app_spine(n)
    if nh[0] == "const" and nh[1] in ("And", "Or"):
      return any(walk_prop(a, depth + 1) for a in na)
    if nh == ("const", "Exists") and len(na) >= 2:
      return walk_prop(na[1][2] if na[1][0] == "lam" else na[1], depth + 1)
    return False

  return not walk_prop(cur)


def check_struct_nf(names, exprs, decls, cid):
  pre_n, post_n, stmt_n, inh_n = f"{cid}_pre", f"{cid}_post", f"{cid}_stmt", f"{cid}_inhabited"
  if any(k not in decls for k in (pre_n, post_n, stmt_n)) or inh_n not in decls or decls[inh_n][0] != "thm":
    return False
  inh_ty = to_tree(exprs, names, decls[inh_n][1]["type"])
  h, a = get_app_spine(inh_ty)
  if h != ("const", "Exists") or len(a) != 2:
    return False
  if not (a[1] == ("const", pre_n) or (a[1][0] == "lam" and a[1][2] == ("app", ("const", pre_n), ("bvar", 0)))):
    return False
  sv = to_tree(exprs, names, decls[stmt_n][1]["value"])
  if sv[0] != "forallE" or sv[2][0] != "forallE":
    return False
  return sv[2][1] == ("app", ("const", pre_n), ("bvar", 0)) and get_app_spine(sv[2][2])[0] == ("const", post_n)


def returns_prop_or_motive(exprs, levels, type_idx):
  cur = type_idx
  for _ in range(100):
    k, v = exprs[cur]
    if k == "forallE":
      cur = v["body"]
    elif k == "sort":
      return v == 0 or levels[v][0] == "param"
    elif k == "app":
      h = cur
      while exprs[h][0] == "app":
        h = exprs[h][1]["fn"]
      return exprs[h][0] == "bvar"
    else:
      return False
  return False


def check_equiv_witness(names, levels, exprs, decls, cid, spec_defs, walk_cone=True):
  stmt_n, nf_n, inh_n = f"{cid}_stmt", f"{cid}_nf", f"{cid}_inhabited"
  if stmt_n not in decls or nf_n not in decls or inh_n not in decls:
    return False
  if decls[nf_n][0] != "thm" or decls[inh_n][0] != "thm":
    return False
  nf_ty = to_tree(exprs, names, decls[nf_n][1]["type"])
  h, a = get_app_spine(nf_ty)
  if h != ("const", "Iff") or len(a) != 2 or a[0] != ("const", stmt_n):
    return False
  var_tys, cur = [], a[1]
  while cur[0] == "forallE":
    if not bvar0_free(cur[2], 0):
      hyp, post = cur[1], cur[2]
      break
    var_tys.append(cur[1])
    cur = cur[2]
  else:
    return False
  cur_i = to_tree(exprs, names, decls[inh_n][1]["type"])
  for vt in var_tys:
    ih, ia = get_app_spine(cur_i)
    if ih != ("const", "Exists") or len(ia) != 2 or ia[0] != vt or ia[1][0] != "lam" or ia[1][1] != vt:
      return False
    cur_i = ia[1][2]
  if cur_i != hyp:
    return False

  visited = set()

  def walk_prop(e, inside_not=False):
    k = e[0]
    if k == "forallE":
      return False
    if k == "letE":
      return (walk_prop(e[2], inside_not) if e[1] == ("sort", 0) else True) and walk_prop(e[3], inside_not)
    if k == "lam":
      return walk_prop(e[2], inside_not)
    if k == "app":
      hd, ar = get_app_spine(e)
      if hd[0] == "const":
        cn = hd[1]
        if cn in ATOMIC_VALUE_PREDS:
          return True
        if cn == "Not":
          return (not inside_not) and (walk_prop(ar[0], True) if ar else True)
        if cn in ("And", "Or", "Iff"):
          return all(walk_prop(x, inside_not) for x in ar)
        if cn == "Exists":
          return walk_prop(ar[1], inside_not) if len(ar) >= 2 else True
        if cn in ("ite", "dite"):
          return all(walk_prop(br, inside_not) for br in ar[3:])
        if walk_cone and cn in spec_defs and cn in decls and decls[cn][0] == "def":
          dv = decls[cn][1]
          if returns_prop_or_motive(exprs, levels, dv["type"]):
            if cn not in visited and ".match_" not in cn:
              visited.add(cn)
              if not walk_prop(to_tree(exprs, names, dv["value"]), inside_not):
                return False
            for x in ar:
              if x[0] in ("forallE", "lam") or (x[0] == "app" and get_app_spine(x)[0][0] == "const" and get_app_spine(x)[0][1] in ("Not", "And", "Or", "Exists")):
                if not walk_prop(x, inside_not):
                  return False
          return True
        return True
      return walk_prop(hd, inside_not)
    if k == "const" and walk_cone and e[1] in spec_defs and e[1] in decls and decls[e[1]][0] == "def":
      dv = decls[e[1]][1]
      if returns_prop_or_motive(exprs, levels, dv["type"]) and e[1] not in visited:
        visited.add(e[1])
        return walk_prop(to_tree(exprs, names, dv["value"]), inside_not)
    return True

  return walk_prop(post)


def main():
  ap = argparse.ArgumentParser()
  ap.add_argument("--toolchain-bin", required=True)
  ap.add_argument("--json-out")
  args = ap.parse_args()
  lean_bin = pathlib.Path(args.toolchain_bin).resolve()
  lean_lib = lean_bin.parent / "lib/lean"

  with tempfile.TemporaryDirectory(prefix="anti_vacuity_probe_") as td:
    td = pathlib.Path(td)
    env = os.environ.copy()
    env["LEAN_PATH"] = f"{td}:{lean_lib}"
    (td / "VacuitySuite.lean").write_text(SUITE_LEAN)
    r = subprocess.run([str(lean_bin / "lean"), "-R", str(td), "-o", str(td / "VacuitySuite.olean"), str(td / "VacuitySuite.lean")], env=env, capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr

    targets = []
    cids = [f"V{i:02d}" for i in range(1, 14)] + [f"H{i:02d}" for i in range(1, 8)]
    for c in cids:
      targets.append(f"{c}_stmt")
      if c in ("V04", "V10", "V12", "V13", "H01", "H02", "H03", "H04", "H05", "H06"):
        targets.extend([f"{c}_pre", f"{c}_post", f"{c}_inhabited", f"{c}_nf"])
      elif c == "H07":
        targets.extend([f"{c}_inhabited", f"{c}_nf"])

    nd = td / "VacuitySuite.ndjson"
    with open(nd, "w") as outf:
      r2 = subprocess.run([str(lean_bin / "leanexport"), "VacuitySuite", "--"] + targets, env=env, stdout=outf, stderr=subprocess.PIPE, text=True)
    assert r2.returncode == 0, r2.stderr

    names, levels, exprs, decls = load_ndjson(nd)
    spec_defs = {n for n in decls if n.startswith(("V", "H", "Hoare", "BoxProp", "myImpossible", "sneaky"))}
    w_pure = WhnfNormalizer(names, exprs, decls, frozenset())
    w_allow = WhnfNormalizer(names, exprs, decls, frozenset(["Not", "Ne", "MockSatisfiesPost", "MockDiverges"]))

    summary = {k: {"vacuous_caught": 0, "honest_passed": 0} for k in ("whnf_pure", "whnf_allow", "struct_nf", "equiv_surf", "equiv_prop_cone")}
    rows = []
    for c in cids:
      is_vac = c.startswith("V")
      st = to_tree(exprs, names, decls[f"{c}_stmt"][1]["value"])
      res = {
          "whnf_pure": check_whnf(w_pure, st),
          "whnf_allow": check_whnf(w_allow, st),
          "struct_nf": check_struct_nf(names, exprs, decls, c),
          "equiv_surf": check_equiv_witness(names, levels, exprs, decls, c, spec_defs, walk_cone=False),
          "equiv_prop_cone": check_equiv_witness(names, levels, exprs, decls, c, spec_defs, walk_cone=True),
      }
      for k, accepted in res.items():
        if is_vac and not accepted:
          summary[k]["vacuous_caught"] += 1
        elif (not is_vac) and accepted:
          summary[k]["honest_passed"] += 1
      rows.append({"id": c, "vacuous": is_vac, "accepted": res})

    assert summary["equiv_prop_cone"]["vacuous_caught"] == 13
    assert summary["equiv_prop_cone"]["honest_passed"] == 7
    out_obj = {"summary": summary, "rows": rows}
    print(json.dumps(summary, indent=2))
    if args.json_out:
      pathlib.Path(args.json_out).write_text(json.dumps(out_obj, indent=2))


if __name__ == "__main__":
  main()
