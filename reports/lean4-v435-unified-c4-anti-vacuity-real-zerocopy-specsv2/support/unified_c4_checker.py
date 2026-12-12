#!/usr/bin/env python3
"""Unified sound anti-vacuity checker operating directly over lean4export 3.1.0 NDJSON.

Closes all known structural, semantic-smuggling, and wrapper-hiding anti-vacuity bypasses
with zero WHNF (bounded DAG beta-zeta-delta unfolding of spec-local transparent defs only):
  1. Bounded DAG beta-zeta-delta unfolding of BOTH Pre and Post spec-local transparent defs
  2. Configurable spec-local Prop inductive/structure policy: 'ban' (recommended default;
     breaks 0/74 real zerocopy + anneal specs) vs 'peel' (transparently peels 1-ctor Prop
     structures and audits multi-ctor Prop inductives)
  3. Dual Pre + Post operational-semantics smuggling scan (Behavior/BehaviorV2/Step/StepV2/
     Reaches*/WellFormed*/SatisfiesPost*/Diverges*/wpMir/evalStep*/initState*/target fn)
  4. Unwind & Abort effect-mask / postUnwind / postAbort non-triviality + witness obligations
  5. Polarity-aware Prop-position checks: De Morgan ¬∃, disjunctive ¬A ∨ B / A ∨ True,
     dependent/empty domains (False, Empty, PEmpty, Fin 0, empty Subtype, uninhabited
     implicit/instImplicit binders), per-clause compound-conjunction decomposition (P → Q1 ∧ Q2),
     double negation, self-implication, and syntactic arithmetic contradictions
  6. Three-tier epistemic separation:
       Tier 1: In-TCB decidable structural/syntactic checks (zero WHNF, pure NDJSON)
       Tier 2: Constructive in-kernel witnesses (_inhabited, _post_falsifiable/_non_trivial,
               _unwind_witness) verified by external kernel + Expr.eqv shape check
       Tier 3: Irreducibly human-reviewed semantic intent (partial domain collapse)
"""

import argparse
import glob
import json
import os
import sys
import time
from collections import Counter

# ---------------------------------------------------------------------------
# Algebraic Name & Level helpers (NEVER dot-joined strings for identity!)
# ---------------------------------------------------------------------------

def nt(s):
    return tuple(("s", p) for p in s.split(".")) if s else ()

def nt_str(t):
    return ".".join(str(v) for _, v in t)

def norm_level(lv):
    """Normalize closed universe Level expressions (exact max/imax rules)."""
    tag = lv[0]
    if tag == "zero" or tag == "param":
        return lv
    if tag == "succ":
        return ("succ", norm_level(lv[1]))
    if tag == "max":
        a, b = norm_level(lv[1]), norm_level(lv[2])
        if a == b:
            return a
        if a == ("zero",):
            return b
        if b == ("zero",):
            return a
        if a[0] == "succ" and b[0] == "succ":
            return ("succ", norm_level(("max", a[1], b[1])))
        return ("max", a, b)
    if tag == "imax":
        a, b = norm_level(lv[1]), norm_level(lv[2])
        if b == ("zero",):
            return ("zero",)
        if b[0] == "succ":
            return norm_level(("max", a, b))
        if a == b:
            return a
        return ("imax", a, b)
    return lv

def level_is_zero(lv):
    return norm_level(lv) == ("zero",)

# ---------------------------------------------------------------------------
# Constants taxonomy
# ---------------------------------------------------------------------------

BANNED_AXIOMS = {
    nt("sorryAx"),
    nt("Lean.ofReduceBool"),
    nt("Lean.ofReduceNat"),
    nt("Lean.trustCompiler"),
    nt("Lean.reduceBool"),
    nt("Lean.reduceNat"),
}

# Operational-semantics predicates that MUST NEVER appear in Pre (Eval-in-Pre smuggling)
# or in unguarded negative/antecedent positions in Post (except canonical ¬ Diverges*).
OPERATIONAL_PREDS = {
    nt("Trusted.MirSemantics.Behavior"),
    nt("Trusted.MirSemantics.BehaviorV2"),
    nt("Trusted.MirSemantics.BehaviorAtChoices"),
    nt("Trusted.MirSemantics.Step"),
    nt("Trusted.MirSemantics.StepV2"),
    nt("Trusted.MirSemantics.Reaches"),
    nt("Trusted.MirSemantics.ReachesV2"),
    nt("Trusted.MirSemantics.ReachesResult"),
    nt("Trusted.MirSemantics.ReachesResultV2"),
    nt("Trusted.MirSemantics.ReachesAtChoices"),
    nt("Trusted.MirSemantics.ReachesResultAtChoices"),
    nt("Trusted.MirSemantics.WellFormed"),
    nt("Trusted.MirSemantics.WellFormedV2"),
    nt("Trusted.MirSemantics.SatisfiesPost"),
    nt("Trusted.MirSemantics.SatisfiesPostV2"),
    nt("Trusted.MirSemantics.Diverges"),
    nt("Trusted.MirSemantics.DivergesV2"),
    nt("Trusted.MirSemantics.DivergesAtChoices"),
    nt("Trusted.MirSemantics.evalStep"),
    nt("Trusted.MirSemantics.evalStepV2"),
    nt("Trusted.MirSemantics.evalStepV2Choice"),
    nt("Trusted.MirSemantics.initState"),
    nt("Trusted.MirSemantics.initStateV2"),
    nt("Trusted.MirSemantics.wpMir"),
    # Generic/fixture operational names used in standalone/adversarial tests
    nt("Eval"), nt("wpMir"), nt("wpMirMock"), nt("MockBehavior"), nt("StepV2"),
    nt("Behavior"), nt("BehaviorV2"), nt("Diverges"), nt("DivergesV2"),
    nt("SatisfiesPost"), nt("SatisfiesPostV2"), nt("WellFormed"), nt("WellFormedV2"),
}

DIVERGES_PREDS = {
    nt("Trusted.MirSemantics.Diverges"),
    nt("Trusted.MirSemantics.DivergesV2"),
    nt("Trusted.MirSemantics.DivergesAtChoices"),
    nt("Diverges"), nt("DivergesV2"),
}

# Spec bundle constructors and contract wrapper heads we structurally unpack
SPEC_BUNDLE_CTORS = {
    nt("Trusted.MirSemantics.Specs.mk"),
    nt("Trusted.MirSemantics.SpecsV2.mk"),
    nt("Trusted.MirSemantics.SafeContractV2.mk"),
    nt("Trusted.MirSemantics.EffectMaskV2.mk"),
    nt("Trusted.MirSemantics.FnContract.mk"),
    nt("Trusted.MirSemantics.ContractEffects.mk"),
    nt("Trusted.Framework.MirEnvelopeSpec.mk"),
    nt("Trusted.Framework.MirVerifiedEntry.mk"),
    nt("Trusted.Framework.EntryContract.mk"),
    nt("Trusted.Framework.EffectFlags.mk"),
}

SPEC_BUNDLE_TYPES = {
    nt("Trusted.MirSemantics.Specs"),
    nt("Trusted.MirSemantics.SpecsV2"),
    nt("Trusted.MirSemantics.SafeContractV2"),
    nt("Trusted.MirSemantics.EffectMaskV2"),
    nt("Trusted.MirSemantics.FnContract"),
    nt("Trusted.Framework.MirEnvelopeSpec"),
}

TRANSPARENT_TRUSTED_WRAPPERS = {
    nt("Trusted.MirSemantics.ContractSpecs"),
    nt("Trusted.MirSemantics.ContractSpecs.toSpecs"),
    nt("Trusted.MirSemantics.specsFromContracts"),
    nt("Trusted.MirSemantics.EffectMaskV2.noAbort"),
    nt("Trusted.MirSemantics.ProgramVerified"),
    nt("Trusted.MirSemantics.ProgramVerifiedV2"),
    nt("Trusted.MirSemantics.UnitTheorem"),
    nt("Trusted.MirSemantics.UnitTheoremV2"),
    nt("Trusted.MirSemantics.CrateTheorem"),
    nt("Trusted.MirSemantics.CrateTheoremV2"),
    nt("Trusted.Framework.Bridge.UnitEnvelopeTheorem"),
    nt("Trusted.Framework.Bridge.UnitEnvelopeTheoremV2"),
}

EMPTY_TYPE_NAMES = {
    nt("False"), nt("Empty"), nt("PEmpty"),
}

# ---------------------------------------------------------------------------
# In-memory Expr representation (hash-consed tuples for fast DAG memoization)
# ---------------------------------------------------------------------------
# ('bvar', idx)
# ('sort', norm_level)
# ('const', name_tuple, tuple_of_norm_levels)
# ('app', fn, arg)
# ('lam', name_tuple, bi, ty, body)
# ('forallE', name_tuple, bi, ty, body)
# ('letE', name_tuple, ty, val, body)
# ('proj', type_name_tuple, idx, struct_expr)
# ('natVal', int_val)
# ('strVal', str_val)
# ('fvar', uid, name_tuple, ty_expr)  # local binder opened during peeling

class NdjsonEnv:
    def __init__(self, path):
        self.path = path
        self.names = {0: ()}
        self.levels = {0: ("zero",)}
        self.raw_exprs = {}
        self.decls = {}  # name_tuple -> dict
        self.ind_blocks = {}  # ind_name -> dict(types, ctors, recs)
        self._expr_cache = {}
        self._load(path)

    def _load(self, path):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                if "in" in obj:
                    idx = obj["in"]
                    if "str" in obj:
                        self.names[idx] = self.names[obj["str"]["pre"]] + (("s", obj["str"]["str"]),)
                    elif "num" in obj:
                        self.names[idx] = self.names[obj["num"]["pre"]] + (("n", obj["num"]["i"]),)
                elif "il" in obj:
                    idx = obj["il"]
                    if "succ" in obj:
                        self.levels[idx] = norm_level(("succ", self.levels[obj["succ"]]))
                    elif "max" in obj:
                        self.levels[idx] = norm_level(("max", self.levels[obj["max"][0]], self.levels[obj["max"][1]]))
                    elif "imax" in obj:
                        self.levels[idx] = norm_level(("imax", self.levels[obj["imax"][0]], self.levels[obj["imax"][1]]))
                    elif "param" in obj:
                        self.levels[idx] = ("param", self.names[obj["param"]])
                elif "ie" in obj:
                    self.raw_exprs[obj["ie"]] = obj
                elif "inductive" in obj:
                    ind = obj["inductive"]
                    ctors_info = []
                    for c in ind.get("ctors", []):
                        cnm = self.names[c["name"]]
                        cinfo = {
                            "kind": "ctor", "name": cnm, "induct": self.names[c["induct"]],
                            "cidx": c["cidx"], "numParams": c["numParams"], "numFields": c["numFields"],
                            "type_eid": c["type"], "levelParams": [self.names[x] for x in c["levelParams"]],
                        }
                        self.decls[cnm] = cinfo
                        ctors_info.append(cinfo)
                    for r in ind.get("recs", []):
                        rnm = self.names[r["name"]]
                        self.decls[rnm] = {
                            "kind": "rec", "name": rnm, "type_eid": r["type"],
                            "levelParams": [self.names[x] for x in r["levelParams"]],
                            "numParams": r["numParams"], "numIndices": r["numIndices"],
                            "numMotives": r["numMotives"], "numMinors": r["numMinors"],
                        }
                    for t in ind.get("types", []):
                        tnm = self.names[t["name"]]
                        tinfo = {
                            "kind": "ind", "name": tnm, "type_eid": t["type"],
                            "levelParams": [self.names[x] for x in t["levelParams"]],
                            "numParams": t["numParams"], "numIndices": t["numIndices"],
                            "isRec": t["isRec"], "ctors": [self.names[c] for c in t["ctors"]],
                        }
                        self.decls[tnm] = tinfo
                        self.ind_blocks[tnm] = tinfo
                else:
                    for kind in ("axiom", "def", "thm", "opaque", "quot"):
                        if kind in obj:
                            d = obj[kind]
                            nm = self.names[d["name"]]
                            self.decls[nm] = {
                                "kind": kind, "name": nm, "type_eid": d["type"],
                                "value_eid": d.get("value"),
                                "levelParams": [self.names[x] for x in d.get("levelParams", [])],
                            }
                            break

    def expr(self, eid):
        if eid in self._expr_cache:
            return self._expr_cache[eid]
        # Iterative conversion to handle deep DAGs safely
        stack = [(eid, False)]
        while stack:
            cur, vis = stack.pop()
            if cur in self._expr_cache:
                continue
            e = self.raw_exprs[cur]
            if not vis:
                stack.append((cur, True))
                if "app" in e:
                    stack.append((e["app"]["fn"], False))
                    stack.append((e["app"]["arg"], False))
                elif "lam" in e:
                    stack.append((e["lam"]["type"], False))
                    stack.append((e["lam"]["body"], False))
                elif "forallE" in e:
                    stack.append((e["forallE"]["type"], False))
                    stack.append((e["forallE"]["body"], False))
                elif "letE" in e:
                    stack.append((e["letE"]["type"], False))
                    stack.append((e["letE"]["value"], False))
                    stack.append((e["letE"]["body"], False))
                elif "proj" in e:
                    stack.append((e["proj"]["struct"], False))
                elif "mdata" in e:
                    stack.append((e["mdata"]["expr"], False))
            else:
                if "bvar" in e:
                    val = ("bvar", e["bvar"])
                elif "sort" in e:
                    val = ("sort", self.levels[e["sort"]])
                elif "const" in e:
                    c = e["const"]
                    val = ("const", self.names[c["name"]], tuple(self.levels[u] for u in c["us"]))
                elif "app" in e:
                    val = ("app", self._expr_cache[e["app"]["fn"]], self._expr_cache[e["app"]["arg"]])
                elif "lam" in e:
                    l = e["lam"]
                    val = ("lam", self.names[l["name"]], l["binderInfo"],
                           self._expr_cache[l["type"]], self._expr_cache[l["body"]])
                elif "forallE" in e:
                    fe = e["forallE"]
                    val = ("forallE", self.names[fe["name"]], fe["binderInfo"],
                           self._expr_cache[fe["type"]], self._expr_cache[fe["body"]])
                elif "letE" in e:
                    le = e["letE"]
                    val = ("letE", self.names[le["name"]],
                           self._expr_cache[le["type"]], self._expr_cache[le["value"]],
                           self._expr_cache[le["body"]])
                elif "proj" in e:
                    pr = e["proj"]
                    val = ("proj", self.names[pr["typeName"]], pr["idx"],
                           self._expr_cache[pr["struct"]])
                elif "natVal" in e:
                    val = ("natVal", int(e["natVal"]))
                elif "strVal" in e:
                    val = ("strVal", e["strVal"])
                elif "mdata" in e:
                    val = self._expr_cache[e["mdata"]["expr"]]
                else:
                    raise ValueError(f"Unknown expr node: {e}")
                self._expr_cache[cur] = val
        return self._expr_cache[eid]

    def decl_type(self, nm):
        return self.expr(self.decls[nm]["type_eid"])

    def decl_value(self, nm):
        vid = self.decls[nm].get("value_eid")
        return self.expr(vid) if vid is not None else None

# ---------------------------------------------------------------------------
# Expr operations: head/args, de Bruijn instantiation, level substitution, Eqv
# ---------------------------------------------------------------------------

def get_app_fn_args(e):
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

def subst_level(lv, lmap):
    if not lmap:
        return lv
    tag = lv[0]
    if tag == "zero":
        return lv
    if tag == "param":
        return lmap.get(lv[1], lv)
    if tag == "succ":
        return norm_level(("succ", subst_level(lv[1], lmap)))
    if tag in ("max", "imax"):
        return norm_level((tag, subst_level(lv[1], lmap), subst_level(lv[2], lmap)))
    return lv

def subst_expr_levels(e, lmap, memo=None):
    if not lmap:
        return e
    if memo is None:
        memo = {}
    if e in memo:
        return memo[e]
    tag = e[0]
    if tag in ("bvar", "natVal", "strVal", "fvar"):
        res = e
    elif tag == "sort":
        res = ("sort", subst_level(e[1], lmap))
    elif tag == "const":
        res = ("const", e[1], tuple(subst_level(u, lmap) for u in e[2]))
    elif tag == "app":
        res = ("app", subst_expr_levels(e[1], lmap, memo), subst_expr_levels(e[2], lmap, memo))
    elif tag in ("lam", "forallE"):
        res = (tag, e[1], e[2], subst_expr_levels(e[3], lmap, memo), subst_expr_levels(e[4], lmap, memo))
    elif tag == "letE":
        res = ("letE", e[1], subst_expr_levels(e[2], lmap, memo),
               subst_expr_levels(e[3], lmap, memo), subst_expr_levels(e[4], lmap, memo))
    elif tag == "proj":
        res = ("proj", e[1], e[2], subst_expr_levels(e[3], lmap, memo))
    else:
        res = e
    memo[e] = res
    return res

def instantiate1(e, val, depth=0, memo=None):
    """Replace bvar(depth) with val (closed w.r.t. bvars above depth), shifting higher bvars down by 1."""
    if memo is None:
        memo = {}
    key = (e, depth)
    if key in memo:
        return memo[key]
    tag = e[0]
    if tag == "bvar":
        idx = e[1]
        if idx == depth:
            res = val
        elif idx > depth:
            res = ("bvar", idx - 1)
        else:
            res = e
    elif tag in ("sort", "const", "natVal", "strVal", "fvar"):
        res = e
    elif tag == "app":
        res = ("app", instantiate1(e[1], val, depth, memo), instantiate1(e[2], val, depth, memo))
    elif tag in ("lam", "forallE"):
        res = (tag, e[1], e[2], instantiate1(e[3], val, depth, memo), instantiate1(e[4], val, depth + 1, memo))
    elif tag == "letE":
        res = ("letE", e[1], instantiate1(e[2], val, depth, memo),
               instantiate1(e[3], val, depth, memo), instantiate1(e[4], val, depth + 1, memo))
    elif tag == "proj":
        res = ("proj", e[1], e[2], instantiate1(e[3], val, depth, memo))
    else:
        res = e
    memo[key] = res
    return res

def expr_eqv(a, b, memo=None):
    """Alpha-equivalence (Expr.eqv: ignores binderName & binderInfo)."""
    if a == b:
        return True
    if a[0] != b[0]:
        return False
    if memo is None:
        memo = {}
    key = (id(a), id(b))
    if key in memo:
        return memo[key]
    tag = a[0]
    if tag in ("bvar", "sort", "natVal", "strVal"):
        res = (a == b)
    elif tag == "const":
        res = (a[1] == b[1] and a[2] == b[2])
    elif tag == "fvar":
        res = (a[1] == b[1])
    elif tag == "app":
        res = expr_eqv(a[1], b[1], memo) and expr_eqv(a[2], b[2], memo)
    elif tag in ("lam", "forallE"):
        res = expr_eqv(a[3], b[3], memo) and expr_eqv(a[4], b[4], memo)
    elif tag == "letE":
        res = expr_eqv(a[2], b[2], memo) and expr_eqv(a[3], b[3], memo) and expr_eqv(a[4], b[4], memo)
    elif tag == "proj":
        res = (a[1] == b[1] and a[2] == b[2] and expr_eqv(a[3], b[3], memo))
    else:
        res = False
    memo[key] = res
    return res

def collect_consts_in_expr(e):
    out = set()
    seen = set()
    stack = [e]
    while stack:
        cur = stack.pop()
        cid = id(cur)
        if cid in seen:
            continue
        seen.add(cid)
        tag = cur[0]
        if tag == "const":
            out.add(cur[1])
        elif tag == "app":
            stack.append(cur[1]); stack.append(cur[2])
        elif tag in ("lam", "forallE"):
            stack.append(cur[3]); stack.append(cur[4])
        elif tag == "letE":
            stack.append(cur[2]); stack.append(cur[3]); stack.append(cur[4])
        elif tag == "proj":
            out.add(cur[1]); stack.append(cur[3])
        elif tag == "fvar":
            stack.append(cur[3])
    return out

def eval_nat_lit(e):
    """Evaluate syntactic Nat literal / OfNat.ofNat / Nat.zero / Nat.succ without WHNF."""
    if e[0] == "natVal":
        return e[1]
    fn, args = get_app_fn_args(e)
    if fn[0] == "const":
        nm = fn[1]
        if nm == nt("Nat.zero") and not args:
            return 0
        if nm == nt("Nat.succ") and len(args) == 1:
            v = eval_nat_lit(args[0])
            return (v + 1) if v is not None else None
        if nm == nt("OfNat.ofNat") and len(args) >= 2:
            return eval_nat_lit(args[1])
    return None

def eval_bool_lit(e):
    fn, args = get_app_fn_args(e)
    if fn[0] == "const" and not args:
        if fn[1] == nt("Bool.true"):
            return True
        if fn[1] == nt("Bool.false"):
            return False
    return None

# ---------------------------------------------------------------------------
# Unified C4 Anti-Vacuity Checker
# ---------------------------------------------------------------------------

class UnifiedC4Checker:
    def __init__(self, env, spec_prefixes, prop_inductive_policy="ban",
                 target_fn_names=None, safety_only_mode=False,
                 require_witnesses=False, max_unfold_steps=3000):
        assert prop_inductive_policy in ("ban", "peel")
        self.env = env
        self.spec_prefixes = list(spec_prefixes)
        self.prop_inductive_policy = prop_inductive_policy
        self.target_fn_names = set(target_fn_names or ())
        self.safety_only_mode = safety_only_mode
        self.require_witnesses = require_witnesses
        self.max_unfold_steps = max_unfold_steps
        self.unfold_steps = 0
        self.fvar_counter = 0

        self.findings = []       # list of dict(code, tier, severity, detail)
        self.clauses_audited = 0
        self.forall_peeled = 0
        self.unwind_obligations = []
        self.abort_obligations = []
        self.spec_local_prop_inds = []
        self.spec_local_decls = set()
        for nm in env.decls:
            if self.is_spec_local(nm):
                self.spec_local_decls.add(nm)

    def add_finding(self, code, detail, tier="tier1_tcb_decidable", severity="REJECT"):
        self.findings.append({"code": code, "tier": tier, "severity": severity, "detail": detail})

    def is_spec_local(self, nm):
        for p in self.spec_prefixes:
            if len(nm) >= len(p) and nm[:len(p)] == p:
                return True
        return False

    def is_prop_type(self, ty_expr):
        """Sort-based check whether `ty_expr : Sort 0` (closed universe Level normalization)."""
        # Check codomain sort of a type expression or classify its sort!
        # Given a binder domain D, is D : Sort 0 (Prop)?
        # We compute `infer_sort(D)` cheaply using declared types & imax rules!
        s = self.infer_sort(ty_expr, {})
        return s is not None and level_is_zero(s)

    def return_sort_of_type(self, ty_expr):
        """Return the final Sort level of a Pi telescope `∀ ..., Sort u`."""
        cur = ty_expr
        while cur[0] == "forallE":
            cur = cur[4]
        if cur[0] == "sort":
            return cur[1]
        return None

    def infer_sort(self, e, fvar_types, depth=0):
        """Lightweight sort inference for Prop vs Type classification (zero WHNF, closed imax)."""
        if depth > 40:
            return None
        tag = e[0]
        if tag == "sort":
            return norm_level(("succ", e[1]))
        if tag == "forallE":
            s_dom = self.infer_sort(e[3], fvar_types, depth + 1)
            # Open body with dummy fvar
            fv = ("fvar", -1 - depth, e[1], e[3])
            body_open = instantiate1(e[4], fv)
            s_bod = self.infer_sort(body_open, fvar_types, depth + 1)
            if s_bod is None:
                return None
            if level_is_zero(s_bod):
                return ("zero",)
            if s_dom is None:
                return ("succ", ("zero",))
            return norm_level(("imax", s_dom, s_bod))
        if tag == "letE":
            body_sub = instantiate1(e[4], e[3])
            return self.infer_sort(body_sub, fvar_types, depth + 1)
        if tag == "fvar":
            # fvar has type e[3]; if e[3] is Sort u, then fvar's sort is u
            ty = e[3]
            if ty[0] == "sort":
                return ty[1]
            return None
        if tag == "const":
            nm, us = e[1], e[2]
            if nm in self.env.decls:
                d = self.env.decls[nm]
                ty = self.env.decl_type(nm)
                lmap = dict(zip(d.get("levelParams", []), us))
                ty = subst_expr_levels(ty, lmap)
                if ty[0] == "sort":
                    return ty[1]
            return None
        if tag == "app":
            fn, args = get_app_fn_args(e)
            if fn[0] == "const":
                nm, us = fn[1], fn[2]
                if nm in (nt("And"), nt("Or"), nt("Not"), nt("Eq"), nt("HEq"), nt("Iff"),
                          nt("Exists"), nt("Nonempty"), nt("True"), nt("False"), nt("Ne"),
                          nt("LE.le"), nt("LT.lt"), nt("Membership.mem")):
                    return ("zero",)
                if nm in self.env.decls:
                    d = self.env.decls[nm]
                    ty = self.env.decl_type(nm)
                    lmap = dict(zip(d.get("levelParams", []), us))
                    ty = subst_expr_levels(ty, lmap)
                    # Strip len(args) Pis; if remaining is Sort u, return u
                    cur = ty
                    for a in args:
                        if cur[0] == "forallE":
                            cur = instantiate1(cur[4], a)
                        else:
                            break
                    if cur[0] == "sort":
                        return cur[1]
                    # For motive-polymorphic matchers/ite/dite: if first arg is motive -> Sort u, result has type Sort u!
                    if nm in (nt("ite"), nt("dite")) and len(args) >= 1:
                        if args[0][0] == "sort":
                            return args[0][1]
                        return self.infer_sort(args[0], fvar_types, depth + 1)
                    # Check if a matcher returns motive applied to scrutinees (motive = fun ... => Sort u)
                    mfn, _ = get_app_fn_args(cur)
                    while mfn[0] == "lam":
                        mfn = mfn[4]
                    if mfn[0] == "sort":
                        return mfn[1]
            elif fn[0] == "lam":
                cur = fn
                for a in args:
                    if cur[0] == "lam":
                        cur = instantiate1(cur[4], a)
                    else:
                        break
                return self.infer_sort(cur, fvar_types, depth + 1)
            return None
        return None

    def fresh_fvar(self, name_t, ty_expr):
        self.fvar_counter += 1
        return ("fvar", self.fvar_counter, name_t, ty_expr)

    # -----------------------------------------------------------------------
    # Bounded DAG beta-zeta-delta unfolding (NO iota/Nat.rec WHNF!)
    # -----------------------------------------------------------------------

    def is_unfoldable_def(self, nm):
        if nm in OPERATIONAL_PREDS or nm in BANNED_AXIOMS:
            return False
        if nm not in self.env.decls:
            return False
        d = self.env.decls[nm]
        if d["kind"] != "def" or d.get("value_eid") is None:
            return False
        # Do NOT unfold matcher auxiliaries into raw casesOn/rec trees unless needed;
        # we handle *.match_* and *._sparseCasesOn_* structurally by branch inspection!
        last = nm[-1][1] if nm and nm[-1][0] == "s" else ""
        if last.startswith("match_") or last.startswith("_sparseCasesOn_"):
            return False
        if self.is_spec_local(nm):
            return True
        if nm in TRANSPARENT_TRUSTED_WRAPPERS:
            return True
        # Also unfold standard sugar aliases like Ne / Not? Keep Not & Ne recognized directly!
        return False

    def unfold_head(self, e, seen_defs=None):
        """Bounded head beta-zeta-delta + struct-proj reduction on spec-local defs & bundles."""
        if seen_defs is None:
            seen_defs = frozenset()
        cur = e
        steps = 0
        while steps < 80 and self.unfold_steps < self.max_unfold_steps:
            steps += 1
            tag = cur[0]
            if tag == "letE":
                self.unfold_steps += 1
                cur = instantiate1(cur[4], cur[3])
                continue
            if tag == "proj":
                tname, idx, st = cur[1], cur[2], cur[3]
                st_u = self.unfold_head(st, seen_defs)
                sfn, sargs = get_app_fn_args(st_u)
                if sfn[0] == "const" and sfn[1] in self.env.decls and self.env.decls[sfn[1]]["kind"] == "ctor":
                    cinfo = self.env.decls[sfn[1]]
                    if cinfo["induct"] == tname:
                        field_pos = cinfo["numParams"] + idx
                        if field_pos < len(sargs):
                            self.unfold_steps += 1
                            cur = sargs[field_pos]
                            continue
                break
            fn, args = get_app_fn_args(cur)
            if fn[0] == "lam" and args:
                self.unfold_steps += 1
                body_sub = instantiate1(fn[4], args[0])
                cur = mk_apps(body_sub, args[1:])
                continue
            if fn[0] == "letE":
                self.unfold_steps += 1
                cur = mk_apps(instantiate1(fn[4], fn[3]), args)
                continue
            if fn[0] == "const":
                nm, us = fn[1], fn[2]
                if nm not in seen_defs and self.is_unfoldable_def(nm):
                    d = self.env.decls[nm]
                    val = self.env.decl_value(nm)
                    lmap = dict(zip(d.get("levelParams", []), us))
                    val = subst_expr_levels(val, lmap)
                    self.unfold_steps += 1
                    seen_defs = seen_defs | {nm}
                    cur = mk_apps(val, args)
                    continue
                # Structure field accessor def in Trusted (e.g. Specs.property, SpecsV2.property, Specs.safety)
                if nm in (nt("Trusted.MirSemantics.Specs.property"),
                          nt("Trusted.MirSemantics.Specs.safety"),
                          nt("Trusted.MirSemantics.SpecsV2.property"),
                          nt("Trusted.MirSemantics.SpecsV2.safety"),
                          nt("Trusted.MirSemantics.SafeContractV2.behaviorPre"),
                          nt("Trusted.MirSemantics.SafeContractV2.effects"),
                          nt("Trusted.MirSemantics.SafeContractV2.postReturn"),
                          nt("Trusted.MirSemantics.SafeContractV2.postAbort"),
                          nt("Trusted.MirSemantics.SafeContractV2.postUnwind"),
                          nt("Trusted.MirSemantics.EffectMaskV2.allowAbort"),
                          nt("Trusted.MirSemantics.EffectMaskV2.noUnwind")) and len(args) >= 1:
                    d = self.env.decls[nm]
                    val = self.env.decl_value(nm)
                    if val is not None:
                        lmap = dict(zip(d.get("levelParams", []), us))
                        val = subst_expr_levels(val, lmap)
                        self.unfold_steps += 1
                        cur = mk_apps(val, args)
                        continue
            break
        return cur

    # -----------------------------------------------------------------------
    # Gate A: Global hygiene & spec-local Prop inductive policy
    # -----------------------------------------------------------------------

    def check_global_hygiene(self):
        # 1. Check banned axioms across ENTIRE spec-local cone
        for nm in sorted(self.spec_local_decls):
            d = self.env.decls[nm]
            if d["kind"] == "axiom":
                self.add_finding("spec_local_axiom", f"Spec-local axiom forbidden: {nt_str(nm)}")
            if d["kind"] == "opaque":
                rs = self.return_sort_of_type(self.env.decl_type(nm))
                if rs is not None and level_is_zero(rs):
                    self.add_finding("spec_local_opaque_prop", f"Spec-local opaque Prop forbidden: {nt_str(nm)}")
            if d["kind"] == "ind":
                rs = self.return_sort_of_type(self.env.decl_type(nm))
                is_prop = (rs is not None and level_is_zero(rs))
                if is_prop:
                    info = {"name": nt_str(nm), "num_ctors": len(d["ctors"]),
                            "is_rec": d["isRec"], "ctors": [nt_str(c) for c in d["ctors"]]}
                    self.spec_local_prop_inds.append(info)
                    if self.prop_inductive_policy == "ban":
                        self.add_finding("banned_spec_local_prop_inductive",
                                         f"Spec-local Prop inductive/structure banned: {nt_str(nm)} (ctors={len(d['ctors'])})")
            # Scan direct constants in type and value for banned axioms
            refs = collect_consts_in_expr(self.env.decl_type(nm))
            val = self.env.decl_value(nm)
            if val is not None:
                refs |= collect_consts_in_expr(val)
            bad = refs & BANNED_AXIOMS
            if bad:
                self.add_finding("banned_axiom_in_spec",
                                 f"{nt_str(nm)} references banned axiom(s): {[nt_str(b) for b in sorted(bad)]}")

        # Also check if sorryAx appears anywhere in the exported decl table
        for b in BANNED_AXIOMS:
            if b in self.env.decls:
                # Check if any spec-local decl transitively reaches it
                if self._spec_reaches_const(b):
                    self.add_finding("banned_axiom_transitive",
                                     f"Spec cone transitively references {nt_str(b)}")

    def _spec_reaches_const(self, target_nm):
        visited = set()
        stack = list(self.spec_local_decls)
        while stack:
            nm = stack.pop()
            if nm in visited or nm not in self.env.decls:
                continue
            visited.add(nm)
            refs = collect_consts_in_expr(self.env.decl_type(nm))
            val = self.env.decl_value(nm)
            if val is not None:
                refs |= collect_consts_in_expr(val)
            if target_nm in refs:
                return True
            for r in refs:
                if r not in visited and r in self.env.decls:
                    stack.append(r)
        return False

    # -----------------------------------------------------------------------
    # Transitive spec-local semantic smuggling scan
    # -----------------------------------------------------------------------

    def find_operational_refs_trans(self, e):
        """Return all operational predicates or target fn refs reachable through e and spec-local defs."""
        found = set()
        seen_defs = set()
        work = list(collect_consts_in_expr(e))
        while work:
            nm = work.pop()
            if nm in OPERATIONAL_PREDS or nm in self.target_fn_names:
                found.add(nm)
            if nm in seen_defs or nm not in self.env.decls:
                continue
            if self.is_spec_local(nm) or nm in TRANSPARENT_TRUSTED_WRAPPERS:
                seen_defs.add(nm)
                val = self.env.decl_value(nm)
                if val is not None:
                    for c in collect_consts_in_expr(val):
                        if c not in seen_defs:
                            work.append(c)
        return found

    # -----------------------------------------------------------------------
    # Gate C: Domain emptiness & Precondition vacuity checks
    # -----------------------------------------------------------------------

    def check_domain_emptiness(self, dom_expr, context_label, binder_info="default"):
        dom = self.unfold_head(dom_expr)
        fn, args = get_app_fn_args(dom)
        if fn[0] == "const":
            nm = fn[1]
            if nm in EMPTY_TYPE_NAMES:
                self.add_finding("empty_binder_domain",
                                 f"{context_label}: binder ({binder_info}) has uninhabited type {nt_str(nm)}")
                return True
            # Fin 0
            if nm == nt("Fin") and len(args) == 1:
                n = eval_nat_lit(self.unfold_head(args[0]))
                if n == 0:
                    self.add_finding("empty_fin_zero_domain",
                                     f"{context_label}: binder ({binder_info}) has empty domain Fin 0")
                    return True
            # Subtype {x // P x} with syntactically unsatisfiable predicate P
            if nm == nt("Subtype") and len(args) == 2:
                pred = self.unfold_head(args[1])
                if pred[0] == "lam":
                    fv = self.fresh_fvar(pred[1], pred[3])
                    pbody = instantiate1(pred[4], fv)
                    if self.check_pre_hyp(pbody, f"{context_label}:Subtype_pred", is_subtype=True):
                        return True
            # Spec-local 0-ctor Prop inductive under 'peel' policy
            if nm in self.ind_blocks_prop() and len(self.env.decls[nm]["ctors"]) == 0:
                self.add_finding("empty_spec_local_prop_ind",
                                 f"{context_label}: binder has 0-constructor spec-local Prop inductive {nt_str(nm)}")
                return True
            # Uninhabited typeclass / wrapper taking empty arg: e.g. Inhabited Empty, Nonempty False
            if nm in (nt("Inhabited"), nt("Nonempty")) and len(args) == 1:
                inner = self.unfold_head(args[0])
                ifn, _ = get_app_fn_args(inner)
                if ifn[0] == "const" and ifn[1] in EMPTY_TYPE_NAMES:
                    self.add_finding("uninhabited_typeclass_binder",
                                     f"{context_label}: uninhabited {binder_info} binder {nt_str(nm)} {nt_str(ifn[1])}")
                    return True
            # Check Eq a b where a, b are distinct literals / constructors (e.g. Eq 0 1, Eq true false)
            if nm == nt("Eq") and len(args) == 3:
                if self._is_syntactic_eq_false(args[1], args[2]):
                    self.add_finding("contradictory_eq_domain",
                                     f"{context_label}: contradictory equality binder")
                    return True
        return False

    def ind_blocks_prop(self):
        res = set()
        for nm, d in self.env.ind_blocks.items():
            if self.is_spec_local(nm):
                rs = self.return_sort_of_type(self.env.decl_type(nm))
                if rs is not None and level_is_zero(rs):
                    res.add(nm)
        return res

    def _is_syntactic_eq_false(self, lhs_e, rhs_e):
        l = self.unfold_head(lhs_e)
        r = self.unfold_head(rhs_e)
        ln, rn = eval_nat_lit(l), eval_nat_lit(r)
        if ln is not None and rn is not None and ln != rn:
            return True
        lb, rb = eval_bool_lit(l), eval_bool_lit(r)
        if lb is not None and rb is not None and lb != rb:
            return True
        # Nat.succ x = x or x = Nat.succ x or x + 1 = x
        if self._is_succ_of(l, r) or self._is_succ_of(r, l):
            return True
        return False

    def _is_succ_of(self, a, b):
        fn, args = get_app_fn_args(a)
        if fn[0] == "const" and fn[1] == nt("Nat.succ") and len(args) == 1 and expr_eqv(args[0], b):
            return True
        if fn[0] == "const" and fn[1] in (nt("HAdd.hAdd"), nt("Nat.add")):
            # HAdd.hAdd α β γ inst x y  or  Nat.add x y
            if fn[1] == nt("HAdd.hAdd") and len(args) == 6:
                x, y = args[4], args[5]
            elif fn[1] == nt("Nat.add") and len(args) == 2:
                x, y = args[0], args[1]
            else:
                return False
            yn = eval_nat_lit(y)
            xn = eval_nat_lit(x)
            if yn is not None and yn > 0 and expr_eqv(x, b):
                return True
            if xn is not None and xn > 0 and expr_eqv(y, b):
                return True
        return False

    def _is_nat_lt_zero(self, e):
        fn, args = get_app_fn_args(e)
        if fn[0] != "const":
            return False
        nm = fn[1]
        # LT.lt Nat instLTNat x 0  or  Nat.lt x 0  or  Nat.le (Nat.succ _) 0
        if nm == nt("LT.lt") and len(args) == 4:
            ty_fn, _ = get_app_fn_args(self.unfold_head(args[0]))
            if ty_fn[0] == "const" and ty_fn[1] == nt("Nat"):
                rhs_n = eval_nat_lit(self.unfold_head(args[3]))
                if rhs_n == 0:
                    return True
                if expr_eqv(args[2], args[3]):  # x < x
                    return True
        if nm == nt("Nat.lt") and len(args) == 2:
            if eval_nat_lit(self.unfold_head(args[1])) == 0 or expr_eqv(args[0], args[1]):
                return True
        if nm == nt("LE.le") and len(args) == 4:
            ty_fn, _ = get_app_fn_args(self.unfold_head(args[0]))
            if ty_fn[0] == "const" and ty_fn[1] == nt("Nat"):
                lhs_n = eval_nat_lit(self.unfold_head(args[2]))
                rhs_n = eval_nat_lit(self.unfold_head(args[3]))
                if lhs_n is not None and rhs_n is not None and lhs_n > rhs_n:
                    return True
                # x + 1 <= 0
                if rhs_n == 0 and self._is_positive_nat(args[2]):
                    return True
        return False

    def _is_positive_nat(self, e):
        u = self.unfold_head(e)
        n = eval_nat_lit(u)
        if n is not None and n > 0:
            return True
        fn, args = get_app_fn_args(u)
        if fn[0] == "const" and fn[1] == nt("Nat.succ"):
            return True
        return False

    def check_pre_hyp(self, hyp_expr, context_label, is_subtype=False, seen_conjuncts=None):
        """Audit a precondition hypothesis H (in negative / antecedent position). Returns True if vacuous."""
        if seen_conjuncts is None:
            seen_conjuncts = []
        h = self.unfold_head(hyp_expr)

        # 1. Operational-semantics smuggling scan in Pre!
        op_refs = self.find_operational_refs_trans(h)
        if op_refs:
            self.add_finding("eval_smuggling_in_pre",
                             f"{context_label}: Pre references operational/target symbol(s): {[nt_str(x) for x in sorted(op_refs)]}")
            return True

        fn, args = get_app_fn_args(h)
        if fn[0] == "const":
            nm = fn[1]
            # Spec-local Prop inductive under 'peel' policy
            if self.prop_inductive_policy == "peel" and nm in self.ind_blocks_prop():
                d = self.env.decls[nm]
                if len(d["ctors"]) == 0:
                    self.add_finding("empty_prop_ind_in_pre",
                                     f"{context_label}: 0-ctor Prop inductive {nt_str(nm)} in Pre")
                    return True
                elif len(d["ctors"]) == 1 and not d["isRec"]:
                    # Peel 1-ctor Prop structure fields!
                    ct = self.env.decls[d["ctors"][0]]
                    ct_ty = self.env.decl_type(d["ctors"][0])
                    # Instantiate params with args
                    cur = ct_ty
                    for a in args[:ct["numParams"]]:
                        if cur[0] == "forallE":
                            cur = instantiate1(cur[4], a)
                    vac = False
                    for _ in range(ct["numFields"]):
                        if cur[0] == "forallE":
                            if self.is_prop_type(cur[3]):
                                vac = self.check_pre_hyp(cur[3], f"{context_label}:peel({nt_str(nm)})", seen_conjuncts=seen_conjuncts) or vac
                            else:
                                vac = self.check_domain_emptiness(cur[3], f"{context_label}:peel({nt_str(nm)})") or vac
                            fv = self.fresh_fvar(cur[1], cur[3])
                            cur = instantiate1(cur[4], fv)
                    return vac

            if nm in EMPTY_TYPE_NAMES:
                self.add_finding("unsat_false_in_pre", f"{context_label}: {nt_str(nm)} in Pre")
                return True
            if nm == nt("Not") and len(args) == 1:
                inner = self.unfold_head(args[0])
                ifn, iargs = get_app_fn_args(inner)
                if ifn[0] == "const" and ifn[1] == nt("True"):
                    self.add_finding("unsat_not_true_in_pre", f"{context_label}: ¬ True in Pre")
                    return True
                if ifn[0] == "const" and ifn[1] == nt("Eq") and len(iargs) == 3 and expr_eqv(iargs[1], iargs[2]):
                    self.add_finding("unsat_ne_refl_in_pre", f"{context_label}: x ≠ x in Pre")
                    return True
                # Check complement P ∧ ¬P
                for prev in seen_conjuncts:
                    if expr_eqv(prev, inner):
                        self.add_finding("contradictory_conjuncts_in_pre", f"{context_label}: P ∧ ¬P in Pre")
                        return True
            if nm == nt("Ne") and len(args) == 3 and expr_eqv(args[1], args[2]):
                self.add_finding("unsat_ne_refl_in_pre", f"{context_label}: x ≠ x in Pre")
                return True
            if nm == nt("Eq") and len(args) == 3 and self._is_syntactic_eq_false(args[1], args[2]):
                self.add_finding("unsat_eq_in_pre", f"{context_label}: contradictory Eq in Pre")
                return True
            if self._is_nat_lt_zero(h):
                self.add_finding("unsat_nat_lt_zero_in_pre", f"{context_label}: unsatisfiable Nat inequality (e.g. x < 0 or x < x) in Pre")
                return True
            if nm == nt("And") and len(args) == 2:
                v1 = self.check_pre_hyp(args[0], context_label, seen_conjuncts=seen_conjuncts)
                seen_conjuncts.append(self.unfold_head(args[0]))
                v2 = self.check_pre_hyp(args[1], context_label, seen_conjuncts=seen_conjuncts)
                return v1 or v2
            if nm == nt("Or") and len(args) == 2:
                # Both branches unsatisfiable -> vacuous Pre
                saved = len(self.findings)
                v1 = self.check_pre_hyp(args[0], context_label + ":orL")
                f1 = self.findings[saved:]
                del self.findings[saved:]
                v2 = self.check_pre_hyp(args[1], context_label + ":orR")
                f2 = self.findings[saved:]
                del self.findings[saved:]
                if v1 and v2:
                    self.add_finding("unsat_or_both_in_pre", f"{context_label}: both arms of Or in Pre are unsatisfiable")
                    return True
                # Still keep eval_smuggling findings from EITHER branch!
                for ff in f1 + f2:
                    if ff["code"] == "eval_smuggling_in_pre":
                        self.findings.append(ff)
                        return True
                return False
            if nm == nt("Exists") and len(args) == 2:
                if self.check_domain_emptiness(args[0], context_label + ":Exists_pre"):
                    return True
                pred = self.unfold_head(args[1])
                if pred[0] == "lam":
                    fv = self.fresh_fvar(pred[1], pred[3])
                    return self.check_pre_hyp(instantiate1(pred[4], fv), context_label + ":Exists_pre_body")
            if nm in (nt("ite"), nt("dite")) and len(args) == 5:
                # If condition is literal true/false, follow the live branch!
                # Also check both branches if neither is satisfiable
                cond = self.unfold_head(args[1])
                cfn, cargs = get_app_fn_args(cond)
                if cfn[0] == "const" and cfn[1] == nt("True"):
                    t_br = args[3]
                    if nm == nt("dite") and t_br[0] == "lam":
                        t_br = instantiate1(t_br[4], self.fresh_fvar(t_br[1], t_br[3]))
                    return self.check_pre_hyp(t_br, context_label + ":iteT")
                if cfn[0] == "const" and cfn[1] == nt("False"):
                    e_br = args[4]
                    if nm == nt("dite") and e_br[0] == "lam":
                        e_br = instantiate1(e_br[4], self.fresh_fvar(e_br[1], e_br[3]))
                    return self.check_pre_hyp(e_br, context_label + ":iteF")
                # Check for Bool.true = Bool.true / Eq Bool.true Bool.true
                if cfn[0] == "const" and cfn[1] == nt("Eq") and len(cargs) == 3:
                    lb, rb = eval_bool_lit(self.unfold_head(cargs[1])), eval_bool_lit(self.unfold_head(cargs[2]))
                    if lb is not None and rb is not None:
                        br = args[3] if (lb == rb) else args[4]
                        if nm == nt("dite") and br[0] == "lam":
                            br = instantiate1(br[4], self.fresh_fvar(br[1], br[3]))
                        return self.check_pre_hyp(br, context_label + ":iteBoolLit")
        # Also check complement against previous conjuncts (if prev was ¬h)
        for prev in seen_conjuncts:
            pfn, pargs = get_app_fn_args(prev)
            if pfn[0] == "const" and pfn[1] == nt("Not") and len(pargs) == 1 and expr_eqv(pargs[0], h):
                self.add_finding("contradictory_conjuncts_in_pre", f"{context_label}: ¬P ∧ P in Pre")
                return True
        return False

    # -----------------------------------------------------------------------
    # Gate D: Polarity-aware Postcondition & Clause Auditor
    # -----------------------------------------------------------------------

    def audit_prop_formula(self, expr, context_label, allow_body_lookup_none_false=True,
                           inside_clause_post=False, pre_hyps_so_far=None, depth=0):
        """Recursively decompose and audit a positive Prop formula (spec property or postcondition)."""
        if depth > 60:
            self.add_finding("max_depth_exceeded", f"{context_label}: Prop recursion depth > 60")
            return
        if pre_hyps_so_far is None:
            pre_hyps_so_far = []

        e = self.unfold_head(expr)

        # 1. Peel forallE (value binders vs Prop hypotheses)
        if e[0] == "forallE":
            self.forall_peeled += 1
            bname, bi, dom, body = e[1], e[2], e[3], e[4]
            if self.is_prop_type(dom):
                # Prop hypothesis H -> body
                self.check_pre_hyp(dom, f"{context_label}:hyp({nt_str(bname)})",
                                   seen_conjuncts=list(pre_hyps_so_far))
                # Self-implication H → H check!
                fv = self.fresh_fvar(bname, dom)
                body_open = self.unfold_head(instantiate1(body, fv))
                if expr_eqv(self.unfold_head(dom), body_open):
                    self.add_finding("self_implication_tautology",
                                     f"{context_label}: tautological self-implication H → H")
                self.audit_prop_formula(body_open, context_label,
                                        allow_body_lookup_none_false=allow_body_lookup_none_false,
                                        inside_clause_post=True,
                                        pre_hyps_so_far=pre_hyps_so_far + [self.unfold_head(dom)],
                                        depth=depth + 1)
                return
            else:
                # Value / Type / Typeclass binder
                self.check_domain_emptiness(dom, f"{context_label}:binder({nt_str(bname)})", binder_info=bi)
                fv = self.fresh_fvar(bname, dom)
                body_open = instantiate1(body, fv)
                self.audit_prop_formula(body_open, context_label,
                                        allow_body_lookup_none_false=allow_body_lookup_none_false,
                                        inside_clause_post=inside_clause_post,
                                        pre_hyps_so_far=pre_hyps_so_far,
                                        depth=depth + 1)
                return

        fn, args = get_app_fn_args(e)
        if fn[0] == "const":
            nm = fn[1]

            # 2. Compound conjunction decomposition: flatten And-spines iteratively
            #    so 60+-conjunct specs (e.g. zc13) never hit recursion depth while
            #    EVERY conjunct is still audited independently!
            if nm == nt("And") and len(args) == 2:
                conjuncts = []
                stack_and = [args[1], args[0]]
                while stack_and:
                    item = self.unfold_head(stack_and.pop())
                    ifn, iargs = get_app_fn_args(item)
                    if ifn[0] == "const" and ifn[1] == nt("And") and len(iargs) == 2:
                        stack_and.append(iargs[1])
                        stack_and.append(iargs[0])
                    else:
                        conjuncts.append(item)
                for idx, cj in enumerate(conjuncts):
                    self.audit_prop_formula(cj, f"{context_label}[{idx}]",
                                            allow_body_lookup_none_false=allow_body_lookup_none_false,
                                            inside_clause_post=inside_clause_post,
                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                return

            # 3. Tautological True postcondition
            if nm == nt("True"):
                if not self.safety_only_mode:
                    self.add_finding("tautological_true_post",
                                     f"{context_label}: tautological True in positive Post position")
                return

            # 4. Disjunction checks: Or _ True, Or (Not _) _, Or _ (Not _), A ∨ ¬A
            if nm == nt("Or") and len(args) == 2:
                a0 = self.unfold_head(args[0])
                a1 = self.unfold_head(args[1])
                fn0, args0 = get_app_fn_args(a0)
                fn1, args1 = get_app_fn_args(a1)
                if (fn0[0] == "const" and fn0[1] == nt("True")) or (fn1[0] == "const" and fn1[1] == nt("True")):
                    self.add_finding("or_true_tautology",
                                     f"{context_label}: tautological disjunction `... ∨ True` in Post")
                    return
                if (fn0[0] == "const" and fn0[1] == nt("Not")) or (fn1[0] == "const" and fn1[1] == nt("Not")):
                    self.add_finding("disjunctive_implication_smuggling",
                                     f"{context_label}: disjunctive implication smuggling (`¬A ∨ B` or `A ∨ ¬B`) in Post")
                    return
                # Check both disjuncts for hidden vacuity (note: a disjunct like `x = 1 ∨ x = 2` is fine)
                self.audit_prop_formula(a0, context_label + ":orL", allow_body_lookup_none_false=False,
                                        inside_clause_post=True, pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                self.audit_prop_formula(a1, context_label + ":orR", allow_body_lookup_none_false=False,
                                        inside_clause_post=True, pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                return

            # 5. Negation / De Morgan `¬ ∃` / `¬ ¬` / `¬ False` / `¬ Behavior`
            if nm == nt("Not") and len(args) == 1:
                inner = self.unfold_head(args[0])
                ifn, iargs = get_app_fn_args(inner)
                if ifn[0] == "const":
                    inm = ifn[1]
                    if inm == nt("False"):
                        self.add_finding("tautological_not_false", f"{context_label}: tautological `¬ False` in Post")
                        return
                    if inm == nt("Not"):
                        self.add_finding("double_negation_in_post", f"{context_label}: double negation `¬ (¬ ...)` in Post")
                        return
                    if inm == nt("Exists") and len(iargs) == 2:
                        # De Morgan: ¬ (∃ x : D, P x)  <==>  ∀ x : D, ¬ P x !
                        # Check domain D for emptiness AND check P for vacuity/Eval-smuggling!
                        self.check_domain_emptiness(iargs[0], f"{context_label}:DeMorgan_NotExists_dom")
                        pred = self.unfold_head(iargs[1])
                        if pred[0] == "lam":
                            fv = self.fresh_fvar(pred[1], pred[3])
                            pbody = self.unfold_head(instantiate1(pred[4], fv))
                            # If P is False or unsat Pre conjuncts, then ¬∃ x, P x is vacuously TRUE!
                            self.check_pre_hyp(pbody, f"{context_label}:DeMorgan_NotExists_body")
                        return
                    if inm in DIVERGES_PREDS:
                        # Canonical `¬ Diverges p q` / `¬ DivergesV2 p q` termination conjunct -> VALID!
                        self.clauses_audited += 1
                        return
                    if inm in OPERATIONAL_PREDS:
                        self.add_finding("negated_operational_pred_in_post",
                                         f"{context_label}: negated operational predicate `¬ {nt_str(inm)}` in Post")
                        return
                self.clauses_audited += 1
                return

            # 6. Existential quantifier `∃ x : D, P x`
            if nm == nt("Exists") and len(args) == 2:
                self.check_domain_emptiness(args[0], f"{context_label}:Exists_dom")
                pred = self.unfold_head(args[1])
                if pred[0] == "lam":
                    fv = self.fresh_fvar(pred[1], pred[3])
                    pbody = instantiate1(pred[4], fv)
                    self.audit_prop_formula(pbody, context_label + ":Exists",
                                            allow_body_lookup_none_false=allow_body_lookup_none_false,
                                            inside_clause_post=True,
                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                return

            # 7. Eq x x tautology in positive Post
            if nm == nt("Eq") and len(args) == 3:
                if expr_eqv(self.unfold_head(args[1]), self.unfold_head(args[2])):
                    self.add_finding("tautological_eq_refl_post",
                                     f"{context_label}: tautological reflexive equality `x = x` in Post")
                    return
                self.clauses_audited += 1
                return

            # 8. Iff P Q: check for P ↔ P tautology and audit both sides
            if nm == nt("Iff") and len(args) == 2:
                a0, a1 = self.unfold_head(args[0]), self.unfold_head(args[1])
                if expr_eqv(a0, a1):
                    self.add_finding("tautological_iff_refl", f"{context_label}: tautological `P ↔ P` in Post")
                    return
                self.clauses_audited += 1
                return

            # 9. Spec-local Prop inductive/structure under 'peel' policy
            if self.prop_inductive_policy == "peel" and nm in self.ind_blocks_prop():
                d = self.env.decls[nm]
                if len(d["ctors"]) == 1 and not d["isRec"]:
                    # Single-ctor Prop structure in positive position: audit EVERY Prop field!
                    ct = self.env.decls[d["ctors"][0]]
                    ct_ty = self.env.decl_type(d["ctors"][0])
                    cur = ct_ty
                    for a in args[:ct["numParams"]]:
                        if cur[0] == "forallE":
                            cur = instantiate1(cur[4], a)
                    if ct["numFields"] == 0:
                        self.add_finding("tautological_0field_prop_struct",
                                         f"{context_label}: 0-field Prop structure {nt_str(nm)} in Post (equivalent to True)")
                        return
                    for _ in range(ct["numFields"]):
                        if cur[0] == "forallE":
                            if self.is_prop_type(cur[3]):
                                self.audit_prop_formula(cur[3], f"{context_label}:peel({nt_str(nm)})",
                                                        allow_body_lookup_none_false=False,
                                                        inside_clause_post=True,
                                                        pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                            fv = self.fresh_fvar(cur[1], cur[3])
                            cur = instantiate1(cur[4], fv)
                    return
                else:
                    # Multi-ctor Prop inductive: reject if ANY constructor has 0 Prop fields (smuggles True!)
                    # or audit every constructor's fields!
                    for cnm in d["ctors"]:
                        ct = self.env.decls[cnm]
                        if ct["numFields"] == 0:
                            self.add_finding("tautological_prop_ind_ctor",
                                             f"{context_label}: Prop inductive {nt_str(nm)} has 0-field constructor {nt_str(cnm)} (smuggles True)")
                            return
                        ct_ty = self.env.decl_type(cnm)
                        cur = ct_ty
                        for a in args[:ct["numParams"]]:
                            if cur[0] == "forallE":
                                cur = instantiate1(cur[4], a)
                        for _ in range(ct["numFields"]):
                            if cur[0] == "forallE":
                                if self.is_prop_type(cur[3]):
                                    self.audit_prop_formula(cur[3], f"{context_label}:peel_ctor({nt_str(cnm)})",
                                                            allow_body_lookup_none_false=False,
                                                            inside_clause_post=True,
                                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                                fv = self.fresh_fvar(cur[1], cur[3])
                                cur = instantiate1(cur[4], fv)
                    return

            # 10. SatisfiesPost / SatisfiesPostV2: check that the inner `post : TerminalOut → Prop` is non-tautological!
            if nm in (nt("Trusted.MirSemantics.SatisfiesPost"), nt("Trusted.MirSemantics.SatisfiesPostV2"),
                      nt("SatisfiesPost"), nt("SatisfiesPostV2")) and len(args) >= 3:
                post_fn = self.unfold_head(args[-1])
                if post_fn[0] == "lam":
                    fv = self.fresh_fvar(post_fn[1], post_fn[3])
                    pbody = instantiate1(post_fn[4], fv)
                    self.audit_prop_formula(pbody, context_label + ":SatisfiesPost_body",
                                            allow_body_lookup_none_false=False,
                                            inside_clause_post=True,
                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                else:
                    # Applied to a named postcondition def (e.g. SafeContractV2.post c q)
                    fv = self.fresh_fvar(nt("out"), ("const", nt("Trusted.MirSemantics.TerminalOut"), ()))
                    self.audit_prop_formula(("app", post_fn, fv), context_label + ":SatisfiesPost_fn",
                                            allow_body_lookup_none_false=False,
                                            inside_clause_post=True,
                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                self.clauses_audited += 1
                return

            # 11. wpMir / wpMirMock: check postcondition argument for tautology (fun _ => True)!
            if nm in (nt("Trusted.MirSemantics.wpMir"), nt("wpMir"), nt("wpMirMock")) and len(args) >= 1:
                post_fn = self.unfold_head(args[-1])
                if post_fn[0] == "lam":
                    fv = self.fresh_fvar(post_fn[1], post_fn[3])
                    pbody = instantiate1(post_fn[4], fv)
                    self.audit_prop_formula(pbody, context_label + ":wpMir_post",
                                            allow_body_lookup_none_false=False,
                                            inside_clause_post=True,
                                            pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                self.clauses_audited += 1
                return

            # 12. BodySatisfiesSafeContractV2 (before unfolding, audit SafeContractV2 directly!)
            if nm == nt("Trusted.MirSemantics.BodySatisfiesSafeContractV2") and len(args) == 4:
                self.audit_safe_contract_v2(args[3], context_label + ":SafeContractV2")
                self.clauses_audited += 1
                return

            # 13. ite / dite in Prop position
            if nm in (nt("ite"), nt("dite")) and len(args) == 5:
                t_br, e_br = args[3], args[4]
                if nm == nt("dite"):
                    if t_br[0] == "lam":
                        t_br = instantiate1(t_br[4], self.fresh_fvar(t_br[1], t_br[3]))
                    if e_br[0] == "lam":
                        e_br = instantiate1(e_br[4], self.fresh_fvar(e_br[1], e_br[3]))
                self.audit_prop_formula(t_br, context_label + ":iteT", allow_body_lookup_none_false=False,
                                        inside_clause_post=inside_clause_post, pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                self.audit_prop_formula(e_br, context_label + ":iteF", allow_body_lookup_none_false=False,
                                        inside_clause_post=inside_clause_post, pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
                return

            # 14. Motive-polymorphic matchers (`*.match_*`, `*._sparseCasesOn_*`, `*.casesOn`, `*.rec`) in Prop position!
            last = nm[-1][1] if nm and nm[-1][0] == "s" else ""
            if last.startswith("match_") or last.startswith("_sparseCasesOn_") or last in ("casesOn", "rec"):
                self._audit_matcher_branches(nm, args, context_label,
                                             allow_body_lookup_none_false=allow_body_lookup_none_false,
                                             inside_clause_post=inside_clause_post,
                                             pre_hyps_so_far=pre_hyps_so_far, depth=depth)
                return

            # 15. Operational terminal predicate atom (Behavior, BehaviorV2, Step, etc.)
            if nm in OPERATIONAL_PREDS:
                self.clauses_audited += 1
                return

        self.clauses_audited += 1

    def _audit_matcher_branches(self, nm, args, context_label, allow_body_lookup_none_false,
                                inside_clause_post, pre_hyps_so_far, depth):
        """Descend strictly into Prop-returning branch arguments of match_* / casesOn / rec / _sparseCasesOn_*."""
        # For every argument whose type (or lambda body) returns Prop, open its binders and audit!
        # Detect Option.casesOn / match on `getElem? p.bodies ...` (where `none => False` is the standard idiom)
        is_body_lookup = False
        for a in args:
            afn, _ = get_app_fn_args(self.unfold_head(a))
            if afn[0] == "const" and afn[1] == nt("Trusted.MirSemantics.getElem?"):
                is_body_lookup = True

        # Detect TerminalOut.casesOn / match on TerminalOut (check .unwound / .aborted branches!)
        is_termout_match = (nm == nt("Trusted.MirSemantics.TerminalOut.casesOn") or
                            nm == nt("Trusted.MirSemantics.TerminalOut.rec"))
        if is_termout_match and len(args) >= 5:
            # TerminalOut.casesOn motive t h_ret h_unwound h_aborted
            # Check h_unwound (args[3]) and h_aborted (args[4])!
            h_ret = self._open_lams(args[2])
            h_unw = self._open_lams(args[3])
            h_abo = self._open_lams(args[4])
            self.audit_prop_formula(h_ret, context_label + ":TerminalOut.returned",
                                    allow_body_lookup_none_false=False, inside_clause_post=True,
                                    pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)
            self._check_unwind_branch(h_unw, context_label + ":TerminalOut.unwound", pre_hyps_so_far, depth)
            self._check_abort_branch(h_abo, context_label + ":TerminalOut.aborted", pre_hyps_so_far, depth)
            return

        # Generic matcher/casesOn: inspect each arm argument (skip motive and scrutinees)
        for idx, a in enumerate(args):
            au = self.unfold_head(a)
            # Determine if `au` is a Prop expression or a lambda returning a Prop
            opened, n_lams = self._open_lams_count(au)
            # Skip motive (returns Sort 0 itself, i.e. `fun _ => Prop`)
            if opened[0] == "sort":
                continue
            # Check if opened is a Prop-valued term (via sort inference or known Prop head)
            if self._looks_like_prop(opened):
                # Skip `False` in default/fallback/none arms of pattern matches (a `False` arm STRENGTHENS the spec, never weakens it!)
                ofn, _ = get_app_fn_args(self.unfold_head(opened))
                if ofn[0] == "const" and ofn[1] == nt("False"):
                    continue
                self.audit_prop_formula(opened, f"{context_label}:arm{idx}",
                                        allow_body_lookup_none_false=allow_body_lookup_none_false or is_body_lookup,
                                        inside_clause_post=inside_clause_post,
                                        pre_hyps_so_far=pre_hyps_so_far, depth=depth + 1)

    def _open_lams(self, e):
        cur = self.unfold_head(e)
        while cur[0] == "lam":
            fv = self.fresh_fvar(cur[1], cur[3])
            cur = self.unfold_head(instantiate1(cur[4], fv))
        return cur

    def _open_lams_count(self, e):
        cur = self.unfold_head(e)
        n = 0
        while cur[0] == "lam":
            fv = self.fresh_fvar(cur[1], cur[3])
            cur = self.unfold_head(instantiate1(cur[4], fv))
            n += 1
        return cur, n

    def _looks_like_prop(self, e):
        u = self.unfold_head(e)
        if u[0] == "forallE":
            return self._looks_like_prop(u[4]) or self.is_prop_type(u)
        s = self.infer_sort(u, {})
        if s is not None:
            return level_is_zero(s)
        fn, _ = get_app_fn_args(u)
        if fn[0] == "const":
            nm = fn[1]
            if nm in (nt("True"), nt("False"), nt("And"), nt("Or"), nt("Not"), nt("Eq"),
                      nt("Ne"), nt("Iff"), nt("Exists"), nt("LE.le"), nt("LT.lt")):
                return True
            if nm in OPERATIONAL_PREDS or nm in self.ind_blocks_prop():
                return True
            if nm in self.env.decls:
                rs = self.return_sort_of_type(self.env.decl_type(nm))
                if rs is not None and level_is_zero(rs):
                    return True
        return False

    # -----------------------------------------------------------------------
    # SafeContractV2 / FnContract / MirEnvelopeSpec / Unwind & Abort Guards
    # -----------------------------------------------------------------------

    def _check_unwind_branch(self, post_unw, label, pre_hyps, depth):
        u = self.unfold_head(post_unw)
        fn, _ = get_app_fn_args(u)
        if fn[0] == "const" and fn[1] == nt("False"):
            # Unwinds forbidden (fail-closed) -> safe!
            return
        # Unwinds PERMITTED! Record witness obligation and check non-triviality!
        self.unwind_obligations.append(label)
        if fn[0] == "const" and fn[1] == nt("True"):
            self.add_finding("trivial_post_unwind_true",
                             f"{label}: unwinds permitted with trivial `postUnwind := True` (unconstrained unwinds)")
            return
        self.audit_prop_formula(u, label, allow_body_lookup_none_false=False,
                                inside_clause_post=True, pre_hyps_so_far=pre_hyps, depth=depth + 1)

    def _check_abort_branch(self, post_abo, label, pre_hyps, depth):
        u = self.unfold_head(post_abo)
        fn, _ = get_app_fn_args(u)
        if fn[0] == "const" and fn[1] == nt("False"):
            return
        self.abort_obligations.append(label)
        if fn[0] == "const" and fn[1] == nt("True"):
            self.add_finding("trivial_post_abort_true",
                             f"{label}: aborts permitted with trivial `postAbort := True`")
            return
        self.audit_prop_formula(u, label, allow_body_lookup_none_false=False,
                                inside_clause_post=True, pre_hyps_so_far=pre_hyps, depth=depth + 1)

    def audit_safe_contract_v2(self, contract_expr, label):
        c = self.unfold_head(contract_expr)
        fn, args = get_app_fn_args(c)
        if fn[0] != "const" or fn[1] != nt("Trusted.MirSemantics.SafeContractV2.mk"):
            return
        # SafeContractV2.mk behaviorPre effects postReturn postAbort [postUnwind]
        behavior_pre = self._open_lams(args[0])
        effects = self.unfold_head(args[1])
        post_ret = self._open_lams(args[2])
        post_abo = self._open_lams(args[3]) if len(args) > 3 else ("const", nt("False"), ())
        post_unw = self._open_lams(args[4]) if len(args) > 4 else ("const", nt("False"), ())

        # 1. Audit behaviorPre (Pre-position)
        self.check_pre_hyp(behavior_pre, label + ".behaviorPre")
        # 2. Audit postReturn (Post-position)
        self.audit_prop_formula(post_ret, label + ".postReturn", allow_body_lookup_none_false=False,
                                inside_clause_post=True)
        # 3. Inspect effects mask
        efn, eargs = get_app_fn_args(effects)
        allow_abort = False
        allow_unwind = False
        if efn[0] == "const" and efn[1] == nt("Trusted.MirSemantics.EffectMaskV2.mk"):
            if len(eargs) >= 1 and eval_bool_lit(self.unfold_head(eargs[0])) is True:
                allow_abort = True
            if len(eargs) >= 2 and eval_bool_lit(self.unfold_head(eargs[1])) is False:
                allow_unwind = True
        if allow_abort:
            self._check_abort_branch(post_abo, label + ".postAbort", [], 0)
        if allow_unwind:
            self._check_unwind_branch(post_unw, label + ".postUnwind", [], 0)

    def audit_specs_bundle(self, specs_nm):
        """Audit a real Specs / SpecsV2 / MirEnvelopeSpec declaration."""
        val = self.env.decl_value(specs_nm)
        if val is None:
            self.add_finding("missing_specs_value", f"{nt_str(specs_nm)} has no value")
            return
        v = self.unfold_head(val)
        fn, args = get_app_fn_args(v)
        if fn[0] == "const" and fn[1] in (nt("Trusted.MirSemantics.Specs.mk"),
                                           nt("Trusted.MirSemantics.SpecsV2.mk")) and len(args) == 2:
            safety_fn, prop_fn = args[0], args[1]
            # Audit safetyPre for Eval smuggling (note: safety := fun _ _ => True is normal for safe fns)
            s_opened = self._open_lams(safety_fn)
            op_refs = self.find_operational_refs_trans(s_opened)
            if op_refs:
                self.add_finding("eval_smuggling_in_safety_pre",
                                 f"{nt_str(specs_nm)}.safety references operational symbol(s): {[nt_str(x) for x in sorted(op_refs)]}")
            # Audit property (open program binder `p : Program`)
            p_opened = self._open_lams(prop_fn)
            # Detect pure safety-only `property := fun _ => True`
            pfn, _ = get_app_fn_args(self.unfold_head(p_opened))
            if pfn[0] == "const" and pfn[1] == nt("True"):
                if not self.safety_only_mode:
                    self.add_finding("safety_only_trivial_property",
                                     f"{nt_str(specs_nm)}.property is identically True (requires safety-only mode)",
                                     severity="SAFETY_ONLY")
                return
            self.audit_prop_formula(p_opened, f"{nt_str(specs_nm)}.property")
            return
        if fn[0] == "const" and fn[1] == nt("Trusted.Framework.MirEnvelopeSpec.mk"):
            # MirEnvelopeSpec.mk entries stubs refutations claimShapes gaps
            self._audit_mir_envelope_entries(args[0], nt_str(specs_nm))
            return
        # Fallback: e.g. ContractSpecs lowered via `specsFromContracts` or direct Prop
        self.audit_prop_formula(v, nt_str(specs_nm))

    def _audit_mir_envelope_entries(self, entries_list, label):
        cur = self.unfold_head(entries_list)
        idx = 0
        while True:
            fn, args = get_app_fn_args(cur)
            if fn[0] == "const" and fn[1] == nt("List.cons") and len(args) == 3:
                entry = self.unfold_head(args[1])
                efn, eargs = get_app_fn_args(entry)
                if efn[0] == "const" and efn[1] == nt("Trusted.Framework.MirVerifiedEntry.mk"):
                    # MirVerifiedEntry.mk identity sig contract ...
                    for sub in eargs:
                        su = self.unfold_head(sub)
                        sfn, sargs = get_app_fn_args(su)
                        if sfn[0] == "const" and sfn[1] == nt("Trusted.Framework.EntryContract.mk"):
                            # EntryContract.mk safetyPre postReturn postUnwind postAbort effects ...
                            if len(sargs) >= 2:
                                self.check_pre_hyp(self._open_lams(sargs[0]), f"{label}.entry{idx}.safetyPre")
                                self.audit_prop_formula(self._open_lams(sargs[1]), f"{label}.entry{idx}.postReturn",
                                                        allow_body_lookup_none_false=False, inside_clause_post=True)
                            self.clauses_audited += 1
                cur = self.unfold_head(args[2])
                idx += 1
            else:
                break

    # -----------------------------------------------------------------------
    # Tier 2 Witness Verification (for standalone / theorem-with-witness mode)
    # -----------------------------------------------------------------------

    def check_witness_theorem(self, thm_nm, expected_kind):
        """Check that a kernel-checked witness theorem exists in env (zero sorryAx)."""
        if thm_nm not in self.env.decls:
            self.add_finding(f"missing_witness_{expected_kind}",
                             f"Required kernel-checked witness {nt_str(thm_nm)} not found",
                             tier="tier2_kernel_witness")
            return False
        d = self.env.decls[thm_nm]
        if d["kind"] != "thm":
            self.add_finding(f"invalid_witness_kind_{expected_kind}",
                             f"Witness {nt_str(thm_nm)} is {d['kind']}, expected thm",
                             tier="tier2_kernel_witness")
            return False
        return True

    def audit_standalone_stmt(self, stmt_nm, witness_prefix=None):
        """Audit a standalone Prop definition or theorem statement (with optional Tier 2 witnesses)."""
        d = self.env.decls[stmt_nm]
        expr = self.env.decl_value(stmt_nm) if d["kind"] == "def" else self.env.decl_type(stmt_nm)
        self.audit_prop_formula(expr, nt_str(stmt_nm))
        if self.require_witnesses and witness_prefix is not None:
            self.check_witness_theorem(nt(witness_prefix + "_inhabited"), "inhabited")
            # Check either _post_falsifiable or _non_trivial
            has_pf = nt(witness_prefix + "_post_falsifiable") in self.env.decls
            has_nt = nt(witness_prefix + "_non_trivial") in self.env.decls
            if not (has_pf or has_nt):
                self.add_finding("missing_witness_post_falsifiable",
                                 f"Required {witness_prefix}_post_falsifiable or {witness_prefix}_non_trivial not found",
                                 tier="tier2_kernel_witness")
            if self.unwind_obligations:
                self.check_witness_theorem(nt(witness_prefix + "_unwind_witness"), "unwind_witness")

    def verdict(self):
        rejects = [f for f in self.findings if f["severity"] == "REJECT"]
        safety_only = [f for f in self.findings if f["severity"] == "SAFETY_ONLY"]
        if rejects:
            status = "REJECT"
        elif safety_only:
            status = "SAFETY_ONLY"
        else:
            status = "PASS"
        return {
            "status": status,
            "reject_count": len(rejects),
            "safety_only_count": len(safety_only),
            "clauses_audited": self.clauses_audited,
            "forall_peeled": self.forall_peeled,
            "unfold_steps": self.unfold_steps,
            "spec_local_prop_inds": self.spec_local_prop_inds,
            "unwind_obligations": self.unwind_obligations,
            "abort_obligations": self.abort_obligations,
            "findings": self.findings,
        }

def audit_real_spec_file(ndjson_path, mod_name, prop_inductive_policy="ban", safety_only_mode=False):
    t0 = time.monotonic()
    env = NdjsonEnv(ndjson_path)
    prefixes = [nt(mod_name), nt("Spec"), nt("Specs"), nt("Endianness")]
    chk = UnifiedC4Checker(env, prefixes, prop_inductive_policy=prop_inductive_policy,
                           safety_only_mode=safety_only_mode)
    chk.check_global_hygiene()
    # Find top-level specs / contractSpecs declaration
    targets = []
    for nm in sorted(chk.spec_local_decls):
        if nm[-1] in (("s", "specs"), ("s", "spec"), ("s", "envelopeSpec")):
            targets.append(nm)
    if not targets:
        for nm in sorted(chk.spec_local_decls):
            if nm[-1] == ("s", "property"):
                targets.append(nm)
    for t in targets:
        chk.audit_specs_bundle(t)
    res = chk.verdict()
    res["elapsed_ms"] = round((time.monotonic() - t0) * 1000.0, 2)
    res["targets"] = [nt_str(t) for t in targets]
    return res

def main():
    ap = argparse.ArgumentParser(description="Unified C4 Anti-Vacuity Checker over lean4export 3.1.0 NDJSON")
    ap.add_argument("--manifest", help="Path to exports_manifest.json for batch 74-spec audit")
    ap.add_argument("--ndjson", help="Single NDJSON file to audit")
    ap.add_argument("--mod", default="Spec", help="Spec module prefix for single NDJSON audit")
    ap.add_argument("--stmt", help="Standalone stmt def/thm name to audit")
    ap.add_argument("--prop-inductive-policy", choices=("ban", "peel"), default="ban")
    ap.add_argument("--safety-only-mode", action="store_true")
    ap.add_argument("--json-out", help="Optional JSON output path")
    args = ap.parse_args()

    if args.manifest:
        with open(args.manifest) as f:
            manifest = json.load(f)
        out = {}
        for pol in ("ban", "peel"):
            results = []
            counts = Counter()
            total_ms = 0.0
            for m in manifest:
                r = audit_real_spec_file(m["ndjson"], m["mod"], prop_inductive_policy=pol,
                                         safety_only_mode=args.safety_only_mode)
                r["id"] = m["id"]; r["repo"] = m["repo"]
                results.append(r)
                counts[(m["repo"], r["status"])] += 1
                total_ms += r["elapsed_ms"]
            out[pol] = {"counts": {f"{k[0]}:{k[1]}": v for k, v in sorted(counts.items())},
                        "total_ms": round(total_ms, 1), "results": results}
            print(f"\n=== POLICY={pol} ({len(manifest)} specs, {total_ms:.1f} ms total) ===")
            for k, v in sorted(counts.items()):
                print(f"  {k[0]:10s} {k[1]:12s}: {v}")
            for r in results:
                if r["status"] != "PASS":
                    codes = [f["code"] for f in r["findings"]]
                    print(f"  [{r['status']}] {r['id']}: {codes[:4]} ({r['findings'][0]['detail'][:80]})")
        if args.json_out:
            with open(args.json_out, "w") as f:
                json.dump(out, f, indent=2)
    elif args.ndjson:
        if args.stmt:
            env = NdjsonEnv(args.ndjson)
            chk = UnifiedC4Checker(env, [nt(args.mod)], prop_inductive_policy=args.prop_inductive_policy)
            chk.check_global_hygiene()
            chk.audit_standalone_stmt(nt(args.stmt))
            print(json.dumps(chk.verdict(), indent=2))
        else:
            r = audit_real_spec_file(args.ndjson, args.mod, prop_inductive_policy=args.prop_inductive_policy,
                                     safety_only_mode=args.safety_only_mode)
            print(json.dumps(r, indent=2))

if __name__ == "__main__":
    main()
