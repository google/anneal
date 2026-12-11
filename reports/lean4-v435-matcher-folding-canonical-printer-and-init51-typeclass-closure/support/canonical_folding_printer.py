#!/usr/bin/env python3
"""Trusted canonical kernel-Expr pretty-printer for lean4export 3.1.0 NDJSON
with verified matcher/_sparseCasesOn_ folding and canonical-instance-gated
operator sugar.

Soundness invariants:
  1. Zero user-defined macros/notations; all constants use fully-qualified kernel
     names and explicit non-empty universe arguments (except where uniquely
     determined by an explicit type annotation in a sugared form).
  2. Verified matcher folding:
     - Auxiliary `*._sparseCasesOn_*` defs are verified against the kernel
       `inductive` descriptor (exact bitmask, ordered constructors, exact
       field forwarding on handled ctors, verified `Nat.hasNotBit` else proof
       on unhandled ctors, and `fun _ => PUnit` dummy motives on nested inductives).
     - Auxiliary `*.match_*` defs are symbolically verified as pure exhaustive
       decision trees over audited `casesOn`, verified `_sparseCasesOn_`, and
       `Nat`-literal `dite` (`instDecidableEqNat`) nodes whose every leaf matches
       its declared pattern and respects first-match precedence over all earlier arms.
     - Any non-canonical or tampered auxiliary fails verification and is
       rendered verbatim in raw kernel form.
  3. Canonical-instance-gated operator sugar:
     - Arithmetic, ordering, literal, equality, membership, and `ite`/`decide`
       operators are sugared ONLY when the exact type arguments AND the
       supplied instance expression (recursively) structurally equal the single
       pinned canonical `Init` instance for that exact target type.
     - Non-canonical instances (`instSizeOfDefault`, `BitVec.Signed.instLE`,
       `Ord.opposite`, `Add.mk._flat_ctor`, custom `BEq`/`Decidable`, etc.)
       ALWAYS render verbatim as full explicit `@Const ... (raw_inst) ...`.
  4. Visual injectivity:
     - Local binders are alpha-disambiguated against both enclosing binders and
       every constant name in the environment (zero shadowing collisions).
     - Type tags are preserved on overloaded literals (`(n : UInt64)` vs `n`),
       equalities (`=[T]`), inequalities (`≠[T]`), non-`Nat` arithmetic/order
       (`+[Int]`, `≤u[BitVec w]`), and `ite` return types.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import re
import sys
from pathlib import Path
from typing import Any

EXPR_KEYS = (
    "bvar", "natVal", "strVal", "sort", "const",
    "app", "lam", "forallE", "letE", "proj", "mdata",
)
DECL_KEYS = ("axiom", "def", "opaque", "thm", "quot", "inductive")
TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|[A-Za-z0-9_.\']+|[()\[\]{}:=,|→∧∨¬↔∀∃≤≠∈]|:=|=>|\+\+|&&&|==|!=|[+\-*/%^<>]'
)


@dataclasses.dataclass(frozen=True)
class CtorDesc:
    name: str
    cidx: int
    num_params: int
    num_fields: int
    type_id: int


@dataclasses.dataclass(frozen=True)
class IndDesc:
    name: str
    num_params: int
    num_indices: int
    ctors: tuple[CtorDesc, ...]
    rec_name: str | None
    rec_num_motives: int
    rec_num_minors: int
    rec_minor_arities: tuple[int, ...]


@dataclasses.dataclass(frozen=True)
class SparseSpec:
    decl_name: str
    ind_name: str
    num_params: int
    mask: int
    handled_cidxs: tuple[int, ...]
    handled_ctors: tuple[CtorDesc, ...]
    all_ctors: tuple[CtorDesc, ...]


@dataclasses.dataclass(frozen=True)
class MatchArmSpec:
    binder_names: tuple[str, ...]
    is_unit_thunk: bool
    pat_exprs: tuple[int, ...]


@dataclasses.dataclass(frozen=True)
class MatchSpec:
    decl_name: str
    num_params: int
    num_discrs: int
    arms: tuple[MatchArmSpec, ...]


class ExportEnv:
    def __init__(self) -> None:
        self.names: dict[int, str] = {0: ""}
        self.levels: dict[int, Any] = {0: ("zero",)}
        self.exprs: dict[int, tuple[str, Any]] = {}
        self.decls: list[tuple[str, dict[str, Any]]] = []
        self.decl_by_name: dict[str, tuple[str, dict[str, Any]]] = {}
        self.inductives: dict[str, IndDesc] = {}
        self.ctor_to_ind: dict[str, tuple[str, CtorDesc]] = {}
        self.all_const_names: set[str] = set()
        self.meta: dict[str, Any] = {}

    @classmethod
    def from_ndjson(cls, path: Path) -> "ExportEnv":
        env = cls()
        with path.open("r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                if "meta" in obj:
                    env.meta = obj["meta"]
                elif "in" in obj:
                    idx = obj["in"]
                    if "str" in obj:
                        pre = env.names[obj["str"]["pre"]]
                        s = obj["str"]["str"]
                        env.names[idx] = f"{pre}.{s}" if pre else s
                    elif "num" in obj:
                        pre = env.names[obj["num"]["pre"]]
                        i = obj["num"]["i"]
                        env.names[idx] = f"{pre}.{i}" if pre else str(i)
                elif "il" in obj:
                    idx = obj["il"]
                    for k in ("succ", "param"):
                        if k in obj:
                            env.levels[idx] = (k, obj[k])
                    for k in ("max", "imax"):
                        if k in obj:
                            env.levels[idx] = (k, obj[k][0], obj[k][1])
                elif "ie" in obj:
                    idx = obj["ie"]
                    for k in EXPR_KEYS:
                        if k in obj:
                            env.exprs[idx] = (k, obj[k])
                            break
                else:
                    for k in DECL_KEYS:
                        if k in obj:
                            body = obj[k]
                            env.decls.append((k, body))
                            if k == "inductive":
                                env._index_inductive(body)
                            else:
                                nm = env.names[body["name"]]
                                env.decl_by_name[nm] = (k, body)
                                env.all_const_names.add(nm)
                            break
        return env

    def _index_inductive(self, body: dict[str, Any]) -> None:
        ctors_by_ind: dict[str, list[CtorDesc]] = {}
        for c in body.get("ctors", []):
            cn = self.names[c["name"]]
            ind_n = self.names[c["induct"]]
            cd = CtorDesc(cn, c["cidx"], c["numParams"], c["numFields"], c["type"])
            ctors_by_ind.setdefault(ind_n, []).append(cd)
            self.ctor_to_ind[cn] = (ind_n, cd)
            self.all_const_names.add(cn)
        recs_by_name: dict[str, dict[str, Any]] = {}
        for r in body.get("recs", []):
            rn = self.names[r["name"]]
            recs_by_name[rn] = r
            self.all_const_names.add(rn)
        for t in body.get("types", []):
            ind_n = self.names[t["name"]]
            self.all_const_names.add(ind_n)
            self.decl_by_name[ind_n] = ("inductive", body)
            ctors = tuple(sorted(ctors_by_ind.get(ind_n, []), key=lambda x: x.cidx))
            rec_name = f"{ind_n}.rec"
            r = recs_by_name.get(rec_name)
            rec_motives = r["numMotives"] if r else 1
            minor_arities: list[int] = []
            if r:
                cur = r["type"]
                binders = []
                while self.exprs[cur][0] == "forallE":
                    v = self.exprs[cur][1]
                    binders.append(v["type"])
                    cur = v["body"]
                m_start = r["numParams"] + r["numMotives"]
                for mi in range(r["numMinors"]):
                    if m_start + mi < len(binders):
                        mt = binders[m_start + mi]
                        cnt = 0
                        while self.exprs[mt][0] == "forallE":
                            cnt += 1
                            mt = self.exprs[mt][1]["body"]
                        minor_arities.append(cnt)
            self.inductives[ind_n] = IndDesc(
                name=ind_n,
                num_params=t["numParams"],
                num_indices=t["numIndices"],
                ctors=ctors,
                rec_name=rec_name if r else None,
                rec_num_motives=rec_motives,
                rec_num_minors=r["numMinors"] if r else len(ctors),
                rec_minor_arities=tuple(minor_arities),
            )

    def fmt_level(self, lid: int) -> str:
        k, cur = 0, lid
        while self.levels[cur][0] == "succ":
            k += 1
            cur = self.levels[cur][1]
        node = self.levels[cur]
        if node[0] == "zero":
            return str(k)
        base = self.names[node[1]] if node[0] == "param" else f"({node[0]} {self.fmt_level(node[1])} {self.fmt_level(node[2])})"
        return f"({base}+{k})" if k else base

    def expr_struct_eq(self, a: int, b: int) -> bool:
        if a == b:
            return True
        ka, va = self.exprs[a]
        kb, vb = self.exprs[b]
        if ka != kb:
            return False
        if ka in ("bvar", "natVal", "strVal"):
            return va == vb
        if ka == "sort":
            return self.fmt_level(va) == self.fmt_level(vb)
        if ka == "const":
            return (
                self.names[va["name"]] == self.names[vb["name"]]
                and [self.fmt_level(u) for u in va["us"]] == [self.fmt_level(u) for u in vb["us"]]
            )
        if ka == "app":
            return self.expr_struct_eq(va["fn"], vb["fn"]) and self.expr_struct_eq(va["arg"], vb["arg"])
        if ka in ("lam", "forallE"):
            return self.expr_struct_eq(va["type"], vb["type"]) and self.expr_struct_eq(va["body"], vb["body"])
        if ka == "letE":
            return (
                self.expr_struct_eq(va["type"], vb["type"])
                and self.expr_struct_eq(va["value"], vb["value"])
                and self.expr_struct_eq(va["body"], vb["body"])
            )
        if ka == "proj":
            return (
                self.names[va["typeName"]] == self.names[vb["typeName"]]
                and va["idx"] == vb["idx"]
                and self.expr_struct_eq(va["struct"], vb["struct"])
            )
        if ka == "mdata":
            return va["data"] == vb["data"] and self.expr_struct_eq(va["expr"], vb["expr"])
        return False

    def has_free_bvar(self, eid: int, target: int, cache: dict[tuple[int, int], bool]) -> bool:
        key = (eid, target)
        if key in cache:
            return cache[key]
        kind, val = self.exprs[eid]
        if kind == "bvar":
            res = val == target
        elif kind == "app":
            res = self.has_free_bvar(val["fn"], target, cache) or self.has_free_bvar(val["arg"], target, cache)
        elif kind in ("lam", "forallE"):
            res = self.has_free_bvar(val["type"], target, cache) or self.has_free_bvar(val["body"], target + 1, cache)
        elif kind == "letE":
            res = (
                self.has_free_bvar(val["type"], target, cache)
                or self.has_free_bvar(val["value"], target, cache)
                or self.has_free_bvar(val["body"], target + 1, cache)
            )
        elif kind == "proj":
            res = self.has_free_bvar(val["struct"], target, cache)
        elif kind == "mdata":
            res = self.has_free_bvar(val["expr"], target, cache)
        else:
            res = False
        cache[key] = res
        return res

    def unwind_app(self, eid: int) -> tuple[int, list[int]]:
        args: list[int] = []
        cur = eid
        while self.exprs[cur][0] == "app":
            _, val = self.exprs[cur]
            args.append(val["arg"])
            cur = val["fn"]
        args.reverse()
        return cur, args

    def const_name(self, eid: int) -> str | None:
        k, v = self.exprs[eid]
        return self.names[v["name"]] if k == "const" else None

    def is_const(self, eid: int, expected: str) -> bool:
        return self.const_name(eid) == expected

    def extract_nat_lit(self, eid: int) -> int | None:
        k, v = self.exprs[eid]
        if k == "natVal":
            return int(v)
        if k == "const" and self.names[v["name"]] == "Nat.zero" and not v["us"]:
            return 0
        if k == "app":
            fn_id, args = self.unwind_app(eid)
            if self.is_const(fn_id, "OfNat.ofNat") and len(args) == 3 and self.is_const(args[0], "Nat"):
                if self.exprs[args[1]][0] == "natVal":
                    inst_fn, inst_args = self.unwind_app(args[2])
                    if self.is_const(inst_fn, "instOfNatNat") and len(inst_args) == 1 and self.expr_struct_eq(inst_args[0], args[1]):
                        return int(self.exprs[args[1]][1])
        return None

    def pick_binder(self, raw_name: str, ctx: list[str]) -> str:
        base = raw_name.split("._@.")[0] if "._@." in raw_name else raw_name
        parts = [p for p in base.split(".") if p and not p.isdigit() and p not in ("_hyg", "_hygCtx")]
        cand = parts[-1] if parts else "x"
        if not cand or cand.startswith("_") or cand[0].isdigit():
            cand = "x"
        if cand not in ctx and cand not in self.all_const_names:
            return cand
        i = 1
        while f"{cand}_{i}" in ctx or f"{cand}_{i}" in self.all_const_names:
            i += 1
        return f"{cand}_{i}"


# ---------------------------------------------------------------------------
# Strict Structural Verifiers for _sparseCasesOn_* and *.match_*
# ---------------------------------------------------------------------------

def verify_sparse_cases_on(env: ExportEnv, decl_name: str, body: dict[str, Any]) -> SparseSpec | None:
    ty_binders: list[tuple[str, int]] = []
    cur_t = body["type"]
    while env.exprs[cur_t][0] == "forallE":
        v = env.exprs[cur_t][1]
        ty_binders.append((env.names[v["name"]], v["type"]))
        cur_t = v["body"]
    ret_fn, ret_args = env.unwind_app(cur_t)
    if env.exprs[ret_fn][0] != "bvar" or len(ret_args) != 1 or env.exprs[ret_args[0]][0] != "bvar":
        return None
    n_ty = len(ty_binders)
    motive_idx = n_ty - 1 - env.exprs[ret_fn][1]
    t_idx = n_ty - 1 - env.exprs[ret_args[0]][1]
    if t_idx != motive_idx + 1 or motive_idx < 0:
        return None
    num_params = motive_idx
    if n_ty < num_params + 3:
        return None
    t_ty_fn, t_ty_args = env.unwind_app(ty_binders[t_idx][1])
    ind_name = env.const_name(t_ty_fn)
    if ind_name is None or ind_name not in env.inductives:
        return None
    ind = env.inductives[ind_name]
    if ind.num_params != num_params or ind.num_indices != 0 or ind.rec_name is None:
        return None
    if len(t_ty_args) != num_params:
        return None
    for pi in range(num_params):
        if env.exprs[t_ty_args[pi]][0] != "bvar" or env.exprs[t_ty_args[pi]][1] != (t_idx - 1 - pi):
            return None

    else_idx = n_ty - 1
    else_ty = ty_binders[else_idx][1]
    if env.exprs[else_ty][0] != "forallE":
        return None
    hnb_ty = env.exprs[else_ty][1]["type"]
    hnb_fn, hnb_args = env.unwind_app(hnb_ty)
    if not env.is_const(hnb_fn, "Nat.hasNotBit") or len(hnb_args) != 2:
        return None
    mask = env.extract_nat_lit(hnb_args[0])
    if mask is None:
        return None
    cidx_fn, cidx_args = env.unwind_app(hnb_args[1])
    if not env.is_const(cidx_fn, f"{ind_name}.ctorIdx") or len(cidx_args) != num_params + 1:
        return None

    handled_cidxs = [c.cidx for c in ind.ctors if ((mask >> c.cidx) & 1) == 1]
    num_handled = len(handled_cidxs)
    if else_idx != t_idx + 1 + num_handled:
        return None

    handled_ctors: list[CtorDesc] = []
    for hj, cidx in enumerate(handled_cidxs):
        ctor = ind.ctors[cidx]
        handled_ctors.append(ctor)
        h_ty = ty_binders[t_idx + 1 + hj][1]
        nf = 0
        c_cur = h_ty
        while env.exprs[c_cur][0] == "forallE":
            nf += 1
            c_cur = env.exprs[c_cur][1]["body"]
        if nf != ctor.num_fields:
            return None
        m_fn, m_args = env.unwind_app(c_cur)
        expected_motive_bv = (t_idx + 1 + hj - motive_idx) + nf - 1
        if env.exprs[m_fn][0] != "bvar" or env.exprs[m_fn][1] != expected_motive_bv or len(m_args) != 1:
            return None
        c_fn, c_args = env.unwind_app(m_args[0])
        if not env.is_const(c_fn, ctor.name) or len(c_args) != num_params + nf:
            return None
        for fi in range(nf):
            if env.exprs[c_args[num_params + fi]][0] != "bvar" or env.exprs[c_args[num_params + fi]][1] != (nf - 1 - fi):
                return None

    val_lams = 0
    cur_v = body["value"]
    while env.exprs[cur_v][0] == "lam" and val_lams < num_params + 2 + num_handled:
        val_lams += 1
        cur_v = env.exprs[cur_v][1]["body"]
    if val_lams != num_params + 2 + num_handled:
        return None
    rec_fn, rec_args = env.unwind_app(cur_v)
    if not env.is_const(rec_fn, ind.rec_name):
        return None
    expected_rec_args = num_params + ind.rec_num_motives + ind.rec_num_minors + 1
    if len(rec_args) != expected_rec_args:
        return None
    t_bv_at_rec = val_lams - 1 - t_idx
    if env.exprs[rec_args[-1]][0] != "bvar" or env.exprs[rec_args[-1]][1] != t_bv_at_rec:
        return None
    mot_e = rec_args[num_params]
    if env.exprs[mot_e][0] != "lam" or env.exprs[env.exprs[mot_e][1]["body"]][0] != "forallE":
        return None
    # Verify any nested-inductive auxiliary motives are pure `fun _ => PUnit`
    for aux_mi in range(1, ind.rec_num_motives):
        am = rec_args[num_params + aux_mi]
        if env.exprs[am][0] != "lam" or not env.is_const(env.exprs[am][1]["body"], "PUnit"):
            return None

    minors_start = num_params + ind.rec_num_motives
    hj_map = {cidx: idx for idx, cidx in enumerate(handled_cidxs)}
    for j, ctor in enumerate(ind.ctors):
        minor = rec_args[minors_start + j]
        base_arity = ind.rec_minor_arities[j] if j < len(ind.rec_minor_arities) else ctor.num_fields
        nf = ctor.num_fields
        nih = base_arity - nf
        if nih < 0:
            return None
        m_cur = minor
        for _ in range(nf + nih + 1):
            if env.exprs[m_cur][0] != "lam":
                return None
            m_cur = env.exprs[m_cur][1]["body"]
        m_fn, m_args = env.unwind_app(m_cur)
        if ((mask >> j) & 1) == 1:
            hj = hj_map[j]
            h_outer_idx = t_idx + 1 + hj
            expected_h_bv = (val_lams - 1 - h_outer_idx) + (nf + nih + 1)
            if env.exprs[m_fn][0] != "bvar" or env.exprs[m_fn][1] != expected_h_bv or len(m_args) != nf:
                return None
            for fi in range(nf):
                expected_f_bv = (nf + nih) - fi
                if env.exprs[m_args[fi]][0] != "bvar" or env.exprs[m_args[fi]][1] != expected_f_bv:
                    return None
        else:
            if env.exprs[m_fn][0] != "bvar" or env.exprs[m_fn][1] != 0 or len(m_args) != 1:
                return None
            if ((mask >> j) & 1) != 0:
                return None
            pf_fn, pf_args = env.unwind_app(m_args[0])
            if not env.is_const(pf_fn, "Nat.ne_of_beq_eq_false") or len(pf_args) != 3:
                return None

    # Verify nested-inductive auxiliary minors are pure `... => PUnit.unit`
    for aux_j in range(len(ind.ctors), ind.rec_num_minors):
        m_cur = rec_args[minors_start + aux_j]
        while env.exprs[m_cur][0] == "lam":
            m_cur = env.exprs[m_cur][1]["body"]
        if not env.is_const(m_cur, "PUnit.unit"):
            return None

    return SparseSpec(
        decl_name=decl_name,
        ind_name=ind_name,
        num_params=num_params,
        mask=mask,
        handled_cidxs=tuple(handled_cidxs),
        handled_ctors=tuple(handled_ctors),
        all_ctors=ind.ctors,
    )


@dataclasses.dataclass(frozen=True)
class SymVar:
    vid: int


@dataclasses.dataclass(frozen=True)
class SymCtor:
    ctor: str
    fields: tuple["SymTerm", ...]


@dataclasses.dataclass(frozen=True)
class SymUnit:
    pass


@dataclasses.dataclass(frozen=True)
class SymNatLit:
    n: int


@dataclasses.dataclass(frozen=True)
class SymOpaque:
    eid: int


SymTerm = SymVar | SymCtor | SymUnit | SymNatLit | SymOpaque


def sym_refine(term: SymTerm, target_vid: int, replacement: SymTerm) -> SymTerm:
    if isinstance(term, SymVar):
        return replacement if term.vid == target_vid else term
    if isinstance(term, SymCtor):
        return SymCtor(term.ctor, tuple(sym_refine(f, target_vid, replacement) for f in term.fields))
    return term


def eval_expr_to_sym(env: ExportEnv, eid: int, sym_stack: list[SymTerm]) -> SymTerm | None:
    nat_v = env.extract_nat_lit(eid)
    if nat_v is not None:
        return SymCtor("Nat.zero", ()) if nat_v == 0 else SymNatLit(nat_v)
    k, v = env.exprs[eid]
    if k == "bvar":
        idx = len(sym_stack) - 1 - v
        return sym_stack[idx] if 0 <= idx < len(sym_stack) else None
    if k == "const":
        nm = env.names[v["name"]]
        if nm == "Unit.unit":
            return SymUnit()
        if nm in env.ctor_to_ind:
            _, cd = env.ctor_to_ind[nm]
            if cd.num_params == 0 and cd.num_fields == 0:
                return SymCtor(nm, ())
        return SymOpaque(eid)
    if k == "app":
        fn_id, args = env.unwind_app(eid)
        cn = env.const_name(fn_id)
        if cn and cn in env.ctor_to_ind:
            _, cd = env.ctor_to_ind[cn]
            if len(args) == cd.num_params + cd.num_fields:
                f_syms = []
                for a in args[cd.num_params :]:
                    s = eval_expr_to_sym(env, a, sym_stack)
                    if s is None:
                        return None
                    f_syms.append(s)
                return SymCtor(cn, tuple(f_syms))
        return None
    return None


def sym_matches_pattern(
    env: ExportEnv,
    pat_eid: int,
    sym: SymTerm,
    n_pat_vars: int,
    neg_constraints: dict[int, frozenset[str]],
    bindings: dict[int, SymTerm],
) -> bool:
    nat_v = env.extract_nat_lit(pat_eid)
    if nat_v is not None:
        if nat_v == 0:
            if isinstance(sym, SymCtor):
                return sym.ctor == "Nat.zero" and len(sym.fields) == 0
            if isinstance(sym, SymNatLit):
                return sym.n == 0
            if isinstance(sym, SymVar):
                excl = neg_constraints.get(sym.vid, frozenset())
                return "Nat.zero" not in excl and "nat:0" not in excl
            return False
        if isinstance(sym, SymNatLit):
            return sym.n == nat_v
        if isinstance(sym, SymCtor):
            return sym.ctor != "Nat.zero"
        if isinstance(sym, SymVar):
            return f"nat:{nat_v}" not in neg_constraints.get(sym.vid, frozenset())
        return False

    k, v = env.exprs[pat_eid]
    if k == "bvar":
        if v < n_pat_vars:
            if v in bindings:
                return bindings[v] == sym
            bindings[v] = sym
            return True
        return False
    if k == "const":
        nm = env.names[v["name"]]
        if nm in env.ctor_to_ind:
            _, cd = env.ctor_to_ind[nm]
            if cd.num_params == 0 and cd.num_fields == 0:
                if isinstance(sym, SymCtor):
                    return sym.ctor == nm and len(sym.fields) == 0
                if isinstance(sym, SymVar):
                    return nm not in neg_constraints.get(sym.vid, frozenset())
                return False
        return True
    if k == "app":
        fn_id, args = env.unwind_app(pat_eid)
        cn = env.const_name(fn_id)
        if cn and cn in env.ctor_to_ind:
            _, cd = env.ctor_to_ind[cn]
            if len(args) == cd.num_params + cd.num_fields:
                if isinstance(sym, SymCtor):
                    if sym.ctor != cn or len(sym.fields) != cd.num_fields:
                        return False
                    for pa, sf in zip(args[cd.num_params :], sym.fields):
                        if not sym_matches_pattern(env, pa, sf, n_pat_vars, neg_constraints, bindings):
                            return False
                    return True
                if isinstance(sym, SymVar):
                    return cn not in neg_constraints.get(sym.vid, frozenset())
                return False
    return True


def verify_match_decl(
    env: ExportEnv,
    decl_name: str,
    body: dict[str, Any],
    verified_sparse: dict[str, SparseSpec],
) -> MatchSpec | None:
    ty_binders: list[tuple[str, int]] = []
    cur_t = body["type"]
    while env.exprs[cur_t][0] == "forallE":
        v = env.exprs[cur_t][1]
        ty_binders.append((env.names[v["name"]], v["type"]))
        cur_t = v["body"]
    ret_fn, ret_args = env.unwind_app(cur_t)
    if env.exprs[ret_fn][0] != "bvar" or not ret_args:
        return None
    n_ty = len(ty_binders)
    motive_idx = n_ty - 1 - env.exprs[ret_fn][1]
    if motive_idx < 0:
        return None
    nd = len(ret_args)
    for di in range(nd):
        if env.exprs[ret_args[di]][0] != "bvar" or env.exprs[ret_args[di]][1] != (n_ty - 1 - (motive_idx + 1 + di)):
            return None
    num_params = motive_idx
    alts_start = motive_idx + 1 + nd
    num_alts = n_ty - alts_start
    if num_alts < 1:
        return None

    arms: list[MatchArmSpec] = []
    for ai in range(num_alts):
        h_ty = ty_binders[alts_start + ai][1]
        bnames: list[str] = []
        btypes: list[int] = []
        c2 = h_ty
        while env.exprs[c2][0] == "forallE":
            v = env.exprs[c2][1]
            bnames.append(env.names[v["name"]])
            btypes.append(v["type"])
            c2 = v["body"]
        is_unit_thunk = False
        if len(btypes) == 1 and env.is_const(btypes[0], "Unit"):
            if not env.has_free_bvar(c2, 0, {}):
                is_unit_thunk = True
        m_fn, m_args = env.unwind_app(c2)
        expected_m_bv = (alts_start + ai - motive_idx) + len(bnames) - 1
        if env.exprs[m_fn][0] != "bvar" or env.exprs[m_fn][1] != expected_m_bv or len(m_args) != nd:
            return None
        arms.append(MatchArmSpec(
            binder_names=() if is_unit_thunk else tuple(bnames),
            is_unit_thunk=is_unit_thunk,
            pat_exprs=tuple(m_args),
        ))

    cur_v = body["value"]
    for _ in range(n_ty):
        if env.exprs[cur_v][0] != "lam":
            return None
        cur_v = env.exprs[cur_v][1]["body"]

    next_vid = [nd]
    reached_arms: set[int] = set()

    def fresh_var() -> SymVar:
        v = SymVar(next_vid[0])
        next_vid[0] += 1
        return v

    init_stack: list[SymTerm] = (
        [SymOpaque(-1 - i) for i in range(num_params + 1)]
        + [SymVar(i) for i in range(nd)]
        + [SymOpaque(100000 + i) for i in range(num_alts)]
    )
    init_discrs = tuple(SymVar(i) for i in range(nd))

    def verify_node(
        eid: int,
        sym_stack: list[SymTerm],
        discrs: tuple[SymTerm, ...],
        neg_cons: dict[int, frozenset[str]],
    ) -> bool:
        k, v = env.exprs[eid]
        if k == "letE":
            sv = eval_expr_to_sym(env, v["value"], sym_stack)
            if sv is None:
                sv = SymOpaque(v["value"])
            return verify_node(v["body"], sym_stack + [sv], discrs, neg_cons)
        fn_id, args = env.unwind_app(eid)
        fk, fv = env.exprs[fn_id]

        if fk == "bvar":
            slot = len(sym_stack) - 1 - fv
            if alts_start <= slot < n_ty:
                ai = slot - alts_start
                arm = arms[ai]
                if arm.is_unit_thunk:
                    if len(args) != 1 or not env.is_const(args[0], "Unit.unit"):
                        return False
                    pat_env: list[SymTerm] = [SymOpaque(-1)] * (alts_start + ai) + [SymUnit()]
                else:
                    if len(args) != len(arm.binder_names):
                        return False
                    arg_syms: list[SymTerm] = []
                    for a in args:
                        s = eval_expr_to_sym(env, a, sym_stack)
                        if s is None:
                            return False
                        arg_syms.append(s)
                    pat_env = [SymOpaque(-1)] * (alts_start + ai) + arg_syms
                for di in range(nd):
                    inst_pat = eval_expr_to_sym(env, arm.pat_exprs[di], pat_env)
                    if inst_pat != discrs[di]:
                        return False
                for earlier_i in range(ai):
                    earlier = arms[earlier_i]
                    n_pv = 1 if earlier.is_unit_thunk else len(earlier.binder_names)
                    binds: dict[int, SymTerm] = {}
                    all_match = True
                    for di in range(nd):
                        if not sym_matches_pattern(env, earlier.pat_exprs[di], discrs[di], n_pv, neg_cons, binds):
                            all_match = False
                            break
                    if all_match:
                        return False
                reached_arms.add(ai)
                return True
            return False

        if fk == "const":
            cn = env.names[fv["name"]]
            if cn in verified_sparse:
                sp = verified_sparse[cn]
                expected = sp.num_params + 2 + len(sp.handled_ctors) + 1
                if len(args) != expected:
                    return False
                scrut_sym = eval_expr_to_sym(env, args[sp.num_params + 1], sym_stack)
                if not isinstance(scrut_sym, SymVar):
                    return False
                for bi, ctor in enumerate(sp.handled_ctors):
                    br = args[sp.num_params + 2 + bi]
                    fvars = tuple(fresh_var() for _ in range(ctor.num_fields))
                    b_cur = br
                    for _ in range(ctor.num_fields):
                        if env.exprs[b_cur][0] != "lam":
                            return False
                        b_cur = env.exprs[b_cur][1]["body"]
                    repl = SymCtor(ctor.name, fvars)
                    new_stack = [sym_refine(s, scrut_sym.vid, repl) for s in sym_stack] + list(fvars)
                    new_discrs = tuple(sym_refine(d, scrut_sym.vid, repl) for d in discrs)
                    if not verify_node(b_cur, new_stack, new_discrs, neg_cons):
                        return False
                else_br = args[-1]
                if env.exprs[else_br][0] != "lam":
                    return False
                else_body = env.exprs[else_br][1]["body"]
                new_neg = dict(neg_cons)
                prev_excl = new_neg.get(scrut_sym.vid, frozenset())
                new_neg[scrut_sym.vid] = prev_excl | frozenset(c.name for c in sp.handled_ctors)
                return verify_node(else_body, sym_stack + [SymOpaque(-99)], discrs, new_neg)

            if cn.endswith(".casesOn"):
                ind_name = cn[: -len(".casesOn")]
                if ind_name not in env.inductives:
                    return False
                ind = env.inductives[ind_name]
                if ind.num_indices != 0:
                    return False
                expected = ind.num_params + 2 + len(ind.ctors)
                if len(args) != expected:
                    return False
                scrut_sym = eval_expr_to_sym(env, args[ind.num_params + 1], sym_stack)
                if not isinstance(scrut_sym, SymVar):
                    return False
                for ci, ctor in enumerate(ind.ctors):
                    br = args[ind.num_params + 2 + ci]
                    fvars = tuple(fresh_var() for _ in range(ctor.num_fields))
                    b_cur = br
                    for _ in range(ctor.num_fields):
                        if env.exprs[b_cur][0] != "lam":
                            return False
                        b_cur = env.exprs[b_cur][1]["body"]
                    repl = SymCtor(ctor.name, fvars)
                    new_stack = [sym_refine(s, scrut_sym.vid, repl) for s in sym_stack] + list(fvars)
                    new_discrs = tuple(sym_refine(d, scrut_sym.vid, repl) for d in discrs)
                    if not verify_node(b_cur, new_stack, new_discrs, neg_cons):
                        return False
                return True

            if cn == "dite" and len(args) == 5:
                cond_fn, cond_args = env.unwind_app(args[1])
                dec_fn, dec_args = env.unwind_app(args[2])
                if (
                    env.is_const(cond_fn, "Eq")
                    and len(cond_args) == 3
                    and env.is_const(cond_args[0], "Nat")
                    and env.is_const(dec_fn, "instDecidableEqNat")
                    and len(dec_args) == 2
                    and env.expr_struct_eq(dec_args[0], cond_args[1])
                    and env.expr_struct_eq(dec_args[1], cond_args[2])
                ):
                    scrut_sym = eval_expr_to_sym(env, cond_args[1], sym_stack)
                    lit_v = env.extract_nat_lit(cond_args[2])
                    if isinstance(scrut_sym, SymVar) and lit_v is not None:
                        thn_br, els_br = args[3], args[4]
                        if env.exprs[els_br][0] != "lam":
                            return False
                        # True branch may be either eta-reduced `Eq.ndrec_symm Nat lit mot inner val` (5 args)
                        # or `fun h => Eq.ndrec_symm Nat lit mot inner val h` (6 args)
                        repl = SymCtor("Nat.zero", ()) if lit_v == 0 else SymNatLit(lit_v)
                        if env.exprs[thn_br][0] == "lam":
                            thn_body = env.exprs[thn_br][1]["body"]
                            tfn, targs = env.unwind_app(thn_body)
                            thn_inner = targs[3] if env.const_name(tfn) in ("Eq.ndrec_symm", "Eq.ndrec") and len(targs) == 6 else thn_body
                            new_stack = [sym_refine(s, scrut_sym.vid, repl) for s in sym_stack] + [SymOpaque(-98)]
                        else:
                            tfn, targs = env.unwind_app(thn_br)
                            if env.const_name(tfn) not in ("Eq.ndrec_symm", "Eq.ndrec") or len(targs) != 5:
                                return False
                            thn_inner = targs[3]
                            new_stack = [sym_refine(s, scrut_sym.vid, repl) for s in sym_stack]
                        new_discrs = tuple(sym_refine(d, scrut_sym.vid, repl) for d in discrs)
                        if not verify_node(thn_inner, new_stack, new_discrs, neg_cons):
                            return False
                        els_body = env.exprs[els_br][1]["body"]
                        new_neg = dict(neg_cons)
                        prev_excl = new_neg.get(scrut_sym.vid, frozenset())
                        excl = frozenset({f"nat:{lit_v}", "Nat.zero"}) if lit_v == 0 else frozenset({f"nat:{lit_v}"})
                        new_neg[scrut_sym.vid] = prev_excl | excl
                        return verify_node(els_body, sym_stack + [SymOpaque(-97)], discrs, new_neg)
        return False

    if not verify_node(cur_v, init_stack, init_discrs, {}):
        return None
    if len(reached_arms) != num_alts:
        return None
    return MatchSpec(
        decl_name=decl_name,
        num_params=num_params,
        num_discrs=nd,
        arms=tuple(arms),
    )


# ---------------------------------------------------------------------------
# Canonical-Instance-Gated Operator Sugar + Folding Pretty-Printer
# ---------------------------------------------------------------------------

def is_canonical_bitvec_type(env: ExportEnv, eid: int) -> int | None:
    fn_id, args = env.unwind_app(eid)
    return args[0] if env.is_const(fn_id, "BitVec") and len(args) == 1 else None


def is_canonical_list_type(env: ExportEnv, eid: int) -> int | None:
    fn_id, args = env.unwind_app(eid)
    return args[0] if env.is_const(fn_id, "List") and len(args) == 1 else None


def is_canonical_decidable_inst(env: ExportEnv, cond_id: int, inst_id: int) -> bool:
    cfn, cargs = env.unwind_app(cond_id)
    ifn, iargs = env.unwind_app(inst_id)
    cname = env.const_name(cfn)
    iname = env.const_name(ifn)
    if cname is None or iname is None:
        return False
    if cname == "Eq" and len(cargs) == 3:
        ty, lhs, rhs = cargs
        if env.is_const(ty, "Bool") and iname == "instDecidableEqBool" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        if env.is_const(ty, "String") and iname == "instDecidableEqString" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        if env.is_const(ty, "Nat") and iname == "instDecidableEqNat" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        if env.is_const(ty, "Int") and iname == "Int.instDecidableEq" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        w = is_canonical_bitvec_type(env, ty)
        if w is not None and iname == "instDecidableEqBitVec" and len(iargs) == 3:
            return env.expr_struct_eq(iargs[0], w) and env.expr_struct_eq(iargs[1], lhs) and env.expr_struct_eq(iargs[2], rhs)
    if cname == "LE.le" and len(cargs) == 4:
        ty, le_inst, lhs, rhs = cargs
        if env.is_const(ty, "Nat") and env.is_const(le_inst, "instLENat") and iname == "Nat.decLe" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        if env.is_const(ty, "Int") and env.is_const(le_inst, "Int.instLEInt") and iname == "Int.decLe" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
    if cname == "LT.lt" and len(cargs) == 4:
        ty, lt_inst, lhs, rhs = cargs
        if env.is_const(ty, "Nat") and env.is_const(lt_inst, "instLTNat") and iname == "Nat.decLt" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        if env.is_const(ty, "Int") and env.is_const(lt_inst, "Int.instLTInt") and iname == "Int.decLt" and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
    return False


def is_canonical_beq_inst(env: ExportEnv, ty_id: int, inst_id: int) -> str | None:
    ifn, iargs = env.unwind_app(inst_id)
    if not env.is_const(ifn, "instBEqOfDecidableEq") or len(iargs) != 2:
        return None
    if not env.expr_struct_eq(iargs[0], ty_id):
        return None
    dec_id = iargs[1]
    if env.is_const(ty_id, "String") and env.is_const(dec_id, "instDecidableEqString"):
        return "String"
    if env.is_const(ty_id, "Bool") and env.is_const(dec_id, "instDecidableEqBool"):
        return "Bool"
    if env.is_const(ty_id, "Nat") and env.is_const(dec_id, "instDecidableEqNat"):
        return "Nat"
    w = is_canonical_bitvec_type(env, ty_id)
    if w is not None:
        dfn, dargs = env.unwind_app(dec_id)
        if env.is_const(dfn, "instDecidableEqBitVec") and len(dargs) == 1 and env.expr_struct_eq(dargs[0], w):
            return "BitVec"
    return None


class CanonicalFoldingPrinter:
    def __init__(self, env: ExportEnv, mode: str = "folded") -> None:
        self.env = env
        self.mode = mode  # "raw" | "sugar" | "folded"
        self.bvar_cache: dict[tuple[int, int], bool] = {}
        self.verified_sparse: dict[str, SparseSpec] = {}
        self.verified_match: dict[str, MatchSpec] = {}
        self.failed_aux: dict[str, str] = {}
        self.unfolded_aux_refs: set[str] = set()
        self.op_sugar_hits = 0
        self.op_nonsugar_fallbacks = 0
        self.match_fold_hits = 0

    def verify_all_aux(self, selected: list[tuple[str, str, dict[str, Any]]]) -> None:
        for kind, primary, body in selected:
            if kind == "def" and "._sparseCasesOn_" in primary:
                sp = verify_sparse_cases_on(self.env, primary, body)
                if sp is not None:
                    self.verified_sparse[primary] = sp
                else:
                    self.failed_aux[primary] = "sparse_verification_failed"
        for kind, primary, body in selected:
            if kind == "def" and ".match_" in primary:
                ms = verify_match_decl(self.env, primary, body, self.verified_sparse)
                if ms is not None:
                    self.verified_match[primary] = ms
                else:
                    self.failed_aux[primary] = "match_verification_failed"

    def fmt_const_with_us(self, val: dict[str, Any]) -> str:
        nm = self.env.names[val["name"]]
        if val["us"]:
            return f"{nm}.{{{', '.join(self.env.fmt_level(u) for u in val['us'])}}}"
        return nm

    def fmt_pattern(self, pat_eid: int, pat_vars: list[str]) -> str:
        env = self.env
        nat_v = env.extract_nat_lit(pat_eid)
        if nat_v is not None:
            return str(nat_v)
        k, v = env.exprs[pat_eid]
        if k == "bvar":
            idx = len(pat_vars) - 1 - v
            return pat_vars[idx] if 0 <= idx < len(pat_vars) else f"#{v}"
        if k == "const":
            nm = env.names[v["name"]]
            return "[]" if nm == "List.nil" else nm
        if k == "app":
            fn_id, args = env.unwind_app(pat_eid)
            cn = env.const_name(fn_id)
            if cn and cn in env.ctor_to_ind:
                _, cd = env.ctor_to_ind[cn]
                fargs = args[cd.num_params :]
                if cn == "List.nil" and not fargs:
                    return "[]"
                if cn == "List.cons" and len(fargs) == 2:
                    elems = [self.fmt_pattern(fargs[0], pat_vars)]
                    tail = fargs[1]
                    while True:
                        tfn, targs = env.unwind_app(tail)
                        tcn = env.const_name(tfn)
                        if tcn == "List.nil":
                            return f"[{', '.join(elems)}]"
                        if tcn == "List.cons" and len(targs) == 3:
                            elems.append(self.fmt_pattern(targs[1], pat_vars))
                            tail = targs[2]
                        else:
                            return f"({elems[0]} :: {self.fmt_pattern(fargs[1], pat_vars)})"
                if not fargs:
                    return cn
                return f"({cn} {' '.join(self.fmt_pattern(a, pat_vars) for a in fargs)})"
        return self.fmt_expr(pat_eid, pat_vars)

    def try_canonical_op_sugar(self, fn_id: int, args: list[int], ctx: list[str]) -> str | None:
        env = self.env
        cn = env.const_name(fn_id)
        if cn is None:
            return None

        if cn == "OfNat.ofNat" and len(args) == 3 and env.exprs[args[1]][0] == "natVal":
            ty_id, lit_id, inst_id = args
            lit_s = str(env.exprs[lit_id][1])
            ifn, iargs = env.unwind_app(inst_id)
            iname = env.const_name(ifn)
            if env.is_const(ty_id, "Nat") and iname == "instOfNatNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id):
                self.op_sugar_hits += 1
                return lit_s
            if env.is_const(ty_id, "UInt8") and iname == "UInt8.instOfNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id):
                self.op_sugar_hits += 1
                return f"({lit_s} : UInt8)"
            if env.is_const(ty_id, "UInt64") and iname == "UInt64.instOfNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id):
                self.op_sugar_hits += 1
                return f"({lit_s} : UInt64)"
            if env.is_const(ty_id, "Int") and iname == "instOfNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id):
                self.op_sugar_hits += 1
                return f"({lit_s} : Int)"
            w = is_canonical_bitvec_type(env, ty_id)
            if w is not None and iname == "BitVec.instOfNat" and len(iargs) == 2 and env.expr_struct_eq(iargs[0], w) and env.expr_struct_eq(iargs[1], lit_id):
                self.op_sugar_hits += 1
                return f"({lit_s} : BitVec {self.fmt_expr(w, ctx)})"
            ty_cn = env.const_name(ty_id)
            if ty_cn in ("Trusted.MirAst.DefId", "Trusted.MirAst.AllocId", "Trusted.MirAst.BasicBlockId", "Spec.Utf8State") and iname == "instOfNatNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id):
                self.op_sugar_hits += 1
                return f"({lit_s} : {ty_cn})"
            if ty_cn == "Spec.UsizeWord" and iname == "BitVec.instOfNat" and len(iargs) == 2 and env.expr_struct_eq(iargs[1], lit_id) and env.extract_nat_lit(iargs[0]) == 64:
                self.op_sugar_hits += 1
                return f"({lit_s} : Spec.UsizeWord)"
            self.op_nonsugar_fallbacks += 1
            return None

        bin_spec = {
            "HAdd.hAdd": ("+", "instHAdd", "instAddNat", "Int.instAdd", "BitVec.instAdd"),
            "HSub.hSub": ("-", "instHSub", "instSubNat", "Int.instSub", "BitVec.instSub"),
            "HMul.hMul": ("*", "instHMul", "instMulNat", "Int.instMul", "BitVec.instMul"),
            "HDiv.hDiv": ("/", "instHDiv", "Nat.instDiv", None, None),
            "HMod.hMod": ("%", "instHMod", "Nat.instMod", None, None),
        }
        if cn in bin_spec and len(args) == 6:
            sym, h_inst, nat_inst, int_inst, bv_inst = bin_spec[cn]
            t0, t1, t2, inst_id, a, b = args
            if env.expr_struct_eq(t0, t1) and env.expr_struct_eq(t1, t2):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, h_inst) and len(iargs) == 2 and env.expr_struct_eq(iargs[0], t0):
                    inner = iargs[1]
                    if env.is_const(t0, "Nat") and env.is_const(inner, nat_inst):
                        self.op_sugar_hits += 1
                        return f"({self.fmt_expr(a, ctx)} {sym} {self.fmt_expr(b, ctx)})"
                    if int_inst and env.is_const(t0, "Int") and env.is_const(inner, int_inst):
                        self.op_sugar_hits += 1
                        return f"({self.fmt_expr(a, ctx)} {sym}[Int] {self.fmt_expr(b, ctx)})"
                    w = is_canonical_bitvec_type(env, t0)
                    if bv_inst and w is not None:
                        bfn, bargs = env.unwind_app(inner)
                        if env.is_const(bfn, bv_inst) and len(bargs) == 1 and env.expr_struct_eq(bargs[0], w):
                            self.op_sugar_hits += 1
                            return f"({self.fmt_expr(a, ctx)} {sym}[BitVec {self.fmt_expr(w, ctx)}] {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "HPow.hPow" and len(args) == 6:
            t0, t1, t2, inst_id, a, b = args
            if env.is_const(t0, "Nat") and env.is_const(t1, "Nat") and env.is_const(t2, "Nat"):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "instHPow") and len(iargs) == 3 and env.is_const(iargs[0], "Nat") and env.is_const(iargs[1], "Nat"):
                    pfn, pargs = env.unwind_app(iargs[2])
                    if env.is_const(pfn, "instPowNat") and len(pargs) == 2 and env.is_const(pargs[0], "Nat") and env.is_const(pargs[1], "instNatPowNat"):
                        self.op_sugar_hits += 1
                        return f"({self.fmt_expr(a, ctx)} ^ {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "HAppend.hAppend" and len(args) == 6:
            t0, t1, t2, inst_id, a, b = args
            elem_ty = is_canonical_list_type(env, t0)
            if elem_ty is not None and env.expr_struct_eq(t0, t1) and env.expr_struct_eq(t1, t2):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "instHAppendOfAppend") and len(iargs) == 2 and env.expr_struct_eq(iargs[0], t0):
                    afn, aargs = env.unwind_app(iargs[1])
                    if env.is_const(afn, "List.instAppend") and len(aargs) == 1 and env.expr_struct_eq(aargs[0], elem_ty):
                        self.op_sugar_hits += 1
                        return f"({self.fmt_expr(a, ctx)} ++[List {self.fmt_expr(elem_ty, ctx)}] {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "HAnd.hAnd" and len(args) == 6:
            t0, t1, t2, inst_id, a, b = args
            w = is_canonical_bitvec_type(env, t0)
            if w is not None and env.expr_struct_eq(t0, t1) and env.expr_struct_eq(t1, t2):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "instHAndOfAndOp") and len(iargs) == 2 and env.expr_struct_eq(iargs[0], t0):
                    afn, aargs = env.unwind_app(iargs[1])
                    if env.is_const(afn, "BitVec.instAndOp") and len(aargs) == 1 and env.expr_struct_eq(aargs[0], w):
                        self.op_sugar_hits += 1
                        return f"({self.fmt_expr(a, ctx)} &&&[BitVec {self.fmt_expr(w, ctx)}] {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn in ("LE.le", "LT.lt") and len(args) == 4:
            ty_id, inst_id, a, b = args
            sym = "≤" if cn == "LE.le" else "<"
            nat_i = "instLENat" if cn == "LE.le" else "instLTNat"
            int_i = "Int.instLEInt" if cn == "LE.le" else "Int.instLTInt"
            bv_i = "instLEBitVec" if cn == "LE.le" else "instLTBitVec"
            if env.is_const(ty_id, "Nat") and env.is_const(inst_id, nat_i):
                self.op_sugar_hits += 1
                return f"({self.fmt_expr(a, ctx)} {sym} {self.fmt_expr(b, ctx)})"
            if env.is_const(ty_id, "Int") and env.is_const(inst_id, int_i):
                self.op_sugar_hits += 1
                return f"({self.fmt_expr(a, ctx)} {sym}[Int] {self.fmt_expr(b, ctx)})"
            w = is_canonical_bitvec_type(env, ty_id)
            if w is not None:
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, bv_i) and len(iargs) == 1 and env.expr_struct_eq(iargs[0], w):
                    self.op_sugar_hits += 1
                    return f"({self.fmt_expr(a, ctx)} {sym}u[BitVec {self.fmt_expr(w, ctx)}] {self.fmt_expr(b, ctx)})"
            if env.is_const(ty_id, "Trusted.MirAst.AllocId") and env.is_const(inst_id, nat_i):
                self.op_sugar_hits += 1
                return f"({self.fmt_expr(a, ctx)} {sym}[Trusted.MirAst.AllocId] {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn in ("BEq.beq", "bne") and len(args) == 4:
            ty_id, inst_id, a, b = args
            lbl = is_canonical_beq_inst(env, ty_id, inst_id)
            if lbl is not None:
                sym = "==" if cn == "BEq.beq" else "!="
                ty_s = self.fmt_expr(ty_id, ctx)
                self.op_sugar_hits += 1
                return f"({self.fmt_expr(a, ctx)} {sym}[{ty_s}] {self.fmt_expr(b, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "Membership.mem" and len(args) == 5:
            elem_ty, coll_ty, inst_id, coll, elem = args
            list_elem = is_canonical_list_type(env, coll_ty)
            if list_elem is not None and env.expr_struct_eq(elem_ty, list_elem):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "List.instMembership") and len(iargs) == 1 and env.expr_struct_eq(iargs[0], elem_ty):
                    self.op_sugar_hits += 1
                    return f"({self.fmt_expr(elem, ctx)} ∈[List {self.fmt_expr(elem_ty, ctx)}] {self.fmt_expr(coll, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "ite" and len(args) == 5:
            ret_ty, cond, dec_inst, thn, els = args
            if is_canonical_decidable_inst(env, cond, dec_inst):
                self.op_sugar_hits += 1
                return f"(if {self.fmt_expr(cond, ctx)} then {self.fmt_expr(thn, ctx)} else {self.fmt_expr(els, ctx)} : {self.fmt_expr(ret_ty, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        if cn == "Decidable.decide" and len(args) == 2:
            cond, dec_inst = args
            if is_canonical_decidable_inst(env, cond, dec_inst):
                self.op_sugar_hits += 1
                return f"(decide {self.fmt_expr(cond, ctx)})"
            self.op_nonsugar_fallbacks += 1
            return None

        return None

    def try_fold_match(self, fn_id: int, args: list[int], ctx: list[str]) -> str | None:
        cn = self.env.const_name(fn_id)
        if cn is None or cn not in self.verified_match:
            return None
        ms = self.verified_match[cn]
        expected_args = ms.num_params + 1 + ms.num_discrs + len(ms.arms)
        if len(args) < expected_args:
            self.unfolded_aux_refs.add(cn)
            return None
        extra_args = args[expected_args:]
        mot_id = args[ms.num_params]
        discr_ids = args[ms.num_params + 1 : ms.num_params + 1 + ms.num_discrs]
        alt_ids = args[ms.num_params + 1 + ms.num_discrs : expected_args]

        mot_ret_s: str | None = None
        mcur = mot_id
        non_dep = True
        for _ in range(ms.num_discrs):
            if self.env.exprs[mcur][0] != "lam":
                non_dep = False
                break
            mbody = self.env.exprs[mcur][1]["body"]
            if self.env.has_free_bvar(mbody, 0, self.bvar_cache):
                non_dep = False
                break
            mcur = mbody
        if non_dep:
            mot_ret_s = self.fmt_expr(mcur, ctx + ["_"] * ms.num_discrs)

        discrs_s = ", ".join(self.fmt_expr(d, ctx) for d in discr_ids)
        arm_strs: list[str] = []
        for arm, alt_id in zip(ms.arms, alt_ids):
            if arm.is_unit_thunk:
                if self.env.exprs[alt_id][0] == "lam":
                    v = self.env.exprs[alt_id][1]
                    bn = self.env.pick_binder(self.env.names[v["name"]], ctx)
                    body_s = self.fmt_expr(v["body"], ctx + [bn])
                else:
                    body_s = f"({self.fmt_expr(alt_id, ctx)} Unit.unit)"
                pat_s = ", ".join(self.fmt_pattern(pe, ["_"]) for pe in arm.pat_exprs)
                arm_strs.append(f"| {pat_s} => {body_s}")
            else:
                nvars = len(arm.binder_names)
                local_names: list[str] = []
                cur_a = alt_id
                peeled = 0
                cur_ctx = list(ctx)
                while peeled < nvars and self.env.exprs[cur_a][0] == "lam":
                    v = self.env.exprs[cur_a][1]
                    bn = self.env.pick_binder(self.env.names[v["name"]], cur_ctx)
                    local_names.append(bn)
                    cur_ctx.append(bn)
                    cur_a = v["body"]
                    peeled += 1
                if peeled == nvars:
                    body_s = self.fmt_expr(cur_a, cur_ctx)
                else:
                    rem = nvars - peeled
                    extra = []
                    for ri in range(rem):
                        bn = self.env.pick_binder(arm.binder_names[peeled + ri], cur_ctx)
                        local_names.append(bn)
                        cur_ctx.append(bn)
                        extra.append(bn)
                    fn_part = self.fmt_expr(cur_a, cur_ctx[: len(ctx) + peeled])
                    body_s = f"({fn_part} {' '.join(extra)})"
                pat_s = ", ".join(self.fmt_pattern(pe, local_names) for pe in arm.pat_exprs)
                arm_strs.append(f"| {pat_s} => {body_s}")

        self.match_fold_hits += 1
        ret_ann = f" : {mot_ret_s}" if mot_ret_s is not None else f" [motive := {self.fmt_expr(mot_id, ctx)}]"
        base = f"(match {discrs_s}{ret_ann} with {' '.join(arm_strs)})"
        if extra_args:
            return f"({base} {' '.join(self.fmt_expr(a, ctx) for a in extra_args)})"
        return base

    def fmt_expr(self, eid: int, ctx: list[str]) -> str:
        env = self.env
        kind, val = env.exprs[eid]
        if kind == "bvar":
            idx = len(ctx) - 1 - val
            return ctx[idx] if 0 <= idx < len(ctx) else f"#{val}"
        if kind == "natVal":
            return f"(natVal {val})" if self.mode == "raw" else str(val)
        if kind == "strVal":
            return json.dumps(val, ensure_ascii=False)
        if kind == "sort":
            lvl = env.fmt_level(val)
            return "Prop" if lvl == "0" else ("Type" if lvl == "1" else f"Sort {lvl}")
        if kind == "const":
            nm = env.names[val["name"]]
            if nm in self.verified_match or nm in self.verified_sparse:
                self.unfolded_aux_refs.add(nm)
            if self.mode in ("sugar", "folded") and nm == "Nat.zero" and not val["us"]:
                return "0"
            return self.fmt_const_with_us(val)
        if kind == "mdata":
            return f"(mdata {json.dumps(val['data'], sort_keys=True)} {self.fmt_expr(val['expr'], ctx)})"
        if kind == "proj":
            return f"({self.fmt_expr(val['struct'], ctx)}).({env.names[val['typeName']]}.{val['idx']})"
        if kind == "lam":
            bn = env.pick_binder(env.names[val["name"]], ctx)
            return f"(fun ({bn} : {self.fmt_expr(val['type'], ctx)}) => {self.fmt_expr(val['body'], ctx + [bn])})"
        if kind == "letE":
            bn = env.pick_binder(env.names[val["name"]], ctx)
            return f"(let {bn} : {self.fmt_expr(val['type'], ctx)} := {self.fmt_expr(val['value'], ctx)}; {self.fmt_expr(val['body'], ctx + [bn])})"
        if kind == "forallE":
            ty = self.fmt_expr(val["type"], ctx)
            if self.mode in ("sugar", "folded") and not env.has_free_bvar(val["body"], 0, self.bvar_cache):
                return f"({ty} → {self.fmt_expr(val['body'], ctx + ['_'])})"
            bn = env.pick_binder(env.names[val["name"]], ctx)
            q = "∀" if self.mode in ("sugar", "folded") else "forall"
            return f"({q} ({bn} : {ty}), {self.fmt_expr(val['body'], ctx + [bn])})"
        if kind == "app":
            fn_id, args = env.unwind_app(eid)
            if self.mode == "folded":
                folded = self.try_fold_match(fn_id, args, ctx)
                if folded is not None:
                    return folded
                op_s = self.try_canonical_op_sugar(fn_id, args, ctx)
                if op_s is not None:
                    return op_s
            if self.mode in ("sugar", "folded"):
                if env.is_const(fn_id, "OfNat.ofNat") and len(args) == 3 and env.is_const(args[0], "Nat") and env.exprs[args[1]][0] == "natVal":
                    inst_fn, inst_args = env.unwind_app(args[2])
                    if env.is_const(inst_fn, "instOfNatNat") and len(inst_args) == 1 and env.expr_struct_eq(inst_args[0], args[1]):
                        return str(env.exprs[args[1]][1])
                if env.is_const(fn_id, "Eq") and len(args) == 3:
                    return f"({self.fmt_expr(args[1], ctx)} =[{self.fmt_expr(args[0], ctx)}] {self.fmt_expr(args[2], ctx)})"
                if self.mode == "folded" and env.is_const(fn_id, "Ne") and len(args) == 3:
                    return f"({self.fmt_expr(args[1], ctx)} ≠[{self.fmt_expr(args[0], ctx)}] {self.fmt_expr(args[2], ctx)})"
                for cname, sym in (("And", "∧"), ("Or", "∨"), ("Iff", "↔")):
                    if env.is_const(fn_id, cname) and len(args) == 2:
                        return f"({self.fmt_expr(args[0], ctx)} {sym} {self.fmt_expr(args[1], ctx)})"
                if env.is_const(fn_id, "Not") and len(args) == 1:
                    return f"(¬ {self.fmt_expr(args[0], ctx)})"
                if env.is_const(fn_id, "Exists") and len(args) == 2 and env.exprs[args[1]][0] == "lam":
                    lv = env.exprs[args[1]][1]
                    bn = env.pick_binder(env.names[lv["name"]], ctx)
                    return f"(∃ ({bn} : {self.fmt_expr(args[0], ctx)}), {self.fmt_expr(lv['body'], ctx + [bn])})"
            fn_s = self.fmt_expr(fn_id, ctx)
            return f"({fn_s} {' '.join(self.fmt_expr(a, ctx) for a in args)})"
        return f"<{kind}>"

    def render(self, selected: list[tuple[str, str, dict[str, Any]]], width: int = 100) -> tuple[str, dict[str, Any]]:
        if self.mode == "folded":
            self.verify_all_aux(selected)

        rendered_by_name: dict[str, str] = {}
        ordered_names: list[str] = []
        deferred_verified: list[tuple[str, str, dict[str, Any]]] = []

        def fmt_decl(kind: str, primary: str, body: dict[str, Any]) -> str:
            if kind in ("def", "thm", "opaque", "axiom"):
                lps = [self.env.names[u] for u in body.get("levelParams", [])]
                lp_s = f".{{{', '.join(lps)}}}" if lps else ""
                ty_s = self.fmt_expr(body["type"], [])
                if "value" in body:
                    val_s = self.fmt_expr(body["value"], [])
                    return wrap_pretty(f"{kind} {primary}{lp_s} : {ty_s} :=", width) + "\n  " + wrap_pretty(val_s, width).replace("\n", "\n  ")
                return wrap_pretty(f"{kind} {primary}{lp_s} : {ty_s}", width)
            t_lines = [f"inductive {self.env.names[t['name']]} : {self.fmt_expr(t['type'], [])}" for t in body["types"]]
            t_lines += [f"  | {self.env.names[c['name']]} : {self.fmt_expr(c['type'], [])}" for c in body["ctors"]]
            return "\n".join(t_lines)

        for kind, primary, body in selected:
            ordered_names.append(primary)
            if self.mode == "folded" and (primary in self.verified_sparse or primary in self.verified_match):
                deferred_verified.append((kind, primary, body))
                continue
            rendered_by_name[primary] = fmt_decl(kind, primary, body)

        for kind, primary, body in deferred_verified:
            if primary in self.unfolded_aux_refs:
                rendered_by_name[primary] = fmt_decl(kind, primary, body)

        blocks = [rendered_by_name[nm] for nm in ordered_names if nm in rendered_by_name]
        text = "\n\n".join(blocks) + ("\n" if blocks else "")
        hidden_sparse = len([n for n in self.verified_sparse if n not in self.unfolded_aux_refs])
        hidden_match = len([n for n in self.verified_match if n not in self.unfolded_aux_refs])
        return text, {
            "mode": self.mode,
            "total_selected_decls": len(selected),
            "emitted_decls": len(blocks),
            "verified_sparse_count": len(self.verified_sparse),
            "verified_match_count": len(self.verified_match),
            "hidden_sparse_count": hidden_sparse,
            "hidden_match_count": hidden_match,
            "failed_aux": self.failed_aux,
            "unfolded_aux_refs": sorted(self.unfolded_aux_refs),
            "match_fold_hits": self.match_fold_hits,
            "op_sugar_hits": self.op_sugar_hits,
            "op_nonsugar_fallbacks": self.op_nonsugar_fallbacks,
            "lines": text.count("\n"),
            "tokens": len(TOKEN_RE.findall(text)),
            "chars": len(text),
        }


def wrap_pretty(text: str, width: int = 100) -> str:
    if len(text) <= width:
        return text
    lines, cur, depth, i, n, in_str = [], "", 0, 0, len(text), False
    while i < n:
        ch = text[i]
        if in_str:
            cur += ch
            if ch == "\\" and i + 1 < n:
                cur += text[i + 1]
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            cur += ch
        elif ch == "(":
            depth += 1
            cur += ch
        elif ch == ")":
            depth = max(0, depth - 1)
            cur += ch
        elif ch == " " and len(cur) >= width:
            lines.append(cur)
            cur = "  " * min(depth, 8)
        else:
            cur += ch
        i += 1
    if cur:
        lines.append(cur)
    return "\n".join(lines)


def filter_spec_decls(env: ExportEnv, mod_decls: set[str] | None, mod_name: str | None) -> list[tuple[str, str, dict[str, Any]]]:
    selected = []
    for kind, body in env.decls:
        primary = env.names[body["types"][0]["name"]] if kind == "inductive" else env.names[body["name"]]
        if mod_decls is not None:
            ok = (
                primary in mod_decls
                or (mod_name is not None and primary.startswith(f"_private.{mod_name}."))
                or any(primary.startswith(d + ".") for d in mod_decls)
            )
            if not ok:
                continue
        else:
            if any(primary == p or primary.startswith(p + ".") for p in ("Init", "Trusted", "Std", "Lean", "Endianness")):
                continue
        selected.append((kind, primary, body))
    return selected


def main() -> int:
    ap = argparse.ArgumentParser(description="Canonical kernel-Expr pretty-printer with verified matcher folding & canonical-instance-gated operator sugar.")
    ap.add_argument("ndjson", type=Path)
    ap.add_argument("--mode", choices=("raw", "sugar", "folded"), default="folded")
    ap.add_argument("--width", type=int, default=100)
    ap.add_argument("--stats-json", action="store_true")
    args = ap.parse_args()
    env = ExportEnv.from_ndjson(args.ndjson)
    sel = filter_spec_decls(env, None, None)
    printer = CanonicalFoldingPrinter(env, mode=args.mode)
    rendered, stats = printer.render(sel, width=args.width)
    sys.stdout.write(json.dumps(stats, indent=2) + "\n" if args.stats_json else rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
