#!/usr/bin/env python3
"""First-match-verified ASCII canonical kernel-Expr printer for leanexport 3.1.0 NDJSON.

Zero Lean runtime, zero external dependencies. Guarantees:
  1. Strict printable 7-bit ASCII output: every identifier, binder, constant,
     and string escapes any non-ASCII or unsafe character deterministically via
     `\\u{XXXX}` (with `\\` escaped), eliminating Greek/Latin/Cyrillic
     confusables, Unicode BiDi controls, ZWJ/ZWNJ, and Tag characters.
  2. Full-chain matcher verification down to kernel-primitive `I.rec`:
     `I.casesOn` -> `I.ctorIdx` -> `*._sparseCasesOn_*` -> `*.match_*` (including
     `dite`-guarded `Eq Nat` dispatch with verified proof-binder binding and
     first-match precedence across all earlier arms). Any tampered or
     non-canonical auxiliary fails closed to verbatim raw rendering.
  3. Canonical-instance-gated operator sugar (`OfNat`, `HAdd`..`HMod`, `HPow`,
     `HAppend`, `HAnd`, `LE`, `LT`, `BEq`/`bne`, `Ord`, `GetElem`/`GetElem?`,
     `Membership`, `ite`, `dite`, `Decidable.decide`).
"""
from __future__ import annotations

import argparse, json, re, sys
from pathlib import Path
from typing import Any, NamedTuple

EXPR_KEYS = ("bvar", "natVal", "strVal", "sort", "const", "app", "lam", "forallE", "letE", "proj", "mdata")
DECL_KEYS = ("axiom", "def", "opaque", "thm", "quot", "inductive")
SAFE_SEG_RE = re.compile(r"^[A-Za-z0-9_'?]+$")
TOKEN_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|\\u\{[0-9A-F]+\}|[A-Za-z0-9_.\']+|[()\[\]{}:=,|]|:=|=>|->|<->|/\\|\\/|<=|!=|==|\+\+|&&&|[+\-*/%^<>~]'
)
RESERVED = frozenset({
    "def", "thm", "axiom", "opaque", "inductive", "quot", "fun", "let", "forall",
    "exists", "match", "with", "if", "then", "else", "Prop", "Type", "Sort", "decide", "mdata", "in",
})
DEC_EQ = {"Bool": "instDecidableEqBool", "String": "instDecidableEqString", "Nat": "instDecidableEqNat", "Int": "Int.instDecidableEq"}
DEC_ORD = {
    ("LE.le", "Nat"): ("instLENat", "Nat.decLe"), ("LE.le", "Int"): ("Int.instLEInt", "Int.decLe"),
    ("LT.lt", "Nat"): ("instLTNat", "Nat.decLt"), ("LT.lt", "Int"): ("Int.instLTInt", "Int.decLt"),
}
BIN_OPS = {
    "HAdd.hAdd": ("+", "instHAdd", "instAddNat", "Int.instAdd", "BitVec.instAdd"),
    "HSub.hSub": ("-", "instHSub", "instSubNat", "Int.instSub", "BitVec.instSub"),
    "HMul.hMul": ("*", "instHMul", "instMulNat", "Int.instMul", "BitVec.instMul"),
    "HDiv.hDiv": ("/", "instHDiv", "Nat.instDiv", None, None),
    "HMod.hMod": ("%", "instHMod", "Nat.instMod", None, None),
}
ORD_INSTS = {"Nat": "instOrdNat", "Int": "Int.instOrd", "Bool": "instOrdBool", "String": "String.instOrd"}
NAT_ABBREVS = frozenset({"Trusted.MirAst.DefId", "Trusted.MirAst.AllocId", "Trusted.MirAst.BasicBlockId", "Spec.Utf8State"})


def escape_ascii_seg(seg: str) -> str:
    if seg and SAFE_SEG_RE.match(seg):
        return seg
    return "".join(c if (65 <= ord(c) <= 90 or 97 <= ord(c) <= 122 or 48 <= ord(c) <= 57 or c in "_'?") else f"\\u{{{ord(c):04X}}}" for c in seg)


def escape_ascii_name(name: str) -> str:
    return ".".join(escape_ascii_seg(p) for p in name.split("."))


def escape_ascii_str(s: str) -> str:
    esc = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t"}
    return '"' + "".join(esc[c] if c in esc else (c if 32 <= ord(c) <= 126 else f"\\u{{{ord(c):04X}}}") for c in s) + '"'


def assert_pure_ascii(text: str) -> None:
    for idx, ch in enumerate(text):
        if ord(ch) != 10 and not (32 <= ord(ch) <= 126):
            raise ValueError(f"non-ASCII U+{ord(ch):04X} at offset {idx}")


class CtorDesc(NamedTuple):
    name: str; cidx: int; num_params: int; num_fields: int; type_id: int

class IndDesc(NamedTuple):
    name: str; num_params: int; num_indices: int; ctors: tuple[CtorDesc, ...]
    rec_name: str | None; rec_num_motives: int; rec_num_minors: int; rec_minor_arities: tuple[int, ...]

class SparseSpec(NamedTuple):
    decl_name: str; ind_name: str; num_params: int; mask: int
    handled_cidxs: tuple[int, ...]; handled_ctors: tuple[CtorDesc, ...]

class MatchArmSpec(NamedTuple):
    binder_names: tuple[str, ...]; is_unit_thunk: bool; pat_exprs: tuple[int, ...]

class MatchSpec(NamedTuple):
    decl_name: str; num_params: int; num_discrs: int; arms: tuple[MatchArmSpec, ...]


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
        self.all_escaped_const_names: set[str] = set()
        self.meta: dict[str, Any] = {}

    @classmethod
    def from_ndjson(cls, path: Path) -> "ExportEnv":
        env = cls()
        with path.open("r", encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                obj = json.loads(line)
                if "meta" in obj:
                    env.meta = obj["meta"]
                elif "in" in obj:
                    sub = obj.get("str") or obj.get("num")
                    pre = env.names[sub["pre"]]
                    tail = sub["str"] if "str" in obj else str(sub["i"])
                    env.names[obj["in"]] = f"{pre}.{tail}" if pre else tail
                elif "il" in obj:
                    idx = obj["il"]
                    for k in ("succ", "param", "max", "imax"):
                        if k in obj:
                            env.levels[idx] = (k, obj[k]) if k in ("succ", "param") else (k, obj[k][0], obj[k][1])
                elif "ie" in obj:
                    for k in EXPR_KEYS:
                        if k in obj:
                            env.exprs[obj["ie"]] = (k, obj[k]); break
                else:
                    for k in DECL_KEYS:
                        if k in obj:
                            body = obj[k]; env.decls.append((k, body))
                            if k == "inductive":
                                env._index_inductive(body)
                            else:
                                nm = env.names[body["name"]]
                                env.decl_by_name[nm] = (k, body); env._reg_const(nm)
                            break
        return env

    def _reg_const(self, nm: str) -> None:
        self.all_const_names.add(nm); self.all_escaped_const_names.add(escape_ascii_name(nm))

    def _index_inductive(self, body: dict[str, Any]) -> None:
        by_ind: dict[str, list[CtorDesc]] = {}
        for c in body.get("ctors", []):
            cn, ind_n = self.names[c["name"]], self.names[c["induct"]]
            cd = CtorDesc(cn, c["cidx"], c["numParams"], c["numFields"], c["type"])
            by_ind.setdefault(ind_n, []).append(cd); self.ctor_to_ind[cn] = (ind_n, cd); self._reg_const(cn)
        recs = {self.names[r["name"]]: r for r in body.get("recs", [])}
        for rn in recs:
            self._reg_const(rn)
        for t in body.get("types", []):
            ind_n = self.names[t["name"]]; self._reg_const(ind_n); self.decl_by_name[ind_n] = ("inductive", body)
            ctors = tuple(sorted(by_ind.get(ind_n, []), key=lambda x: x.cidx))
            rec_name, r = f"{ind_n}.rec", recs.get(f"{ind_n}.rec")
            arities: list[int] = []
            if r:
                binders, _ = self.unwind_forall(r["type"])
                ms = r["numParams"] + r["numMotives"]
                arities = [len(self.unwind_forall(binders[ms + mi][1])[0]) for mi in range(r["numMinors"]) if ms + mi < len(binders)]
            self.inductives[ind_n] = IndDesc(
                ind_n, t["numParams"], t["numIndices"], ctors, rec_name if r else None,
                r["numMotives"] if r else 1, r["numMinors"] if r else len(ctors), tuple(arities),
            )

    def unwind_forall(self, eid: int) -> tuple[list[tuple[str, int]], int]:
        out, cur = [], eid
        while self.exprs[cur][0] == "forallE":
            v = self.exprs[cur][1]; out.append((self.names[v["name"]], v["type"])); cur = v["body"]
        return out, cur

    def unwind_app(self, eid: int) -> tuple[int, list[int]]:
        args, cur = [], eid
        while self.exprs[cur][0] == "app":
            _, v = self.exprs[cur]; args.append(v["arg"]); cur = v["fn"]
        args.reverse(); return cur, args

    def peel_lams(self, eid: int, count: int) -> int | None:
        cur = eid
        for _ in range(count):
            if self.exprs[cur][0] != "lam":
                return None
            cur = self.exprs[cur][1]["body"]
        return cur

    def fmt_level(self, lid: int) -> str:
        k, cur = 0, lid
        while self.levels[cur][0] == "succ":
            k += 1; cur = self.levels[cur][1]
        node = self.levels[cur]
        if node[0] == "zero":
            return str(k)
        base = escape_ascii_name(self.names[node[1]]) if node[0] == "param" else f"({node[0]} {self.fmt_level(node[1])} {self.fmt_level(node[2])})"
        return f"({base}+{k})" if k else base

    def expr_struct_eq(self, a: int, b: int) -> bool:
        if a == b:
            return True
        ka, va = self.exprs[a]; kb, vb = self.exprs[b]
        if ka != kb:
            return False
        if ka in ("bvar", "natVal", "strVal"): return va == vb
        if ka == "sort": return self.fmt_level(va) == self.fmt_level(vb)
        if ka == "const":
            return self.names[va["name"]] == self.names[vb["name"]] and [self.fmt_level(u) for u in va["us"]] == [self.fmt_level(u) for u in vb["us"]]
        if ka == "app": return self.expr_struct_eq(va["fn"], vb["fn"]) and self.expr_struct_eq(va["arg"], vb["arg"])
        if ka in ("lam", "forallE"): return self.expr_struct_eq(va["type"], vb["type"]) and self.expr_struct_eq(va["body"], vb["body"])
        if ka == "letE":
            return self.expr_struct_eq(va["type"], vb["type"]) and self.expr_struct_eq(va["value"], vb["value"]) and self.expr_struct_eq(va["body"], vb["body"])
        if ka == "proj":
            return self.names[va["typeName"]] == self.names[vb["typeName"]] and va["idx"] == vb["idx"] and self.expr_struct_eq(va["struct"], vb["struct"])
        return ka == "mdata" and va["data"] == vb["data"] and self.expr_struct_eq(va["expr"], vb["expr"])

    def has_free_bvar(self, eid: int, target: int, cache: dict[tuple[int, int], bool]) -> bool:
        key = (eid, target)
        if key in cache:
            return cache[key]
        k, v = self.exprs[eid]
        if k == "bvar": res = v == target
        elif k == "app": res = self.has_free_bvar(v["fn"], target, cache) or self.has_free_bvar(v["arg"], target, cache)
        elif k in ("lam", "forallE"): res = self.has_free_bvar(v["type"], target, cache) or self.has_free_bvar(v["body"], target + 1, cache)
        elif k == "letE":
            res = self.has_free_bvar(v["type"], target, cache) or self.has_free_bvar(v["value"], target, cache) or self.has_free_bvar(v["body"], target + 1, cache)
        elif k in ("proj", "mdata"): res = self.has_free_bvar(v["struct" if k == "proj" else "expr"], target, cache)
        else: res = False
        cache[key] = res; return res

    def const_name(self, eid: int) -> str | None:
        k, v = self.exprs[eid]; return self.names[v["name"]] if k == "const" else None

    def is_const(self, eid: int, expected: str) -> bool:
        return self.const_name(eid) == expected

    def unwrap1(self, eid: int, cname: str) -> int | None:
        fn_id, args = self.unwind_app(eid); return args[0] if self.is_const(fn_id, cname) and len(args) == 1 else None

    def extract_nat_lit(self, eid: int) -> int | None:
        k, v = self.exprs[eid]
        if k == "natVal": return int(v)
        if k == "const" and self.names[v["name"]] == "Nat.zero" and not v["us"]: return 0
        if k == "app":
            fn_id, args = self.unwind_app(eid)
            if self.is_const(fn_id, "OfNat.ofNat") and len(args) == 3 and self.is_const(args[0], "Nat") and self.exprs[args[1]][0] == "natVal":
                ifn, iargs = self.unwind_app(args[2])
                if self.is_const(ifn, "instOfNatNat") and len(iargs) == 1 and self.expr_struct_eq(iargs[0], args[1]):
                    return int(self.exprs[args[1]][1])
        return None

    def pick_binder(self, raw_name: str, ctx: list[str]) -> str:
        base = raw_name.split("._@.")[0] if "._@." in raw_name else raw_name
        parts = [p for p in base.split(".") if p and not p.isdigit() and p not in ("_hyg", "_hygCtx")]
        cand = escape_ascii_seg(parts[-1]) if parts else "x"
        if not cand or cand.startswith("_") or cand[0].isdigit():
            cand = "x"
        if cand not in ctx and cand not in self.all_escaped_const_names and cand not in RESERVED:
            return cand
        i = 1
        while f"{cand}_{i}" in ctx or f"{cand}_{i}" in self.all_escaped_const_names or f"{cand}_{i}" in RESERVED:
            i += 1
        return f"{cand}_{i}"


# --- Full-Chain Matcher Verification: casesOn -> ctorIdx -> _sparseCasesOn_ -> match_ ---

def _check_bvars(env: ExportEnv, args: list[int], expected: list[int]) -> bool:
    return len(args) == len(expected) and all(env.exprs[a] == ("bvar", b) for a, b in zip(args, expected))


def _verify_punit_aux(env: ExportEnv, ind: IndDesc, rec_args: list[int], np: int) -> bool:
    for aux_mi in range(1, ind.rec_num_motives):
        am = rec_args[np + aux_mi]
        if env.exprs[am][0] != "lam" or not env.is_const(env.exprs[am][1]["body"], "PUnit"):
            return False
    ms = np + ind.rec_num_motives
    for aux_j in range(len(ind.ctors), ind.rec_num_minors):
        c = rec_args[ms + aux_j]
        while env.exprs[c][0] == "lam":
            c = env.exprs[c][1]["body"]
        if not env.is_const(c, "PUnit.unit"):
            return False
    return True


def verify_cases_on(env: ExportEnv, ind_name: str) -> IndDesc | None:
    """Verify `I.casesOn` directly against kernel-primitive `I.rec`."""
    ind = env.inductives.get(ind_name)
    dk, body = env.decl_by_name.get(f"{ind_name}.casesOn", ("", {}))
    if ind is None or ind.num_indices != 0 or ind.rec_name is None or dk != "def" or "value" not in body:
        return None
    np, nl = ind.num_params, ind.num_params + 2 + len(ind.ctors)
    if (cur := env.peel_lams(body["value"], nl)) is None:
        return None
    rec_fn, rec_args = env.unwind_app(cur)
    if (
        not env.is_const(rec_fn, ind.rec_name) or len(rec_args) != np + ind.rec_num_motives + ind.rec_num_minors + 1
        or not _check_bvars(env, rec_args[: np + 1], [nl - 1 - i for i in range(np + 1)])
        or env.exprs[rec_args[-1]] != ("bvar", nl - 1 - (np + 1)) or not _verify_punit_aux(env, ind, rec_args, np)
    ):
        return None
    ms = np + ind.rec_num_motives
    for j, ctor in enumerate(ind.ctors):
        nf = ctor.num_fields
        nih = (ind.rec_minor_arities[j] if j < len(ind.rec_minor_arities) else nf) - nf
        outer_bv = nl - 1 - (np + 2 + j)
        if nih < 0:
            return None
        if nih == 0 and env.exprs[rec_args[ms + j]] == ("bvar", outer_bv):
            continue
        if (m_cur := env.peel_lams(rec_args[ms + j], nf + nih)) is None:
            return None
        m_fn, m_args = env.unwind_app(m_cur)
        if env.exprs[m_fn] != ("bvar", outer_bv + nf + nih) or not _check_bvars(env, m_args, [nf + nih - 1 - fi for fi in range(nf)]):
            return None
    return ind


def verify_ctor_idx(env: ExportEnv, ind_name: str, verified_cases: dict[str, IndDesc]) -> bool:
    """Verify `I.ctorIdx` maps every constructor `j` strictly to `natVal j`."""
    ind = env.inductives.get(ind_name)
    dk, body = env.decl_by_name.get(f"{ind_name}.ctorIdx", ("", {}))
    if ind is None or dk != "def" or "value" not in body or (cur := env.peel_lams(body["value"], ind.num_params + 1)) is None:
        return False
    np = ind.num_params
    if len(ind.ctors) == 1 and env.extract_nat_lit(cur) == 0:
        return True
    fn_id, args = env.unwind_app(cur); cn = env.const_name(fn_id)
    if cn == f"{ind_name}.casesOn" and ind_name in verified_cases and len(args) == np + 2 + len(ind.ctors):
        return _check_bvars(env, args[:np], [np - i for i in range(np)]) and env.exprs[args[np + 1]] == ("bvar", 0) and all(
            (b := env.peel_lams(args[np + 2 + j], c.num_fields)) is not None and env.extract_nat_lit(b) == j for j, c in enumerate(ind.ctors)
        )
    if cn == ind.rec_name and len(args) == np + ind.rec_num_motives + ind.rec_num_minors + 1:
        ms = np + ind.rec_num_motives
        return _check_bvars(env, args[:np], [np - i for i in range(np)]) and env.exprs[args[-1]] == ("bvar", 0) and _verify_punit_aux(env, ind, args, np) and all(
            (b := env.peel_lams(args[ms + j], ind.rec_minor_arities[j] if j < len(ind.rec_minor_arities) else c.num_fields)) is not None and env.extract_nat_lit(b) == j for j, c in enumerate(ind.ctors)
        )
    return False


def verify_sparse_cases_on(
    env: ExportEnv, decl_name: str, body: dict[str, Any], verified_cases: dict[str, IndDesc], verified_cidx: set[str],
) -> SparseSpec | None:
    ty_binders, cur_t = env.unwind_forall(body["type"])
    ret_fn, ret_args = env.unwind_app(cur_t)
    if env.exprs[ret_fn][0] != "bvar" or len(ret_args) != 1 or env.exprs[ret_args[0]][0] != "bvar":
        return None
    n_ty = len(ty_binders); np, t_idx = n_ty - 1 - env.exprs[ret_fn][1], n_ty - 1 - env.exprs[ret_args[0]][1]
    if t_idx != np + 1 or np < 0 or n_ty < np + 3:
        return None
    t_fn, t_args = env.unwind_app(ty_binders[t_idx][1])
    ind_name = env.const_name(t_fn) or ""; ind = env.inductives.get(ind_name)
    if ind is None or ind.num_params != np or ind.num_indices != 0 or ind.rec_name is None or not _check_bvars(env, t_args, [t_idx - 1 - i for i in range(np)]):
        return None
    if ind_name not in verified_cidx:
        if not verify_ctor_idx(env, ind_name, verified_cases):
            return None
        verified_cidx.add(ind_name)

    else_idx = n_ty - 1; else_ty = ty_binders[else_idx][1]
    if env.exprs[else_ty][0] != "forallE":
        return None
    hnb_fn, hnb_args = env.unwind_app(env.exprs[else_ty][1]["type"])
    if not env.is_const(hnb_fn, "Nat.hasNotBit") or len(hnb_args) != 2:
        return None
    mask = env.extract_nat_lit(hnb_args[0]); cidx_fn, cidx_args = env.unwind_app(hnb_args[1])
    if mask is None or not env.is_const(cidx_fn, f"{ind_name}.ctorIdx") or not _check_bvars(env, cidx_args, [else_idx - 1 - i for i in range(np)] + [else_idx - 1 - t_idx]):
        return None

    handled_cidxs = [c.cidx for c in ind.ctors if ((mask >> c.cidx) & 1) == 1]
    handled_ctors = [ind.ctors[cidx] for cidx in handled_cidxs]
    if else_idx != t_idx + 1 + len(handled_cidxs):
        return None
    for hj, ctor in enumerate(handled_ctors):
        hb, c_cur = env.unwind_forall(ty_binders[t_idx + 1 + hj][1]); m_fn, m_args = env.unwind_app(c_cur); nf = len(hb)
        if nf != ctor.num_fields or env.exprs[m_fn] != ("bvar", (t_idx + 1 + hj - np) + nf - 1) or len(m_args) != 1:
            return None
        c_fn, c_args = env.unwind_app(m_args[0])
        if not env.is_const(c_fn, ctor.name) or len(c_args) != np + nf or not _check_bvars(env, c_args[np:], [nf - 1 - i for i in range(nf)]):
            return None

    val_lams = np + 2 + len(handled_cidxs)
    if (cur_v := env.peel_lams(body["value"], val_lams)) is None:
        return None
    rec_fn, rec_args = env.unwind_app(cur_v)
    if (
        not env.is_const(rec_fn, ind.rec_name) or len(rec_args) != np + ind.rec_num_motives + ind.rec_num_minors + 1
        or not _check_bvars(env, rec_args[:np], [val_lams - 1 - i for i in range(np)])
        or env.exprs[rec_args[-1]] != ("bvar", val_lams - 1 - t_idx)
        or env.exprs[rec_args[np]][0] != "lam" or env.exprs[env.exprs[rec_args[np]][1]["body"]][0] != "forallE"
        or not _verify_punit_aux(env, ind, rec_args, np)
    ):
        return None

    ms, hj_map = np + ind.rec_num_motives, {cidx: idx for idx, cidx in enumerate(handled_cidxs)}
    for j, ctor in enumerate(ind.ctors):
        nf = ctor.num_fields; nih = (ind.rec_minor_arities[j] if j < len(ind.rec_minor_arities) else nf) - nf
        if nih < 0 or (m_cur := env.peel_lams(rec_args[ms + j], nf + nih + 1)) is None:
            return None
        m_fn, m_args = env.unwind_app(m_cur)
        if ((mask >> j) & 1) == 1:
            if env.exprs[m_fn] != ("bvar", (val_lams - 1 - (t_idx + 1 + hj_map[j])) + nf + nih + 1) or not _check_bvars(env, m_args, [nf + nih - i for i in range(nf)]):
                return None
        else:
            if env.exprs[m_fn] != ("bvar", 0) or len(m_args) != 1:
                return None
            pf_fn, pf_args = env.unwind_app(m_args[0])
            if not env.is_const(pf_fn, "Nat.ne_of_beq_eq_false") or len(pf_args) != 3:
                return None
    return SparseSpec(decl_name, ind_name, np, mask, tuple(handled_cidxs), tuple(handled_ctors))


SymTerm = tuple[Any, ...]


def sym_refine(term: SymTerm, vid: int, repl: SymTerm) -> SymTerm:
    if term[0] == "var": return repl if term[1] == vid else term
    return ("ctor", term[1], tuple(sym_refine(f, vid, repl) for f in term[2])) if term[0] == "ctor" else term


def eval_expr_to_sym(env: ExportEnv, eid: int, st: list[SymTerm]) -> SymTerm | None:
    if (nat_v := env.extract_nat_lit(eid)) is not None:
        return ("ctor", "Nat.zero", ()) if nat_v == 0 else ("nat", nat_v)
    k, v = env.exprs[eid]
    if k == "bvar":
        idx = len(st) - 1 - v; return st[idx] if 0 <= idx < len(st) else None
    if k == "const":
        nm = env.names[v["name"]]
        if nm == "Unit.unit": return ("unit",)
        if nm in env.ctor_to_ind and env.ctor_to_ind[nm][1].num_params == 0 and env.ctor_to_ind[nm][1].num_fields == 0:
            return ("ctor", nm, ())
        return ("op", eid)
    if k == "app":
        fn_id, args = env.unwind_app(eid); cn = env.const_name(fn_id)
        if cn and cn in env.ctor_to_ind:
            cd = env.ctor_to_ind[cn][1]
            if len(args) == cd.num_params + cd.num_fields:
                fs = [eval_expr_to_sym(env, a, st) for a in args[cd.num_params :]]
                return None if any(s is None for s in fs) else ("ctor", cn, tuple(fs))
    return None


def sym_matches_pattern(env: ExportEnv, pat_eid: int, sym: SymTerm, n_pv: int, neg: dict[int, frozenset[str]], binds: dict[int, SymTerm]) -> bool:
    if (nat_v := env.extract_nat_lit(pat_eid)) is not None:
        if nat_v == 0:
            if sym[0] == "ctor": return sym[1] == "Nat.zero" and not sym[2]
            return (sym[1] == 0) if sym[0] == "nat" else (sym[0] == "var" and "Nat.zero" not in neg.get(sym[1], frozenset()) and "nat:0" not in neg.get(sym[1], frozenset()))
        if sym[0] == "nat": return sym[1] == nat_v
        return (sym[1] != "Nat.zero") if sym[0] == "ctor" else (sym[0] == "var" and f"nat:{nat_v}" not in neg.get(sym[1], frozenset()))
    k, v = env.exprs[pat_eid]
    if k == "bvar":
        if v >= n_pv: return False
        if v in binds: return binds[v] == sym
        binds[v] = sym; return True
    if k == "const":
        nm = env.names[v["name"]]
        if nm in env.ctor_to_ind and env.ctor_to_ind[nm][1].num_params == 0 and env.ctor_to_ind[nm][1].num_fields == 0:
            return (sym[0] == "ctor" and sym[1] == nm and not sym[2]) or (sym[0] == "var" and nm not in neg.get(sym[1], frozenset()))
        return True
    if k == "app":
        fn_id, args = env.unwind_app(pat_eid); cn = env.const_name(fn_id)
        if cn and cn in env.ctor_to_ind:
            cd = env.ctor_to_ind[cn][1]
            if len(args) == cd.num_params + cd.num_fields:
                if cn == "Nat.succ" and sym[0] == "nat" and sym[1] >= 1:
                    pred: SymTerm = ("ctor", "Nat.zero", ()) if sym[1] == 1 else ("nat", sym[1] - 1)
                    return sym_matches_pattern(env, args[cd.num_params], pred, n_pv, neg, binds)
                if sym[0] == "ctor":
                    return sym[1] == cn and len(sym[2]) == cd.num_fields and all(sym_matches_pattern(env, pa, sf, n_pv, neg, binds) for pa, sf in zip(args[cd.num_params :], sym[2]))
                return sym[0] == "var" and cn not in neg.get(sym[1], frozenset())
    return True


def verify_match_decl(
    env: ExportEnv, decl_name: str, body: dict[str, Any], verified_cases: dict[str, IndDesc], verified_sparse: dict[str, SparseSpec],
) -> MatchSpec | None:
    ty_binders, cur_t = env.unwind_forall(body["type"]); ret_fn, ret_args = env.unwind_app(cur_t)
    if env.exprs[ret_fn][0] != "bvar" or not ret_args:
        return None
    n_ty, nd = len(ty_binders), len(ret_args); np = n_ty - 1 - env.exprs[ret_fn][1]
    if np < 0 or not _check_bvars(env, ret_args, [n_ty - 1 - (np + 1 + i) for i in range(nd)]):
        return None
    alts_start, num_alts = np + 1 + nd, n_ty - (np + 1 + nd)
    if num_alts < 1:
        return None
    arms: list[MatchArmSpec] = []
    for ai in range(num_alts):
        hb, c2 = env.unwind_forall(ty_binders[alts_start + ai][1])
        is_unit = len(hb) == 1 and env.is_const(hb[0][1], "Unit") and not env.has_free_bvar(c2, 0, {})
        m_fn, m_args = env.unwind_app(c2)
        if env.exprs[m_fn] != ("bvar", (alts_start + ai - np) + len(hb) - 1) or len(m_args) != nd:
            return None
        arms.append(MatchArmSpec(() if is_unit else tuple(b[0] for b in hb), is_unit, tuple(m_args)))
    if (cur_v := env.peel_lams(body["value"], n_ty)) is None:
        return None
    next_vid, reached = [nd], set()

    def fresh_var() -> SymTerm:
        v = ("var", next_vid[0]); next_vid[0] += 1; return v

    def check_branches(ctors: tuple[CtorDesc, ...], brs: list[int], svid: int, st: list[SymTerm], discrs: tuple[SymTerm, ...], neg: dict[int, frozenset[str]]) -> bool:
        for ctor, br in zip(ctors, brs):
            if (bc := env.peel_lams(br, ctor.num_fields)) is None:
                return False
            fvars = tuple(fresh_var() for _ in range(ctor.num_fields)); repl: SymTerm = ("ctor", ctor.name, fvars)
            if not verify_node(bc, [sym_refine(s, svid, repl) for s in st] + list(fvars), tuple(sym_refine(d, svid, repl) for d in discrs), neg):
                return False
        return True

    def verify_node(eid: int, st: list[SymTerm], discrs: tuple[SymTerm, ...], neg: dict[int, frozenset[str]]) -> bool:
        k, v = env.exprs[eid]
        if k == "letE":
            sv = eval_expr_to_sym(env, v["value"], st)
            return verify_node(v["body"], st + [sv if sv is not None else ("op", v["value"])], discrs, neg)
        fn_id, args = env.unwind_app(eid); fk, fv = env.exprs[fn_id]
        if fk == "bvar":
            slot = len(st) - 1 - fv
            if not (alts_start <= slot < n_ty):
                return False
            ai = slot - alts_start; arm = arms[ai]
            if arm.is_unit_thunk:
                if len(args) != 1 or not env.is_const(args[0], "Unit.unit"):
                    return False
                pat_env: list[SymTerm] = [("op", -1)] * (alts_start + ai) + [("unit",)]
            else:
                if len(args) != len(arm.binder_names):
                    return False
                asyms = [eval_expr_to_sym(env, a, st) for a in args]
                if any(s is None for s in asyms):
                    return False
                pat_env = [("op", -1)] * (alts_start + ai) + [s for s in asyms if s is not None]
            if any(eval_expr_to_sym(env, arm.pat_exprs[di], pat_env) != discrs[di] for di in range(nd)):
                return False
            for ek in range(ai):
                ea = arms[ek]; n_pv = 1 if ea.is_unit_thunk else len(ea.binder_names); binds: dict[int, SymTerm] = {}
                if all(sym_matches_pattern(env, ea.pat_exprs[di], discrs[di], n_pv, neg, binds) for di in range(nd)):
                    return False
            reached.add(ai); return True

        if fk == "const":
            cn = env.names[fv["name"]]
            if cn in verified_sparse:
                sp = verified_sparse[cn]
                if len(args) != sp.num_params + 2 + len(sp.handled_ctors) + 1:
                    return False
                scrut = eval_expr_to_sym(env, args[sp.num_params + 1], st)
                if scrut is None or scrut[0] != "var" or not check_branches(sp.handled_ctors, args[sp.num_params + 2 : -1], scrut[1], st, discrs, neg):
                    return False
                if (eb := env.peel_lams(args[-1], 1)) is None:
                    return False
                return verify_node(eb, st + [("op", -99)], discrs, {**neg, scrut[1]: neg.get(scrut[1], frozenset()) | frozenset(c.name for c in sp.handled_ctors)})

            if cn.endswith(".casesOn"):
                ind_n = cn[: -len(".casesOn")]; ind = verified_cases.get(ind_n) or verify_cases_on(env, ind_n)
                if ind is None or len(args) != ind.num_params + 2 + len(ind.ctors):
                    return False
                verified_cases[ind_n] = ind; scrut = eval_expr_to_sym(env, args[ind.num_params + 1], st)
                return scrut is not None and scrut[0] == "var" and check_branches(ind.ctors, args[ind.num_params + 2 :], scrut[1], st, discrs, neg)

            if cn == "dite" and len(args) == 5:
                cond_id, dec_id, thn_br, els_br = args[1], args[2], args[3], args[4]
                cfn, cargs = env.unwind_app(cond_id); dfn, dargs = env.unwind_app(dec_id)
                if not (env.is_const(cfn, "Eq") and len(cargs) == 3 and env.is_const(cargs[0], "Nat") and env.is_const(dfn, "instDecidableEqNat") and len(dargs) == 2 and env.expr_struct_eq(dargs[0], cargs[1]) and env.expr_struct_eq(dargs[1], cargs[2])):
                    return False
                scrut_e, lit_e = cargs[1], cargs[2]; scrut, lit_v = eval_expr_to_sym(env, scrut_e, st), env.extract_nat_lit(lit_e)
                if scrut is None or scrut[0] != "var" or lit_v is None or env.exprs[els_br][0] != "lam":
                    return False
                efn, eargs = env.unwind_app(env.exprs[els_br][1]["type"])
                if not (env.is_const(efn, "Not") and len(eargs) == 1 and env.expr_struct_eq(eargs[0], cond_id)):
                    return False
                repl: SymTerm = ("ctor", "Nat.zero", ()) if lit_v == 0 else ("nat", lit_v)
                if env.exprs[thn_br][0] == "lam":
                    if not env.expr_struct_eq(env.exprs[thn_br][1]["type"], cond_id):
                        return False
                    tb = env.exprs[thn_br][1]["body"]; tfn, targs = env.unwind_app(tb); tcn = env.const_name(tfn)
                    if tcn in ("Eq.ndrec_symm", "Eq.ndrec") and len(targs) == 6:
                        st1 = st + [("op", -98)]
                        ok_end = (env.extract_nat_lit(targs[1]) == lit_v and eval_expr_to_sym(env, targs[4], st1) == scrut) if tcn == "Eq.ndrec_symm" else (eval_expr_to_sym(env, targs[1], st1) == scrut and env.extract_nat_lit(targs[4]) == lit_v)
                        if not (env.is_const(targs[0], "Nat") and env.exprs[targs[5]] == ("bvar", 0) and ok_end):
                            return False
                        thn_inner = targs[3]
                    else:
                        thn_inner = tb
                    nst = [sym_refine(s, scrut[1], repl) for s in st] + [("op", -98)]
                else:
                    tfn, targs = env.unwind_app(thn_br); tcn = env.const_name(tfn)
                    if tcn not in ("Eq.ndrec_symm", "Eq.ndrec") or len(targs) != 5 or not env.is_const(targs[0], "Nat"):
                        return False
                    ok_end = (env.extract_nat_lit(targs[1]) == lit_v and env.expr_struct_eq(targs[4], scrut_e)) if tcn == "Eq.ndrec_symm" else (env.expr_struct_eq(targs[1], scrut_e) and env.extract_nat_lit(targs[4]) == lit_v)
                    if not ok_end:
                        return False
                    thn_inner, nst = targs[3], [sym_refine(s, scrut[1], repl) for s in st]
                if not verify_node(thn_inner, nst, tuple(sym_refine(d, scrut[1], repl) for d in discrs), neg):
                    return False
                excl = frozenset({f"nat:{lit_v}", "Nat.zero"}) if lit_v == 0 else frozenset({f"nat:{lit_v}"})
                return verify_node(env.exprs[els_br][1]["body"], st + [("op", -97)], discrs, {**neg, scrut[1]: neg.get(scrut[1], frozenset()) | excl})
        return False

    init_st: list[SymTerm] = [("op", -1 - i) for i in range(np + 1)] + [("var", i) for i in range(nd)] + [("op", 100000 + i) for i in range(num_alts)]
    return MatchSpec(decl_name, np, nd, tuple(arms)) if verify_node(cur_v, init_st, tuple(("var", i) for i in range(nd)), {}) and len(reached) == num_alts else None


# --- Canonical-Instance-Gated Operator Sugar + Verified ASCII Pretty-Printer ---

def is_canonical_decidable(env: ExportEnv, cond_id: int, inst_id: int) -> bool:
    cfn, cargs = env.unwind_app(cond_id); ifn, iargs = env.unwind_app(inst_id); cn, iname = env.const_name(cfn), env.const_name(ifn)
    if cn == "Eq" and len(cargs) == 3:
        ty, lhs, rhs = cargs; tname = env.const_name(ty)
        if tname in DEC_EQ and iname == DEC_EQ[tname] and len(iargs) == 2:
            return env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
        return (w := env.unwrap1(ty, "BitVec")) is not None and iname == "instDecidableEqBitVec" and len(iargs) == 3 and env.expr_struct_eq(iargs[0], w) and env.expr_struct_eq(iargs[1], lhs) and env.expr_struct_eq(iargs[2], rhs)
    if cn in ("LE.le", "LT.lt") and len(cargs) == 4:
        ty, oi, lhs, rhs = cargs; pair = DEC_ORD.get((cn, env.const_name(ty) or ""))
        return pair is not None and env.is_const(oi, pair[0]) and iname == pair[1] and len(iargs) == 2 and env.expr_struct_eq(iargs[0], lhs) and env.expr_struct_eq(iargs[1], rhs)
    return False


def is_canonical_beq(env: ExportEnv, ty_id: int, inst_id: int) -> bool:
    ifn, iargs = env.unwind_app(inst_id)
    if not (env.is_const(ifn, "instBEqOfDecidableEq") and len(iargs) == 2 and env.expr_struct_eq(iargs[0], ty_id)):
        return False
    if (tname := env.const_name(ty_id)) in DEC_EQ and env.is_const(iargs[1], DEC_EQ[tname]):
        return True
    if (w := env.unwrap1(ty_id, "BitVec")) is not None:
        dfn, dargs = env.unwind_app(iargs[1])
        return env.is_const(dfn, "instDecidableEqBitVec") and len(dargs) == 1 and env.expr_struct_eq(dargs[0], w)
    return False


class VerifiedCanonicalPrinter:
    def __init__(self, env: ExportEnv, mode: str = "folded", normalize_aux_names: bool = False) -> None:
        self.env, self.mode, self.normalize_aux_names = env, mode, normalize_aux_names
        self.bvar_cache: dict[tuple[int, int], bool] = {}
        self.verified_cases: dict[str, IndDesc] = {}; self.verified_cidx: set[str] = set()
        self.verified_sparse: dict[str, SparseSpec] = {}; self.verified_match: dict[str, MatchSpec] = {}
        self.failed_aux: dict[str, str] = {}; self.unfolded_aux_refs: set[str] = set(); self.aux_rename_map: dict[str, str] = {}
        self.op_sugar_hits = self.op_nonsugar_fallbacks = self.match_fold_hits = self.cases_fold_hits = 0

    def verify_all_aux(self, selected: list[tuple[str, str, dict[str, Any]]]) -> None:
        for ind_n in self.env.inductives:
            if (ok := verify_cases_on(self.env, ind_n)) is not None:
                self.verified_cases[ind_n] = ok
        for kind, primary, body in selected:
            if kind == "def" and "._sparseCasesOn_" in primary:
                if (sp := verify_sparse_cases_on(self.env, primary, body, self.verified_cases, self.verified_cidx)) is not None:
                    self.verified_sparse[primary] = sp
                else: self.failed_aux[primary] = "sparse_verification_failed"
        for kind, primary, body in selected:
            if kind == "def" and ".match_" in primary:
                if (ms := verify_match_decl(self.env, primary, body, self.verified_cases, self.verified_sparse)) is not None:
                    self.verified_match[primary] = ms
                else: self.failed_aux[primary] = "match_verification_failed"
        if self.normalize_aux_names:
            cnt: dict[tuple[str, str], int] = {}
            for _, primary, _ in selected:
                if (m := re.match(r"^(.*)\.(match|_sparseCasesOn)_(\d+)$", primary)):
                    k = (m.group(1), m.group(2)); cnt[k] = cnt.get(k, 0) + 1; self.aux_rename_map[primary] = f"{k[0]}.{k[1]}_{cnt[k]}"

    def disp_name(self, raw: str) -> str:
        return escape_ascii_name(self.aux_rename_map.get(raw, raw) if self.normalize_aux_names else raw)

    def _hit(self, s: str) -> str: self.op_sugar_hits += 1; return s
    def _miss(self) -> None: self.op_nonsugar_fallbacks += 1; return None

    def fmt_pattern(self, pat_eid: int, pat_vars: list[str]) -> str:
        env = self.env
        if (nat_v := env.extract_nat_lit(pat_eid)) is not None: return str(nat_v)
        k, v = env.exprs[pat_eid]
        if k == "bvar": idx = len(pat_vars) - 1 - v; return pat_vars[idx] if 0 <= idx < len(pat_vars) else f"#{v}"
        if k == "const": nm = env.names[v["name"]]; return "[]" if nm == "List.nil" else self.disp_name(nm)
        if k == "app":
            fn_id, args = env.unwind_app(pat_eid); cn = env.const_name(fn_id)
            if cn and cn in env.ctor_to_ind:
                fargs = args[env.ctor_to_ind[cn][1].num_params :]
                if cn == "List.nil" and not fargs: return "[]"
                if cn == "List.cons" and len(fargs) == 2:
                    elems, tail = [self.fmt_pattern(fargs[0], pat_vars)], fargs[1]
                    while True:
                        tfn, targs = env.unwind_app(tail); tcn = env.const_name(tfn)
                        if tcn == "List.nil": return f"[{', '.join(elems)}]"
                        if tcn == "List.cons" and len(targs) == 3: elems.append(self.fmt_pattern(targs[1], pat_vars)); tail = targs[2]
                        else: return f"({elems[0]} :: {self.fmt_pattern(fargs[1], pat_vars)})"
                dcn = self.disp_name(cn); return dcn if not fargs else f"({dcn} {' '.join(self.fmt_pattern(a, pat_vars) for a in fargs)})"
        return self.fmt_expr(pat_eid, pat_vars)

    def try_canonical_op_sugar(self, fn_id: int, args: list[int], ctx: list[str]) -> str | None:
        env, cn = self.env, self.env.const_name(fn_id)
        if cn is None: return None
        if cn == "OfNat.ofNat" and len(args) == 3 and env.exprs[args[1]][0] == "natVal":
            ty_id, lit_id, inst_id = args; lit_s = str(env.exprs[lit_id][1]); ifn, iargs = env.unwind_app(inst_id); iname, tcn = env.const_name(ifn), env.const_name(ty_id)
            tbl = {"Nat": ("instOfNatNat", lit_s), "UInt8": ("UInt8.instOfNat", f"({lit_s} : UInt8)"), "UInt64": ("UInt64.instOfNat", f"({lit_s} : UInt64)"), "Int": ("instOfNat", f"({lit_s} : Int)")}
            if tcn in tbl and iname == tbl[tcn][0] and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id): return self._hit(tbl[tcn][1])
            if (w := env.unwrap1(ty_id, "BitVec")) is not None and iname == "BitVec.instOfNat" and len(iargs) == 2 and env.expr_struct_eq(iargs[0], w) and env.expr_struct_eq(iargs[1], lit_id): return self._hit(f"({lit_s} : BitVec {self.fmt_expr(w, ctx)})")
            if tcn in NAT_ABBREVS and iname == "instOfNatNat" and len(iargs) == 1 and env.expr_struct_eq(iargs[0], lit_id): return self._hit(f"({lit_s} : {self.disp_name(tcn)})")
            if tcn == "Spec.UsizeWord" and iname == "BitVec.instOfNat" and len(iargs) == 2 and env.expr_struct_eq(iargs[1], lit_id) and env.extract_nat_lit(iargs[0]) == 64: return self._hit(f"({lit_s} : Spec.UsizeWord)")
            return self._miss()
        if cn in BIN_OPS and len(args) == 6:
            sym, h_i, nat_i, int_i, bv_i = BIN_OPS[cn]; t0, t1, t2, inst_id, a, b = args
            if env.expr_struct_eq(t0, t1) and env.expr_struct_eq(t1, t2):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, h_i) and len(iargs) == 2 and env.expr_struct_eq(iargs[0], t0):
                    inner = iargs[1]
                    if env.is_const(t0, "Nat") and env.is_const(inner, nat_i): return self._hit(f"({self.fmt_expr(a, ctx)} {sym} {self.fmt_expr(b, ctx)})")
                    if int_i and env.is_const(t0, "Int") and env.is_const(inner, int_i): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}[Int] {self.fmt_expr(b, ctx)})")
                    if bv_i and (w := env.unwrap1(t0, "BitVec")) is not None:
                        bfn, bargs = env.unwind_app(inner)
                        if env.is_const(bfn, bv_i) and len(bargs) == 1 and env.expr_struct_eq(bargs[0], w): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}[BitVec {self.fmt_expr(w, ctx)}] {self.fmt_expr(b, ctx)})")
            return self._miss()
        if cn == "HPow.hPow" and len(args) == 6:
            t0, t1, t2, inst_id, a, b = args
            if all(env.is_const(t, "Nat") for t in (t0, t1, t2)):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "instHPow") and len(iargs) == 3 and env.is_const(iargs[0], "Nat") and env.is_const(iargs[1], "Nat"):
                    pfn, pargs = env.unwind_app(iargs[2])
                    if env.is_const(pfn, "instPowNat") and len(pargs) == 2 and env.is_const(pargs[0], "Nat") and env.is_const(pargs[1], "instNatPowNat"): return self._hit(f"({self.fmt_expr(a, ctx)} ^ {self.fmt_expr(b, ctx)})")
            return self._miss()
        if cn in ("HAppend.hAppend", "HAnd.hAnd") and len(args) == 6:
            t0, t1, t2, inst_id, a, b = args
            wc, h_i, in_i, sym = ("List", "instHAppendOfAppend", "List.instAppend", "++") if cn == "HAppend.hAppend" else ("BitVec", "instHAndOfAndOp", "BitVec.instAndOp", "&&&")
            if (p := env.unwrap1(t0, wc)) is not None and env.expr_struct_eq(t0, t1) and env.expr_struct_eq(t1, t2):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, h_i) and len(iargs) == 2 and env.expr_struct_eq(iargs[0], t0):
                    afn, aargs = env.unwind_app(iargs[1])
                    if env.is_const(afn, in_i) and len(aargs) == 1 and env.expr_struct_eq(aargs[0], p): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}[{wc} {self.fmt_expr(p, ctx)}] {self.fmt_expr(b, ctx)})")
            return self._miss()
        if cn in ("LE.le", "LT.lt") and len(args) == 4:
            ty_id, inst_id, a, b = args; sym, nat_i, int_i, bv_i = ("<=", "instLENat", "Int.instLEInt", "instLEBitVec") if cn == "LE.le" else ("<", "instLTNat", "Int.instLTInt", "instLTBitVec")
            if env.is_const(ty_id, "Nat") and env.is_const(inst_id, nat_i): return self._hit(f"({self.fmt_expr(a, ctx)} {sym} {self.fmt_expr(b, ctx)})")
            if env.is_const(ty_id, "Int") and env.is_const(inst_id, int_i): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}[Int] {self.fmt_expr(b, ctx)})")
            if (w := env.unwrap1(ty_id, "BitVec")) is not None:
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, bv_i) and len(iargs) == 1 and env.expr_struct_eq(iargs[0], w): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}u[BitVec {self.fmt_expr(w, ctx)}] {self.fmt_expr(b, ctx)})")
            if env.is_const(ty_id, "Trusted.MirAst.AllocId") and env.is_const(inst_id, nat_i): return self._hit(f"({self.fmt_expr(a, ctx)} {sym}[Trusted.MirAst.AllocId] {self.fmt_expr(b, ctx)})")
            return self._miss()
        if cn in ("BEq.beq", "bne") and len(args) == 4:
            ty_id, inst_id, a, b = args
            return self._hit(f"({self.fmt_expr(a, ctx)} {'==' if cn == 'BEq.beq' else '!='}[{self.fmt_expr(ty_id, ctx)}] {self.fmt_expr(b, ctx)})") if is_canonical_beq(env, ty_id, inst_id) else self._miss()
        if cn == "Ord.compare" and len(args) == 4:
            ty_id, inst_id, a, b = args; tcn = env.const_name(ty_id)
            return self._hit(f"(cmp[{tcn}] {self.fmt_expr(a, ctx)} {self.fmt_expr(b, ctx)})") if tcn in ORD_INSTS and env.is_const(inst_id, ORD_INSTS[tcn]) else self._miss()
        if cn in ("GetElem.getElem", "GetElem?.getElem?") and len(args) == (8 if cn == "GetElem.getElem" else 7):
            coll_ty, idx_ty, elem_ty, _, inst_id, coll, idx = args[:7]
            if (le := env.unwrap1(coll_ty, "List")) is not None and env.is_const(idx_ty, "Nat") and env.expr_struct_eq(le, elem_ty):
                ifn, iargs = env.unwind_app(inst_id); exp_i = "List.instGetElemNatLtLength" if cn == "GetElem.getElem" else "List.instGetElem?NatLtLength"
                if env.is_const(ifn, exp_i) and len(iargs) == 1 and env.expr_struct_eq(iargs[0], elem_ty):
                    return self._hit(f"({self.fmt_expr(coll, ctx)}[{self.fmt_expr(idx, ctx)} ; {self.fmt_expr(args[7], ctx)}])" if len(args) == 8 else f"({self.fmt_expr(coll, ctx)}[{self.fmt_expr(idx, ctx)}]?)")
            return self._miss()
        if cn == "Membership.mem" and len(args) == 5:
            elem_ty, coll_ty, inst_id, coll, elem = args
            if (le := env.unwrap1(coll_ty, "List")) is not None and env.expr_struct_eq(elem_ty, le):
                ifn, iargs = env.unwind_app(inst_id)
                if env.is_const(ifn, "List.instMembership") and len(iargs) == 1 and env.expr_struct_eq(iargs[0], elem_ty): return self._hit(f"({self.fmt_expr(elem, ctx)} in[List {self.fmt_expr(elem_ty, ctx)}] {self.fmt_expr(coll, ctx)})")
            return self._miss()
        if cn == "ite" and len(args) == 5:
            ret_ty, cond, dec_i, thn, els = args
            return self._hit(f"(if {self.fmt_expr(cond, ctx)} then {self.fmt_expr(thn, ctx)} else {self.fmt_expr(els, ctx)} : {self.fmt_expr(ret_ty, ctx)})") if is_canonical_decidable(env, cond, dec_i) else self._miss()
        if cn == "dite" and len(args) == 5:
            ret_ty, cond, dec_i, thn, els = args
            if is_canonical_decidable(env, cond, dec_i) and env.exprs[thn][0] == "lam" and env.exprs[els][0] == "lam":
                tv, ev = env.exprs[thn][1], env.exprs[els][1]; efn, eargs = env.unwind_app(ev["type"])
                if env.expr_struct_eq(tv["type"], cond) and env.is_const(efn, "Not") and len(eargs) == 1 and env.expr_struct_eq(eargs[0], cond):
                    ht, he = env.pick_binder(env.names[tv["name"]], ctx), env.pick_binder(env.names[ev["name"]], ctx)
                    return self._hit(f"(if {ht} : {self.fmt_expr(cond, ctx)} then {self.fmt_expr(tv['body'], ctx + [ht])} else ({he} => {self.fmt_expr(ev['body'], ctx + [he])}) : {self.fmt_expr(ret_ty, ctx)})")
            return self._miss()
        if cn == "Decidable.decide" and len(args) == 2:
            return self._hit(f"(decide {self.fmt_expr(args[0], ctx)})") if is_canonical_decidable(env, args[0], args[1]) else self._miss()
        return None

    def _peel_arm(self, alt_id: int, nvars: int, names: tuple[str, ...], ctx: list[str]) -> tuple[list[str], str]:
        local, cur_a, cctx = [], alt_id, list(ctx)
        while len(local) < nvars and self.env.exprs[cur_a][0] == "lam":
            v = self.env.exprs[cur_a][1]; bn = self.env.pick_binder(self.env.names[v["name"]], cctx)
            local.append(bn); cctx.append(bn); cur_a = v["body"]
        if len(local) == nvars: return local, self.fmt_expr(cur_a, cctx)
        peeled, extra = len(local), []
        for ri in range(nvars - peeled):
            bn = self.env.pick_binder(names[peeled + ri] if peeled + ri < len(names) else "x", cctx)
            local.append(bn); cctx.append(bn); extra.append(bn)
        return local, f"({self.fmt_expr(cur_a, cctx[: len(ctx) + peeled])} {' '.join(extra)})"

    def _motive_ann(self, mot_id: int, nd: int, ctx: list[str]) -> str:
        mc, non_dep = mot_id, True
        for _ in range(nd):
            if self.env.exprs[mc][0] != "lam" or self.env.has_free_bvar(self.env.exprs[mc][1]["body"], 0, self.bvar_cache):
                non_dep = False; break
            mc = self.env.exprs[mc][1]["body"]
        return f" : {self.fmt_expr(mc, ctx + ['_'] * nd)}" if non_dep else f" [motive := {self.fmt_expr(mot_id, ctx)}]"

    def try_fold_match(self, fn_id: int, args: list[int], ctx: list[str]) -> str | None:
        cn = self.env.const_name(fn_id)
        if cn in self.verified_match:
            ms = self.verified_match[cn]; exp = ms.num_params + 1 + ms.num_discrs + len(ms.arms)
            if len(args) < exp: self.unfolded_aux_refs.add(cn); return None
            mot_id, discrs, arm_strs = args[ms.num_params], args[ms.num_params + 1 : ms.num_params + 1 + ms.num_discrs], []
            for arm, alt_id in zip(ms.arms, args[ms.num_params + 1 + ms.num_discrs : exp]):
                if arm.is_unit_thunk:
                    if self.env.exprs[alt_id][0] == "lam":
                        v = self.env.exprs[alt_id][1]; body_s = self.fmt_expr(v["body"], ctx + [self.env.pick_binder(self.env.names[v["name"]], ctx)])
                    else: body_s = f"({self.fmt_expr(alt_id, ctx)} Unit.unit)"
                    pat_s = ", ".join(self.fmt_pattern(pe, ["_"]) for pe in arm.pat_exprs)
                else:
                    local, body_s = self._peel_arm(alt_id, len(arm.binder_names), arm.binder_names, ctx)
                    pat_s = ", ".join(self.fmt_pattern(pe, local) for pe in arm.pat_exprs)
                arm_strs.append(f"| {pat_s} => {body_s}")
            self.match_fold_hits += 1
            base = f"(match {', '.join(self.fmt_expr(d, ctx) for d in discrs)}{self._motive_ann(mot_id, ms.num_discrs, ctx)} with {' '.join(arm_strs)})"
            return f"({base} {' '.join(self.fmt_expr(a, ctx) for a in args[exp:])})" if len(args) > exp else base
        if cn and cn.endswith(".casesOn") and (ind := self.verified_cases.get(cn[: -len(".casesOn")])) is not None:
            exp = ind.num_params + 2 + len(ind.ctors)
            if len(args) >= exp:
                mot_id, scrut_id, arm_strs = args[ind.num_params], args[ind.num_params + 1], []
                for ctor, alt_id in zip(ind.ctors, args[ind.num_params + 2 : exp]):
                    local, body_s = self._peel_arm(alt_id, ctor.num_fields, (), ctx); dcn = self.disp_name(ctor.name)
                    arm_strs.append(f"| {dcn if not local else '(' + dcn + ' ' + ' '.join(local) + ')'} => {body_s}")
                self.cases_fold_hits += 1
                base = f"(match {self.fmt_expr(scrut_id, ctx)}{self._motive_ann(mot_id, 1, ctx)} with {' '.join(arm_strs)})"
                return f"({base} {' '.join(self.fmt_expr(a, ctx) for a in args[exp:])})" if len(args) > exp else base
        return None

    def fmt_expr(self, eid: int, ctx: list[str]) -> str:
        env = self.env; k, v = env.exprs[eid]
        if k == "bvar": idx = len(ctx) - 1 - v; return ctx[idx] if 0 <= idx < len(ctx) else f"#{v}"
        if k == "natVal": return f"(natVal {v})" if self.mode == "raw" else str(v)
        if k == "strVal": return escape_ascii_str(v)
        if k == "sort": lvl = env.fmt_level(v); return "Prop" if lvl == "0" else ("Type" if lvl == "1" else f"Sort {lvl}")
        if k == "const":
            nm = env.names[v["name"]]
            if nm in self.verified_match or nm in self.verified_sparse: self.unfolded_aux_refs.add(nm)
            if self.mode in ("sugar", "folded") and nm == "Nat.zero" and not v["us"]: return "0"
            dnm = self.disp_name(nm)
            return f"{dnm}.{{{', '.join(env.fmt_level(u) for u in v['us'])}}}" if v["us"] else dnm
        if k == "mdata": return f"(mdata {escape_ascii_str(json.dumps(v['data'], sort_keys=True))} {self.fmt_expr(v['expr'], ctx)})"
        if k == "proj": return f"({self.fmt_expr(v['struct'], ctx)}).({self.disp_name(env.names[v['typeName']])}.{v['idx']})"
        if k == "lam":
            bn = env.pick_binder(env.names[v["name"]], ctx)
            return f"(fun ({bn} : {self.fmt_expr(v['type'], ctx)}) => {self.fmt_expr(v['body'], ctx + [bn])})"
        if k == "letE":
            bn = env.pick_binder(env.names[v["name"]], ctx)
            return f"(let {bn} : {self.fmt_expr(v['type'], ctx)} := {self.fmt_expr(v['value'], ctx)}; {self.fmt_expr(v['body'], ctx + [bn])})"
        if k == "forallE":
            ty = self.fmt_expr(v["type"], ctx)
            if self.mode in ("sugar", "folded") and not env.has_free_bvar(v["body"], 0, self.bvar_cache):
                return f"({ty} -> {self.fmt_expr(v['body'], ctx + ['_'])})"
            bn = env.pick_binder(env.names[v["name"]], ctx)
            return f"(forall ({bn} : {ty}), {self.fmt_expr(v['body'], ctx + [bn])})"
        if k == "app":
            fn_id, args = env.unwind_app(eid)
            if self.mode == "folded" and (res := self.try_fold_match(fn_id, args, ctx) or self.try_canonical_op_sugar(fn_id, args, ctx)) is not None: return res
            if self.mode in ("sugar", "folded"):
                if env.is_const(fn_id, "OfNat.ofNat") and len(args) == 3 and env.is_const(args[0], "Nat") and env.exprs[args[1]][0] == "natVal":
                    ifn, iargs = env.unwind_app(args[2])
                    if env.is_const(ifn, "instOfNatNat") and len(iargs) == 1 and env.expr_struct_eq(iargs[0], args[1]): return str(env.exprs[args[1]][1])
                if env.is_const(fn_id, "Eq") and len(args) == 3: return f"({self.fmt_expr(args[1], ctx)} =[{self.fmt_expr(args[0], ctx)}] {self.fmt_expr(args[2], ctx)})"
                if self.mode == "folded" and env.is_const(fn_id, "Ne") and len(args) == 3: return f"({self.fmt_expr(args[1], ctx)} !=[{self.fmt_expr(args[0], ctx)}] {self.fmt_expr(args[2], ctx)})"
                for cname, sym in (("And", "/\\"), ("Or", "\\/"), ("Iff", "<->")):
                    if env.is_const(fn_id, cname) and len(args) == 2: return f"({self.fmt_expr(args[0], ctx)} {sym} {self.fmt_expr(args[1], ctx)})"
                if env.is_const(fn_id, "Not") and len(args) == 1: return f"(~ {self.fmt_expr(args[0], ctx)})"
                if env.is_const(fn_id, "Exists") and len(args) == 2 and env.exprs[args[1]][0] == "lam":
                    lv = env.exprs[args[1]][1]; bn = env.pick_binder(env.names[lv["name"]], ctx)
                    return f"(exists ({bn} : {self.fmt_expr(args[0], ctx)}), {self.fmt_expr(lv['body'], ctx + [bn])})"
            return f"({self.fmt_expr(fn_id, ctx)} {' '.join(self.fmt_expr(a, ctx) for a in args)})"
        return f"<{k}>"

    def render(self, selected: list[tuple[str, str, dict[str, Any]]], width: int = 100) -> tuple[str, dict[str, Any]]:
        if self.mode == "folded": self.verify_all_aux(selected)
        rendered, ordered, deferred = {}, [], []

        def fmt_decl(kind: str, primary: str, body: dict[str, Any]) -> str:
            if kind in ("def", "thm", "opaque", "axiom"):
                lps = [escape_ascii_name(self.env.names[u]) for u in body.get("levelParams", [])]
                hdr = f"{kind} {self.disp_name(primary)}{'.{' + ', '.join(lps) + '}' if lps else ''} : {self.fmt_expr(body['type'], [])}"
                return (wrap_pretty(hdr + " :=", width) + "\n  " + wrap_pretty(self.fmt_expr(body["value"], []), width).replace("\n", "\n  ")) if "value" in body else wrap_pretty(hdr, width)
            lines = [f"inductive {self.disp_name(self.env.names[t['name']])} : {self.fmt_expr(t['type'], [])}" for t in body["types"]]
            return "\n".join(lines + [f"  | {self.disp_name(self.env.names[c['name']])} : {self.fmt_expr(c['type'], [])}" for c in body["ctors"]])

        for kind, primary, body in selected:
            ordered.append(primary)
            if self.mode == "folded" and (primary in self.verified_sparse or primary in self.verified_match): deferred.append((kind, primary, body))
            else: rendered[primary] = fmt_decl(kind, primary, body)
        for kind, primary, body in deferred:
            if primary in self.unfolded_aux_refs: rendered[primary] = fmt_decl(kind, primary, body)
        blocks = [rendered[nm] for nm in sorted(rendered)]
        text = "\n\n".join(blocks) + ("\n" if blocks else "")
        assert_pure_ascii(text)
        return text, {
            "mode": self.mode, "total_selected_decls": len(selected), "emitted_decls": len(blocks),
            "verified_cases_count": len(self.verified_cases), "verified_sparse_count": len(self.verified_sparse),
            "verified_match_count": len(self.verified_match), "failed_aux": self.failed_aux,
            "unfolded_aux_refs": sorted(self.unfolded_aux_refs), "match_fold_hits": self.match_fold_hits,
            "cases_fold_hits": self.cases_fold_hits, "op_sugar_hits": self.op_sugar_hits,
            "op_nonsugar_fallbacks": self.op_nonsugar_fallbacks, "lines": text.count("\n"),
            "tokens": len(TOKEN_RE.findall(text)), "chars": len(text), "pure_ascii": True,
        }


def wrap_pretty(text: str, width: int = 100) -> str:
    if len(text) <= width: return text
    lines, cur, depth, i, n, in_str = [], "", 0, 0, len(text), False
    while i < n:
        ch = text[i]
        if in_str:
            cur += ch
            if ch == "\\" and i + 1 < n: cur += text[i + 1]; i += 2; continue
            if ch == '"': in_str = False
        elif ch == '"': in_str = True; cur += ch
        elif ch == "(": depth += 1; cur += ch
        elif ch == ")": depth = max(0, depth - 1); cur += ch
        elif ch == " " and len(cur) >= width: lines.append(cur); cur = "  " * min(depth, 8)
        else: cur += ch
        i += 1
    return "\n".join(lines + ([cur] if cur else []))


def filter_spec_decls(env: ExportEnv, mod_decls: set[str] | None, mod_name: str | None) -> list[tuple[str, str, dict[str, Any]]]:
    selected = []
    for kind, body in env.decls:
        primary = env.names[body["types"][0]["name"]] if kind == "inductive" else env.names[body["name"]]
        if mod_decls is not None:
            if not (primary in mod_decls or (mod_name and primary.startswith(f"_private.{mod_name}.")) or any(primary.startswith(d + ".") for d in mod_decls)): continue
        elif any(primary == p or primary.startswith(p + ".") for p in ("Init", "Trusted", "Std", "Lean", "Endianness")): continue
        selected.append((kind, primary, body))
    return selected


def main() -> int:
    ap = argparse.ArgumentParser(description="First-match-verified ASCII canonical kernel-Expr printer.")
    ap.add_argument("ndjson", type=Path)
    ap.add_argument("--mode", choices=("raw", "sugar", "folded"), default="folded")
    ap.add_argument("--width", type=int, default=100)
    ap.add_argument("--normalize-aux-names", action="store_true")
    ap.add_argument("--stats-json", action="store_true")
    args = ap.parse_args()
    env = ExportEnv.from_ndjson(args.ndjson)
    rendered, stats = VerifiedCanonicalPrinter(env, mode=args.mode, normalize_aux_names=args.normalize_aux_names).render(filter_spec_decls(env, None, None), width=args.width)
    sys.stdout.write(json.dumps(stats, indent=2) + "\n" if args.stats_json else rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
