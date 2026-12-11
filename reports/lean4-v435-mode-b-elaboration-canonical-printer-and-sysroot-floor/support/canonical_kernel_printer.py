#!/usr/bin/env python3
"""Deterministic canonical kernel-Expr pretty-printer for lean4export 3.1.0 NDJSON.

Prints exported kernel declarations with fully-qualified names, explicit binder
types/domains, and zero user-defined notation. Supports two auditable modes:
  - raw:   zero syntactic sugar; every implicit, universe arg, and typeclass
           instance argument is printed verbatim.
  - sugar: minimal auditable sugar restricted strictly to canonical Nat literals
           (OfNat.ofNat Nat <lit> (instOfNatNat <lit>) and Nat.zero), typed Eq
           (a =[T] b), And, Or, Not, Iff, non-dependent implication (->),
           Forall, and Exists.
"""

from __future__ import annotations

import argparse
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
TOKEN_RE = re.compile(r'"(?:\\.|[^"\\])*"|[A-Za-z0-9_.\']+|[()\[\]{}:=,→∧∨¬↔∀∃]|:=')


class ExportEnv:
    def __init__(self) -> None:
        self.names: dict[int, str] = {0: ""}
        self.levels: dict[int, Any] = {0: ("zero",)}
        self.exprs: dict[int, tuple[str, Any]] = {}
        self.decls: list[tuple[str, dict[str, Any]]] = []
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
                            env.decls.append((k, obj[k]))
                            break
        return env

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

    def is_const(self, eid: int, expected: str) -> bool:
        k, v = self.exprs[eid]
        return k == "const" and self.names[v["name"]] == expected

    def pick_binder(self, raw_name: str, ctx: list[str]) -> str:
        base = raw_name.split("._@.")[0] if "._@." in raw_name else raw_name
        parts = [p for p in base.split(".") if p and not p.isdigit() and p not in ("_hyg", "_hygCtx")]
        cand = parts[-1] if parts else "x"
        if not cand or cand.startswith("_") or cand[0].isdigit():
            cand = "x"
        if cand not in ctx:
            return cand
        i = 1
        while f"{cand}_{i}" in ctx:
            i += 1
        return f"{cand}_{i}"

    def fmt_expr(self, eid: int, ctx: list[str], mode: str, bvar_cache: dict[tuple[int, int], bool]) -> str:
        kind, val = self.exprs[eid]
        if kind == "bvar":
            idx = len(ctx) - 1 - val
            return ctx[idx] if 0 <= idx < len(ctx) else f"#{val}"
        if kind == "natVal":
            return str(val)
        if kind == "strVal":
            return json.dumps(val, ensure_ascii=False)
        if kind == "sort":
            lvl = self.fmt_level(val)
            return "Prop" if lvl == "0" else ("Type" if lvl == "1" else f"Sort {lvl}")
        if kind == "const":
            nm = self.names[val["name"]]
            if mode == "sugar" and nm == "Nat.zero" and not val["us"]:
                return "0"
            if val["us"] and mode == "raw":
                return f"{nm}.{{{', '.join(self.fmt_level(u) for u in val['us'])}}}"
            return nm
        if kind == "mdata":
            return self.fmt_expr(val["expr"], ctx, mode, bvar_cache)
        if kind == "proj":
            return f"({self.fmt_expr(val['struct'], ctx, mode, bvar_cache)}).({self.names[val['typeName']]}.{val['idx']})"
        if kind == "lam":
            bn = self.pick_binder(self.names[val["name"]], ctx)
            return f"(fun ({bn} : {self.fmt_expr(val['type'], ctx, mode, bvar_cache)}) => {self.fmt_expr(val['body'], ctx + [bn], mode, bvar_cache)})"
        if kind == "letE":
            bn = self.pick_binder(self.names[val["name"]], ctx)
            return f"(let {bn} : {self.fmt_expr(val['type'], ctx, mode, bvar_cache)} := {self.fmt_expr(val['value'], ctx, mode, bvar_cache)}; {self.fmt_expr(val['body'], ctx + [bn], mode, bvar_cache)})"
        if kind == "forallE":
            ty = self.fmt_expr(val["type"], ctx, mode, bvar_cache)
            if mode == "sugar" and not self.has_free_bvar(val["body"], 0, bvar_cache):
                return f"({ty} → {self.fmt_expr(val['body'], ctx + ['_'], mode, bvar_cache)})"
            bn = self.pick_binder(self.names[val["name"]], ctx)
            q = "∀" if mode == "sugar" else "forall"
            return f"({q} ({bn} : {ty}), {self.fmt_expr(val['body'], ctx + [bn], mode, bvar_cache)})"
        if kind == "app":
            fn_id, args = self.unwind_app(eid)
            if mode == "sugar":
                if self.is_const(fn_id, "OfNat.ofNat") and len(args) == 3 and self.is_const(args[0], "Nat") and self.exprs[args[1]][0] == "natVal":
                    inst_fn, inst_args = self.unwind_app(args[2])
                    if self.is_const(inst_fn, "instOfNatNat") and inst_args == [args[1]]:
                        return str(self.exprs[args[1]][1])
                if self.is_const(fn_id, "Eq") and len(args) == 3:
                    return f"({self.fmt_expr(args[1], ctx, mode, bvar_cache)} =[{self.fmt_expr(args[0], ctx, mode, bvar_cache)}] {self.fmt_expr(args[2], ctx, mode, bvar_cache)})"
                for cname, sym in (("And", "∧"), ("Or", "∨"), ("Iff", "↔")):
                    if self.is_const(fn_id, cname) and len(args) == 2:
                        return f"({self.fmt_expr(args[0], ctx, mode, bvar_cache)} {sym} {self.fmt_expr(args[1], ctx, mode, bvar_cache)})"
                if self.is_const(fn_id, "Not") and len(args) == 1:
                    return f"(¬ {self.fmt_expr(args[0], ctx, mode, bvar_cache)})"
                if self.is_const(fn_id, "Exists") and len(args) == 2 and self.exprs[args[1]][0] == "lam":
                    lv = self.exprs[args[1]][1]
                    bn = self.pick_binder(self.names[lv["name"]], ctx)
                    return f"(∃ ({bn} : {self.fmt_expr(args[0], ctx, mode, bvar_cache)}), {self.fmt_expr(lv['body'], ctx + [bn], mode, bvar_cache)})"
            fn_s = self.fmt_expr(fn_id, ctx, mode, bvar_cache)
            return f"({fn_s} {' '.join(self.fmt_expr(a, ctx, mode, bvar_cache) for a in args)})"
        return f"<{kind}>"

    def collect_expr_consts(self, eid: int, out: list[str]) -> None:
        kind, val = self.exprs[eid]
        if kind == "const":
            out.append(self.names[val["name"]])
        elif kind == "app":
            self.collect_expr_consts(val["fn"], out)
            self.collect_expr_consts(val["arg"], out)
        elif kind in ("lam", "forallE"):
            self.collect_expr_consts(val["type"], out)
            self.collect_expr_consts(val["body"], out)
        elif kind == "letE":
            self.collect_expr_consts(val["type"], out)
            self.collect_expr_consts(val["value"], out)
            self.collect_expr_consts(val["body"], out)
        elif kind == "proj":
            out.append(self.names[val["typeName"]])
            self.collect_expr_consts(val["struct"], out)
        elif kind == "mdata":
            self.collect_expr_consts(val["expr"], out)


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


def filter_decls(env: ExportEnv, prefixes: list[str], exclude_prefixes: list[str]):
    selected = []
    for kind, body in env.decls:
        primary = env.names[body["types"][0]["name"]] if kind == "inductive" else env.names[body["name"]]
        if prefixes and not any(primary == p or primary.startswith(p + ".") for p in prefixes):
            continue
        if any(primary == p or primary.startswith(p + ".") for p in exclude_prefixes):
            continue
        selected.append((kind, primary, body))
    return selected


def render_decls(env: ExportEnv, selected, mode: str, width: int = 100) -> tuple[str, dict[str, Any]]:
    bvar_cache: dict[tuple[int, int], bool] = {}
    blocks, match_aux, sparse_aux, proof_aux = [], [], [], []
    inst_hits, inst_names = 0, {}
    for kind, primary, body in selected:
        if ".match_" in primary:
            match_aux.append(primary)
        if "._sparseCasesOn_" in primary:
            sparse_aux.append(primary)
        if ".proof_" in primary or "._proof_" in primary:
            proof_aux.append(primary)
        if kind in ("def", "thm", "opaque", "axiom"):
            lps = [env.names[u] for u in body.get("levelParams", [])]
            lp_s = f".{{{', '.join(lps)}}}" if lps else ""
            ty_s = env.fmt_expr(body["type"], [], mode, bvar_cache)
            consts: list[str] = []
            env.collect_expr_consts(body["type"], consts)
            if "value" in body:
                val_s = env.fmt_expr(body["value"], [], mode, bvar_cache)
                env.collect_expr_consts(body["value"], consts)
                block = wrap_pretty(f"{kind} {primary}{lp_s} : {ty_s} :=", width) + "\n  " + wrap_pretty(val_s, width).replace("\n", "\n  ")
            else:
                block = wrap_pretty(f"{kind} {primary}{lp_s} : {ty_s}", width)
            blocks.append(block)
            for c in consts:
                if c.split(".")[-1].startswith("inst") or ".inst" in c:
                    inst_hits += 1
                    inst_names[c] = inst_names.get(c, 0) + 1
        elif kind == "inductive":
            t_lines = [f"inductive {env.names[t['name']]} : {env.fmt_expr(t['type'], [], mode, bvar_cache)}" for t in body["types"]]
            t_lines += [f"  | {env.names[c['name']]} : {env.fmt_expr(c['type'], [], mode, bvar_cache)}" for c in body["ctors"]]
            blocks.append("\n".join(t_lines))
    rendered = "\n\n".join(blocks) + ("\n" if blocks else "")
    return rendered, {
        "mode": mode, "decl_count": len(selected), "match_aux_count": len(match_aux),
        "sparse_cases_aux_count": len(sparse_aux), "proof_aux_count": len(proof_aux),
        "typeclass_inst_refs": inst_hits, "unique_typeclass_insts": sorted(inst_names),
        "lines": rendered.count("\n"), "tokens": len(TOKEN_RE.findall(rendered)), "chars": len(rendered),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Canonical kernel-Expr pretty-printer for lean4export 3.1.0 NDJSON.")
    ap.add_argument("ndjson", type=Path)
    ap.add_argument("--mode", choices=("raw", "sugar"), default="sugar")
    ap.add_argument("--prefix", action="append", default=[])
    ap.add_argument("--exclude-prefix", action="append", default=["Init", "Trusted", "Std", "Lean"])
    ap.add_argument("--width", type=int, default=100)
    ap.add_argument("--stats-json", action="store_true")
    args = ap.parse_args()
    env = ExportEnv.from_ndjson(args.ndjson)
    rendered, stats = render_decls(env, filter_decls(env, args.prefix, args.exclude_prefix), args.mode, args.width)
    sys.stdout.write(json.dumps(stats, indent=2) + "\n" if args.stats_json else rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
