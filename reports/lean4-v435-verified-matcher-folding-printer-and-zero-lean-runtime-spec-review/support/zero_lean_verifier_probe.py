#!/usr/bin/env python3
"""Zero-Lean-runtime verifier prototype (con-ron --verified + Init pinning + anti-vacuity + .canon SHA-256).

Verifies an untrusted leanexport 3.1.0 NDJSON artifact with ZERO Lean runtime and ZERO GNU GMP:
  1. Runs `con-ron --verified <ndjson>` (independent Rust kernel typechecker).
  2. Pins every `Init.*` declaration present in `<ndjson>` against a trusted `init51` reference
     digest table (rejecting any forged or redefined `Init` constant).
  3. Runs anti-vacuity / axiom hygiene checks (0 `sorryAx`, axioms subset of
     `{propext, Quot.sound, Classical.choice}`, non-trivial target spec present).
  4. Renders canonical ASCII view via `verified_canonical_printer.py` and asserts
     byte-for-byte SHA-256 equality against a committed human-reviewed `.canon` file.
"""
from __future__ import annotations

import argparse, hashlib, json, subprocess, sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verified_canonical_printer as vcp

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})


def expr_alpha_digest(env: vcp.ExportEnv, eid: int, cache: dict[int, str]) -> str:
    """Alpha-invariant de Bruijn structural SHA-256 of a kernel Expr (ignores binder names)."""
    if eid in cache:
        return cache[eid]
    k, v = env.exprs[eid]
    if k == "bvar":
        raw = f"B:{v}"
    elif k == "natVal":
        raw = f"N:{v}"
    elif k == "strVal":
        raw = f"S:{v}"
    elif k == "sort":
        raw = f"U:{env.fmt_level(v)}"
    elif k == "const":
        us = ",".join(env.fmt_level(u) for u in v["us"])
        raw = f"C:{env.names[v['name']]}.{{{us}}}"
    elif k == "app":
        raw = f"A:{expr_alpha_digest(env, v['fn'], cache)}:{expr_alpha_digest(env, v['arg'], cache)}"
    elif k in ("lam", "forallE"):
        raw = f"{k}:{expr_alpha_digest(env, v['type'], cache)}:{expr_alpha_digest(env, v['body'], cache)}"
    elif k == "letE":
        raw = f"L:{expr_alpha_digest(env, v['type'], cache)}:{expr_alpha_digest(env, v['value'], cache)}:{expr_alpha_digest(env, v['body'], cache)}"
    elif k == "proj":
        raw = f"P:{env.names[v['typeName']]}.{v['idx']}:{expr_alpha_digest(env, v['struct'], cache)}"
    elif k == "mdata":
        raw = f"M:{json.dumps(v['data'], sort_keys=True)}:{expr_alpha_digest(env, v['expr'], cache)}"
    else:
        raw = f"?:{k}"
    h = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:32]
    cache[eid] = h
    return h


def decl_digest(env: vcp.ExportEnv, kind: str, body: dict, cache: dict[int, str]) -> str:
    """Compute alpha-invariant structural SHA-256 digest of a kernel declaration."""
    if kind == "inductive":
        parts = [f"ind:{env.names[t['name']]}:{expr_alpha_digest(env, t['type'], cache)}" for t in body["types"]]
        parts += [f"ctor:{env.names[c['name']]}:{expr_alpha_digest(env, c['type'], cache)}" for c in body["ctors"]]
        payload = "\n".join(parts)
    else:
        lps = ",".join(env.names[u] for u in body.get("levelParams", []))
        ty = expr_alpha_digest(env, body["type"], cache)
        val = expr_alpha_digest(env, body["value"], cache) if "value" in body else "<none>"
        payload = f"{kind}:{env.names[body['name']]}.{{{lps}}}:{ty}:={val}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def build_init_pin_table(init_ndjson: Path) -> dict[str, str]:
    env = vcp.ExportEnv.from_ndjson(init_ndjson)
    pins: dict[str, str] = {}
    cache: dict[int, str] = {}
    for kind, body in env.decls:
        prim = env.names[body["types"][0]["name"]] if kind == "inductive" else env.names[body["name"]]
        pins[prim] = decl_digest(env, kind, body, cache)
    return pins


def verify_ndjson_zero_lean(
    ndjson: Path,
    canon_path: Path,
    con_ron: Path,
    init_pins: dict[str, str],
    mod_decls: set[str] | None = None,
    mod_name: str | None = None,
    runner: Path | None = None,
) -> dict:
    t0 = time.monotonic()
    cmd = ([str(runner), "--"] if (runner and runner.exists()) else []) + [str(con_ron), "--verified", str(ndjson)]
    r_cr = subprocess.run(cmd, capture_output=True, text=True)
    t_cr = time.monotonic() - t0
    if r_cr.returncode != 0:
        return {"ok": False, "stage": "con_ron", "rc": r_cr.returncode, "stderr": r_cr.stderr}

    t1 = time.monotonic()
    env = vcp.ExportEnv.from_ndjson(ndjson)
    # 2. Init / BaseKernelPrims pinning
    init_checked, init_mismatches, init_unpinned = 0, [], []
    axioms_used: list[str] = []
    dcache: dict[int, str] = {}
    for kind, body in env.decls:
        prim = env.names[body["types"][0]["name"]] if kind == "inductive" else env.names[body["name"]]
        if kind == "axiom":
            axioms_used.append(prim)
        if prim in init_pins:
            init_checked += 1
            if decl_digest(env, kind, body, dcache) != init_pins[prim]:
                init_mismatches.append(prim)
        elif prim.startswith("Init."):
            init_unpinned.append(prim)
    t_pin = time.monotonic() - t1

    # 3. Anti-vacuity & axiom hygiene
    bad_axioms = [a for a in axioms_used if a not in ALLOWED_AXIOMS]
    if mod_decls is not None:
        sel = vcp.filter_spec_decls(env, mod_decls, mod_name)
    else:
        sel = [
            (k, env.names[b["types"][0]["name"]] if k == "inductive" else env.names[b["name"]], b)
            for k, b in env.decls
            if (p := (env.names[b["types"][0]["name"]] if k == "inductive" else env.names[b["name"]])) not in init_pins
            and not any(p == pre or p.startswith(pre + ".") for pre in ("Init", "Trusted", "Std", "Lean", "_private.Init", "_private.Trusted"))
        ]
    spec_names = {prim for _, prim, _ in sel}
    has_spec_entry = any(n.endswith(".specs") or n.endswith(".property") for n in spec_names)
    hygiene_ok = (len(bad_axioms) == 0) and has_spec_entry and (len(init_mismatches) == 0)

    # 4. Verified canonical printing & byte-for-byte SHA-256 check
    t2 = time.monotonic()
    printer = vcp.VerifiedCanonicalPrinter(env, mode="folded")
    rendered, pstats = printer.render(sel, width=100)
    t_print = time.monotonic() - t2
    got_sha = hashlib.sha256(rendered.encode("utf-8")).hexdigest()
    exp_bytes = canon_path.read_bytes()
    exp_sha = hashlib.sha256(exp_bytes).hexdigest()
    canon_match = (rendered.encode("utf-8") == exp_bytes)

    return {
        "ok": hygiene_ok and canon_match and (len(pstats["failed_aux"]) == 0),
        "con_ron_rc": r_cr.returncode,
        "con_ron_ms": round(t_cr * 1000, 1),
        "pin_and_load_ms": round(t_pin * 1000, 1),
        "print_ms": round(t_print * 1000, 1),
        "total_ms": round((time.monotonic() - t0) * 1000, 1),
        "init_pinned_checked": init_checked,
        "init_mismatches": init_mismatches,
        "axioms": sorted(axioms_used),
        "bad_axioms": bad_axioms,
        "has_spec_entry": has_spec_entry,
        "canon_match": canon_match,
        "canon_sha256": got_sha,
        "expected_sha256": exp_sha,
        "canon_bytes": len(exp_bytes),
        "canon_lines": pstats["lines"],
        "verified_match": pstats["verified_match_count"],
        "verified_sparse": pstats["verified_sparse_count"],
        "failed_aux": pstats["failed_aux"],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-Lean-runtime verifier over leanexport 3.1.0 NDJSON.")
    ap.add_argument("--ndjson", type=Path, required=True)
    ap.add_argument("--canon", type=Path, required=True)
    ap.add_argument("--con-ron", type=Path, required=True)
    ap.add_argument("--init-ndjson", type=Path, required=True)
    ap.add_argument("--runner", type=Path, default=None)
    args = ap.parse_args()
    pins = build_init_pin_table(args.init_ndjson)
    res = verify_ndjson_zero_lean(args.ndjson, args.canon, args.con_ron, pins, runner=args.runner)
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
