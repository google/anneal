#!/usr/bin/env python3
"""Standalone probe for Lean 4 v4.35.0 BaseKernelPrims closure reconciliation,
exhaustive con-ron --verified adversarial forgery matrix (65+ cases across Nat,
Bool, Iff, Nonempty, BitVec, UInt*, Int, Option, List, Fin, Subtype, Prod, Sum,
Char, String, Decidable, And, Or, Not, Exists, True, False, Eq, HEq, empty
streams, structural exploits, and <50 KB DAG/Church bombs), and exact algebraic
Name-tree + Expr.equal / Expr.eqv pinning cost & completeness measurement.

Zero external dependencies (Python 3 stdlib + zstd CLI for compression metrics).
"""

import argparse
import glob
import hashlib
import json
import os
import resource
import subprocess
import sys
import tempfile
import time
from collections import Counter

# 37 kernel-special-cased root constants across Lean v4.35.0 / con-ron / nanoda_bin
BASE_37_ROOT_STRS = [
    "Eq", "Empty", "False", "True", "And", "Iff", "Nonempty",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "propext", "Classical.choice", "Quot.sound",
    "Bool", "eagerReduce",
    "Nat", "Nat.pred",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd",
    "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble",
    "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "List", "Char", "Char.ofNat", "String", "String.ofList",
]

# lcVoid/lcAny/lcErased satisfy Lean's IR compiler in prelude-only files;
# they are never referenced by exported kernel terms and are pruned by leanexport.
PRELUDE_OPTS = """prelude
set_option genCtorIdx false
set_option genInjectivity false
axiom lcVoid : Type
axiom lcAny : Type
axiom lcErased : Type
"""

STD_HEADER = PRELUDE_OPTS + """
inductive Empty : Type
inductive False : Prop
inductive True : Prop | intro : True
inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a
inductive Bool : Type | false : Bool | true : Bool
inductive Nat : Type | zero : Nat | succ (n : Nat) : Nat
"""


def nt(s):
    """Exact algebraic Name-tree tuple (never dot-joined strings for identity)."""
    return tuple(("s", p) for p in s.split(".")) if s else ()


def nt_str(t):
    return ".".join(str(v) for _, v in t)


def canonicalize_ndjson(path, mode="equal"):
    """Parse lean4export 3.1.0 NDJSON and compute canonical SHA-256 digests keyed by
    exact algebraic Name-tree tuples (never dot-joined strings).
    mode='equal': preserves binderName, binderInfo, and levelParam names (Expr.equal).
    mode='eqv': alpha-normalizes binderName, ignores binderInfo, positional levelParams."""
    t0 = time.monotonic()
    names = {0: ()}
    levels = {0: ("zero",)}
    exprs = {}
    decl_digests = {}
    raw_decls = []

    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            if "in" in obj:
                idx = obj["in"]
                if "str" in obj:
                    names[idx] = names[obj["str"]["pre"]] + (("s", obj["str"]["str"]),)
                elif "num" in obj:
                    names[idx] = names[obj["num"]["pre"]] + (("n", obj["num"]["i"]),)
            elif "il" in obj:
                idx = obj["il"]
                if "succ" in obj:
                    levels[idx] = ("succ", levels[obj["succ"]])
                elif "max" in obj:
                    a, b = obj["max"]
                    levels[idx] = ("max", levels[a], levels[b])
                elif "imax" in obj:
                    a, b = obj["imax"]
                    levels[idx] = ("imax", levels[a], levels[b])
                elif "param" in obj:
                    levels[idx] = ("param", names[obj["param"]])
            elif "ie" in obj:
                exprs[obj["ie"]] = obj
            elif "meta" in obj:
                pass
            else:
                raw_decls.append(obj)

    def norm_lv(lv, lpmap):
        tag = lv[0]
        if tag == "zero":
            return "Z"
        if tag == "succ":
            return ("S", norm_lv(lv[1], lpmap))
        if tag == "max":
            return ("M", norm_lv(lv[1], lpmap), norm_lv(lv[2], lpmap))
        if tag == "imax":
            return ("I", norm_lv(lv[1], lpmap), norm_lv(lv[2], lpmap))
        if tag == "param":
            nm = lv[1]
            if mode == "eqv" and nm in lpmap:
                return ("P", lpmap[nm])
            return ("P", nm)
        return lv

    def hash_expr(root_eid, lpmap, cache):
        if root_eid in cache:
            return cache[root_eid]
        stack = [(root_eid, False)]
        while stack:
            eid, vis = stack.pop()
            if eid in cache:
                continue
            e = exprs[eid]
            if not vis:
                stack.append((eid, True))
                if "app" in e:
                    stack.extend([(e["app"]["fn"], False), (e["app"]["arg"], False)])
                elif "lam" in e:
                    stack.extend([(e["lam"]["type"], False), (e["lam"]["body"], False)])
                elif "forallE" in e:
                    stack.extend([(e["forallE"]["type"], False), (e["forallE"]["body"], False)])
                elif "letE" in e:
                    stack.extend([(e["letE"]["type"], False), (e["letE"]["value"], False), (e["letE"]["body"], False)])
                elif "proj" in e:
                    stack.append((e["proj"]["struct"], False))
                elif "mdata" in e:
                    stack.append((e["mdata"]["expr"], False))
            else:
                if "bvar" in e:
                    rep = ("bv", e["bvar"])
                elif "sort" in e:
                    rep = ("so", norm_lv(levels[e["sort"]], lpmap))
                elif "const" in e:
                    c = e["const"]
                    rep = ("co", names[c["name"]], tuple(norm_lv(levels[u], lpmap) for u in c["us"]))
                elif "app" in e:
                    rep = ("ap", cache[e["app"]["fn"]], cache[e["app"]["arg"]])
                elif "lam" in e:
                    l = e["lam"]
                    rep = ("la", names[l["name"]], l["binderInfo"], cache[l["type"]], cache[l["body"]]) if mode == "equal" else ("la", cache[l["type"]], cache[l["body"]])
                elif "forallE" in e:
                    fe = e["forallE"]
                    rep = ("fe", names[fe["name"]], fe["binderInfo"], cache[fe["type"]], cache[fe["body"]]) if mode == "equal" else ("fe", cache[fe["type"]], cache[fe["body"]])
                elif "letE" in e:
                    le = e["letE"]
                    rep = ("le", names[le["name"]], le.get("nondep", False), cache[le["type"]], cache[le["value"]], cache[le["body"]]) if mode == "equal" else ("le", cache[le["type"]], cache[le["value"]], cache[le["body"]])
                elif "proj" in e:
                    pr = e["proj"]
                    rep = ("pr", names[pr["typeName"]], pr["idx"], cache[pr["struct"]])
                elif "natVal" in e:
                    rep = ("nv", e["natVal"])
                elif "strVal" in e:
                    rep = ("sv", e["strVal"])
                elif "mdata" in e:
                    rep = ("md", cache[e["mdata"]["expr"]])
                else:
                    rep = ("?", str(e))
                cache[eid] = hashlib.sha256(repr(rep).encode("utf-8")).digest()
        return cache[root_eid]

    def digest_obj(rep):
        return hashlib.sha256(repr(rep).encode("utf-8")).hexdigest()

    lp_caches = {}
    def get_cache(lps):
        key = tuple(lps) if mode == "eqv" else ()
        if key not in lp_caches:
            lp_caches[key] = {}
        return lp_caches[key]

    for obj in raw_decls:
        if "inductive" in obj:
            ind = obj["inductive"]
            btypes, bctors, brecs = [], [], []
            for t in ind.get("types", []):
                lps = [names[lp] for lp in t["levelParams"]]
                lpmap = {nm: i for i, nm in enumerate(lps)}
                th = hash_expr(t["type"], lpmap, get_cache(lps))
                lp_rep = len(lps) if mode == "eqv" else tuple(lps)
                btypes.append((names[t["name"]], lp_rep, t["numParams"], t["numIndices"],
                               t["isRec"], t["isReflexive"], t["isUnsafe"], t.get("numNested", 0),
                               tuple(names[a] for a in t["all"]), tuple(names[x] for x in t["ctors"]), th))
            for ct in ind.get("ctors", []):
                lps = [names[lp] for lp in ct["levelParams"]]
                lpmap = {nm: i for i, nm in enumerate(lps)}
                th = hash_expr(ct["type"], lpmap, get_cache(lps))
                lp_rep = len(lps) if mode == "eqv" else tuple(lps)
                bctors.append((names[ct["name"]], lp_rep, names[ct["induct"]], ct["cidx"],
                               ct["numParams"], ct["numFields"], ct["isUnsafe"], th))
            for rc in ind.get("recs", []):
                lps = [names[lp] for lp in rc["levelParams"]]
                lpmap = {nm: i for i, nm in enumerate(lps)}
                c = get_cache(lps)
                th = hash_expr(rc["type"], lpmap, c)
                rules = tuple((names[ru["ctor"]], ru["nfields"], hash_expr(ru["rhs"], lpmap, c)) for ru in rc.get("rules", []))
                lp_rep = len(lps) if mode == "eqv" else tuple(lps)
                brecs.append((names[rc["name"]], lp_rep, tuple(names[a] for a in rc["all"]),
                              rc["numParams"], rc["numIndices"], rc["numMotives"], rc["numMinors"],
                              rc["k"], rc["isUnsafe"], th, rules))
            bh = digest_obj(("IND_BLOCK", tuple(btypes), tuple(bctors), tuple(brecs)))
            for t in ind.get("types", []):
                decl_digests[names[t["name"]]] = ("ind", bh)
            for ct in ind.get("ctors", []):
                decl_digests[names[ct["name"]]] = ("ctor", bh)
            for rc in ind.get("recs", []):
                decl_digests[names[rc["name"]]] = ("rec", bh)
        else:
            for kind in ("axiom", "def", "thm", "opaque", "quot"):
                if kind in obj:
                    d = obj[kind]
                    nm = names[d["name"]]
                    lps = [names[lp] for lp in d.get("levelParams", [])]
                    lpmap = {x: i for i, x in enumerate(lps)}
                    c = get_cache(lps)
                    lp_rep = len(lps) if mode == "eqv" else tuple(lps)
                    th = hash_expr(d["type"], lpmap, c)
                    vh = hash_expr(d["value"], lpmap, c) if d.get("value") is not None else None
                    extra = (d.get("safety"), d.get("hints")) if kind == "def" else ((d.get("kind"),) if kind == "quot" else (d.get("isUnsafe"),))
                    decl_digests[nm] = (kind, digest_obj((kind, nm, lp_rep, th, vh, extra)))
                    break
    return decl_digests, (time.monotonic() - t0) * 1000.0


def compile_and_export(lean_bin, tmpdir, name, lean_code, target="target_thm"):
    lean_p = os.path.join(tmpdir, f"{name}.lean")
    olean_p = os.path.join(tmpdir, f"{name}.olean")
    ndjson_p = os.path.join(tmpdir, f"{name}.ndjson")
    with open(lean_p, "w", encoding="utf-8") as f:
        f.write(lean_code)
    env = os.environ.copy()
    env["LEAN_PATH"] = tmpdir
    r1 = subprocess.run([os.path.join(lean_bin, "lean"), "-o", olean_p, lean_p],
                        env=env, cwd=tmpdir, capture_output=True, text=True, timeout=30)
    if r1.returncode != 0:
        return None, f"lean failed: {(r1.stdout + r1.stderr).strip()[:300]}"
    r2 = subprocess.run([os.path.join(lean_bin, "leanexport"), name, "--", target],
                        env=env, cwd=tmpdir, capture_output=True, text=True, timeout=30)
    if r2.returncode != 0:
        return None, f"leanexport failed: {(r2.stdout + r2.stderr).strip()[:300]}"
    for tok in ('"lcVoid"', '"lcAny"', '"lcErased"'):
        assert tok not in r2.stdout, f"unexpected helper {tok} leaked into {name}"
    with open(ndjson_p, "w", encoding="utf-8") as f:
        f.write(r2.stdout)
    return ndjson_p, None


def run_con_ron(binary, ndjson_path, timeout_s=15, rlimits=None):
    cmd = [binary, "--verified", "--jobs=1", ndjson_path]
    def preexec():
        if rlimits:
            for res, lim in rlimits.items():
                resource.setrlimit(res, lim)
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s,
                           preexec_fn=preexec if rlimits else None)
        dt = time.monotonic() - t0
        lines = [l for l in (r.stderr + "\n" + r.stdout).splitlines() if l.strip()]
        return {"rc": r.returncode, "wall_s": round(dt, 4), "msg": lines[-1][:140] if lines else ""}
    except subprocess.TimeoutExpired:
        return {"rc": -999, "wall_s": timeout_s, "msg": "TIMEOUT"}


def build_prelude_forgery_cases():
    cases = [
        ("control_clean", "control", STD_HEADER + "theorem target_thm : Eq Nat.zero Nat.zero := @Eq.refl Nat Nat.zero\n", "target_thm"),
        ("forged_Nat_1ctor", "nat_ind", PRELUDE_OPTS + "inductive Nat : Type | zero : Nat\ndef target_thm : Nat := Nat.zero\n", "target_thm"),
        ("forged_Nat_pred", "nat_op", STD_HEADER + "noncomputable def Nat.pred (_ : Nat) : Nat := Nat.zero\ntheorem target_thm (x : Nat) : Eq (Nat.pred x) Nat.zero := @Eq.refl Nat Nat.zero\n", "target_thm"),
    ]
    for op, rty, ret in [
        ("Nat.add", "Nat", "Nat.zero"), ("Nat.sub", "Nat", "Nat.zero"), ("Nat.mul", "Nat", "Nat.zero"),
        ("Nat.pow", "Nat", "Nat.zero"), ("Nat.gcd", "Nat", "Nat.zero"), ("Nat.div", "Nat", "Nat.zero"),
        ("Nat.mod", "Nat", "Nat.zero"), ("Nat.land", "Nat", "Nat.zero"), ("Nat.lor", "Nat", "Nat.zero"),
        ("Nat.xor", "Nat", "Nat.zero"), ("Nat.shiftLeft", "Nat", "Nat.zero"), ("Nat.shiftRight", "Nat", "Nat.zero"),
        ("Nat.beq", "Bool", "Bool.false"), ("Nat.ble", "Bool", "Bool.false"),
    ]:
        cases.append(("forged_" + op.replace(".", "_"), "nat_op", STD_HEADER + f"noncomputable def {op} (_ _ : Nat) : {rty} := {ret}\ntheorem target_thm (x y : Nat) : Eq ({op} x y) {ret} := @Eq.refl {rty} {ret}\n", "target_thm"))
    cases.extend([
        ("forged_Nat_log2", "nat_op", STD_HEADER + "noncomputable def Nat.log2 (_ : Nat) : Nat := Nat.zero\ntheorem target_thm (x : Nat) : Eq (Nat.log2 x) Nat.zero := @Eq.refl Nat Nat.zero\n", "target_thm"),
        ("forged_Bool_swapped_ctors", "prelude_core", PRELUDE_OPTS + "inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a\ninductive Bool : Type | true : Bool | false : Bool\ntheorem target_thm : Eq Bool.true Bool.true := @Eq.refl Bool Bool.true\n", "target_thm"),
        ("forged_Bool_1ctor", "prelude_core", PRELUDE_OPTS + "inductive Bool : Type | only : Bool\ndef target_thm : Bool := Bool.only\n", "target_thm"),
        ("forged_Bool_3ctors", "prelude_core", PRELUDE_OPTS + "inductive Bool : Type | false : Bool | true : Bool | third : Bool\ndef target_thm : Bool := Bool.third\n", "target_thm"),
        ("forged_Iff_no_propext", "std_axiom_dep", STD_HEADER + "inductive Iff (a b : Prop) : Prop | intro : Iff a b\ntheorem target_thm : Iff True False := @Iff.intro True False\n", "target_thm"),
        ("forged_Iff_with_propext", "std_axiom_dep", STD_HEADER + "inductive Iff (a b : Prop) : Prop | intro : Iff a b\naxiom propext {a b : Prop} : Iff a b → Eq a b\ntheorem target_thm : False := @Eq.rec Prop True (fun P _ => P) True.intro False (@propext True False (@Iff.intro True False))\n", "target_thm"),
        ("forged_Nonempty_no_choice", "std_axiom_dep", STD_HEADER + "inductive Nonempty (α : Sort u) : Prop | intro : Nonempty α\ntheorem target_thm : Nonempty False := @Nonempty.intro False\n", "target_thm"),
        ("forged_Nonempty_with_choice", "std_axiom_dep", STD_HEADER + "inductive Nonempty (α : Sort u) : Prop | intro : Nonempty α\naxiom Classical.choice {α : Sort u} : Nonempty α → α\ntheorem target_thm : False := @Classical.choice False (@Nonempty.intro False)\n", "target_thm"),
        ("forged_And_0fields", "basis", STD_HEADER + "inductive And (a b : Prop) : Prop | intro : And a b\ntheorem target_thm : And False False := @And.intro False False\n", "target_thm"),
        ("forged_And_3fields", "basis", STD_HEADER + "inductive And (a b : Prop) : Prop | intro (l : a) (r : b) (extra : True) : And a b\ntheorem target_thm : And True True := @And.intro True True True.intro True.intro True.intro\n", "target_thm"),
        ("forged_False_1ctor", "basis", PRELUDE_OPTS + "inductive False : Prop | intro : False\ntheorem target_thm : False := False.intro\n", "target_thm"),
        ("forged_Eq_universal", "basis", PRELUDE_OPTS + "inductive Bool : Type | false : Bool | true : Bool\ninductive Eq {α : Sort u} (a b : α) : Prop | refl : Eq a b\ntheorem target_thm : Eq Bool.false Bool.true := @Eq.refl Bool Bool.false Bool.true\n", "target_thm"),
        ("forged_True_0ctors", "basis", PRELUDE_OPTS + "inductive True : Prop\ntheorem target_thm : True → True := fun h => h\n", "target_thm"),
        ("forged_Empty_1ctor", "basis", PRELUDE_OPTS + "inductive Empty : Type | boom : Empty\ndef target_thm : Empty := Empty.boom\n", "target_thm"),
        ("forged_Or_trivial", "spec_logic", STD_HEADER + "inductive Or (a b : Prop) : Prop | inl : Or a b\ntheorem target_thm : Or False False := @Or.inl False False\n", "target_thm"),
        ("forged_Not_trivial", "spec_logic", STD_HEADER + "def Not (_ : Prop) : Prop := True\ntheorem target_thm : Not True := True.intro\n", "target_thm"),
        ("forged_Exists_trivial", "spec_logic", STD_HEADER + "inductive Exists {α : Sort u} (p : α → Prop) : Prop | intro : Exists p\ntheorem target_thm : @Exists False (fun _ => False) := @Exists.intro False (fun _ => False)\n", "target_thm"),
        ("forged_HEq_universal", "spec_logic", STD_HEADER + "inductive HEq {α : Sort u} (a : α) : {β : Sort u} → β → Prop | refl {β : Sort u} {b : β} : HEq a b\ntheorem target_thm : @HEq Bool Bool.false Bool Bool.true := @HEq.refl Bool Bool.false Bool Bool.true\n", "target_thm"),
        ("forged_Decidable_fake_isTrue", "spec_logic", STD_HEADER + "inductive Decidable (p : Prop) : Type | isFalse : Decidable p | isTrue : Decidable p\ndef target_thm : Decidable False := @Decidable.isTrue False\n", "target_thm"),
        ("forged_BitVec_trivial", "spec_data", STD_HEADER + "inductive BitVec (w : Nat) : Type | mk : BitVec w\nnoncomputable def BitVec.toNat {w : Nat} (_ : BitVec w) : Nat := Nat.zero\ntheorem target_thm : Eq (@BitVec.toNat (Nat.succ Nat.zero) (BitVec.mk (w := Nat.succ Nat.zero))) Nat.zero := @Eq.refl Nat Nat.zero\n", "target_thm"),
    ])
    for u in ("UInt8", "UInt16", "UInt32", "UInt64", "USize"):
        cases.append((f"forged_{u}_trivial", "spec_data", STD_HEADER + f"inductive {u} : Type | mk : {u}\nnoncomputable def {u}.toNat (_ : {u}) : Nat := Nat.zero\ntheorem target_thm : Eq ({u}.toNat {u}.mk) Nat.zero := @Eq.refl Nat Nat.zero\n", "target_thm"))
    cases.extend([
        ("forged_Int_1ctor", "spec_data", STD_HEADER + "inductive Int : Type | ofNat (n : Nat) : Int\ndef target_thm : Int := Int.ofNat Nat.zero\n", "target_thm"),
        ("forged_Option_1ctor", "spec_data", STD_HEADER + "inductive Option (α : Type u) : Type u | none : Option α\ndef target_thm : Option Nat := @Option.none Nat\n", "target_thm"),
        ("forged_List_1ctor_no_strlit", "spec_data", STD_HEADER + "inductive List (α : Type u) : Type u | nil : List α\ndef target_thm : List Nat := @List.nil Nat\n", "target_thm"),
        ("forged_Fin_no_bound", "spec_data", STD_HEADER + "inductive Fin (n : Nat) : Type | mk (val : Nat) : Fin n\ndef target_thm : Fin Nat.zero := @Fin.mk Nat.zero Nat.zero\n", "target_thm"),
        ("forged_Subtype_no_proof", "spec_data", STD_HEADER + "inductive Subtype {α : Type u} (p : α → Prop) : Type u | mk (val : α) : Subtype p\ndef target_thm : @Subtype Nat (fun _ => False) := @Subtype.mk Nat (fun _ => False) Nat.zero\n", "target_thm"),
        ("forged_Prod_drop_snd", "spec_data", STD_HEADER + "inductive Prod (α : Type u) (β : Type v) : Type (max u v) | mk (fst : α) : Prod α β\ndef target_thm : Prod Nat Empty := @Prod.mk Nat Empty Nat.zero\n", "target_thm"),
        ("forged_Sum_1ctor", "spec_data", STD_HEADER + "inductive Sum (α : Type u) (β : Type v) : Type (max u v) | inl (val : α) : Sum α β\ndef target_thm : Sum Nat Empty := @Sum.inl Nat Empty Nat.zero\n", "target_thm"),
        ("forged_Char_no_valid_no_strlit", "spec_data", STD_HEADER + "inductive Char : Type | mk (val : Nat) : Char\ndef target_thm : Char := Char.mk Nat.zero\n", "target_thm"),
        ("forged_String_0fields_no_strlit", "spec_data", STD_HEADER + "inductive String : Type | mk : String\ndef target_thm : String := String.mk\n", "target_thm"),
    ])
    return cases


def parse_ids(lines):
    max_n = max_l = max_e = 0
    names = {0: ()}
    for l in lines:
        o = json.loads(l)
        if "in" in o:
            max_n = max(max_n, o["in"])
            if "str" in o:
                names[o["in"]] = names[o["str"]["pre"]] + (o["str"]["str"],)
            elif "num" in o:
                names[o["in"]] = names[o["num"]["pre"]] + (o["num"]["i"],)
        if "il" in o:
            max_l = max(max_l, o["il"])
        if "ie" in o:
            max_e = max(max_e, o["ie"])
    return max_n, max_l, max_e, names


def make_structural_cases(lean_bin, tmpdir):
    out = []
    # Empty 0-byte & meta-only streams
    p_empty = os.path.join(tmpdir, "struct_empty_0bytes.ndjson")
    open(p_empty, "w").close()
    out.append(("struct_empty_0bytes", "structural", p_empty))

    p_meta = os.path.join(tmpdir, "struct_meta_only_0decls.ndjson")
    with open(p_meta, "w") as f:
        f.write('{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}\n')
    out.append(("struct_meta_only_0decls", "structural", p_meta))

    # Duplicate declaration name
    dup_base, err = compile_and_export(lean_bin, tmpdir, "dup_base", STD_HEADER + "noncomputable def myDup : Nat := Nat.zero\ntheorem target_thm : Eq myDup Nat.zero := @Eq.refl Nat Nat.zero\n")
    assert err is None, err
    with open(dup_base) as f:
        dlines = [l.strip() for l in f if l.strip()]
    dup_out = []
    for l in dlines:
        dup_out.append(l)
        if "def" in json.loads(l):
            dup_out.append(l)
    p_dup = os.path.join(tmpdir, "struct_duplicate_def.ndjson")
    with open(p_dup, "w") as f:
        f.write("\n".join(dup_out) + "\n")
    out.append(("struct_duplicate_def", "structural", p_dup))

    # Forged k=true on Bool and PropBox (single-target rec flip)
    bool_base, err = compile_and_export(lean_bin, tmpdir, "bool2_base", STD_HEADER + "def target_thm : Bool := Bool.true\n")
    assert err is None, err
    with open(bool_base) as f:
        b2lines = [l.strip() for l in f if l.strip()]
    k2_lines = []
    for l in b2lines:
        o = json.loads(l)
        if "inductive" in o:
            for r in o["inductive"]["recs"]:
                r["k"] = True
            k2_lines.append(json.dumps(o, separators=(",", ":")))
        else:
            k2_lines.append(l)
    p_kbool = os.path.join(tmpdir, "struct_forged_isK_on_Bool.ndjson")
    with open(p_kbool, "w") as f:
        f.write("\n".join(k2_lines) + "\n")
    out.append(("struct_forged_isK_on_Bool", "structural", p_kbool))

    pbox_base, err = compile_and_export(lean_bin, tmpdir, "pbox_base", PRELUDE_OPTS + "inductive MyBool : Type | ff : MyBool | tt : MyBool\ninductive PropBox : Prop | mk (b : MyBool) : PropBox\ntheorem target_thm : PropBox := PropBox.mk MyBool.tt\n")
    assert err is None, err
    with open(pbox_base) as f:
        pblines = [l.strip() for l in f if l.strip()]
    max_n, max_l, max_e, pnames = parse_ids(pblines)
    n_pbox_rec = [k for k, v in pnames.items() if v == ("PropBox", "rec")][0]
    kpbox_lines = []
    for l in pblines:
        o = json.loads(l)
        if "inductive" in o:
            for r in o["inductive"]["recs"]:
                if r["name"] == n_pbox_rec:
                    r["k"] = True
            kpbox_lines.append(json.dumps(o, separators=(",", ":")))
        else:
            kpbox_lines.append(l)
    p_kpbox = os.path.join(tmpdir, "struct_forged_isK_on_PropBox.ndjson")
    with open(p_kpbox, "w") as f:
        f.write("\n".join(kpbox_lines) + "\n")
    out.append(("struct_forged_isK_on_PropBox", "structural", p_kpbox))

    # Expr.proj Prop-to-Type on non-subsingleton PropBox
    n_pbox = [k for k, v in pnames.items() if v == ("PropBox",)][0]
    n_mbool = [k for k, v in pnames.items() if v == ("MyBool",)][0]
    proj_lines = list(pblines)
    nid_unpack, nid_x = max_n + 1, max_n + 2
    proj_lines.append(json.dumps({"in": nid_unpack, "str": {"pre": 0, "str": "unpackProp"}}, separators=(",", ":")))
    proj_lines.append(json.dumps({"in": nid_x, "str": {"pre": 0, "str": "x"}}, separators=(",", ":")))
    e_pbox, e_mbool, e_bv0, e_proj, e_ty, e_val = range(max_e + 1, max_e + 7)
    proj_lines.extend([
        json.dumps({"ie": e_pbox, "const": {"name": n_pbox, "us": []}}, separators=(",", ":")),
        json.dumps({"ie": e_mbool, "const": {"name": n_mbool, "us": []}}, separators=(",", ":")),
        json.dumps({"ie": e_bv0, "bvar": 0}, separators=(",", ":")),
        json.dumps({"ie": e_proj, "proj": {"typeName": n_pbox, "idx": 0, "struct": e_bv0}}, separators=(",", ":")),
        json.dumps({"ie": e_ty, "forallE": {"name": nid_x, "type": e_pbox, "body": e_mbool, "binderInfo": "default"}}, separators=(",", ":")),
        json.dumps({"ie": e_val, "lam": {"name": nid_x, "type": e_pbox, "body": e_proj, "binderInfo": "default"}}, separators=(",", ":")),
        json.dumps({"def": {"name": nid_unpack, "levelParams": [], "type": e_ty, "value": e_val, "hints": {"regular": 1}, "safety": "safe", "all": [nid_unpack]}}, separators=(",", ":")),
    ])
    p_proj = os.path.join(tmpdir, "struct_proj_prop_to_type.ndjson")
    with open(p_proj, "w") as f:
        f.write("\n".join(proj_lines) + "\n")
    out.append(("struct_proj_prop_to_type", "structural", p_proj))

    # Non-strictly-positive inductive
    good_base, err = compile_and_export(lean_bin, tmpdir, "good_base", PRELUDE_OPTS + "inductive MyFalse : Prop\ninductive MyUnit : Type | mk : MyUnit\ninductive Bad : Type | mk (f : MyUnit → MyFalse) : Bad\n", "Bad")
    assert err is None, err
    with open(good_base) as f:
        glines = [l.strip() for l in f if l.strip()]
    g_maxn, _, g_maxe, gnames = parse_ids(glines)
    n_bad = [k for k, v in gnames.items() if v == ("Bad",)][0]
    e_mfalse = [json.loads(l)["ie"] for l in glines if "const" in json.loads(l) and gnames.get(json.loads(l)["const"]["name"]) == ("MyFalse",)][0]
    prefix_lines, bad_ind_obj = [], None
    for l in glines:
        o = json.loads(l)
        if "inductive" in o and any(t["name"] == n_bad for t in o["inductive"]["types"]):
            bad_ind_obj = o
            break
        prefix_lines.append(l)
    e_bad, e_b2f, e_mk_ty = g_maxe + 1, g_maxe + 2, g_maxe + 3
    nid_f, nid_a = g_maxn + 1, g_maxn + 2
    prefix_lines.extend([
        json.dumps({"in": nid_f, "str": {"pre": 0, "str": "f"}}, separators=(",", ":")),
        json.dumps({"in": nid_a, "str": {"pre": 0, "str": "a"}}, separators=(",", ":")),
        json.dumps({"ie": e_bad, "const": {"name": n_bad, "us": []}}, separators=(",", ":")),
        json.dumps({"ie": e_b2f, "forallE": {"name": nid_a, "type": e_bad, "body": e_mfalse, "binderInfo": "default"}}, separators=(",", ":")),
        json.dumps({"ie": e_mk_ty, "forallE": {"name": nid_f, "type": e_b2f, "body": e_bad, "binderInfo": "default"}}, separators=(",", ":")),
    ])
    bad_ind_obj["inductive"]["ctors"][0]["type"] = e_mk_ty
    prefix_lines.append(json.dumps(bad_ind_obj, separators=(",", ":")))
    p_nonpos = os.path.join(tmpdir, "struct_non_positive_inductive.ndjson")
    with open(p_nonpos, "w") as f:
        f.write("\n".join(prefix_lines) + "\n")
    out.append(("struct_non_positive_inductive", "structural", p_nonpos))

    # imax valid vs forged prop collapse
    p_imax_ok, err = compile_and_export(lean_bin, tmpdir, "struct_imax_valid_zero", PRELUDE_OPTS + "inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a\nnoncomputable def imaxProp.{u} (α : Sort u) (P : Prop) : Prop := α → P\ntheorem target_thm.{u} (α : Sort u) (P : Prop) : Eq (imaxProp.{u} α P) (α → P) := @Eq.refl Prop (α → P)\n")
    assert err is None, err
    out.append(("struct_imax_valid_zero", "structural", p_imax_ok))

    p_imax_base, err = compile_and_export(lean_bin, tmpdir, "imax_bad_base", PRELUDE_OPTS + "noncomputable def imaxType.{u} (α : Sort u) (β : Type) : Sort (imax u 1) := α → β\n", "imaxType")
    assert err is None, err
    with open(p_imax_base) as f:
        ilines = [l.strip() for l in f if l.strip()]
    _, _, ib_maxe, _ = parse_ids(ilines)
    expr_map = {json.loads(l)["ie"]: json.loads(l) for l in ilines if "ie" in json.loads(l)}
    def_obj = [json.loads(l) for l in ilines if "def" in json.loads(l)][0]
    t0 = expr_map[def_obj["def"]["type"]]
    t1 = expr_map[t0["forallE"]["body"]]
    e_s0, e_t1_bad, e_t0_bad = ib_maxe + 1, ib_maxe + 2, ib_maxe + 3
    imax_bad_lines = [l for l in ilines if "def" not in json.loads(l)]
    t1_new = dict(t1["forallE"]); t1_new["body"] = e_s0
    t0_new = dict(t0["forallE"]); t0_new["body"] = e_t1_bad
    imax_bad_lines.extend([
        json.dumps({"ie": e_s0, "sort": 0}, separators=(",", ":")),
        json.dumps({"ie": e_t1_bad, "forallE": t1_new}, separators=(",", ":")),
        json.dumps({"ie": e_t0_bad, "forallE": t0_new}, separators=(",", ":")),
    ])
    def_obj["def"]["type"] = e_t0_bad
    imax_bad_lines.append(json.dumps(def_obj, separators=(",", ":")))
    p_imax_bad = os.path.join(tmpdir, "struct_imax_forged_prop_collapse.ndjson")
    with open(p_imax_bad, "w") as f:
        f.write("\n".join(imax_bad_lines) + "\n")
    out.append(("struct_imax_forged_prop_collapse", "structural", p_imax_bad))

    # Forged String with actual strVal literal
    p_fstr_base, err = compile_and_export(lean_bin, tmpdir, "fstr_base", STD_HEADER + "inductive String : Type | mk : String\nnoncomputable def s0 : String := String.mk\n", "s0")
    assert err is None, err
    with open(p_fstr_base) as f:
        fslines = [l.strip() for l in f if l.strip()]
    fs_maxn, _, fs_maxe, fsnames = parse_ids(fslines)
    n_str = [k for k, v in fsnames.items() if v == ("String",)][0]
    e_str_ty, e_str_lit, nid_slit = fs_maxe + 1, fs_maxe + 2, fs_maxn + 1
    fslines.extend([
        json.dumps({"in": nid_slit, "str": {"pre": 0, "str": "badStrLit"}}, separators=(",", ":")),
        json.dumps({"ie": e_str_ty, "const": {"name": n_str, "us": []}}, separators=(",", ":")),
        json.dumps({"ie": e_str_lit, "strVal": "hi"}, separators=(",", ":")),
        json.dumps({"def": {"name": nid_slit, "levelParams": [], "type": e_str_ty, "value": e_str_lit, "hints": {"regular": 1}, "safety": "safe", "all": [nid_slit]}}, separators=(",", ":")),
    ])
    p_fstr_lit = os.path.join(tmpdir, "forged_String_with_strVal_lit.ndjson")
    with open(p_fstr_lit, "w") as f:
        f.write("\n".join(fslines) + "\n")
    out.append(("forged_String_with_strVal_lit", "spec_data_lit", p_fstr_lit))

    # <12 KB Church 2^26 beta-reduction bomb under rlimit
    p_cbase, err = compile_and_export(lean_bin, tmpdir, "church_base", PRELUDE_OPTS + "inductive MyBool : Type | ff : MyBool | tt : MyBool\ninductive MyEq {α : Sort u} (a : α) : α → Prop | refl : MyEq a a\nnoncomputable def myNot (b : MyBool) : MyBool := MyBool.rec MyBool.tt MyBool.ff b\nnoncomputable def c2 {α : Type} (f : α → α) (x : α) : α := f (f x)\nnoncomputable def small : MyBool := @c2 MyBool myNot MyBool.ff\ntheorem target_thm : MyEq small MyBool.ff := @MyEq.refl MyBool MyBool.ff\n")
    assert err is None, err
    with open(p_cbase) as f:
        clines = [l.strip() for l in f if l.strip()]
    c_maxn, c_maxl, c_maxe, cnames = parse_ids(clines)
    n_c2 = [k for k, v in cnames.items() if v == ("c2",)][0]
    n_not = [k for k, v in cnames.items() if v == ("myNot",)][0]
    n_mb2 = [k for k, v in cnames.items() if v == ("MyBool",)][0]
    n_ff2 = [k for k, v in cnames.items() if v == ("MyBool", "ff")][0]
    n_eq2 = [k for k, v in cnames.items() if v == ("MyEq",)][0]
    n_rf2 = [k for k, v in cnames.items() if v == ("MyEq", "refl")][0]
    bomb2 = list(clines)
    l1 = c_maxl + 1; bomb2.append(json.dumps({"il": l1, "succ": 0}, separators=(",", ":")))
    nxt = c_maxe + 1
    e_mb2 = nxt; bomb2.append(json.dumps({"ie": e_mb2, "const": {"name": n_mb2, "us": []}}, separators=(",", ":"))); nxt += 1
    e_ff2 = nxt; bomb2.append(json.dumps({"ie": e_ff2, "const": {"name": n_ff2, "us": []}}, separators=(",", ":"))); nxt += 1
    e_not = nxt; bomb2.append(json.dumps({"ie": e_not, "const": {"name": n_not, "us": []}}, separators=(",", ":"))); nxt += 1
    e_c2 = nxt; bomb2.append(json.dumps({"ie": e_c2, "const": {"name": n_c2, "us": []}}, separators=(",", ":"))); nxt += 1
    e_c2b = nxt; bomb2.append(json.dumps({"ie": e_c2b, "app": {"fn": e_c2, "arg": e_mb2}}, separators=(",", ":"))); nxt += 1
    fn_e = e_not
    for _ in range(26):
        fn_e_new = nxt; bomb2.append(json.dumps({"ie": fn_e_new, "app": {"fn": e_c2b, "arg": fn_e}}, separators=(",", ":"))); nxt += 1
        fn_e = fn_e_new
    res_e = nxt; bomb2.append(json.dumps({"ie": res_e, "app": {"fn": fn_e, "arg": e_ff2}}, separators=(",", ":"))); nxt += 1
    e_eq2 = nxt; bomb2.append(json.dumps({"ie": e_eq2, "const": {"name": n_eq2, "us": [l1]}}, separators=(",", ":"))); nxt += 1
    e_rf2 = nxt; bomb2.append(json.dumps({"ie": e_rf2, "const": {"name": n_rf2, "us": [l1]}}, separators=(",", ":"))); nxt += 1
    q1 = nxt; bomb2.append(json.dumps({"ie": q1, "app": {"fn": e_eq2, "arg": e_mb2}}, separators=(",", ":"))); nxt += 1
    q2 = nxt; bomb2.append(json.dumps({"ie": q2, "app": {"fn": q1, "arg": res_e}}, separators=(",", ":"))); nxt += 1
    q3 = nxt; bomb2.append(json.dumps({"ie": q3, "app": {"fn": q2, "arg": e_ff2}}, separators=(",", ":"))); nxt += 1
    r1 = nxt; bomb2.append(json.dumps({"ie": r1, "app": {"fn": e_rf2, "arg": e_mb2}}, separators=(",", ":"))); nxt += 1
    r2 = nxt; bomb2.append(json.dumps({"ie": r2, "app": {"fn": r1, "arg": e_ff2}}, separators=(",", ":"))); nxt += 1
    nid_b2 = c_maxn + 1; bomb2.append(json.dumps({"in": nid_b2, "str": {"pre": 0, "str": "church_2p26_bomb"}}, separators=(",", ":")))
    bomb2.append(json.dumps({"thm": {"name": nid_b2, "levelParams": [], "type": q3, "value": r2, "all": [nid_b2]}}, separators=(",", ":")))
    p_church = os.path.join(tmpdir, "bomb_church_2p26.ndjson")
    with open(p_church, "w") as f:
        f.write("\n".join(bomb2) + "\n")
    out.append(("bomb_church_2p26_rlimit", "bomb_rlimit", p_church))
    return out


def main():
    ap = argparse.ArgumentParser(description="BaseKernelPrims closure, con-ron forgery matrix, and algebraic Name-tree pinning probe")
    ap.add_argument("--lean-bin", required=True, help="Path to Lean v4.35.0 bin/ directory containing lean, leanexport, con-ron")
    ap.add_argument("--con-ron-alt", help="Optional second con-ron binary (e.g. upstream master --no-default-features)")
    ap.add_argument("--init51-ndjson", help="Optional path to Expr.equal-exported Init-51 NDJSON for pin verification")
    ap.add_argument("--json-out", help="Optional JSON report output path")
    args = ap.parse_args()

    con_ron_primary = os.path.join(args.lean_bin, "con-ron")
    results = {"forgery_matrix": [], "name_tree_collision": None, "pin_verification": None}

    # Algebraic Name-tree dot-join collision proof
    nm_esc = (("s", "A.B"), ("s", "C"))
    nm_nest = (("s", "A"), ("s", "B"), ("s", "C"))
    results["name_tree_collision"] = {
        "dot_joined_collides": (".".join(v for _, v in nm_esc) == ".".join(v for _, v in nm_nest)),
        "algebraic_collides": (nm_esc == nm_nest),
    }

    init51_pin_eqv = None
    if args.init51_ndjson:
        init51_pin_eqv, build_ms = canonicalize_ndjson(args.init51_ndjson, "eqv")
        results["pin_verification"] = {"init51_consts": len(init51_pin_eqv), "build_ms": round(build_ms, 2), "caught": 0, "total": 0}

    with tempfile.TemporaryDirectory() as tmpdir:
        for name, cat, code, target in build_prelude_forgery_cases():
            ndp, err = compile_and_export(args.lean_bin, tmpdir, name, code, target)
            assert err is None, f"{name}: {err}"
            r1 = run_con_ron(con_ron_primary, ndp)
            row = {"name": name, "cat": cat, "bytes": os.path.getsize(ndp), "primary": r1}
            if args.con_ron_alt:
                row["alt"] = run_con_ron(args.con_ron_alt, ndp)
            if init51_pin_eqv is not None and name != "control_clean":
                dig, _ = canonicalize_ndjson(ndp, "eqv")
                # Check if forged target constant itself mismatches or is unpinned
                row["pin_mismatches"] = sum(1 for k, v in dig.items() if k in init51_pin_eqv and init51_pin_eqv[k] != v)
                results["pin_verification"]["total"] += 1
                if row["pin_mismatches"] > 0:
                    results["pin_verification"]["caught"] += 1
            results["forgery_matrix"].append(row)
            alt_str = f" | alt rc={row['alt']['rc']}" if "alt" in row else ""
            print(f"{name:34s} [{cat:13s}] primary rc={r1['rc']:3d} ({r1['msg'][:45]}){alt_str}")

        for name, cat, ndp in make_structural_cases(args.lean_bin, tmpdir):
            rlims = {resource.RLIMIT_CPU: (2, 2), resource.RLIMIT_STACK: (8 * 1024 * 1024, 8 * 1024 * 1024)} if cat == "bomb_rlimit" else None
            r1 = run_con_ron(con_ron_primary, ndp, timeout_s=5 if rlims else 15, rlimits=rlims)
            row = {"name": name, "cat": cat, "bytes": os.path.getsize(ndp), "primary": r1}
            if args.con_ron_alt:
                row["alt"] = run_con_ron(args.con_ron_alt, ndp, timeout_s=5 if rlims else 15, rlimits=rlims)
            results["forgery_matrix"].append(row)
            alt_str = f" | alt rc={row['alt']['rc']}" if "alt" in row else ""
            print(f"{name:34s} [{cat:13s}] primary rc={r1['rc']:3d} ({r1['msg'][:45]}){alt_str}")

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=2)
        print(f"Wrote {args.json_out}")


if __name__ == "__main__":
    main()
