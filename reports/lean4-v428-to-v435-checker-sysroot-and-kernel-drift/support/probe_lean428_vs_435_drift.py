#!/usr/bin/env python3
"""Compare Lean 4 v4.28.0-rc1 vs v4.35.0 external checker availability,
Init sysroot file extensions and axioms, libleanshared GMP symbols, module
system support, leanchecker --fresh behavior, and Kernel.Environment.addDeclCore
GMP Nat primitive shadowing.
"""
import argparse
import json
import os
import subprocess
import tempfile


def run(cmd, env=None, timeout=120):
    e = os.environ.copy()
    if env:
        e.update(env)
    try:
        p = subprocess.run(
            cmd,
            env=e,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
    except subprocess.TimeoutExpired:
        return {"rc": -124, "timeout_sec": timeout}


def count_init_size(lib_dir):
    init_dir = os.path.join(lib_dir, "Init")
    ext_stats = {}
    total_files = 0
    total_bytes = 0
    if os.path.isdir(init_dir):
        for root, _, files in os.walk(init_dir):
            for fn in files:
                fp = os.path.join(root, fn)
                sz = os.path.getsize(fp)
                total_files += 1
                total_bytes += sz
                parts = fn.split(".", 1)
                ext = "." + parts[1] if len(parts) > 1 else ""
                if ext not in ext_stats:
                    ext_stats[ext] = {"files": 0, "bytes": 0}
                ext_stats[ext]["files"] += 1
                ext_stats[ext]["bytes"] += sz
    return {
        "init_dir_files": total_files,
        "init_dir_bytes": total_bytes,
        "by_ext": ext_stats,
    }


def check_libleanshared(tc_root):
    so_path = os.path.join(tc_root, "lib", "lean", "libleanshared.so")
    size = os.path.getsize(so_path)
    ldd_res = run(["ldd", so_path])
    nm_res = run(["nm", "-D", "--defined-only", so_path], timeout=30)
    gmp_syms = [l for l in nm_res["stdout"].splitlines() if "__gmp" in l]
    return {
        "size_bytes": size,
        "has_dynamic_libgmp": any("libgmp" in l for l in ldd_res["stdout"].splitlines()),
        "static_gmp_defined_symbol_count": len(gmp_syms),
    }


def probe_toolchain(tc_root, extra_add_decl_arg, td, tag):
    bin_dir = os.path.join(tc_root, "bin")
    lean = os.path.join(bin_dir, "lean")
    lake = os.path.join(bin_dir, "lake")
    lc = os.path.join(bin_dir, "leanchecker")
    wdir = os.path.join(td, tag)
    os.makedirs(wdir, exist_ok=True)
    env = {"LEAN_SYSROOT": tc_root, "LEAN_PATH": wdir, "PATH": bin_dir + ":" + os.environ.get("PATH", "")}

    # 1. Binary inventory and Lake/leanchecker help behavior
    bins = sorted(os.listdir(bin_dir))
    lc_help = run([lc, "--help"], env=env, timeout=10)
    lake_comp = run([lake, "comparator", "--help"], env=env, timeout=10)

    # 2. Module system + non-module rejection
    mod_file = os.path.join(wdir, "ModClean.lean")
    with open(mod_file, "w") as f:
        f.write("module\nprelude\npublic inductive MyBool : Type where | t | f\n")
    m_res = run([lean, "-DElab.async=false", "-R", wdir, "-o", os.path.join(wdir, "ModClean.olean"), mod_file], env=env)
    m_files = sorted(fn for fn in os.listdir(wdir) if fn.startswith("ModClean."))

    nonmod = os.path.join(wdir, "NonMod.lean")
    with open(nonmod, "w") as f:
        f.write("prelude\ninductive NM | mk\n")
    run([lean, "-R", wdir, "-o", os.path.join(wdir, "NonMod.olean"), nonmod], env=env)
    mod_imp = os.path.join(wdir, "ModImpNM.lean")
    with open(mod_imp, "w") as f:
        f.write("module\nprelude\nimport NonMod\n")
    r_imp = run([lean, "-R", wdir, "-o", os.path.join(wdir, "ModImpNM.olean"), mod_imp], env=env)

    # 3. Init axioms
    ax_file = os.path.join(wdir, "InitAxioms.lean")
    with open(ax_file, "w") as f:
        f.write('''import Init
import Lean
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut axs : Array Name := #[]
  for (n, c) in env.constants.toList do
    if let .axiomInfo _ := c then
      axs := axs.push n
  IO.println s!"axiom_count={axs.size} axioms={axs.toList}"
''')
    ax_res = run([lean, ax_file], env=env, timeout=60)

    # 4. leanchecker --fresh on prelude axiom
    sorry_mod = os.path.join(wdir, "PreludeSorry.lean")
    with open(sorry_mod, "w") as f:
        f.write("prelude\ninductive MyFalse : Prop\naxiom mySorry : MyFalse\ntheorem s : MyFalse := mySorry\n")
    r_s = run([lean, "-R", wdir, "-o", os.path.join(wdir, "PreludeSorry.olean"), sorry_mod], env=env)
    r_lc_s = run([lc, "--fresh", "PreludeSorry"], env=env)

    # 5. GMP Nat.add shadowing via Kernel.Environment.addDeclCore
    gmp_file = os.path.join(wdir, "GmpShadow.lean")
    with open(gmp_file, "w") as f:
        f.write(f'''import Lean
open Lean
#eval show IO Unit from do
  let env0 ← unsafe mkEmptyEnvironment
  let k0 := env0.toKernelEnv
  let addE (e : Kernel.Environment) (d : Declaration) : Except Kernel.Exception Kernel.Environment :=
    e.addDeclCore 0 {extra_add_decl_arg}d none
  let natT := Expr.const `Nat []
  let u := Level.param `u
  let eqType := Expr.forallE `α (.sort u) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit
  let reflType := Expr.forallE `α (.sort u) (.forallE `a (.bvar 0) (mkApp3 (.const `Eq [u]) (.bvar 1) (.bvar 0) (.bvar 0)) .implicit) .implicit
  let addT := Expr.forallE `a natT (.forallE `b natT natT .default) .default
  let addV := Expr.lam `a natT (.lam `b natT (.const `Nat.zero []) .default) .default
  let two := Expr.lit (.natVal 2)
  let four := Expr.lit (.natVal 4)
  let zero := Expr.lit (.natVal 0)
  let lhs := mkApp2 (.const `Nat.add []) two two
  let eqC := Expr.const `Eq [.succ .zero]
  let thm0 := Declaration.thmDecl {{
    name := `bad_zero, levelParams := [],
    type := mkApp3 eqC natT lhs zero,
    value := mkApp2 (.const `Eq.refl [.succ .zero]) natT zero
  }}
  let thm4 := Declaration.thmDecl {{
    name := `bad_four, levelParams := [],
    type := mkApp3 eqC natT lhs four,
    value := mkApp2 (.const `Eq.refl [.succ .zero]) natT four
  }}
  let res : Except Kernel.Exception (Bool × Bool) := do
    let k1 ← addE k0 (.inductDecl [] 0 [{{ name := `Nat, type := .sort (.succ .zero), ctors := [{{ name := `Nat.zero, type := natT }}, {{ name := `Nat.succ, type := .forallE `n natT natT .default }}] }}] false)
    let k2 ← addE k1 (.inductDecl [] 0 [{{ name := `False, type := .sort .zero, ctors := [] }}] false)
    let k3 ← addE k2 (.inductDecl [`u] 2 [{{ name := `Eq, type := eqType, ctors := [{{ name := `Eq.refl, type := reflType }}] }}] false)
    let kA ← addE k3 (.defnDecl {{ name := `Nat.add, levelParams := [], type := addT, value := addV, hints := .opaque, safety := .safe }})
    return ((addE kA thm0).toOption.isSome, (addE kA thm4).toOption.isSome)
  match res with
  | .ok (ok0, ok4) => IO.println s!"shadow_add_eq_zero={{ok0}} shadow_add_eq_four={{ok4}}"
  | .error _ => IO.println "kernel_error"
''')
    gmp_res = run([lean, gmp_file], env=env, timeout=60)

    return {
        "bins": bins,
        "leanchecker_help_rc": lc_help["rc"],
        "lake_has_comparator": "comparator" in lake_comp["stdout"],
        "module_outputs": m_files,
        "module_rejects_non_module_rc": r_imp["rc"],
        "init_stats": count_init_size(os.path.join(tc_root, "lib", "lean")),
        "libleanshared": check_libleanshared(tc_root),
        "init_axioms": ax_res["stdout"],
        "leanchecker_fresh_prelude_axiom_rc": r_lc_s["rc"],
        "gmp_nat_add_shadow": gmp_res["stdout"],
    }


def main():
    home = os.path.expanduser("~")
    parser = argparse.ArgumentParser()
    parser.add_argument("--tc428", default=os.path.join(home, ".elan/toolchains/leanprover--lean4---v4.28.0-rc1"))
    parser.add_argument("--tc435", default=os.path.join(home, ".elan/toolchains/leanprover--lean4---v4.35.0"))
    args = parser.parse_args()

    with tempfile.TemporaryDirectory() as td:
        r428 = probe_toolchain(args.tc428, "", td, "v428")
        r435 = probe_toolchain(args.tc435, "0 ", td, "v435")

        w428 = os.path.join(td, "v428")
        cross_export = run(
            [os.path.join(args.tc435, "bin", "leanexport"), "NonMod"],
            env={"LEAN_SYSROOT": args.tc435, "LEAN_PATH": w428, "PATH": os.path.join(args.tc435, "bin") + ":" + os.environ["PATH"]},
        )
        out = {
            "v4.28.0-rc1": r428,
            "v4.35.0": r435,
            "cross_version_435_exporting_428_olean": {
                "rc": cross_export["rc"],
                "stderr": cross_export["stderr"],
            },
        }
        print(json.dumps(out, indent=2))
        assert "leanexport" not in r428["bins"]
        assert "leanexport" in r435["bins"]
        assert r428["lake_has_comparator"] is False
        assert r435["lake_has_comparator"] is True
        assert r428["leanchecker_fresh_prelude_axiom_rc"] == 0
        assert r435["leanchecker_fresh_prelude_axiom_rc"] == 0
        assert "shadow_add_eq_zero=false shadow_add_eq_four=true" in r428["gmp_nat_add_shadow"]
        assert "shadow_add_eq_zero=false shadow_add_eq_four=true" in r435["gmp_nat_add_shadow"]
        assert cross_export["rc"] == 1


if __name__ == "__main__":
    main()
