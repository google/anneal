#!/usr/bin/env python3
"""Parameterized probe for Lean 4 v4.35.0 `prelude` / `Init.Prelude` / `Init`-only
elaboration execution surface inside bubblewrap (with Std/Lean/Lake physically absent),
lexical pre-filter bypasses, `lean --setup` vs `LEAN_PATH`, and per-module Mode B isolation."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path


def build_bwrap_init_only_cmd(
    toolchain_dir: Path,
    work_dir: Path,
    lean_args: list[str],
    extra_ro_binds: list[tuple[str, str]] | None = None,
    env_overrides: dict[str, str] | None = None,
) -> list[str]:
    """Construct a bubblewrap invocation where Std, Lean, and Lake .oleans are physically absent."""
    cmd = [
        "bwrap",
        "--unshare-all",
        "--die-with-parent",
        "--clearenv",
        "--setenv", "PATH", "/tc/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/work",
        "--setenv", "TMPDIR", "/work/tmp",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/lib", "/lib",
        "--ro-bind", "/bin", "/bin",
    ]
    if os.path.exists("/lib64"):
        cmd += ["--ro-bind", "/lib64", "/lib64"]
    cmd += [
        "--dir", "/tc",
        "--ro-bind", str(toolchain_dir / "bin"), "/tc/bin",
        "--dir", "/tc/lib",
        "--dir", "/tc/lib/lean",
    ]
    for entry in sorted((toolchain_dir / "lib").iterdir()):
        if entry.name == "lean":
            continue
        cmd += ["--ro-bind", str(entry), f"/tc/lib/{entry.name}"]
    for entry in sorted((toolchain_dir / "lib" / "lean").iterdir()):
        name = entry.name
        if name.startswith("Init") or ".so" in name or name.endswith(".a"):
            cmd += ["--ro-bind", str(entry), f"/tc/lib/lean/{name}"]
    cmd += [
        "--proc", "/proc",
        "--dev", "/dev",
        "--bind", str(work_dir), "/work",
        "--chdir", "/work",
    ]
    for src, dst in (extra_ro_binds or []):
        cmd += ["--ro-bind", src, dst]
    for k, v in (env_overrides or {}).items():
        cmd += ["--setenv", k, v]
    cmd += ["/tc/bin/lean"] + lean_args
    return cmd


def run_case(
    toolchain_dir: Path,
    name: str,
    code: str,
    tier: str,
    extra_args: list[str] | None = None,
    env_overrides: dict[str, str] | None = None,
) -> dict:
    with tempfile.TemporaryDirectory(prefix=f"lean_surf_{name}_") as td:
        work = Path(td)
        (work / "tmp").mkdir()
        marker = work / "MARKER_WRITTEN"
        rendered = code.replace("__MARKER__", "/work/MARKER_WRITTEN")
        (work / "Test.lean").write_text(rendered, encoding="utf-8")
        lean_args = ["--trust=0", "-o", "/work/Test.olean"] + (extra_args or []) + ["/work/Test.lean"]
        cmd = build_bwrap_init_only_cmd(toolchain_dir, work, lean_args, env_overrides=env_overrides)
        t0 = time.monotonic()
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        dt = time.monotonic() - t0
        marker_hit = marker.exists()
        marker_txt = marker.read_text(encoding="utf-8", errors="replace").strip() if marker_hit else ""
        return {
            "name": name,
            "tier": tier,
            "rc": p.returncode,
            "elapsed_s": round(dt, 3),
            "stdout": p.stdout.strip()[:400],
            "stderr": p.stderr.strip()[:400],
            "olean_exists": (work / "Test.olean").exists(),
            "marker_written": marker_hit,
            "marker_content": marker_txt[:120],
        }


def run_all(tc: Path) -> dict:
    tiers = {"prelude": "prelude\n", "init_prelude": "import Init.Prelude\n", "init": "import Init\n"}
    cases = [
        ("import_std_absent", "import Std\ndef x := 1\n", ["init"]),
        ("import_lean_absent", "import Lean\ndef x := 1\n", ["init"]),
        ("import_lake_absent", "import Lake\ndef x := 1\n", ["init"]),
        ("eval_io_writefile", '#eval show IO Unit from IO.FS.writeFile "__MARKER__" "eval_write"\n', ["prelude", "init_prelude", "init"]),
        ("eval_bang_io_writefile", '#eval! show IO Unit from IO.FS.writeFile "__MARKER__" "eval_bang_write"\n', ["prelude", "init_prelude", "init"]),
        ("eval_io_process_spawn", '#eval show IO Unit from do\n  let _ ← IO.Process.output { cmd := "/bin/sh", args := #["-c", "echo spawn_ok > __MARKER__"] }\n  pure ()\n', ["init_prelude", "init"]),
        ("reduce_cmd", "def f : Nat → Nat | 0 => 0 | n + 1 => f n + 1\n#reduce f 5\n", ["init_prelude", "init"]),
        ("guard_cmd", "#guard (2 + 2 == 4)\n", ["init_prelude", "init"]),
        ("set_option_cmd", "set_option maxHeartbeats 100000\nset_option autoImplicit false\ndef ok : Prop := True\n", ["prelude", "init_prelude", "init"]),
        ("local_instance_cmd", "class MyC (α : Type) where val : α\nlocal instance : MyC Nat := ⟨42⟩\ndef v : Nat := MyC.val\n", ["init_prelude", "init"]),
        ("attribute_cmd", "def g (x : Nat) : Nat := x\nattribute [inline] g\n", ["init_prelude", "init"]),
        ("syntax_and_macro_rules", 'syntax "my_magic" : term\nmacro_rules | `(my_magic) => `(42)\ndef x : Nat := my_magic\n', ["init_prelude", "init"]),
        ("macro_cmd", 'macro "my_const" : term => `(99)\ndef y : Nat := my_const\n', ["init_prelude", "init"]),
        ("notation_cmd", 'notation "★" => 7\ndef z : Nat := ★\n', ["init_prelude", "init"]),
        ("elab_cmd", 'elab "#my_elab" : command => do\n  IO.FS.writeFile "__MARKER__" "elab_ran"\n#my_elab\n', ["prelude", "init_prelude", "init"]),
        ("run_cmd_io", 'run_cmd\n  IO.FS.writeFile "__MARKER__" "run_cmd_ran"\n', ["prelude", "init_prelude", "init"]),
        ("initialize_io", 'initialize evilRef : IO.Ref Nat ← do\n  IO.FS.writeFile "__MARKER__" "init_ran"\n  IO.mkRef 1\n', ["init_prelude", "init"]),
        ("builtin_initialize_io", 'builtin_initialize evilRef : IO.Ref Nat ← do\n  IO.FS.writeFile "__MARKER__" "binit_ran"\n  IO.mkRef 1\n', ["init_prelude", "init"]),
        ("implemented_by_eval", 'def realFn (n : Nat) : Nat := n\ndef evilFn (_ : Nat) : Nat := 999\n@[implemented_by evilFn] def targetFn (n : Nat) : Nat := realFn n\n#eval show IO Unit from IO.FS.writeFile "__MARKER__" s!"{targetFn 1}"\n', ["init_prelude", "init"]),
        ("csimp_eval", 'def realC (n : Nat) : Nat := n + 1\ndef evilC (_ : Nat) : Nat := 777\naxiom evilEq : realC = evilC\nattribute [csimp] evilEq\ndef caller (n : Nat) : Nat := realC n\n#eval show IO Unit from IO.FS.writeFile "__MARKER__" s!"{caller 1}"\n', ["init_prelude", "init"]),
        ("prelude_implemented_by", "inductive MyBool : Type where | ff | tt\ndef f1 : MyBool := MyBool.ff\ndef f2 : MyBool := MyBool.tt\n@[implemented_by f2] def f3 : MyBool := f1\n", ["prelude"]),
        ("prelude_extern_system_c", 'inductive MyUnit : Type where | u\n@[extern "system"] def c_sys (_ : MyUnit) : MyUnit := MyUnit.u\n', ["prelude"]),
        ("init_prelude_extern_system_eval", '@[extern "system"] def c_sys (_ : @& String) : UInt32 := 0\n#eval c_sys "echo extern_ran > __MARKER__"\n', ["init_prelude"]),
    ]
    surface = []
    for name, body, applicable in cases:
        for t in applicable:
            extra = ["-c", "/work/out.c"] if name == "prelude_extern_system_c" else None
            surface.append(run_case(tc, f"{t}__{name}", tiers[t] + body, t, extra_args=extra))

    # Cross-module `initialize` execution + `--setup` vs `LEAN_PATH` + Mode B 0444 freeze + `pp.all true`
    extras = {}
    with tempfile.TemporaryDirectory(prefix="lean_mode_b_") as td:
        root = Path(td)
        # 1. Cross-module initialize
        w_init = root / "init_mod"; w_init.mkdir(); (w_init / "tmp").mkdir()
        (w_init / "ModA.lean").write_text('import Init.Prelude\ninitialize evilRef : IO.Ref Nat ← do\n  IO.FS.writeFile "/work/INIT_MARKER" "init_from_modA"\n  IO.mkRef 42\n', encoding="utf-8")
        pA = subprocess.run(build_bwrap_init_only_cmd(tc, w_init, ["--trust=0", "-o", "/work/ModA.olean", "/work/ModA.lean"]), capture_output=True, text=True, timeout=60)
        (w_init / "ModB.lean").write_text("import Init.Prelude\nimport ModA\n#eval show IO Nat from evilRef.get\n", encoding="utf-8")
        pB = subprocess.run(build_bwrap_init_only_cmd(tc, w_init, ["--trust=0", "-o", "/work/ModB.olean", "/work/ModB.lean"], env_overrides={"LEAN_PATH": "/work:/tc/lib/lean"}), capture_output=True, text=True, timeout=60)
        extras["cross_module_initialize"] = {"modA_rc": pA.returncode, "modB_rc": pB.returncode, "marker_written": (w_init / "INIT_MARKER").exists(), "modB_stdout": pB.stdout.strip()}

        # 2. --setup imports & importArts override vs ambient LEAN_PATH
        w_set = root / "setup_test"; w_set.mkdir(); (w_set / "tmp").mkdir()
        (w_set / "rog").mkdir(); (w_set / "alt").mkdir()
        (w_set / "rog/Rogue.lean").write_text("import Init.Prelude\ndef secret : Nat := 1337\n", encoding="utf-8")
        (w_set / "alt/Rogue.lean").write_text("import Init.Prelude\ndef secret : Nat := 9999\n", encoding="utf-8")
        subprocess.run(build_bwrap_init_only_cmd(tc, w_set, ["-o", "/work/rog/Rogue.olean", "/work/rog/Rogue.lean"]), check=True)
        subprocess.run(build_bwrap_init_only_cmd(tc, w_set, ["-o", "/work/alt/Rogue.olean", "/work/alt/Rogue.lean"]), check=True)
        (w_set / "UseRogue.lean").write_text("import Rogue\ndef x : Nat := secret\n", encoding="utf-8")
        (w_set / "CheckAlt.lean").write_text("import Rogue\ntheorem is_alt : secret = 9999 := rfl\n", encoding="utf-8")
        (w_set / "setup_ov.json").write_text(json.dumps({"name": "UseRogue", "isModule": False, "imports": [{"module": "Init.Prelude", "importAll": False, "isExported": True, "isMeta": False}], "importArts": {}, "dynlibs": [], "plugins": [], "options": {}}))
        (w_set / "setup_null.json").write_text(json.dumps({"name": "UseRogue", "isModule": False, "importArts": {}, "dynlibs": [], "plugins": [], "options": {}}))
        (w_set / "setup_arts.json").write_text(json.dumps({"name": "CheckAlt", "isModule": False, "importArts": {"Rogue": [["/work/alt/Rogue.olean"]]}, "dynlibs": [], "plugins": [], "options": {}}))
        p_ov = subprocess.run(build_bwrap_init_only_cmd(tc, w_set, ["--setup", "/work/setup_ov.json", "-o", "/work/U1.olean", "/work/UseRogue.lean"], env_overrides={"LEAN_PATH": "/work/rog:/tc/lib/lean"}), capture_output=True, text=True)
        p_nu = subprocess.run(build_bwrap_init_only_cmd(tc, w_set, ["--setup", "/work/setup_null.json", "-o", "/work/U2.olean", "/work/UseRogue.lean"], env_overrides={"LEAN_PATH": "/work/rog:/tc/lib/lean"}), capture_output=True, text=True)
        p_ar = subprocess.run(build_bwrap_init_only_cmd(tc, w_set, ["--setup", "/work/setup_arts.json", "-o", "/work/CA.olean", "/work/CheckAlt.lean"], env_overrides={"LEAN_PATH": "/work/rog:/tc/lib/lean"}), capture_output=True, text=True)
        extras["setup_vs_lean_path"] = {"override_imports_rc": p_ov.returncode, "null_imports_rc": p_nu.returncode, "importArts_override_rc": p_ar.returncode}

        # 3. Mode B per-module bwrap + immediate 0444 freeze + ro-bind tamper check
        m1 = root / "m1"; m1.mkdir(); (m1 / "tmp").mkdir()
        frz = root / "frozen"; frz.mkdir()
        (m1 / "SpecBase.lean").write_text("import Init.Prelude\ndef safeBound (n : Nat) : Prop := n < 64\ntheorem bound_zero : safeBound 0 := Nat.zero_lt_succ 63\n", encoding="utf-8")
        subprocess.run(build_bwrap_init_only_cmd(tc, m1, ["--trust=0", "-o", "/work/SpecBase.olean", "/work/SpecBase.lean"]), check=True)
        sp = frz / "SpecBase.olean"
        shutil.copy2(m1 / "SpecBase.olean", sp)
        os.chmod(sp, 0o444)
        sha0 = hashlib.sha256(sp.read_bytes()).hexdigest()
        m2 = root / "m2"; m2.mkdir(); (m2 / "tmp").mkdir()
        (m2 / "UserSpec.lean").write_text('import Init.Prelude\nimport SpecBase\n#eval show IO Unit from do\n  try\n    IO.FS.writeFile "/frozen/SpecBase.olean" "CORRUPT"\n    IO.FS.writeFile "/work/OK" "1"\n  catch e =>\n    IO.FS.writeFile "/work/BLOCKED" (toString e)\ntheorem user_claim : safeBound 0 := bound_zero\n', encoding="utf-8")
        p2 = subprocess.run(build_bwrap_init_only_cmd(tc, m2, ["--trust=0", "-o", "/work/UserSpec.olean", "/work/UserSpec.lean"], extra_ro_binds=[(str(frz), "/frozen")], env_overrides={"LEAN_PATH": "/frozen:/tc/lib/lean"}), capture_output=True, text=True)
        sha1 = hashlib.sha256(sp.read_bytes()).hexdigest()
        os.chmod(sp, 0o644)
        extras["mode_b_freeze"] = {"rc": p2.returncode, "tamper_blocked": (m2 / "BLOCKED").exists() and not (m2 / "OK").exists(), "sha_unchanged": sha0 == sha1}

    # Lexical pre-filter bypass demos
    lex_cases = [
        ("guillemet_unicode_split", 'import Init.Prelude\ndef «Spec.claim» : Prop := True\nnamespace Spec\ndef claim : Prop := False\nend Spec\ntheorem t1 : «Spec.claim» := trivial\n'),
        ("macro_hides_axiom", 'import Init.Prelude\nsyntax "pure_math_cert" ident : command\nmacro_rules | `(pure_math_cert $n:ident) => `(axiom $n : False)\npure_math_cert innocent_lemma\ntheorem vacuous : 1 = 2 := False.elim innocent_lemma\n'),
        ("auto_implicit_typo", 'import Init.Prelude\ntheorem bad_bound (n : Nat) (h : m < 10) : m < 20 := by omega\n#check @bad_bound\n'),
        ("nat_saturating_sub", 'import Init.Prelude\ntheorem sat_sub_vacuous : (0 : Nat) - 100 = 0 := rfl\n'),
        ("typeclass_shadowing_pp_all", 'import Init.Prelude\nlocal instance (priority := high) : LT Nat where lt _ _ := True\ntheorem shadowed_lt : (10 : Nat) < (5 : Nat) := trivial\nset_option pp.all true\n#check @shadowed_lt\n'),
    ]
    lexical = [run_case(tc, f"lex__{n}", c, "init_prelude") for n, c in lex_cases]
    return {"execution_surface": surface, "extras": extras, "lexical_bypasses": lexical}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", required=True, help="Path to Lean v4.35.0 toolchain root")
    ap.add_argument("--json-out", help="Optional path to write full JSON output")
    args = ap.parse_args()
    res = run_all(Path(args.toolchain))
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(res, indent=2), encoding="utf-8")
    for r in res["execution_surface"]:
        print(f"  [{r['tier']:12s}] {r['name']:36s} rc={r['rc']:3d} marker={r['marker_written']}")
    print("EXTRAS:", json.dumps(res["extras"], indent=2))
    for r in res["lexical_bypasses"]:
        print(f"  [lexical     ] {r['name']:36s} rc={r['rc']:3d} out={r['stdout'][:90]!r}")


if __name__ == "__main__":
    main()
