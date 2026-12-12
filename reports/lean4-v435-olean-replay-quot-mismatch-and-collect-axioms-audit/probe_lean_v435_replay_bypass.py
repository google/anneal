#!/usr/bin/env python3
"""Deterministic probe of Lean v4.35.0 Replay.lean, LeanChecker (.olean vs --from-export),
CollectAxioms, and con-ron/nanoda_bin."""
import json
import os
import shutil
import subprocess
import tempfile

LEAN435_BIN = os.environ.get("LEAN435_BIN") or os.path.dirname(shutil.which("lean") or "")

REPLAY_PROBE_LEAN = r"""
import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

def buildMinimalEqEnv : IO Kernel.Environment := do
  initSearchPath (← findSysroot)
  let envInit ← importModules #[{ module := `Init.Core }] {}
  let eqInfo := envInit.find? `Eq |>.get!
  let eqRefl := envInit.find? `Eq.refl |>.get!
  let eqRec := envInit.find? `Eq.rec |>.get!
  let falseInfo := envInit.find? `False |>.get!
  let trueInfo := envInit.find? `True |>.get!
  let trueIntro := envInit.find? `True.intro |>.get!
  let mut cmap : Std.HashMap Name ConstantInfo := {}
  for c in [eqInfo, eqRefl, eqRec, falseInfo, trueInfo, trueIntro] do
    cmap := cmap.insert c.name c
  let empty ← mkEmptyEnvironment
  empty.toKernelEnv.replay cmap

-- 1. Test Replay.replay on forged QuotInfo (Quot.mk with type False, kind := .ctor)
def testForgedQuotReplay : IO String := do
  let base ← buildMinimalEqEnv
  let forgedQuot : ConstantInfo := .quotInfo {
    name := `Quot.mk
    levelParams := []
    type := .const `False []
    kind := .ctor
  }
  let mut cmap : Std.HashMap Name ConstantInfo := {}
  cmap := cmap.insert `Quot.mk forgedQuot
  try
    let env2 ← base.replay cmap
    match env2.find? `Quot.mk with
    | some ci => return s!"REPLAY_ACCEPTED_FORGED_QUOT (kernel_stored_type_is_False={ci.type == .const `False []})"
    | none => return "REPLAY_NO_QUOT"
  catch e =>
    return s!"REPLAY_REJECTED_FORGED_QUOT: {e}"

-- 2. Test Replay.replay on key != ci.name mismatch
def testKeyNameMismatchReplay : IO String := do
  let base ← buildMinimalEqEnv
  let evilAxiom : ConstantInfo := .axiomInfo {
    name := `SecretFalse
    levelParams := []
    type := .const `False []
    isUnsafe := false
  }
  let mut cmap : Std.HashMap Name ConstantInfo := {}
  cmap := cmap.insert `BenignName evilAxiom
  try
    let env2 ← base.replay cmap
    let hasSecret := (env2.find? `SecretFalse).isSome
    let hasBenign := (env2.find? `BenignName).isSome
    return s!"REPLAY_ACCEPTED_MISMATCH: hasSecret={hasSecret} hasBenign={hasBenign}"
  catch e =>
    return s!"REPLAY_REJECTED_MISMATCH: {e}"

-- 3. Negative control: Replay.replay rejects BadThm : False := True.intro
def testValidRejectsFakeProof : IO String := do
  let base ← buildMinimalEqEnv
  let badThm : ConstantInfo := .thmInfo {
    name := `BadThm
    levelParams := []
    type := .const `False []
    value := .const `True.intro []
  }
  let mut cmap : Std.HashMap Name ConstantInfo := {}
  cmap := cmap.insert `BadThm badThm
  try
    let _ ← base.replay cmap
    return "UNEXPECTED_ACCEPT"
  catch e =>
    return s!"NC_REJECTED_BAD_THM: {e}"

-- 4. Write a forged .olean with mismatched constNames (`BenignName -> SecretFalse) & forged Quot.mk
-- Note: we write `ModForgedQuot.olean` with prelude/Eq/False + forged Quot.mk,
-- and `ModForgedName.olean` with prelude/False + key `BenignName -> ci.name = `SecretFalse
def writeForgedOleans (outDir : System.FilePath) : IO Unit := do
  let base ← buildMinimalEqEnv
  -- Add Eq/False/True into ModuleData plus forged `Quot.mk : False
  let eqInfo := base.find? `Eq |>.get!
  let eqRefl := base.find? `Eq.refl |>.get!
  let eqRec := base.find? `Eq.rec |>.get!
  let falseInfo := base.find? `False |>.get!
  let forgedQuot : ConstantInfo := .quotInfo {
    name := `Quot.mk
    levelParams := []
    type := .const `False []
    kind := .ctor
  }
  -- Also a theorem that relies on `Quot.mk` having type `False`? Note kernel replay installs real Quot.mk,
  -- so inside kernel `Quot.mk` has its real type; what we check is whether `leanchecker` rejects forged `.quotInfo`!
  let modDataQuot : ModuleData := {
    isModule := false
    imports := #[]
    constNames := #[`Eq, `Eq.refl, `Eq.rec, `False, `Quot.mk]
    constants := #[eqInfo, eqRefl, eqRec, falseInfo, forgedQuot]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData (outDir / "ModForgedQuot.olean") `ModForgedQuot modDataQuot

  let evilAx : ConstantInfo := .axiomInfo {
    name := `SecretFalse
    levelParams := []
    type := .const `False []
    isUnsafe := false
  }
  let modDataName : ModuleData := {
    isModule := false
    imports := #[]
    constNames := #[`False, `BenignName]
    constants := #[falseInfo, evilAx]
    extraConstNames := #[]
    entries := #[]
  }
  saveModuleData (outDir / "ModForgedName.olean") `ModForgedName modDataName

-- 5. Check v4.35.0 CollectAxioms on opaque & partial
axiom sneakyAx : False
opaque hiddenOpaque : Unit :=
  let _ := sneakyAx
  ()
def usesHiddenOpaque : Unit := hiddenOpaque

#eval do
  IO.println (← testForgedQuotReplay)
  IO.println (← testKeyNameMismatchReplay)
  IO.println (← testValidRejectsFakeProof)
  writeForgedOleans "."

#print axioms usesHiddenOpaque
"""

MOD_EXPORT_TEST_LEAN = r"""
prelude
import Init.Core
axiom customAx : False
theorem ax_witness : False := customAx
"""


def run(cmd, cwd=None, env=None):
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=cwd, env=env, stdin=subprocess.DEVNULL)
    return p.returncode, p.stdout.strip(), p.stderr.strip()


def main():
    lean = os.path.join(LEAN435_BIN, "lean")
    leanexport = os.path.join(LEAN435_BIN, "leanexport")
    leanchecker = os.path.join(LEAN435_BIN, "leanchecker")
    leanchecker_p = os.path.join(LEAN435_BIN, "leanchecker-paranoid")
    con_ron = os.path.join(LEAN435_BIN, "con-ron")
    nanoda = os.path.join(LEAN435_BIN, "nanoda_bin")

    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, PATH=f"{LEAN435_BIN}:{os.environ.get('PATH', '')}")
        _, lean_ver, _ = run([lean, "--version"], env=env)
        out = {"lean_version": lean_ver}

        p1 = os.path.join(tmp, "probe1.lean")
        open(p1, "w").write(REPLAY_PROBE_LEAN)
        rc1, s1, e1 = run([lean, p1], cwd=tmp, env=env)
        out["replay_and_collect_axioms_probe"] = {"rc": rc1, "stdout": s1, "stderr": e1}

        # Test forged .oleans in leanchecker & leanchecker-paranoid!
        for mod in ["ModForgedQuot", "ModForgedName"]:
            for chk_name, chk in [("leanchecker", leanchecker), ("leanchecker_paranoid", leanchecker_p)]:
                rc, so, se = run([chk, "--fresh", mod], cwd=tmp, env=env)
                out[f"{chk_name}_fresh_{mod}"] = {"rc": rc, "stdout": so, "stderr": se}
                rc2, so2, se2 = run([chk, mod], cwd=tmp, env=env)
                out[f"{chk_name}_inc_{mod}"] = {"rc": rc2, "stdout": so2, "stderr": se2}

        # Clean valid baseline export test
        mod_lean = os.path.join(tmp, "ModTest.lean")
        mod_olean = os.path.join(tmp, "ModTest.olean")
        open(mod_lean, "w").write(MOD_EXPORT_TEST_LEAN)
        rc_c, sc, ec = run([lean, mod_lean, "-o", mod_olean], cwd=tmp, env=env)
        ndjson = os.path.join(tmp, "ModTest.ndjson")
        rc_e, so_e, se_e = run([leanexport, "ModTest", "--", "ax_witness"], cwd=tmp, env=env)
        if rc_e == 0:
            open(ndjson, "w").write(so_e + "\n")
        out["mod_export"] = {"compile_rc": rc_c, "export_rc": rc_e, "lines": len(so_e.splitlines()), "stderr": se_e}
        if rc_e == 0:
            nanoda_cfg = os.path.join(tmp, "nanoda_cfg.json")
            open(nanoda_cfg, "w").write(json.dumps({
                "export_file_path": ndjson,
                "use_stdin": False,
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "num_threads": 1,
                "print_success_message": True
            }))
            for label, cmd in [
                ("leanchecker_from_export_ax", [leanchecker, "--from-export", ndjson]),
                ("leanchecker_paranoid_from_export_ax", [leanchecker_p, "--from-export", ndjson]),
                ("con_ron_verified_ax", [con_ron, "--verified", ndjson]),
                ("nanoda_bin_ax", [nanoda, nanoda_cfg]),
            ]:
                rc, so, se = run(cmd, cwd=tmp, env=env)
                out[label] = {"rc": rc, "stdout": so, "stderr": se}

    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
