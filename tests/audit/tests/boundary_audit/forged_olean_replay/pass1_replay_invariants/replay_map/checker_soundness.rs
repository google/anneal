// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 5d: pre-replay checker soundness guards (`Bool.true` provenance and
//! shadow names, `nanoda_lib#97` nested-inductive/`Expr.proj` integrity,
//! `nanoda_lib#95` `Level.imax`/ctor return levels, and `lean4#16887`
//! `partial_fixpoint`/native-eval guards).

use std::{fs, path::Path};

use anneal_audit::{Checker, Failure, ImportEdge};

use crate::common::run_lean_script;

/// Verifies pre-replay checker soundness guards end-to-end on forged `.olean`
/// modules and directly against `TrustedBoundary`'s `replayKernelEnv` and
/// `checkBaseBoolTrueInvariant`.
pub(super) fn rejects_checker_soundness_vectors(
    mut checker: Checker,
    stage: &Path,
    forged_lib: &Path,
    core_edge: Vec<ImportEdge>,
    inspect_pass1_mod: &impl Fn(&mut Checker, &str, &Path, bool, Vec<ImportEdge>) -> Failure,
) -> Checker {
    let bool_nested_olean = forged_lib.join("Anneal/BoolShadowNested.olean");
    let nested_aux_olean = forged_lib.join("Anneal/NestedAux.olean");
    let unprefixed_ctor_olean = forged_lib.join("Anneal/UnprefixedCtor.olean");
    let bad_imax_olean = forged_lib.join("Anneal/BadImax.olean");
    let dup_lp_olean = forged_lib.join("Anneal/DupLevelParam.olean");
    let bad_proj_olean = forged_lib.join("Anneal/BadProjTarget.olean");
    let bad_proj_ctor_olean = forged_lib.join("Anneal/BadProjCtor.olean");
    let non_canon_ctor_olean = forged_lib.join("Anneal/NonCanonCtorRet.olean");
    let escaped_bool_olean = forged_lib.join("Anneal/EscapedBoolTrue.olean");

    run_lean_script(
        &mut checker,
        "forge-checker-soundness-vectors",
        &stage.join("forge_checker_soundness_vectors.lean"),
        &format!(
            "import Lean\n\
             open Lean\n\
             def mkDef (n : Name) (lps : List Name) (ty val : Expr) : ConstantInfo :=\n  \
               .defnInfo {{\n    \
                 name := n, levelParams := lps, type := ty, value := val,\n    \
                 hints := .abbrev, safety := .safe, all := [n]\n  \
               }}\n\
             def mkStruct (sn cn : Name) : Array ConstantInfo :=\n  \
               #[.inductInfo {{\n      \
                   name := sn, levelParams := [], type := .sort (.succ .zero),\n      \
                   numParams := 0, numIndices := 0, all := [sn], ctors := [cn],\n      \
                   numNested := 0, isRec := false, isUnsafe := false,\n      \
                   isReflexive := false\n    \
                 }},\n    \
                 .ctorInfo {{\n      \
                   name := cn, levelParams := [],\n      \
                   type := .forallE `x (.const `Nat []) (.const sn []) .default,\n      \
                   induct := sn, cidx := 0, numParams := 0, numFields := 1,\n      \
                   isUnsafe := false\n    \
                 }}]\n\
             def main : IO Unit := do\n  \
               let imp := #[{{ module := `Init.Core : Import }}]\n  \
               let trueTy := Expr.const `True []\n  \
               let trueVal := Expr.const `True.intro []\n  \
               let nBoolNested := `Anneal.BoolShadowNested.Bool.true\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BoolShadowNested {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nBoolNested],\n    \
                 constants := #[mkDef nBoolNested [] trueTy trueVal],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nEscBool := Name.str .anonymous \"Bool.true\"\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.EscapedBoolTrue {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nEscBool],\n    \
                 constants := #[mkDef nEscBool [] trueTy trueVal],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nNestedAux := `Anneal.NestedAux._nested\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.NestedAux {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nNestedAux],\n    \
                 constants := #[mkDef nNestedAux [] trueTy trueVal],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nInd := `Anneal.UnprefixedCtor.I\n  \
               let nBadCtor := `Anneal.UnprefixedCtor.Other\n  \
               let indUnpref : ConstantInfo := .inductInfo {{\n    \
                 name := nInd, levelParams := [], type := .sort (.succ .zero),\n    \
                 numParams := 0, numIndices := 0, all := [nInd], ctors := [nBadCtor],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let ctorUnpref : ConstantInfo := .ctorInfo {{\n    \
                 name := nBadCtor, levelParams := [], type := .const nInd [],\n    \
                 induct := nInd, cidx := 0, numParams := 0, numFields := 0,\n    \
                 isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.UnprefixedCtor {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nInd, nBadCtor],\n    \
                 constants := #[indUnpref, ctorUnpref],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nBadImax := `Anneal.BadImax.bad\n  \
               let badImaxTy := Expr.sort (.imax .zero (.param `u))\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BadImax {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nBadImax],\n    \
                 constants := #[mkDef nBadImax [`u] (.sort (.succ (.param `u))) badImaxTy],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nDupLp := `Anneal.DupLevelParam.bad\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.DupLevelParam {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nDupLp],\n    \
                 constants := #[mkDef nDupLp [`u, `u] trueTy trueVal],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let nBadProj := `Anneal.BadProjTarget.bad\n  \
               let badProjVal := Expr.proj `Nat 0 (.const `Nat.zero [])\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BadProjTarget {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[nBadProj],\n    \
                 constants := #[mkDef nBadProj [] trueTy badProjVal],\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let s1 := `Anneal.BadProjCtor.S1\n  \
               let s1Mk := `Anneal.BadProjCtor.S1.mk\n  \
               let s2 := `Anneal.BadProjCtor.S2\n  \
               let s2Mk := `Anneal.BadProjCtor.S2.mk\n  \
               let nProjMis := `Anneal.BadProjCtor.bad\n  \
               let projMisVal := Expr.proj s2 0 (.app (.const s1Mk []) (.const `Nat.zero []))\n  \
               let pcConsts := mkStruct s1 s1Mk ++ mkStruct s2 s2Mk ++\n    \
                 #[mkDef nProjMis [] (.const `Nat []) projMisVal]\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.BadProjCtor {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := pcConsts.map ConstantInfo.name,\n    \
                 constants := pcConsts,\n    \
                 extraConstNames := #[], entries := #[] }}\n  \
               let pInd := `Anneal.NonCanonCtorRet.P\n  \
               let pMk := `Anneal.NonCanonCtorRet.P.mk\n  \
               let pIndCi : ConstantInfo := .inductInfo {{\n    \
                 name := pInd, levelParams := [`u],\n    \
                 type := .sort (.succ (.param `u)),\n    \
                 numParams := 0, numIndices := 0, all := [pInd], ctors := [pMk],\n    \
                 numNested := 0, isRec := false, isUnsafe := false,\n    \
                 isReflexive := false }}\n  \
               let pMkCi : ConstantInfo := .ctorInfo {{\n    \
                 name := pMk, levelParams := [`u],\n    \
                 type := .const pInd [.succ (.param `u)],\n    \
                 induct := pInd, cidx := 0, numParams := 0, numFields := 0,\n    \
                 isUnsafe := false }}\n  \
               saveModuleData (System.FilePath.mk {:?}) `Anneal.NonCanonCtorRet {{\n    \
                 isModule := false, imports := imp,\n    \
                 constNames := #[pInd, pMk],\n    \
                 constants := #[pIndCi, pMkCi],\n    \
                 extraConstNames := #[], entries := #[] }}\n",
            bool_nested_olean.to_string_lossy(),
            escaped_bool_olean.to_string_lossy(),
            nested_aux_olean.to_string_lossy(),
            unprefixed_ctor_olean.to_string_lossy(),
            bad_imax_olean.to_string_lossy(),
            dup_lp_olean.to_string_lossy(),
            bad_proj_olean.to_string_lossy(),
            bad_proj_ctor_olean.to_string_lossy(),
            non_canon_ctor_olean.to_string_lossy(),
        ),
    );

    for (mod_name, olean_path, expected_msg) in [
        (
            "Anneal.BoolShadowNested",
            &bool_nested_olean,
            "pre-replay Bool invariant: declaration Anneal.BoolShadowNested.Bool.true",
        ),
        (
            "Anneal.EscapedBoolTrue",
            &escaped_bool_olean,
            "pre-replay Bool invariant: declaration «Bool.true»",
        ),
        ("Anneal.NestedAux", &nested_aux_olean, "reserved `_nested` namespace"),
        (
            "Anneal.UnprefixedCtor",
            &unprefixed_ctor_olean,
            "does not carry inductive Anneal.UnprefixedCtor.I prefix",
        ),
        ("Anneal.BadImax", &bad_imax_olean, "unnormalized `imax` with syntactically zero argument"),
        ("Anneal.DupLevelParam", &dup_lp_olean, "duplicate universe parameters"),
        (
            "Anneal.BadProjTarget",
            &bad_proj_olean,
            "projection .0 of Nat, which is not a one-constructor index-free inductive",
        ),
        (
            "Anneal.BadProjCtor",
            &bad_proj_ctor_olean,
            "projection of Anneal.BadProjCtor.S2 applied to constructor Anneal.BadProjCtor.S1.mk",
        ),
        (
            "Anneal.NonCanonCtorRet",
            &non_canon_ctor_olean,
            "constructor Anneal.NonCanonCtorRet.P.mk returns",
        ),
    ] {
        let err = inspect_pass1_mod(&mut checker, mod_name, olean_path, false, core_edge.clone());
        assert!(
            err.to_string().contains(expected_msg),
            "{mod_name}: expected {expected_msg:?}, got {err}"
        );
    }

    // Directly test `replayKernelEnv` and `checkBaseBoolTrueInvariant`:
    // 1. Forged `Bool.true.{u}` in `replayMap` on an empty base (`prelude`
    //    soundness vector where `Init.Prelude` is absent).
    // 2. Forged `Bool.true.{u}` in `base` (`checkBaseBoolTrueInvariant`).
    // 3. Computational `Lean.Order.fix` reference in `replayMap`
    //    (`lean4#16887`).
    // 4. Escaped native-eval constant `«Lean.ofReduceBool»` in `replayMap`.
    let direct_script = stage.join("verify_bool_true_const_levels_direct.lean");
    fs::write(
        &direct_script,
        "import Lean\n\
         import TrustedBoundary\n\
         open Lean TrustedBoundary\n\
         def expectFail (label expected : String) (act : IO Unit) : IO Unit := do\n  \
           try\n    \
             act\n    \
             throw <| IO.userError s!\"FAIL ({label}): expected failure\"\n  \
           catch e =>\n    \
             let msg := toString e\n    \
             unless (msg.splitOn expected).length > 1 do\n      \
               throw <| IO.userError s!\"FAIL ({label}): expected {expected}, got {msg}\"\n\
         private def runChecks : IO Unit := do\n  \
           let emptyBase ← mkEmptyEnvironment\n  \
           let fakeBool : ConstantInfo := .inductInfo {\n    \
             name := `Bool, levelParams := [`u], type := .sort (.succ (.param `u)),\n    \
             numParams := 0, numIndices := 0, all := [`Bool], ctors := [`Bool.true],\n    \
             numNested := 0, isRec := false, isUnsafe := false, isReflexive := false }\n  \
           let fakeTrue : ConstantInfo := .ctorInfo {\n    \
             name := `Bool.true, levelParams := [`u], type := .const `Bool [.param `u],\n    \
             induct := `Bool, cidx := 0, numParams := 0, numFields := 0,\n    \
             isUnsafe := false }\n  \
           let replayMap : Std.HashMap Name ConstantInfo :=\n    \
             (({} : Std.HashMap Name ConstantInfo).insert `Bool fakeBool).insert `Bool.true fakeTrue\n  \
           expectFail \"bool-true-replay\" \"pre-replay Bool invariant\" do\n    \
             discard <| replayKernelEnv emptyBase.toKernelEnv replayMap \"test\"\n  \
           let badBase ← match emptyBase.toKernelEnv.addDeclCore 0 0\n    \
             (.inductDecl [`u] 0 [{\n      \
               name := `Bool, type := .sort (.succ (.param `u)),\n      \
               ctors := [{ name := `Bool.true, type := .const `Bool [.param `u] }]\n    \
             }] false) none with\n    \
             | .ok env => pure env\n    \
             | .error _ => throw <| IO.userError \"addDeclCore failed\"\n  \
           expectFail \"bool-true-base\" \"pre-replay Bool invariant\" do\n    \
             checkBaseBoolTrueInvariant badBase none \"test\"\n  \
           let pfCi : ConstantInfo := .defnInfo {\n    \
             name := `Test.pf, levelParams := [], type := .sort .zero,\n    \
             value := .const `Lean.Order.fix [], hints := .abbrev,\n    \
             safety := .safe, all := [`Test.pf] }\n  \
           expectFail \"partial-fixpoint\" \"computational partial_fixpoint combinator Lean.Order.fix\" do\n    \
             discard <| replayKernelEnv emptyBase.toKernelEnv\n      \
               (({} : Std.HashMap Name ConstantInfo).insert `Test.pf pfCi) \"test\"\n  \
           let natCi : ConstantInfo := .defnInfo {\n    \
             name := `Test.nat, levelParams := [], type := .sort .zero,\n    \
             value := .const (Name.str .anonymous \"Lean.ofReduceBool\") [],\n    \
             hints := .abbrev, safety := .safe, all := [`Test.nat] }\n  \
           expectFail \"escaped-native-eval\" \"native-evaluation constant «Lean.ofReduceBool»\" do\n    \
             discard <| replayKernelEnv emptyBase.toKernelEnv\n      \
               (({} : Std.HashMap Name ConstantInfo).insert `Test.nat natCi) \"test\"\n\
         #eval runChecks\n",
    )
    .unwrap();
    checker
        .process_with_path(
            "verify-bool-true-const-levels-direct",
            &[
                "-j1".to_string(),
                "-M4096".to_string(),
                direct_script.to_string_lossy().into_owned(),
            ],
            Some(stage.join("control").as_os_str()),
        )
        .unwrap();

    checker
}
