import Lean
import Std.Data.HashMap.Basic

open Lean
open Std (HashMap)

/-- Wrapper keying `Std.HashMap` on `Expr.equal` (distinguishing `binderInfo` and `binderName`)
    instead of Lean's default `BEq Expr := Expr.eqv`. -/
structure ExactExpr where
  val : Expr

instance : BEq ExactExpr where
  beq a b := Expr.equal a.val b.val

/-- Binder-aware hash compatible with `Expr.equal`. Note that `Expr.hash` itself is already
    compatible (equal -> equal hash), and mixing `binderInfo` + `binderName` at the top node
    avoids bucket collisions between alpha-equivalent binders. -/
def biCode : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

def exactExprHash (e : Expr) : UInt64 :=
  let h := e.hash
  match e with
  | .lam n _ _ bi => mixHash h (mixHash n.hash (biCode bi))
  | .forallE n _ _ bi => mixHash h (mixHash n.hash (biCode bi))
  | .letE n _ _ _ nd => mixHash h (mixHash n.hash (if nd then 5 else 6))
  | _ => h

instance : Hashable ExactExpr where
  hash a := exactExprHash a.val

def biToJson : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def hintsToJson : ReducibilityHints → Json
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => .mkObj [("regular", n.toNat)]

def quotKindToJson : QuotKind → Json
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

def safetyToJson : DefinitionSafety → Json
  | .unsafe => "unsafe"
  | .safe => "safe"
  | .partial => "partial"

structure ExportStats where
  lines : Nat := 0
  bytes : Nat := 0
  exprNodes : Nat := 0
  nameNodes : Nat := 0
  levelNodes : Nat := 0
  declCount : Nat := 0
  elapsedMs : Nat := 0
  deriving Repr

-- Parameterized exporter mirroring Lean v4.35.0 `src/LeanExport/Basic.lean`
-- `useExact = false` => stock `Expr.eqv` (visitedExprs : HashMap Expr Nat, noMDataExprs : HashMap Expr Expr)
-- `useExact = true`  => fixed `Expr.equal` (visitedExprs : HashMap ExactExpr Nat, noMDataExprs : HashMap ExactExpr Expr)
namespace BenchExport

structure Ctx where
  env : Environment
  useExact : Bool
  outHandle? : Option IO.FS.Handle

structure St where
  visitedNames : HashMap Name Nat := HashMap.emptyWithCapacity 200000 |>.insert .anonymous 0
  visitedLevels : HashMap Level Nat := HashMap.emptyWithCapacity 1000 |>.insert .zero 0
  visitedExprsEqv : HashMap Expr Nat := HashMap.emptyWithCapacity 200000
  visitedExprsExact : HashMap ExactExpr Nat := HashMap.emptyWithCapacity 200000
  noMDataEqv : HashMap Expr Expr := HashMap.emptyWithCapacity 10000
  noMDataExact : HashMap ExactExpr Expr := HashMap.emptyWithCapacity 10000
  visitedConstants : NameHashSet := {}
  recursorMap : NameMap NameSet := {}
  lines : Nat := 0
  bytes : Nat := 0
  exprNodes : Nat := 0
  declCount : Nat := 0

abbrev M := ReaderT Ctx <| StateT St IO

def emitLine (j : Json) : M Unit := do
  let s := j.compress
  modify fun st => { st with lines := st.lines + 1, bytes := st.bytes + s.utf8ByteSize + 1 }
  if let some h := (← read).outHandle? then
    h.putStrLn s

def initRecursorMap (env : Environment) : M Unit := do
  let mut rmap : NameMap NameSet := {}
  for (_, ci) in env.constants do
    if let .recInfo rv := ci then
      for indName in rv.all do
        rmap := rmap.alter indName fun
          | none => some (NameSet.empty.insert rv.name)
          | some s => some (s.insert rv.name)
  modify fun st => { st with recursorMap := rmap }

def dumpName (n : Name) : M Nat := do
  if let some idx := (← get).visitedNames[n]? then return idx
  let j ← match n with
    | .anonymous => unreachable!
    | .str pre s => pure <| Json.mkObj [("str", Json.mkObj [("pre", ← dumpName pre), ("str", s)])]
    | .num pre i => pure <| Json.mkObj [("num", Json.mkObj [("pre", ← dumpName pre), ("i", i)])]
  let idx := (← get).visitedNames.size
  emitLine (j.setObjVal! "in" idx)
  modify fun st => { st with visitedNames := st.visitedNames.insert n idx }
  return idx

def dumpLevel (l : Level) : M Nat := do
  if let some idx := (← get).visitedLevels[l]? then return idx
  let j ← match l with
    | .zero | .mvar _ => unreachable!
    | .succ l' => pure <| Json.mkObj [("succ", ← dumpLevel l')]
    | .max l1 l2 => pure <| Json.mkObj [("max", Json.arr #[← dumpLevel l1, ← dumpLevel l2])]
    | .imax l1 l2 => pure <| Json.mkObj [("imax", Json.arr #[← dumpLevel l1, ← dumpLevel l2])]
    | .param n => pure <| Json.mkObj [("param", ← dumpName n)]
  let idx := (← get).visitedLevels.size
  emitLine (j.setObjVal! "il" idx)
  modify fun st => { st with visitedLevels := st.visitedLevels.insert l idx }
  return idx

def dumpUparams (us : List Name) : M Json := do
  let idxs ← us.mapM dumpName
  let _ ← (us.map Level.param).mapM dumpLevel
  pure idxs.toJson

def dumpNames (ns : List Name) : M Json := do
  pure (← ns.mapM dumpName).toJson

partial def removeMData (e : Expr) : M Expr := do
  let exact := (← read).useExact
  if exact then
    if let some x := (← get).noMDataExact.get? (ExactExpr.mk e) then return x
  else
    if let some x := (← get).noMDataEqv.get? e then return x
  let e' ← match e with
    | .mdata _ inner => removeMData inner
    | .fvar .. | .mvar .. => unreachable!
    | .bvar .. | .sort .. | .const .. | .lit _ => pure e
    | .app f a => pure <| e.updateApp! (← removeMData f) (← removeMData a)
    | .lam _ d b _ => pure <| e.updateLambdaE! (← removeMData d) (← removeMData b)
    | .letE _ d v b _ => pure <| e.updateLet! (← removeMData d) (← removeMData v) (← removeMData b) false
    | .forallE _ d b _ => pure <| e.updateForallE! (← removeMData d) (← removeMData b)
    | .proj _ _ s => pure <| e.updateProj! (← removeMData s)
  if exact then
    modify fun st => { st with noMDataExact := st.noMDataExact.insert ⟨e⟩ e' }
  else
    modify fun st => { st with noMDataEqv := st.noMDataEqv.insert e e' }
  pure e'

mutual

partial def dumpExprAux (e : Expr) : M Nat := do
  let exact := (← read).useExact
  if exact then
    if let some idx := (← get).visitedExprsExact.get? (ExactExpr.mk e) then return idx
  else
    if let some idx := (← get).visitedExprsEqv.get? e then return idx
  let j ← match e with
    | .fvar .. | .mvar .. => panic! "cannot export fvar/mvar"
    | .mdata _ inner => dumpExprAux inner >>= fun i => pure <| Json.mkObj [("bvar", i)] -- unreachable after removeMData
    | .bvar i => pure <| Json.mkObj [("bvar", i)]
    | .lit (.natVal i) =>
      if !(← get).visitedConstants.contains ``Nat && ((← read).env.find? ``Nat).isSome then
        dumpConstant ``Nat
      pure <| Json.mkObj [("natVal", s!"{i}")]
    | .lit (.strVal s) =>
      if !(← get).visitedConstants.contains ``Char.ofNat && ((← read).env.find? ``Char.ofNat).isSome then
        dumpConstant ``Char.ofNat
      if !(← get).visitedConstants.contains ``String.ofList && ((← read).env.find? ``String.ofList).isSome then
        dumpConstant ``String.ofList
      pure <| Json.mkObj [("strVal", s)]
    | .sort l => pure <| Json.mkObj [("sort", ← dumpLevel l)]
    | .const n us => pure <| Json.mkObj [("const", Json.mkObj [("name", ← dumpName n), ("us", (← us.mapM dumpLevel).toJson)])]
    | .app f a => pure <| Json.mkObj [("app", Json.mkObj [("fn", ← dumpExprAux f), ("arg", ← dumpExprAux a)])]
    | .lam n d b bi => pure <| Json.mkObj [("lam", Json.mkObj [("name", ← dumpName n), ("type", ← dumpExprAux d), ("body", ← dumpExprAux b), ("binderInfo", biToJson bi)])]
    | .forallE n d b bi => pure <| Json.mkObj [("forallE", Json.mkObj [("name", ← dumpName n), ("type", ← dumpExprAux d), ("body", ← dumpExprAux b), ("binderInfo", biToJson bi)])]
    | .letE n d v b nd => pure <| Json.mkObj [("letE", Json.mkObj [("name", ← dumpName n), ("type", ← dumpExprAux d), ("value", ← dumpExprAux v), ("body", ← dumpExprAux b), ("nondep", nd)])]
    | .proj s i st => pure <| Json.mkObj [("proj", Json.mkObj [("typeName", ← dumpName s), ("idx", i), ("struct", ← dumpExprAux st)])]
  let idx ← if exact then
      let i := (← get).visitedExprsExact.size
      emitLine (j.setObjVal! "ie" i)
      modify fun st => { st with visitedExprsExact := st.visitedExprsExact.insert ⟨e⟩ i, exprNodes := st.exprNodes + 1 }
      pure i
    else
      let i := (← get).visitedExprsEqv.size
      emitLine (j.setObjVal! "ie" i)
      modify fun st => { st with visitedExprsEqv := st.visitedExprsEqv.insert e i, exprNodes := st.exprNodes + 1 }
      pure i
  return idx

partial def dumpExpr (e : Expr) : M Nat := do
  modify fun st => { st with noMDataEqv := {}, noMDataExact := {} }
  dumpExprAux (← removeMData e)

partial def dumpConstant (c : Name) : M Unit := do
  let some declar := (← read).env.find? c | return
  if declar.isUnsafe || (← get).visitedConstants.contains c then return
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  match declar with
  | .axiomInfo val =>
    dumpDeps val.type
    emitLine <| Json.mkObj [("axiom", Json.mkObj [
      ("name", ← dumpName val.name), ("levelParams", ← dumpUparams val.levelParams),
      ("type", ← dumpExpr val.type), ("isUnsafe", val.isUnsafe)])]
    modify fun st => { st with declCount := st.declCount + 1 }
  | .defnInfo val =>
    dumpDeps val.type
    dumpDeps val.value
    emitLine <| Json.mkObj [("def", Json.mkObj [
      ("name", ← dumpName val.name), ("levelParams", ← dumpUparams val.levelParams),
      ("type", ← dumpExpr val.type), ("value", ← dumpExpr val.value),
      ("hints", hintsToJson val.hints), ("safety", safetyToJson val.safety),
      ("all", ← dumpNames val.all)])]
    modify fun st => { st with declCount := st.declCount + 1 }
  | .opaqueInfo val =>
    dumpDeps val.type
    dumpDeps val.value
    emitLine <| Json.mkObj [("opaque", Json.mkObj [
      ("name", ← dumpName val.name), ("levelParams", ← dumpUparams val.levelParams),
      ("type", ← dumpExpr val.type), ("value", ← dumpExpr val.value),
      ("all", ← dumpNames val.all), ("isUnsafe", val.isUnsafe)])]
    modify fun st => { st with declCount := st.declCount + 1 }
  | .thmInfo val =>
    dumpDeps val.type
    dumpDeps val.value
    emitLine <| Json.mkObj [("thm", Json.mkObj [
      ("name", ← dumpName val.name), ("levelParams", ← dumpUparams val.levelParams),
      ("type", ← dumpExpr val.type), ("value", ← dumpExpr val.value),
      ("all", ← dumpNames val.all)])]
    modify fun st => { st with declCount := st.declCount + 1 }
  | .quotInfo _ =>
    dumpConstant ``Eq
    for q in [`Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] do
      let some (.quotInfo val) := (← read).env.find? q | continue
      modify fun st => { st with visitedConstants := st.visitedConstants.insert q }
      emitLine <| Json.mkObj [("quot", Json.mkObj [
        ("name", ← dumpName val.name), ("levelParams", ← dumpUparams val.levelParams),
        ("type", ← dumpExpr val.type), ("kind", quotKindToJson val.kind)])]
      modify fun st => { st with declCount := st.declCount + 1 }
  | .inductInfo baseIndVal =>
    let mut indVals := #[]
    let mut ctorVals := #[]
    let mut recNames := NameSet.empty
    for indName in baseIndVal.all do
      let val := ((← read).env.find? indName |>.get!).inductiveVal!
      indVals := indVals.push val
      for ctor in val.ctors do
        if let some (.ctorInfo cv) := (← read).env.find? ctor then
          ctorVals := ctorVals.push cv
      modify fun st => { st with visitedConstants := st.visitedConstants.insert indName }
      dumpDeps val.type
      if let some rs := (← get).recursorMap.get? baseIndVal.name then
        recNames := recNames.union rs
    for cv in ctorVals do
      modify fun st => { st with visitedConstants := st.visitedConstants.insert cv.name }
      dumpDeps cv.type
    let mut recVals := #[]
    for rn in recNames do
      if let some (.recInfo rv) := (← read).env.find? rn then
        recVals := recVals.push rv
    for rv in recVals do
      modify fun st => { st with visitedConstants := st.visitedConstants.insert rv.name }
      dumpDeps rv.type
    for rv in recVals do
      for rule in rv.rules do
        dumpDeps rule.rhs
    let indJ ← indVals.mapM fun iv => do
      pure <| Json.mkObj [
        ("name", ← dumpName iv.name), ("levelParams", ← dumpUparams iv.levelParams),
        ("type", ← dumpExpr iv.type), ("numParams", iv.numParams), ("numIndices", iv.numIndices),
        ("all", ← dumpNames iv.all), ("ctors", ← dumpNames iv.ctors),
        ("numNested", iv.numNested), ("isRec", iv.isRec), ("isReflexive", iv.isReflexive),
        ("isUnsafe", iv.isUnsafe)]
    let ctorJ ← ctorVals.mapM fun cv => do
      pure <| Json.mkObj [
        ("name", ← dumpName cv.name), ("levelParams", ← dumpUparams cv.levelParams),
        ("type", ← dumpExpr cv.type), ("induct", ← dumpName cv.induct), ("cidx", cv.cidx),
        ("numParams", cv.numParams), ("numFields", cv.numFields), ("isUnsafe", cv.isUnsafe)]
    let recJ ← recVals.mapM fun rv => do
      let rulesJ ← rv.rules.mapM fun r => do
        pure <| Json.mkObj [("ctor", ← dumpName r.ctor), ("nfields", r.nfields), ("rhs", ← dumpExpr r.rhs)]
      pure <| Json.mkObj [
        ("name", ← dumpName rv.name), ("levelParams", ← dumpUparams rv.levelParams),
        ("type", ← dumpExpr rv.type), ("all", ← dumpNames rv.all),
        ("numParams", rv.numParams), ("numIndices", rv.numIndices),
        ("numMotives", rv.numMotives), ("numMinors", rv.numMinors),
        ("rules", rulesJ.toJson), ("k", rv.k), ("isUnsafe", rv.isUnsafe)]
    emitLine <| Json.mkObj [("inductive", Json.mkObj [("types", indJ.toJson), ("ctors", ctorJ.toJson), ("recs", recJ.toJson)])]
    modify fun st => { st with declCount := st.declCount + 1 }
  | .ctorInfo val => dumpConstant val.induct
  | .recInfo val =>
    for indName in val.all do dumpConstant indName
where
  dumpDeps (e : Expr) : M Unit := do
    for c in e.getUsedConstants do dumpConstant c

end

def runExport (env : Environment) (roots : List Name) (useExact : Bool) (outPath? : Option System.FilePath) : IO ExportStats := do
  let t0 ← IO.monoMsNow
  let handle? ← outPath?.mapM fun p => IO.FS.Handle.mk p .write
  let metaLine := Json.mkObj [("meta", Json.mkObj [
    ("exporter", Json.mkObj [("name", "lean4export"), ("version", "3.1.0")]),
    ("lean", Json.mkObj [("version", versionString), ("githash", githash)]),
    ("format", Json.mkObj [("version", "3.1.0")])])]
  let (_, st) ← (do
      initRecursorMap env
      emitLine metaLine
      for c in roots do
        modify fun (st : St) => { st with noMDataEqv := {}, noMDataExact := {} }
        dumpConstant c
    ).run { env, useExact, outHandle? := handle? } |>.run {}
  if let some h := handle? then h.flush
  let t1 ← IO.monoMsNow
  return {
    lines := st.lines
    bytes := st.bytes
    exprNodes := st.exprNodes
    nameNodes := st.visitedNames.size
    levelNodes := st.visitedLevels.size
    declCount := st.declCount
    elapsedMs := t1 - t0
  }

end BenchExport

def init51Modules : Array Name := #[
  `Init.BinderNameHint, `Init.Coe,
  `Init.Control.Basic, `Init.Control.Do, `Init.Control.Except, `Init.Control.Id,
  `Init.Control.MonadAttach, `Init.Control.Option, `Init.Control.State,
  `Init.Conv, `Init.Core,
  `Init.Data.Array.Basic, `Init.Data.Array.GetLit, `Init.Data.Array.Set,
  `Init.Data.BitVec.BasicAux, `Init.Data.ByteArray.Bootstrap, `Init.Data.Cast,
  `Init.Data.Char.Basic, `Init.Data.Fin.Basic, `Init.Data.Format.Basic,
  `Init.Data.Int.Basic,
  `Init.Data.List.Basic, `Init.Data.List.Notation, `Init.Data.List.ToArrayImpl,
  `Init.Data.Nat.Basic, `Init.Data.Nat.Bitwise.Basic, `Init.Data.Nat.Div.Basic,
  `Init.Data.NeZero, `Init.Data.Option.Basic, `Init.Data.Repr,
  `Init.Data.String.Bootstrap, `Init.Data.ToString.Basic,
  `Init.Data.UInt.BasicAux, `Init.Data.Zero, `Init.GetElem,
  `Init.Grind.Attr, `Init.Grind.Interactive, `Init.Grind.Tactics,
  `Init.Meta, `Init.Meta.Defs, `Init.MetaTypes,
  `Init.Notation, `Init.NotationExtra, `Init.Prelude, `Init.SimpLemmas,
  `Init.SizeOf, `Init.Syntax, `Init.Tactics, `Init.Util, `Init.WF, `Init.WFTactics
]

def statsToJson (s : ExportStats) : Json :=
  Json.mkObj [
    ("lines", s.lines),
    ("bytes", s.bytes),
    ("expr_nodes", s.exprNodes),
    ("name_nodes", s.nameNodes),
    ("level_nodes", s.levelNodes),
    ("decl_count", s.declCount),
    ("elapsed_ms", s.elapsedMs)
  ]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | "init51" :: eqvOut :: equalOut :: _ =>
    let env ← importModules (init51Modules.map fun m => ({ module := m } : Import)) {} (loadExts := false)
    let roots := env.constants.toList.map Prod.fst |>.filter (!·.isInternal) |>.mergeSort (·.toString < ·.toString)
    let sEqv ← BenchExport.runExport env roots false (some eqvOut)
    let sEqual ← BenchExport.runExport env roots true (some equalOut)
    IO.println <| (Json.mkObj [
      ("target", "Init-51"),
      ("roots_count", roots.length),
      ("eqv", statsToJson sEqv),
      ("equal", statsToJson sEqual)
    ]).compress
  | "mod" :: modStr :: eqvOut :: equalOut :: rootStrs =>
    let modName := Syntax.decodeNameLit ("`" ++ modStr) |>.get!
    let env ← importModules #[{ module := modName }] {} (loadExts := false)
    let roots ← if rootStrs.isEmpty then do
        let some mIdx := env.getModuleIdx? modName | throw <| IO.userError s!"module {modStr} not found"
        let md := env.header.moduleData[mIdx.toNat]!
        pure <| md.constNames.toList.filter (!·.isInternalDetail)
      else
        pure <| rootStrs.map fun r => Syntax.decodeNameLit ("`" ++ r) |>.get!
    let sEqv ← BenchExport.runExport env roots false (some eqvOut)
    let sEqual ← BenchExport.runExport env roots true (some equalOut)
    IO.println <| (Json.mkObj [
      ("target", modStr),
      ("roots_count", roots.length),
      ("eqv", statsToJson sEqv),
      ("equal", statsToJson sEqual)
    ]).compress
  | _ =>
    IO.eprintln "Usage: ... init51 <eqv.ndjson> <equal.ndjson> | mod <Mod> <eqv.ndjson> <equal.ndjson> [roots...]"
    IO.Process.exit 2
