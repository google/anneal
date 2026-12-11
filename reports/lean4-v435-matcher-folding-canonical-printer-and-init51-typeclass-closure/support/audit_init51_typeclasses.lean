import Lean
import Lean.Meta.Instances
import Lean.ScopedEnvExtension

open Lean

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

def getReturnHead (e : Expr) : Name :=
  let rec go : Expr → Name
    | .forallE _ _ b _ => go b
    | .letE _ _ _ b _ => go b
    | .mdata _ e' => go e'
    | e' =>
      match e'.getAppFn with
      | .const n _ => n
      | _ => .anonymous
  go e

def getValueBodyHead (e : Expr) : Name :=
  let rec go : Expr → Name
    | .lam _ _ b _ => go b
    | .letE _ _ _ b _ => go b
    | .mdata _ e' => go e'
    | e' =>
      match e'.getAppFn with
      | .const n _ => n
      | _ => .anonymous
  go e

def hasInstImplicitParam (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ _ b bi => bi == .instImplicit || go b
    | .mdata _ e' => go e'
    | _ => false
  go e

def instImplicitPositions (e : Expr) : List Nat :=
  let rec go (idx : Nat) : Expr → List Nat
    | .forallE _ _ b bi =>
      let rest := go (idx + 1) b
      if bi == .instImplicit then idx :: rest else rest
    | .mdata _ e' => go idx e'
    | _ => []
  go 0 e

def returnTypeArgs (e : Expr) : List String :=
  let rec go : Expr → List String
    | .forallE _ _ b _ => go b
    | .letE _ _ _ b _ => go b
    | .mdata _ e' => go e'
    | e' =>
      e'.getAppArgs.toList.map fun a =>
        match a.getAppFn with
        | .const n _ => n.toString
        | .bvar i => s!"#{i}"
        | .sort l => s!"Sort({l})"
        | .lit (.natVal n) => s!"{n}"
        | _ => "<expr>"
  go e

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := init51Modules.map fun m => ({ module := m } : Import)
  let env ← importModules imports {} (loadExts := true)

  -- Verify exact loaded modules
  let loadedMods := env.header.moduleNames.toList.map Name.toString

  -- Collect classes in Init-51
  let mut classNames : NameSet := {}
  for (n, _) in env.constants do
    if Lean.isClass env n then
      classNames := classNames.insert n

  -- 1. Constants breakdown, ._flat_ctor, class-ctor aliases, instImplicit callees
  let mut totalConsts : Nat := 0
  let mut flatCtors : Array Json := #[]
  let mut flatCtorClasses : Array Json := #[]
  let mut flatCtorNonClasses : Array Json := #[]
  let mut classCtorAliases : Array Json := #[]
  let mut instImplicitConsts : Array String := #[]
  let mut kindCounts : Std.HashMap String Nat := {}

  for (n, ci) in env.constants do
    totalConsts := totalConsts + 1
    let kindStr := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "def"
      | .thmInfo _ => "thm"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
      | .inductInfo _ => "induct"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
    let curCount : Nat := kindCounts.getD kindStr 0
    kindCounts := kindCounts.insert kindStr (curCount + 1)

    let ns := n.toString
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => "<local>"

    if hasInstImplicitParam ci.type then
      instImplicitConsts := instImplicitConsts.push ns

    let retHead := getReturnHead ci.type
    let isClassRet := classNames.contains retHead

    if ns.endsWith "._flat_ctor" || (ns.splitOn "._flat_ctor").length > 1 then
      let bodyHead := match ci.value? with
        | some v => (getValueBodyHead v).toString
        | none => ""
      let entry := Json.mkObj [
        ("name", ns),
        ("kind", kindStr),
        ("module", modName),
        ("return_head", retHead.toString),
        ("is_class", isClassRet),
        ("body_head", bodyHead)
      ]
      flatCtors := flatCtors.push entry
      if isClassRet then
        flatCtorClasses := flatCtorClasses.push entry
      else
        flatCtorNonClasses := flatCtorNonClasses.push entry

    -- Check class-constructor aliases: a def (not a ctor) whose body head is a ctor of a class!
    if kindStr == "def" && isClassRet then
      if let some v := ci.value? then
        let bh := getValueBodyHead v
        let isCtorBody := match env.find? bh with
          | some (.ctorInfo cval) => classNames.contains cval.induct
          | _ => false
        if isCtorBody then
          -- Distinguish true pure constructor wrappers (eta-like or ._flat_ctor or `mk` alias) vs real instances
          let isInstAttr := (Meta.instanceExtension.getState env).instanceNames.contains n
          let isFlat := ns.endsWith "._flat_ctor"
          -- Check if non-instance def directly constructing a class
          if !isInstAttr then
            classCtorAliases := classCtorAliases.push <| Json.mkObj [
              ("name", ns),
              ("module", modName),
              ("return_head", retHead.toString),
              ("body_ctor", bh.toString),
              ("is_flat_ctor", isFlat),
              ("is_private", isPrivateName n),
              ("has_inst_implicit", hasInstImplicitParam ci.type)
            ]

  -- 2. Enumerate ALL instanceExtension entries (global + scoped) in Init-51
  let mut globalEntries : Array Json := #[]
  let mut scopedEntries : Array Json := #[]
  let mut allInstanceEntries : Array Json := #[]

  let extDescr := Meta.instanceExtension.ext
  let numMods := env.header.moduleNames.size
  for i in [:numMods] do
    let mName := env.header.moduleNames[i]!.toString
    let entries := extDescr.getModuleEntries env i
    for entry in entries do
      match entry with
      | .global e =>
        let ty := match env.find? e.val.getAppFn.constName! with
          | some ci => ci.type
          | none => .const `Unknown []
        let cname := e.val.getAppFn.constName!
        let rHead := getReturnHead ty
        let rArgs := returnTypeArgs ty
        let j := Json.mkObj [
          ("scope", "global"),
          ("namespace", ""),
          ("module", mName),
          ("instance", cname.toString),
          ("class", rHead.toString),
          ("target_args", Json.arr (rArgs.toArray.map Json.str)),
          ("priority", e.priority),
          ("globalName", (e.globalName?.map Name.toString).getD "")
        ]
        globalEntries := globalEntries.push j
        allInstanceEntries := allInstanceEntries.push j
      | .scoped ns e =>
        let cname := e.val.getAppFn.constName!
        let ty := match env.find? cname with
          | some ci => ci.type
          | none => .const `Unknown []
        let rHead := getReturnHead ty
        let rArgs := returnTypeArgs ty
        let j := Json.mkObj [
          ("scope", "scoped"),
          ("namespace", ns.toString),
          ("module", mName),
          ("instance", cname.toString),
          ("class", rHead.toString),
          ("target_args", Json.arr (rArgs.toArray.map Json.str)),
          ("priority", e.priority),
          ("globalName", (e.globalName?.map Name.toString).getD "")
        ]
        scopedEntries := scopedEntries.push j
        allInstanceEntries := allInstanceEntries.push j

  let out := Json.mkObj [
    ("init51_module_count", loadedMods.length),
    ("loaded_modules", Json.arr (loadedMods.toArray.map Json.str)),
    ("total_constants", Json.num totalConsts),
    ("kind_counts", Json.mkObj (kindCounts.toList.map fun (k, v) => (k, Json.num v))),
    ("class_count", classNames.size),
    ("classes", Json.arr (classNames.toList.map Name.toString |>.mergeSort (· < ·) |>.toArray.map Json.str)),
    ("flat_ctor_total", flatCtors.size),
    ("flat_ctor_class_count", flatCtorClasses.size),
    ("flat_ctor_non_class_count", flatCtorNonClasses.size),
    ("flat_ctors", Json.arr flatCtors),
    ("non_instance_class_ctor_alias_count", classCtorAliases.size),
    ("non_instance_class_ctor_aliases", Json.arr classCtorAliases),
    ("inst_implicit_const_count", instImplicitConsts.size),
    ("global_instance_count", globalEntries.size),
    ("scoped_instance_count", scopedEntries.size),
    ("all_instances", Json.arr allInstanceEntries)
  ]
  match args with
  | [outPath] => IO.FS.writeFile outPath out.pretty
  | _ => IO.println out.pretty
