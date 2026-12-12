-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean.Data.Json
import Trusted.MirAst
import Trusted.MirSemantics.Memory
import Anneal.MiriTreeBorrows.Model
import Anneal.MiriTreeBorrows.Retag

/-!
# External Tree Borrows Shadow Replay Runner (`ShadowTbRunner`)

Replays programmatic `TbTrace.v1` JSONL streams through unmodified
`Anneal.MiriTreeBorrows.{Model,Retag}`, enforcing `rawInherit` parent-tag
inheritance, pre-replay uniform `freezeRanges` fail-closed checking, and
optional planted negative-control mutants for differential sanity testing.
-/

open Lean (Json)
open Trusted.MirAst Trusted.MirSemantics
open Anneal.MiriTreeBorrows

structure FreezeRange where
  relOff : Nat
  len : Nat
  isFrozen : Bool

inductive ShadowMutant where
  | none
  | rawNewTag
  | dropProtector
  | skipFreezeCheck

def parseNatField (j : Json) (k : String) : Except String Nat := do
  let v ← j.getObjVal? k
  v.getNat?

def parseBoolField (j : Json) (k : String) : Except String Bool := do
  let v ← j.getObjVal? k
  v.getBool?

def parseStrField (j : Json) (k : String) : Except String String := do
  let v ← j.getObjVal? k
  v.getStr?

def parseRefKind (s : String) : Except String MiriRefKind :=
  match s with
  | "shared" => .ok .shared
  | "mutable" => .ok .mutable
  | other => .error s!"unknown ref_kind: {other}"

def parseAccessKind (s : String) : Except String MiriAccessKind :=
  match s with
  | "read" => .ok .read
  | "write" => .ok .write
  | other => .error s!"unknown access_kind: {other}"

def parseFreezeRanges (j : Json) : Except String (List FreezeRange) := do
  let arr ← (← j.getObjVal? "freeze_ranges").getArr?
  let mut out : List FreezeRange := []
  for item in arr do
    let relOff ← parseNatField item "rel_off"
    let len ← parseNatField item "len"
    let isFrozen ← parseBoolField item "is_frozen"
    out := out ++ [{ relOff := relOff, len := len, isFrozen := isFrozen }]
  return out

def insertByRelOff (r : FreezeRange) : List FreezeRange → List FreezeRange
  | [] => [r]
  | h :: t => if r.relOff <= h.relOff then r :: h :: t else h :: insertByRelOff r t

def sortFreezeRanges : List FreezeRange → List FreezeRange
  | [] => []
  | r :: t => insertByRelOff r (sortFreezeRanges t)

def uniformFreezeStatus (ranges : List FreezeRange) (size : Nat) :
    Except String Bool := do
  if size == 0 then
    match ranges with
    | [] => return true
    | r :: _ => return r.isFrozen
  let sorted := sortFreezeRanges ranges
  match sorted with
  | [] => .error "unsupported_mixed_freeze_map"
  | r0 :: rest =>
    if sorted.any (fun r => r.isFrozen != r0.isFrozen) then
      .error "unsupported_mixed_freeze_map"
    else
      -- Require contiguous offset coverage starting at 0 without gaps.
      let mut cursor : Nat := 0
      for r in r0 :: rest do
        if r.relOff > cursor then
          return ← .error "unsupported_mixed_freeze_map"
        let endOff := r.relOff + r.len
        if endOff > cursor then
          cursor := endOff
      if cursor < size then
        .error "unsupported_mixed_freeze_map"
      else
        .ok r0.isFrozen

def tbErrorName : MiriTbError → String
  | .childAccessForbidden t _ => s!"childAccessForbidden:{t}"
  | .protectedDisabled t _ => s!"protectedDisabled:{t}"
  | .impossibleProtectedReservedIM t => s!"impossibleProtectedReservedIM:{t}"
  | .invalidLazyState t => s!"invalidLazyState:{t}"
  | .nonInitialPerm t _ => s!"nonInitialPerm:{t}"
  | .duplicateTag t => s!"duplicateTag:{t}"
  | .missingFrame f => s!"missingFrame:{f}"
  | .deadOrMissingAlloc a => s!"deadOrMissingAlloc:{a}"
  | .writeToReadOnly a => s!"writeToReadOnly:{a}"
  | .missingTag t => s!"missingTag:{t}"
  | .uncoveredRange a => s!"uncoveredRange:{a}"
  | .duplicateFrame f => s!"duplicateFrame:{f}"
  | .multipleRoots t => s!"multipleRoots:{t}"

/-- Look up allocation status: `none` = never allocated, `some true` = live,
    `some false` = previously deallocated. -/
def allocStatus (mem : MemoryState) (aid : Nat) : Option Bool :=
  (mem.allocations.find? (fun (a : Allocation) => a.allocId == aid)).map (fun a => a.live)

/-- Partition genuine semantic UB from trace-integrity / instrumentation
    errors so malformed traces fail as ToolError and never mask as UB. -/
def mapTbError (mem : MemoryState) : MiriTbError → String
  | .multipleRoots _ => "UNSUPPORTED:unsupported_multi_root"
  | err@(.childAccessForbidden _ _) => s!"UB:{tbErrorName err}"
  | err@(.protectedDisabled _ _) => s!"UB:{tbErrorName err}"
  | err@(.writeToReadOnly _) => s!"UB:{tbErrorName err}"
  | .deadOrMissingAlloc a =>
    if allocStatus mem a == some false then s!"UB:deadAlloc:{a}"
    else s!"TRACE_ERR:missingAlloc:{a}"
  | err => s!"TRACE_ERR:{tbErrorName err}"

def allocInitialState (mem : MemoryState) (st : MiriTbState)
    (aid size rootTag : Nat) (isShared : Bool) :
    Except String (MemoryState × MiriTbState) :=
  if (mem.allocations.any (fun (a : Allocation) => a.allocId == aid)) then
    .error s!"TRACE_ERR:duplicateAlloc:{aid}"
  else
    let mutability : Mutability := if isShared then .shared else .mut
    let initBytes := List.replicate size (AllocByte.init 0x11 none)
    let nextAid := if aid + 1 > mem.nextAllocId then aid + 1 else mem.nextAllocId
    let mem' : MemoryState :=
      { nextAllocId := nextAid
        allocations := mem.allocations ++
          [{ allocId := aid, alignLog2 := 3, mutability := mutability,
             bytes := initBytes, live := true }] }
    let rootPerm : MiriPerm := if isShared then .frozen else .unique
    let segs : List MiriSegment :=
      if size == 0 then []
      else [{ offset := 0, size,
              entries := [{ tag := rootTag, loc := ⟨rootPerm, true, .none⟩ }] }]
    let atree : MiriAllocTree :=
      { allocId := aid
        tree := [{ tag := rootTag, parent := none, children := [] }]
        segments := segs }
    let st' : MiriTbState :=
      { frames := st.frames, allocTrees := st.allocTrees ++ [atree] }
    .ok (mem', st')

def markAllocDead (mem : MemoryState) (aid : Nat) : MemoryState :=
  { nextAllocId := mem.nextAllocId
    allocations := mem.allocations.map (fun a =>
      if a.allocId == aid then { a with live := false } else a) }

def deallocCheckAndMark (mem : MemoryState) (st : MiriTbState) (aid tag : Nat) :
    Except String (MemoryState × MiriTbState) :=
  match mem.allocations.find? (fun (x : Allocation) => x.allocId == aid) with
  | none => .error s!"TRACE_ERR:missingAlloc:{aid}"
  | some a =>
    if !a.live then
      .error s!"UB:deadAlloc:{aid}"
    else
      match miriFindAllocTree? aid st.allocTrees with
      | none => .error s!"TRACE_ERR:missingTree:{aid}"
      | some atree =>
        -- Runner-local simplified dealloc check: rejects active protectors and
        -- writes through `tag` across `[0, bytes.len)`; Miri stays
        -- authoritative for upstream deallocation semantics.
        match miriProtectedTagsOnAlloc aid st.frames with
        | t :: _ => .error s!"UB:protectedDisabled:{t}"
        | [] =>
          if a.bytes.length == 0 then
            if atree.tree.any (fun n => n.tag == tag) then
              .ok (markAllocDead mem aid, st)
            else
              .error s!"TRACE_ERR:missingTag:{tag}"
          else
            match miriPerformRangedAccess st aid tag 0 a.bytes.length .write
                .visitChildrenOfAccessed with
            | .ok st' => .ok (markAllocDead mem aid, st')
            | .err _ err => .error (mapTbError mem err)

def lookupRawTag (rawMap : List (Nat × Nat)) (hid : Nat) : Option Nat :=
  rawMap.foldl (fun acc p => if p.1 == hid then some p.2 else acc) none

/-- Reject traces with >1 concurrently live allocation under wire code
    `unsupported_multi_root` (single live-allocation scope in `.none` mode). -/
def checkLiveAlloc (mutant : ShadowMutant) (mem : MemoryState) (aid : Nat) :
    Except String Unit :=
  let liveCount := (mem.allocations.filter (fun (a : Allocation) => a.live)).length
  match mutant with
  | .none =>
    if liveCount > 1 then
      .error "UNSUPPORTED:unsupported_multi_root"
    else
      match allocStatus mem aid with
      | none => .error s!"TRACE_ERR:missingAlloc:{aid}"
      | some false => .error s!"UB:deadAlloc:{aid}"
      | some true => .ok ()
  | _ =>
    match allocStatus mem aid with
    | none => .error s!"TRACE_ERR:missingAlloc:{aid}"
    | some false => .error s!"UB:deadAlloc:{aid}"
    | some true => .ok ()

def stepEvent (mutant : ShadowMutant) (mem : MemoryState) (st : MiriTbState)
    (rawMap : List (Nat × Nat)) (j : Json) :
    IO (Except String (MemoryState × MiriTbState × List (Nat × Nat))) := do
  match parseStrField j "v" with
  | .ok "TbTrace.v1" => pure ()
  | .ok ver => return .error s!"BAD_TRACE:bad_version:{ver}"
  | .error e => return .error s!"BAD_TRACE:{e}"
  let op ← match parseStrField j "op" with
    | .ok s => pure s
    | .error e => return .error s!"BAD_TRACE:{e}"
  match op with
  | "truncated" => return .error "UNSUPPORTED:trace_truncated"
  | "alloc" =>
    match (parseNatField j "alloc_id", parseNatField j "size",
           parseBoolField j "is_shared", parseNatField j "root_tag") with
    | (.ok aid, .ok sz, .ok isSh, .ok rt) =>
      match allocInitialState mem st aid sz rt isSh with
      | .ok (mem', st') => return .ok (mem', st', rawMap)
      | .error msg => return .error msg
    | _ => return .error "BAD_TRACE:alloc"
  | "begin_frame" =>
    match parseNatField j "frame_id" with
    | .ok fid =>
      match mutant with
      | .dropProtector => return .ok (mem, st, rawMap)
      | _ =>
        match miriBeginFrame st fid with
        | .ok st' => return .ok (mem, st', rawMap)
        | .err _ err => return .error (mapTbError mem err)
    | .error e => return .error s!"BAD_TRACE:{e}"
  | "fn_entry" =>
    match (parseNatField j "frame_id", parseNatField j "alloc_id",
           parseNatField j "new_tag", parseNatField j "parent_tag",
           parseStrField j "ref_kind", parseFreezeRanges j,
           parseNatField j "off", parseNatField j "size") with
    | (.ok fid, .ok aid, .ok nt, .ok pt, .ok rkStr, .ok frs, .ok off, .ok sz) =>
      if let .error msg := checkLiveAlloc mutant mem aid then
        return .error msg
      let implicitWrites :=
        (parseBoolField j "implicit_writes").toOption.getD false
      let rk ← match parseRefKind rkStr with
        | .ok r => pure r
        | .error e => return .error s!"BAD_TRACE:{e}"
      let frozen ← match mutant with
        | .skipFreezeCheck => pure true
        | _ =>
          match uniformFreezeStatus frs sz with
          | .ok b => pure b
          | .error reason => return .error s!"UNSUPPORTED:{reason}"
      match mutant with
      | .dropProtector =>
        let inPerm := miriSelectRetagPerm rk true frozen false implicitWrites
        let outPerm := miriSelectRetagPerm rk false frozen false implicitWrites
        match miriReborrowTag mem st none aid nt pt inPerm outPerm off sz with
        | .ok st' => return .ok (mem, st', rawMap)
        | .err _ err => return .error (mapTbError mem err)
      | _ =>
        match miriRegisterFnEntryArg mem st fid aid nt pt rk frozen implicitWrites
            off sz with
        | .ok st' => return .ok (mem, st', rawMap)
        | .err _ err => return .error (mapTbError mem err)
    | _ => return .error "BAD_TRACE:fn_entry"
  | "reborrow" =>
    match (parseNatField j "alloc_id", parseNatField j "new_tag",
           parseNatField j "parent_tag", parseStrField j "ref_kind",
           parseFreezeRanges j, parseNatField j "off", parseNatField j "size") with
    | (.ok aid, .ok nt, .ok pt, .ok rkStr, .ok frs, .ok off, .ok sz) =>
      if let .error msg := checkLiveAlloc mutant mem aid then
        return .error msg
      let rk ← match parseRefKind rkStr with
        | .ok r => pure r
        | .error e => return .error s!"BAD_TRACE:{e}"
      let frozen ← match mutant with
        | .skipFreezeCheck => pure true
        | _ =>
          match uniformFreezeStatus frs sz with
          | .ok b => pure b
          | .error reason => return .error s!"UNSUPPORTED:{reason}"
      -- Match RetagPolicy.create: implicitWrites is false unless isProtected.
      let inPerm := miriSelectRetagPerm rk true frozen false false
      let outPerm := miriSelectRetagPerm rk false frozen false false
      match miriReborrowTag mem st none aid nt pt inPerm outPerm off sz with
      | .ok st' => return .ok (mem, st', rawMap)
      | .err _ err => return .error (mapTbError mem err)
    | _ => return .error "BAD_TRACE:reborrow"
  | "raw_inherit" =>
    match (parseNatField j "alloc_id", parseNatField j "raw_handle_id",
           parseNatField j "new_tag", parseNatField j "parent_tag",
           parseNatField j "off", parseNatField j "size") with
    | (.ok aid, .ok hid, .ok nt, .ok pt, .ok off, .ok sz) =>
      if let .error msg := checkLiveAlloc mutant mem aid then
        return .error msg
      match mutant with
      | .rawNewTag =>
        -- Planted mutant: allocates a fresh `reservedIM` child tag instead of
        -- inheriting `parentTag`.
        match miriReborrowTag mem st none aid nt pt .reservedIM .reservedIM
            off sz with
        | .ok st' => return .ok (mem, st', rawMap ++ [(hid, nt)])
        | .err _ err => return .error (mapTbError mem err)
      | _ => return .ok (mem, st, rawMap)
    | _ => return .error "BAD_TRACE:raw_inherit"
  | "access" =>
    match (parseNatField j "alloc_id", parseNatField j "tag",
           parseStrField j "access_kind", parseNatField j "off",
           parseNatField j "size") with
    | (.ok aid, .ok rawTag, .ok akStr, .ok off, .ok sz) =>
      if let .error msg := checkLiveAlloc mutant mem aid then
        return .error msg
      if (miriFindAllocTree? aid st.allocTrees).isNone then
        return .error s!"TRACE_ERR:missingTree:{aid}"
      let tag := match mutant with
        | .rawNewTag =>
          match (parseNatField j "raw_handle_id").toOption with
          | some hid => (lookupRawTag rawMap hid).getD rawTag
          | none => rawTag
        | _ => rawTag
      let ak ← match parseAccessKind akStr with
        | .ok k => pure k
        | .error e => return .error s!"BAD_TRACE:{e}"
      match miriPerformRangedAccess st aid tag off sz ak
          .visitChildrenOfAccessed with
      | .ok st' => return .ok (mem, st', rawMap)
      | .err _ err => return .error (mapTbError mem err)
    | _ => return .error "BAD_TRACE:access"
  | "exit_frame" =>
    match parseNatField j "frame_id" with
    | .ok fid =>
      match mutant with
      | .dropProtector => return .ok (mem, st, rawMap)
      | _ =>
        match miriExitCallFrame mem st fid with
        | .ok st' => return .ok (mem, st', rawMap)
        | .err _ err => return .error (mapTbError mem err)
    | .error e => return .error s!"BAD_TRACE:{e}"
  | "dealloc" =>
    match (parseNatField j "alloc_id", parseNatField j "tag") with
    | (.ok aid, .ok tag) =>
      if let .error msg := checkLiveAlloc mutant mem aid then
        return .error msg
      match deallocCheckAndMark mem st aid tag with
      | .ok (mem', st') => return .ok (mem', st', rawMap)
      | .error msg => return .error msg
    | _ => return .error "BAD_TRACE:dealloc"
  | other => return .error s!"BAD_TRACE:unknown_op:{other}"

def parseMutantArg (s : String) : Except String ShadowMutant :=
  match s with
  | "none" => .ok .none
  | "raw_new_tag" => .ok .rawNewTag
  | "drop_protector" => .ok .dropProtector
  | "skip_freeze_check" => .ok .skipFreezeCheck
  | other => .error s!"unknown mutant: {other}"

def main (args : List String) : IO UInt32 := do
  let (tracePath, mutantStr) := match args with
    | [p] => (p, "none")
    | [p, "--mutant", m] => (p, m)
    | _ => ("", "bad")
  if tracePath.isEmpty then
    IO.println "ERR:USAGE: ShadowTbRunner <trace.jsonl> [--mutant none|raw_new_tag|drop_protector|skip_freeze_check]"
    return 2
  let mutant ← match parseMutantArg mutantStr with
    | .ok m => pure m
    | .error e =>
      IO.println s!"ERR:{e}"
      return 2
  let raw ← IO.FS.readFile tracePath
  let mut mem : MemoryState := { nextAllocId := 1, allocations := [] }
  let mut st : MiriTbState := { frames := [], allocTrees := [] }
  let mut rawMap : List (Nat × Nat) := []
  let lines := raw.splitOn "\n"
    |>.map (fun s => (s.replace "\r" "").trimAscii.toString)
    |>.filter (fun l => !l.isEmpty)
  if lines.isEmpty then
    IO.println "TRACE_ERR:empty_trace"
    return 0
  for line in lines do
    let j ← match Json.parse line with
      | .ok j => pure j
      | .error e =>
        IO.println s!"BAD_TRACE:json:{e}"
        return 1
    match ← stepEvent mutant mem st rawMap j with
    | .ok (mem', st', rawMap') =>
      mem := mem'
      st := st'
      rawMap := rawMap'
    | .error msg =>
      IO.println msg
      return 0
  IO.println "OK"
  return 0
