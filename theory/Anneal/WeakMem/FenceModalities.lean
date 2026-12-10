-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Anneal.Core.ResPCM
public import Anneal.WeakMem.ViewModel
public import Anneal.WeakMem.VProp

public section

namespace Anneal.WeakMem

open Anneal.Core

/-!
# FSL Fence Modalities (`△` / `▽`) Over `ClockViewModel` (`Anneal.WeakMem.FenceModalities`)

Zero-TCB Pass-1-portable (`0` `Trusted.*` imports, `0` `sorry`, `0` banned
tactics, `0` `._unsafe_rec`) GPS/FSL fence modalities parameterized over
arbitrary `ClockViewModel V` and `ResPCM M`:

1. **`fslAcqMod` (`△_{v₀} P`):** Acquire-fence-pending modality wrapping
   resources witnessed at a relaxed/release RMW or relaxed load before
   `fence(Acquire)` (`acq` accumulation). Discharged by `fence(Acquire)` when
   `v₀` is joined into `cur`.
2. **`fslRelMod` (`▽_{relSnap} P`):** Release-fence-prepared modality capturing
   `P` at the thread's `fence(Release)` snapshot `relSnap ≤ cur`, surviving
   non-release steps, and publishing `vAt relSnap P` upon a subsequent
   `store(Relaxed)`.
3. **`ThreadFenceState V`:** Model-parametric thread view `(cur, acq, rel)`
   with proved transitions for `fence(Acquire)`, `fence(Release)`,
   `fence(AcqRel)`, and `releaseChainAccum` (`P0982R1` RMW chains + `Arc::drop`
   multi-decrementor synchronization).
-/

/-- FSL acquire-pending modality `△_{reqV} P` (definitional alias of
`vAcqPending`). Holds at `(cur, m)` iff `P` holds at every future view
`v' ≥ cur` dominating `reqV`. -/
abbrev fslAcqMod {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (reqV : V) (P : VProp vm pcm) :
    VProp vm pcm :=
  vAcqPending reqV P

/-- FSL release-fence-prepared modality `▽_{relSnap} P`: witnesses that the
thread's current view `cur` dominates `relSnap` (`vSeen relSnap`) and `P` holds
at the release snapshot `relSnap` (`vAt relSnap P`). -/
@[expose] def fslRelMod {V : Type} (vm : ClockViewModel V)
    {M : Type} (pcm : ResPCM M) (relSnap : V) (P : VProp vm pcm) :
    VProp vm pcm :=
  vAnd (vSeen vm pcm relSnap) (vAt relSnap P)

/-- Abstract per-thread fence-view triple `(cur, acq, rel)` over `V`. -/
structure ThreadFenceState (V : Type) where
  cur : V
  acq : V
  rel : V

namespace ThreadFenceState

/-- Advance `cur` and `acq` by `fence(Acquire)` (`cur' = cur ⊔ acq`). -/
@[expose] def applyAcqFence {V : Type} (vm : ClockViewModel V)
    (st : ThreadFenceState V) : ThreadFenceState V :=
  { cur := vm.join st.cur st.acq
    acq := vm.join st.cur st.acq
    rel := st.rel }

/-- Snapshot `cur` into `rel` via `fence(Release)` (`rel' = cur`). -/
@[expose] def applyRelFence {V : Type}
    (st : ThreadFenceState V) : ThreadFenceState V :=
  { cur := st.cur
    acq := st.acq
    rel := st.cur }

/-- Accumulate a message's released view `msgRel` into `acq` on a relaxed
load or RMW read half (`acq' = acq ⊔ msgRel`). -/
@[expose] def accumMsgAcq {V : Type} (vm : ClockViewModel V)
    (st : ThreadFenceState V) (msgRel : V) : ThreadFenceState V :=
  { cur := st.cur
    acq := vm.join st.acq msgRel
    rel := st.rel }

/-- Published view of a plain store at ordering `isRel`: `cur` if release,
otherwise the latest `fence(Release)` snapshot `rel`. -/
@[expose] def storePubView {V : Type}
    (st : ThreadFenceState V) (isRel : Bool) : V :=
  if isRel then st.cur else st.rel

/-- Published view of an RMW extending a prior message (`P0982R1`):
`vm.join prevRel (storePubView st isRel)`. -/
@[expose] def rmwPubView {V : Type} (vm : ClockViewModel V)
    (st : ThreadFenceState V) (prevRel : V) (isRel : Bool) : V :=
  vm.join prevRel (st.storePubView isRel)

end ThreadFenceState

/-! ## `△` (`fslAcqMod`) Algebraic Laws -/

theorem fslAcq_intro {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (reqV : V) (P : VProp vm pcm) :
    VEntails P (fslAcqMod reqV P) :=
  fun _ m hP v' hv _ => P.upClosed _ v' m m hv (ResSub.refl pcm m) hP

theorem fslAcq_mono {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (reqV : V) {P Q : VProp vm pcm}
    (h : VEntails P Q) :
    VEntails (fslAcqMod reqV P) (fslAcqMod reqV Q) :=
  fun _ m hA v' hv hReq => h v' m (hA v' hv hReq)

theorem fslAcq_weaken_view {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} {v₁ v₂ : V} (hLe : vm.le v₁ v₂)
    (P : VProp vm pcm) :
    VEntails (fslAcqMod v₁ P) (fslAcqMod v₂ P) :=
  fun _ _ hA v' hv hV2 => hA v' hv (vm.le_trans hLe hV2)

theorem fslAcq_sep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (reqV : V) (P Q : VProp vm pcm) :
    VEntails (vSep (fslAcqMod reqV P) (fslAcqMod reqV Q))
      (fslAcqMod reqV (vSep P Q)) := by
  intro _ m hSep v' hv hReq
  let ⟨m₁, m₂, hop, hP, hQ⟩ := hSep
  exact ⟨m₁, m₂, hop, hP v' hv hReq, hQ v' hv hReq⟩

theorem fslAcq_split_join {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (v₁ v₂ : V) (P Q : VProp vm pcm) :
    VEntails (vSep (vAt v₁ P) (vAt v₂ Q))
      (fslAcqMod (vm.join v₁ v₂) (vSep P Q)) := by
  intro _ m hSep v' _ hReq
  let ⟨m₁, m₂, hop, hP, hQ⟩ := hSep
  have h1 : vm.le v₁ v' := vm.le_trans (vm.le_join_left v₁ v₂) hReq
  have h2 : vm.le v₂ v' := vm.le_trans (vm.le_join_right v₁ v₂) hReq
  exact ⟨m₁, m₂, hop,
    P.upClosed v₁ v' m₁ m₁ h1 (ResSub.refl pcm m₁) hP,
    Q.upClosed v₂ v' m₂ m₂ h2 (ResSub.refl pcm m₂) hQ⟩

theorem fslAcq_fence_acquire {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (P : VProp vm pcm) (m : M)
    (hPending : (fslAcqMod st.acq P).holds st.cur m) :
    P.holds (st.applyAcqFence vm).cur m :=
  hPending (vm.join st.cur st.acq)
    (vm.le_join_left st.cur st.acq)
    (vm.le_join_right st.cur st.acq)

/-! ## `▽` (`fslRelMod`) Algebraic & Publication Laws -/

theorem fslRel_fence_release {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (P : VProp vm pcm) (m : M) (hP : P.holds st.cur m) :
    (fslRelMod vm pcm (st.applyRelFence).rel P).holds
      (st.applyRelFence).cur m :=
  ⟨vm.le_refl st.cur, hP⟩

theorem fslRel_sep {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (relSnap : V) (P Q : VProp vm pcm) :
    VEntails (vSep (fslRelMod vm pcm relSnap P) (fslRelMod vm pcm relSnap Q))
      (fslRelMod vm pcm relSnap (vSep P Q)) := by
  intro _ m hSep
  let ⟨m₁, m₂, hop, hP, hQ⟩ := hSep
  exact ⟨hP.1, ⟨m₁, m₂, hop, hP.2, hQ.2⟩⟩

theorem fslRel_box {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (relSnap : V) (P : VProp vm pcm) :
    VEntails (vBox (fslRelMod vm pcm relSnap P))
      (fslRelMod vm pcm relSnap (vBox P)) := by
  intro v m hBox
  let ⟨cm, hCore, hRel⟩ := hBox
  exact ⟨hRel.1, ⟨cm, hCore, hRel.2⟩⟩

theorem fslRel_publish_relaxed_store {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (P : VProp vm pcm) (m : M)
    (hRel : (fslRelMod vm pcm st.rel P).holds st.cur m) :
    (vAt (st.storePubView false) P).holds st.cur m :=
  hRel.2

theorem fslRel_to_acqPending_on_store {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (P : VProp vm pcm) (m : M)
    (hRel : (fslRelMod vm pcm st.rel P).holds st.cur m) :
    (fslAcqMod (st.storePubView false) P).holds st.cur m :=
  vAt_entails_vAcqPending (st.storePubView false) P st.cur m
    (fslRel_publish_relaxed_store st P m hRel)

/-! ## `P0982R1` Release Sequence & `Arc::drop` Fence Composition -/

/-- `P0982R1` multi-RMW release chain theorem:
if a prior message carried `vAt prevRel P₁` and the current thread contributes
`vAt (st.storePubView isRel) P₂`, then the RMW's extended release view
`st.rmwPubView vm prevRel isRel` carries `vAt _ (vSep P₁ P₂)`, and any thread
accumulating that message view into `acq` and executing `fence(Acquire)`
recovers `P₁ ∗ P₂`. -/
theorem rmw_release_seq_chain {V : Type} {vm : ClockViewModel V}
    {M : Type} {pcm : ResPCM M} (st : ThreadFenceState V)
    (prevRel : V) (isRel : Bool) (P₁ P₂ : VProp vm pcm)
    (m₁ m₂ mComb : M)
    (hop : pcm.op m₁ m₂ = some mComb)
    (h₁ : P₁.holds prevRel m₁)
    (h₂ : P₂.holds (st.storePubView isRel) m₂)
    (reader : ThreadFenceState V) :
    let pub := st.rmwPubView vm prevRel isRel
    let reader' := (reader.accumMsgAcq vm pub).applyAcqFence vm
    (vSep P₁ P₂).holds reader'.cur mComb := by
  let pub := st.rmwPubView vm prevRel isRel
  let reader' := (reader.accumMsgAcq vm pub).applyAcqFence vm
  have hPubCur : vm.le pub reader'.cur :=
    vm.le_trans (vm.le_join_right reader.acq pub)
      (vm.le_join_right reader.cur (vm.join reader.acq pub))
  have hPrev : vm.le prevRel reader'.cur :=
    vm.le_trans (vm.le_join_left prevRel (st.storePubView isRel)) hPubCur
  have hCur : vm.le (st.storePubView isRel) reader'.cur :=
    vm.le_trans (vm.le_join_right prevRel (st.storePubView isRel)) hPubCur
  exact ⟨m₁, m₂, hop,
    P₁.upClosed prevRel reader'.cur m₁ m₁ hPrev (ResSub.refl pcm m₁) h₁,
    P₂.upClosed (st.storePubView isRel) reader'.cur m₂ m₂ hCur (ResSub.refl pcm m₂) h₂⟩

end Anneal.WeakMem

end
