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

@[expose] public section
namespace Experimental.IsaGenericLiveJit.IsaCore

/-- Closed architectural fault classification across x86-64, RISC-V, and
AArch64. -/
inductive FaultKind where
  | ud
  | gp0
  | constrainedUnpredictable
  | unaligned
  | unsupported
  deriving DecidableEq

/-- Single-step execution outcome for an instruction transition. -/
inductive StepOutcome (State : Type) where
  | step (next : State)
  | trap (code : Nat)
  | halted (ret : UInt64)
  | fault (kind : FaultKind)
  deriving DecidableEq

/-- Result of decoding one instruction from an opaque byte prefix. -/
inductive DecodeResult (Insn : Type) where
  | ok (insn : Insn) (len : Nat)
  | fault (kind : FaultKind)
  deriving DecidableEq

/-- Architectural memory ordering tags consumed by sequential and weak-memory
models. -/
inductive MemOrd where
  | plain
  | acquire
  | release
  | acqRel
  | seqCst
  deriving DecidableEq

/-- Concrete recorded memory/system event emitted during instruction
execution. -/
inductive AccessEvent where
  | readMem (addr : UInt64) (width : Nat) (val : UInt64) (ord : MemOrd)
  | writeMem (addr : UInt64) (width : Nat) (val : UInt64) (ord : MemOrd)
  | lrRead (addr : UInt64) (width : Nat) (val : UInt64) (ord : MemOrd)
  | scWrite (addr : UInt64) (width : Nat) (val : UInt64) (ok : Bool) (ord : MemOrd)
  | atomicRmw (addr : UInt64) (width : Nat) (oldVal newVal : UInt64) (ord : MemOrd)
  | ifetch (pc : UInt64) (word : UInt32)
  | barrier (ord : MemOrd)
  | tlbOp (asid : UInt16) (vaddr : UInt64)
  | cacheOp (addr : UInt64)
  | xret (privLevel : Nat)
  | mmioRead (addr : UInt64) (width : Nat) (val : UInt64)
  deriving DecidableEq

/-- Microarchitectural / timing leakage observation channels for
constant-time contracts. -/
inductive LeakObs where
  | branchPc (pc : UInt64)
  | memAddr (addr : UInt64)
  | varTimeOp
  deriving DecidableEq

end Experimental.IsaGenericLiveJit.IsaCore
