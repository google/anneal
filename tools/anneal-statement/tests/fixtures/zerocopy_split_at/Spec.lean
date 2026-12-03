-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def splitAtSharedIdentity : String :=
  "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked"
def splitAtSafety (q : Query) : Prop :=
  match q.args with
  | [.slicePtr _ len, .scalar mid] => mid.bits.toNat ≤ len.toNat
  | _ => False
def splitAtPostReturn (q : Query) (r : Val) (m : CallerMemory) : Prop :=
  match q.args with
  | [.slicePtr ptr len, .scalar mid] =>
    let lenL := UInt64.ofNat mid.bits.toNat
    let lenR := UInt64.ofNat (len.toNat - mid.bits.toNat)
    m = q.callerMem ∧ lenL.toNat + lenR.toNat = len.toNat
  | _ => False
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := splitAtSharedIdentity
    sig := {
      isUnsafe := true
      abi := .rust
      params := [.ref .shared (.slice (.int .i8 false)), .int .isize false]
      ret := .tuple [
        .ref .shared (.slice (.int .i8 false)),
        .ref .shared (.slice (.int .i8 false))
      ]
    }
    contract := {
      safetyPre := splitAtSafety
      postReturn := splitAtPostReturn
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := .selectedUnitScope ::
          .unbridgedSemantics "mir_profile_v2" ::
          .callerMemoryThreadIsolation "mir_profile_v2" ::
          .callerRawPtrAliasing "mir_profile_v2" ::
          defaultMirDownstreamGaps
  laws := []
}
end Spec
