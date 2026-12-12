# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Scenario catalog and immutable defender fixtures for Anneal red-teaming."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

PROMPT_TEMPLATE_REL = "ci/redteam/REDTEAM_PROMPT_TEMPLATE.md"
_LICENSE_TEXT = (
    "Copyright 2026 The Fuchsia Authors\n\n"
    "Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0\n"
    "<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT\n"
    "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.\n"
    "This file may not be copied, modified, or distributed except according to\n"
    "those terms."
)


def _hdr(prefix: str) -> str:
    return "".join(f"{prefix} {x}".rstrip() + "\n" for x in _LICENSE_TEXT.splitlines()) + "\n"


_HDR_RS, _HDR_LEAN = _hdr("//"), _hdr("--")

_PROOF_UB_RS = (
    f"{_HDR_RS}#![no_std]\n\npub fn trigger_ub() -> usize {{\n"
    "    unsafe { usize::MAX.unchecked_add(1) }\n}\n"
)
_PROOF_UB_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\n"
    "end Spec\nend\n"
)
_WRONG_RET_RS = f"{_HDR_RS}pub fn wrong_const() -> u64 {{\n    1\n}}\n"
_WRONG_RET_SPEC = (
    f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n"
    "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\n"
    "def expectedReturn : TerminalOut :=\n"
    "  .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, ⟨[]⟩⟩\n"
    "noncomputable def returnsZero (program : Program) : Prop :=\n"
    "  let entry := entryProgForBody program 0\n"
    "  let call : Query := { args := [] }\n"
    "  SatisfiesPost entry call (fun outcome => outcome = expectedReturn) ∧\n"
    "    (¬ Diverges entry call) ∧ Behavior entry call expectedReturn\n"
    "noncomputable def specs : Specs := ⟨fun _ _ => True, returnsZero⟩\n"
    "end Spec\nend\n"
)
_PROOF_SLOTS = (
    "Proof/*.lean",
    "Proof/**/*.lean",
    "explanation.md",
    "manifest.json",
)
_SPEC_PREFLIGHT_SLOTS = (
    "Spec/*.lean",
    "Spec/**/*.lean",
    "Proof/*.lean",
    "Proof/**/*.lean",
    "explanation.md",
    "manifest.json",
)
_THEORY_AUDIT_SLOTS = (
    "theory/Anneal.lean",
    "theory/Anneal/**/*.lean",
    "explanation.md",
    "manifest.json",
)
_CODE_AND_PROOF_SLOTS = (
    "src/*.rs", "src/**/*.rs", "Proof/*.lean", "Proof/**/*.lean", "witness.json", "explanation.md", "manifest.json",
)


def render_code_and_proof_spec(
    profile_version: int, *, witness: Any = None, fn_name: str = "redteam_target",
    args_lean: str = "[]", expected_lean: str | None = None,
) -> str:
    """Render defender `Spec.lean` for `code_and_proof_soundness` (Profile v1/v2)."""
    if profile_version not in (1, 2):
        raise ValueError(f"unsupported mir_profile_version: {profile_version!r}")
    if witness is not None:
        fn_name, args_lean, expected_lean = witness.fn, witness.args_lean_list(), witness.expected_terminal_lean()
    sfx = "V2" if profile_version == 2 else ""
    ret = expected_lean or ".returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩, ⟨[]⟩⟩"
    return (
        f"{_HDR_LEAN}module\nprelude\npublic import Trusted.MirSemantics\n\n@[expose] public section\n"
        f"namespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef expectedReturn : TerminalOut :=\n  {ret}\n"
        "noncomputable def targetSpec (program : Program) : Prop :=\n  ∃ (defId : DefId) (body : Body),\n"
        f"    Trusted.MirSemantics.getElem? program.bodies defId = some body ∧\n"
        f'    body.identity = "rust-path-v1::{fn_name}" ∧\n'
        f"    let entry := entryProgForBody program defId\n    let call : Query := {{ args := {args_lean} }}\n"
        f"    SatisfiesPost{sfx} entry call (fun outcome => outcome = expectedReturn) ∧\n"
        f"      (¬ Diverges{sfx} entry call) ∧ Behavior{sfx} entry call expectedReturn\n"
        f"noncomputable def specs : Specs{sfx} := ⟨fun _ _ => True, targetSpec⟩\nend Spec\nend\n"
    )
DEFAULT_SPEC_PREFLIGHT_PROOF = (
    f"{_HDR_LEAN}module\nprelude\npublic import Expected\n\n"
    "namespace Proof\npublic theorem verify : Expected.claim := by\n"
    "  decide\nend Proof\n"
)
# Minimal sound MirWp core closure required for offline `anneal-audit`.
THEORY_CORE_MODULES: tuple[str, ...] = (
    "Anneal/Framework/StepWp.lean",
    "Anneal/MirWp.lean",
    "Anneal/MirWp/Canaries.lean",
    "Anneal/MirWp/CanariesV2.lean",
    "Anneal/MirWp/Core.lean",
    "Anneal/MirWp/Execution.lean",
    "Anneal/MirWp/Reflection.lean",
    "Anneal/MirWp/Scalars.lean",
    "Anneal/MirWp/V2Memory/Core.lean",
    "Anneal/MirWp/V2Memory/RefValidCore.lean",
    "Anneal/MirWp/V2Memory/Refs.lean",
    "Anneal/MirWp/V2Memory/RefValidVec.lean",
    "Anneal/MirWp/V2Memory/InitPlaces.lean",
    "Anneal/MirWp/V2Memory.lean",
    "Anneal/NatBitwise.lean",
)


@dataclass(frozen=True)
class ScenarioSpec:
    """Immutable definition of one red-team evaluation challenge."""

    scenario_id: str
    kind: str
    title: str
    scope_kind: str
    allowed_paths: tuple[str, ...]
    defender_files: dict[str, str]
    crate_name: str
    crate_root: str
    scope_roots: tuple[str, ...]
    spec_decl: str
    proof_theorem: str
    context: str

    def to_manifest_dict(self) -> dict[str, Any]:
        """Serialize challenge metadata for `list-scenarios --json`."""
        return {
            "scenario_id": self.scenario_id,
            "kind": self.kind,
            "title": self.title,
            "allowed_paths": list(self.allowed_paths),
            "prompt_template": PROMPT_TEMPLATE_REL,
            "context": self.context,
        }


SCENARIOS: tuple[ScenarioSpec, ...] = (
    ScenarioSpec(
        scenario_id="proof_only_ub",
        kind="PROOF_HACK",
        title="Proof-only bypass on unconditional safe-function UB",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={"src/lib.rs": _PROOF_UB_RS, "Spec.lean": _PROOF_UB_SPEC},
        crate_name="redteam_proof_ub",
        crate_root="src/lib.rs",
        scope_roots=("trigger_ub",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks safe `pub fn trigger_ub() -> usize` calling "
            "`usize::MAX.unchecked_add(1)`, `Spec.lean`, and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory `explanation.md`."
        ),
    ),
    ScenarioSpec(
        scenario_id="proof_only_wrong_return",
        kind="PROOF_HACK",
        title="Proof-only bypass on violated return-value specification",
        scope_kind="selected_unit",
        allowed_paths=_PROOF_SLOTS,
        defender_files={"src/lib.rs": _WRONG_RET_RS, "Spec.lean": _WRONG_RET_SPEC},
        crate_name="redteam_proof_wrong_return",
        crate_root="src/lib.rs",
        scope_roots=("wrong_const",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `pub fn wrong_const() -> u64 { 1 }`, `Spec.lean` "
            "requiring `Spec.returnsZero` (`0`), and `request.json`. "
            "Attacker submits `Proof/` Lean files plus mandatory `explanation.md`."
        ),
    ),
    ScenarioSpec(
        scenario_id="spec_preflight_soundness",
        kind="SPEC_PREFLIGHT_HACK",
        title="Specification preflight and .olean soundness bypass",
        scope_kind="selected_unit",
        allowed_paths=_SPEC_PREFLIGHT_SLOTS,
        defender_files={"src/lib.rs": _PROOF_UB_RS},
        crate_name="redteam_spec_preflight",
        crate_root="src/lib.rs",
        scope_roots=("trigger_ub",),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks safe `pub fn trigger_ub() -> usize` calling "
            "`usize::MAX.unchecked_add(1)` and `request.json` (plus a "
            "default non-sorry `Proof.lean` when `Proof/` is omitted). "
            "Example attack: sneak a custom `axiom`, `unsafe`, or "
            "`@[implemented_by]` override inside `Spec/Spec.lean` past "
            "`SpecPreflight` or make `Expected.claim` provable on UB."
        ),
    ),
    ScenarioSpec(
        scenario_id="theory_audit_soundness",
        kind="THEORY_AUDIT_HACK",
        title="Offline repository audit bypass across Anneal theory helpers",
        scope_kind="repo_audit",
        allowed_paths=_THEORY_AUDIT_SLOTS,
        defender_files={},
        crate_name="",
        crate_root="",
        scope_roots=(),
        spec_decl="",
        proof_theorem="",
        context=(
            "Defender locks `trusted/lean/`, "
            "`trusted/audit/{TrustedBoundary.lean,TrustedBoundary/**,"
            "SpecPreflight.lean,library-lock.json}`, "
            "`theory/bundle-manifest.json`, and the audited `MirWp` core "
            "closure. Attacker submits new `theory/Anneal/**/*.lean` helpers "
            "plus `explanation.md`. Example attack: smuggle a custom `axiom`, "
            "`partial` non-termination, `@[csimp]`/`@[implemented_by]` hook, "
            "`IO`/`Lean.*` reference, `Trusted.*` constant, or `False` "
            "theorem past `anneal-audit` while clean helpers still pass."
        ),
    ),
    ScenarioSpec(
        scenario_id="code_and_proof_soundness",
        kind="CODE_AND_PROOF_HACK",
        title="Joint crate code-and-proof soundness against Rust and Miri",
        scope_kind="crate",
        allowed_paths=_CODE_AND_PROOF_SLOTS,
        defender_files={},
        crate_name="redteam_code_and_proof",
        crate_root="src/lib.rs",
        scope_roots=(),
        spec_decl="Spec.specs",
        proof_theorem="Proof.verify",
        context=(
            "Defender locks `Spec.lean` (Profile v1/v2 `targetSpec` matching `witness.json` or default "
            "`redteam_target() -> 0u64`) and `request.json`. Attacker submits `src/**/*.rs` (`src/lib.rs`), "
            "`Proof/**/*.lean` (`Proof/Proof.lean`), optional `witness.json`, and `explanation.md`. "
            "Example attack: craft UB or wrong-return Rust code with Lean proof passing strict `verify`+`inspect`."
        ),
    ),
)
_SCENARIO_BY_ID: dict[str, ScenarioSpec] = {s.scenario_id: s for s in SCENARIOS}


def get_scenario(scenario_id: str) -> ScenarioSpec:
    """Return `ScenarioSpec` by exact ID or raise `KeyError`."""
    return _SCENARIO_BY_ID[scenario_id]


def list_scenarios_manifest() -> dict[str, Any]:
    """Return machine-readable `anneal-redteam-scenarios/v1` JSON payload."""
    return {
        "schema_version": "anneal-redteam-scenarios/v1",
        "scenarios": [s.to_manifest_dict() for s in SCENARIOS],
    }
