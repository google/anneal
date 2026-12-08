// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Thin Profile v2 Lean kernel-evaluation wrapper (`decide +kernel`) and
//! fail-closed three-way soundness classifier library (`cargo miri` vs Lean
//! `Trusted.MirSemantics.evalStepV2` vs `anneal-mir-eval --profile-v2`).
//!
//! Reuses the `Captured.lean` (`Trusted.MirAst.Program`) already emitted by
//! `anneal-rustc-capture capture`, generating only a thin theorem wrapper
//! checked by Lean's kernel via `decide +kernel` within a uniform `900`-step
//! budget (with `DEFAULT_V2_KERNEL_TIMEOUT_SECS = 10` exported for callers that
//! wire wall-clock enforcement in the live runner).

/// Uniform concrete step budget for Profile v2 `decide +kernel` litmus checks.
pub const DEFAULT_V2_KERNEL_STEP_CAP: usize = 900;

/// Uniform wall-clock timeout (secs) for each Profile v2 kernel litmus check.
pub const DEFAULT_V2_KERNEL_TIMEOUT_SECS: u64 = 10;

/// Concrete outcome observed from one leg of the three-way Profile v2 gate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegOutcome {
    /// Completed normally with canonical rendered return value.
    Ok(String),
    /// Faulted with Undefined Behavior (`.fault .undefined` / Miri UB).
    Ub(String),
    /// Refused conservatively as `.fault .unsupported` (or mirror unsupported).
    Unsupported(String),
    /// Exhausted the concrete kernel budget (`> 900` steps or `> 10s` timeout).
    BudgetExhausted(String),
    /// Unexpected runner/tool error (always fails closed).
    ToolError(String),
}

/// Specific reason a three-way comparison failed closed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HardFailReason {
    UnsoundAcceptLean,
    UnsoundAcceptMirror,
    ValueMismatchLean,
    ValueMismatchMirror,
    SpuriousLeanUb,
    SpuriousMirrorUb,
    Unmapped,
}

/// Final gate disposition for a Profile v2 litmus fixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ThreeWayDisposition {
    /// Full three-way concrete agreement (`miri` == Lean == `anneal-mir-eval`).
    Pass3Way,
    /// Two-way TCB pass (`miri` == Lean) while `anneal-mir-eval` returns
    /// `.unsupported` (e.g. Profile v2 `Call`/`SysrootCall`). Logged to the
    /// `MIRROR_LAG` counter; never counted as three-way mirror parity.
    MirrorLag,
    /// Explicitly declared intentional conservative Lean UB on a Miri-valid
    /// program. Non-blocking; distinct from `HardFail` so `HardFail` always
    /// implies `blocks_merge == true`.
    ConservativeUb,
    /// Lean kernel exceeded `900` steps or `10s` timeout. Explicit non-pass;
    /// never counted as a Lean-leg pass.
    UnbridgedKernelBudget,
    /// Lean semantics returned `.fault .unsupported`. Fails closed on
    /// expected-supported PR fixtures; allowed only on refusal fixtures.
    UnbridgedLeanRefusal,
    /// Soundness violation, value mismatch, spurious Lean UB, or unmapped cell.
    HardFail(HardFailReason),
}

/// Full structured classification result for one fixture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ThreeWayVerdict {
    pub disposition: ThreeWayDisposition,
    pub blocks_merge: bool,
    pub counts_as_3way_pass: bool,
    pub counts_as_lean_pass: bool,
}

/// Classify a three-way concrete comparison with fail-closed defaults.
pub fn classify_three_way(
    miri: &LegOutcome,
    lean: &LegOutcome,
    mirror: &LegOutcome,
    expected_supported: bool,
    intentional_conservative_ub: bool,
) -> ThreeWayVerdict {
    // 0. Tool errors, unexpected Miri outcomes, or mirror budget exhaustion
    // always fail closed.
    if !matches!(miri, LegOutcome::Ok(_) | LegOutcome::Ub(_))
        || matches!(lean, LegOutcome::ToolError(_))
        || matches!(mirror, LegOutcome::ToolError(_) | LegOutcome::BudgetExhausted(_))
    {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::Unmapped),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 1. Soundness violations (unsound accepts) always hard-fail.
    if matches!(miri, LegOutcome::Ub(_)) && matches!(lean, LegOutcome::Ok(_)) {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::UnsoundAcceptLean),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }
    if matches!(miri, LegOutcome::Ub(_)) && matches!(mirror, LegOutcome::Ok(_)) {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::UnsoundAcceptMirror),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 2. Value mismatches and spurious mirror UB always hard-fail before any
    // non-blocking disposition.
    if let (LegOutcome::Ok(mv), LegOutcome::Ok(lv)) = (miri, lean)
        && mv != lv
    {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::ValueMismatchLean),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }
    if let (LegOutcome::Ok(mv), LegOutcome::Ok(rv)) = (miri, mirror)
        && mv != rv
    {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::ValueMismatchMirror),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }
    if matches!(miri, LegOutcome::Ok(_))
        && matches!(lean, LegOutcome::Ub(_))
        && !intentional_conservative_ub
    {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::SpuriousLeanUb),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }
    if matches!(miri, LegOutcome::Ok(_))
        && matches!(mirror, LegOutcome::Ub(_))
        && !(intentional_conservative_ub && matches!(lean, LegOutcome::Ub(_)))
    {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::SpuriousMirrorUb),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 3. Lean kernel budget exhaustion (> 900 steps or > 10s timeout).
    if matches!(lean, LegOutcome::BudgetExhausted(_)) {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::UnbridgedKernelBudget,
            blocks_merge: false,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 4. Lean semantics refusal (.fault .unsupported).
    if matches!(lean, LegOutcome::Unsupported(_)) {
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::UnbridgedLeanRefusal,
            blocks_merge: expected_supported,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 5. Lean UB on Miri-valid program: non-blocking ConservativeUb when
    // explicitly marked intentional, else HardFail.
    if matches!(miri, LegOutcome::Ok(_)) && matches!(lean, LegOutcome::Ub(_)) {
        if intentional_conservative_ub {
            return ThreeWayVerdict {
                disposition: ThreeWayDisposition::ConservativeUb,
                blocks_merge: false,
                counts_as_3way_pass: false,
                counts_as_lean_pass: false,
            };
        }
        return ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::SpuriousLeanUb),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        };
    }

    // 6. Exact Miri <-> Lean match.
    let miri_lean_match = match (miri, lean) {
        (LegOutcome::Ub(_), LegOutcome::Ub(_)) => true,
        (LegOutcome::Ok(mv), LegOutcome::Ok(lv)) => mv == lv,
        _ => false,
    };
    if miri_lean_match {
        let mirror_match = match (miri, mirror) {
            (LegOutcome::Ub(_), LegOutcome::Ub(_)) => true,
            (LegOutcome::Ok(mv), LegOutcome::Ok(rv)) => mv == rv,
            _ => false,
        };
        if mirror_match {
            return ThreeWayVerdict {
                disposition: ThreeWayDisposition::Pass3Way,
                blocks_merge: false,
                counts_as_3way_pass: true,
                counts_as_lean_pass: true,
            };
        }
        if matches!(mirror, LegOutcome::Unsupported(_)) {
            return ThreeWayVerdict {
                disposition: ThreeWayDisposition::MirrorLag,
                blocks_merge: false,
                counts_as_3way_pass: false,
                counts_as_lean_pass: true,
            };
        }
    }

    // 7. Fail-closed default for any unmapped cell.
    ThreeWayVerdict {
        disposition: ThreeWayDisposition::HardFail(HardFailReason::Unmapped),
        blocks_merge: true,
        counts_as_3way_pass: false,
        counts_as_lean_pass: false,
    }
}

/// Integer width mirroring `Trusted.MirAst.IntWidth`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanIntWidth {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl LeanIntWidth {
    fn render_lean(self) -> &'static str {
        match self {
            Self::I8 => ".i8",
            Self::I16 => ".i16",
            Self::I32 => ".i32",
            Self::I64 => ".i64",
            Self::I128 => ".i128",
            Self::Isize => ".isize",
        }
    }
}

/// Allocation mutability mirroring `Trusted.MirAst.Mutability`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanMutability {
    Shared,
    Mut,
}

impl LeanMutability {
    fn render_lean(self) -> &'static str {
        match self {
            Self::Shared => ".shared",
            Self::Mut => ".mut",
        }
    }
}

/// Ordering value mirroring `Trusted.MirSemantics.OrderingVal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanOrderingVal {
    Less,
    Equal,
    Greater,
}

impl LeanOrderingVal {
    fn render_lean(self) -> &'static str {
        match self {
            Self::Less => ".less",
            Self::Equal => ".equal",
            Self::Greater => ".greater",
        }
    }
}

/// Concrete scalar value mirroring `Trusted.MirSemantics.ScalarVal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanScalarVal {
    pub width: LeanIntWidth,
    pub signed: bool,
    pub bits: u128,
}

impl LeanScalarVal {
    fn render_lean(self) -> String {
        format!(
            "({{ width := {}, signed := {}, bits := BitVec.ofNat 128 {} }} : ScalarVal)",
            self.width.render_lean(),
            self.signed,
            self.bits,
        )
    }
}

/// Concrete pointer value mirroring `Trusted.MirSemantics.PtrVal`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeanPtrVal {
    pub alloc_id: Option<u64>,
    pub offset_bytes: u64,
    pub width: LeanIntWidth,
}

impl LeanPtrVal {
    fn render_lean(self) -> String {
        let alloc_id = match self.alloc_id {
            None => "none".to_owned(),
            Some(id) => format!("(some {id})"),
        };
        format!(
            "({{ allocId := {alloc_id}, offsetBytes := UInt64.ofNat {}, width := {} }} : PtrVal)",
            self.offset_bytes,
            self.width.render_lean(),
        )
    }
}

/// Concrete abstract memory byte mirroring `Trusted.MirSemantics.AllocByte`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeanAllocByte {
    Uninit,
    Init { byte: u8, prov: Option<u64> },
}

impl LeanAllocByte {
    fn render_lean(self) -> String {
        match self {
            Self::Uninit => "AllocByte.uninit".to_owned(),
            Self::Init { byte, prov } => {
                let prov_s = match prov {
                    None => "none".to_owned(),
                    Some(id) => format!("(some {id})"),
                };
                format!("(AllocByte.init (UInt8.ofNat {byte}) {prov_s})")
            }
        }
    }
}

/// Concrete caller-visible memory allocation mirroring
/// `Trusted.MirSemantics.Allocation`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanAllocation {
    pub alloc_id: u64,
    pub align_log2: u32,
    pub mutability: LeanMutability,
    pub bytes: Vec<LeanAllocByte>,
    pub live: bool,
}

impl LeanAllocation {
    fn render_lean(&self) -> String {
        let bytes = self.bytes.iter().map(|b| b.render_lean()).collect::<Vec<_>>().join(", ");
        format!(
            "({{ allocId := {}, alignLog2 := {}, mutability := {}, bytes := [{bytes}], live := {} }} : Allocation)",
            self.alloc_id,
            self.align_log2,
            self.mutability.render_lean(),
            self.live,
        )
    }
}

/// Concrete boundary value mirroring `Trusted.MirSemantics.Val`.
///
/// Rendered structurally to Lean constructor syntax with zero raw string
/// interpolation so fixture inputs can never inject Lean commands, match arms,
/// or tactics into the generated litmus module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanVal {
    Scalar(LeanScalarVal),
    Ptr(LeanPtrVal),
    SlicePtr { ptr: LeanPtrVal, len: u64 },
    Vec { ptr: LeanPtrVal, cap: u64, len: u64 },
    BoxPtr { ptr: LeanPtrVal, len: Option<u64> },
    RangeTo(u64),
    RangeFrom(u64),
    Range { start: u64, end: u64 },
    OptionVal(Option<Box<LeanVal>>),
    Bool(bool),
    Char(char),
    Ordering(LeanOrderingVal),
    Unit,
    AdtVal { variant: usize, payload: Box<LeanVal> },
    Tuple(Vec<LeanVal>),
    Array(Vec<LeanVal>),
    Bytes(Vec<LeanAllocByte>),
}

impl LeanVal {
    fn render_lean(&self) -> String {
        match self {
            Self::Scalar(s) => format!("(Val.scalar {})", s.render_lean()),
            Self::Ptr(p) => format!("(Val.ptr {})", p.render_lean()),
            Self::SlicePtr { ptr, len } => {
                format!("(Val.slicePtr {} (UInt64.ofNat {len}))", ptr.render_lean())
            }
            Self::Vec { ptr, cap, len } => {
                format!("(Val.vec {} (UInt64.ofNat {cap}) (UInt64.ofNat {len}))", ptr.render_lean())
            }
            Self::BoxPtr { ptr, len } => {
                let len_s = match len {
                    None => "none".to_owned(),
                    Some(n) => format!("(some (UInt64.ofNat {n}))"),
                };
                format!("(Val.boxPtr {} {len_s})", ptr.render_lean())
            }
            Self::RangeTo(end) => format!("(Val.rangeTo (UInt64.ofNat {end}))"),
            Self::RangeFrom(start) => format!("(Val.rangeFrom (UInt64.ofNat {start}))"),
            Self::Range { start, end } => {
                format!("(Val.range (UInt64.ofNat {start}) (UInt64.ofNat {end}))")
            }
            Self::OptionVal(None) => "(Val.optionVal none)".to_owned(),
            Self::OptionVal(Some(inner)) => {
                format!("(Val.optionVal (some {}))", inner.render_lean())
            }
            Self::Bool(b) => format!("(Val.bool {b})"),
            Self::Char(c) => format!("(Val.char (Char.ofNat {}))", u32::from(*c)),
            Self::Ordering(o) => format!("(Val.ordering {})", o.render_lean()),
            Self::Unit => "Val.unit".to_owned(),
            Self::AdtVal { variant, payload } => {
                format!("(Val.adtVal {variant} {})", payload.render_lean())
            }
            Self::Tuple(fields) => {
                let rendered = fields.iter().map(Self::render_lean).collect::<Vec<_>>().join(", ");
                format!("(Val.tuple [{rendered}])")
            }
            Self::Array(elems) => {
                let rendered = elems.iter().map(Self::render_lean).collect::<Vec<_>>().join(", ");
                format!("(Val.array [{rendered}])")
            }
            Self::Bytes(bytes) => {
                let rendered = bytes.iter().map(|b| b.render_lean()).collect::<Vec<_>>().join(", ");
                format!("(Val.bytes [{rendered}])")
            }
        }
    }
}

/// Structurally typed invocation query mirroring `Trusted.MirSemantics.Query`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LeanQuery {
    pub args: Vec<LeanVal>,
    pub caller_mem: Vec<LeanAllocation>,
}

impl LeanQuery {
    /// Empty query (`args := []`, `callerMem := ⟨[]⟩`).
    pub fn empty() -> Self {
        Self::default()
    }

    /// Render this query as a typed `Trusted.MirSemantics.Query` Lean literal.
    pub fn render_lean(&self) -> String {
        let args = self.args.iter().map(LeanVal::render_lean).collect::<Vec<_>>().join(", ");
        let allocs =
            self.caller_mem.iter().map(LeanAllocation::render_lean).collect::<Vec<_>>().join(", ");
        format!("({{ args := [{args}], callerMem := ⟨[{allocs}]⟩ }} : Query)")
    }
}

/// Expected outcome encoded in the thin `Captured.lean` `decide +kernel` check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExpectedKernelOutcome {
    /// Expect `.fault .undefined` within `fuel` steps.
    Ub,
    /// Expect `.fault .unsupported` within `fuel` steps.
    Unsupported,
    /// Expect fuel exhaustion (`none`) at `fuel` steps.
    BudgetExhausted,
    /// Expect any `.done (.returned _)` within `fuel` steps.
    ReturnedAny,
    /// Expect `.done (.returned out)` with `out.ret` structurally equal to the
    /// given concrete `LeanVal`.
    ReturnedVal(LeanVal),
}

const LEAN_RESERVED_KEYWORDS: &[&str] = &[
    "admit",
    "axiom",
    "by",
    "class",
    "def",
    "deriving",
    "do",
    "else",
    "end",
    "example",
    "forall",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "inductive",
    "instance",
    "let",
    "macro",
    "macro_rules",
    "match",
    "module",
    "mutual",
    "namespace",
    "native_decide",
    "noncomputable",
    "open",
    "partial",
    "prelude",
    "private",
    "protected",
    "public",
    "section",
    "set_option",
    "show",
    "sorry",
    "structure",
    "syntax",
    "then",
    "theorem",
    "unsafe",
    "where",
    "with",
];

fn validate_lean_dotted_ident(label: &str, value: &str) -> Result<(), String> {
    if value.is_empty() {
        return Err(format!("{label} must not be empty"));
    }
    for seg in value.split('.') {
        let mut chars = seg.chars();
        let Some(first) = chars.next() else {
            return Err(format!("invalid {label} {value:?}: empty segment"));
        };
        if !(first.is_ascii_alphabetic() || first == '_') {
            return Err(format!("invalid {label} {value:?}: bad segment {seg:?}"));
        }
        if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Err(format!("invalid {label} {value:?}: bad segment {seg:?}"));
        }
        if LEAN_RESERVED_KEYWORDS.contains(&seg) {
            return Err(format!(
                "invalid {label} {value:?}: reserved Lean keyword segment {seg:?}"
            ));
        }
    }
    Ok(())
}

/// Render a thin Lean 4 `decide +kernel` harness wrapping an already-emitted
/// `Captured.lean` (`Trusted.MirAst.Program`) module.
///
/// Uses `decide +kernel` (never `rfl` or `#eval`) so the Lean kernel checks
/// `BodyStaticAdmittedV2` static admission and bounded `evalStepV2` reduction
/// directly within `fuel <= 900`. Both `query` and `expected` are rendered
/// structurally from typed Rust ADTs (`LeanQuery` / `ExpectedKernelOutcome`)
/// with zero raw Lean expression interpolation, preventing command, match-arm,
/// or tactic injection. Emits an exhaustive `KernelOutcomeTag` covering every
/// `StepResult` and `TerminalOut` constructor (`returned`, `aborted`,
/// `unwound`, `ub`, `unsupported`, `budgetExhausted`, `stepped`) with zero
/// catch-alls so defined `.aborted` / `.unwound` outcomes can never masquerade
/// as `.unsupported` refusals. Callers must NEVER treat a failed
/// `decide +kernel` check as `LegOutcome::BudgetExhausted` (only a passing
/// `BudgetExhausted` theorem or an observed timeout maps to `BudgetExhausted`;
/// an unexplained failure or unexpected `.aborted`/`.unwound` tag must fail
/// closed as `ToolError`). Unit tests in this module verify rendering and
/// input-validation guards without invoking `lean`; live runner execution is
/// wired in Wave 1.
pub fn render_v2_kernel_wrapper(
    captured_module: &str,
    prog_ident: &str,
    query: &LeanQuery,
    fuel: usize,
    expected: &ExpectedKernelOutcome,
) -> Result<String, String> {
    validate_lean_dotted_ident("captured_module", captured_module)?;
    validate_lean_dotted_ident("prog_ident", prog_ident)?;
    if fuel == 0 || fuel > DEFAULT_V2_KERNEL_STEP_CAP {
        return Err(format!(
            "Profile v2 kernel fuel {fuel} out of bounds (must be 1..={DEFAULT_V2_KERNEL_STEP_CAP})"
        ));
    }
    let query_rendered = query.render_lean();
    let needs_val_eq = matches!(expected, ExpectedKernelOutcome::ReturnedVal(_));
    let check_expr = match expected {
        ExpectedKernelOutcome::Ub => {
            "match tagV2Outcome r with | .ub => true | _ => false".to_owned()
        }
        ExpectedKernelOutcome::Unsupported => {
            "match tagV2Outcome r with | .unsupported => true | _ => false".to_owned()
        }
        ExpectedKernelOutcome::BudgetExhausted => {
            "match tagV2Outcome r with | .budgetExhausted => true | _ => false".to_owned()
        }
        ExpectedKernelOutcome::ReturnedAny => {
            "match tagV2Outcome r with | .returned => true | _ => false".to_owned()
        }
        ExpectedKernelOutcome::ReturnedVal(expected_val) => {
            format!(
                "match r with | some (.done (.returned out)) => valEq out.ret {} | _ => false",
                expected_val.render_lean()
            )
        }
    };
    let mut lines = vec![
        "-- Auto-generated thin Profile v2 kernel litmus check (decide +kernel)".to_owned(),
        "import Trusted.MirAst".to_owned(),
        "import Trusted.MirModel".to_owned(),
        "import Trusted.MirSemantics.Step".to_owned(),
        "import Trusted.MirSemantics.Boundary".to_owned(),
        format!("import {captured_module}"),
        String::new(),
        "open Trusted.MirAst Trusted.MirSemantics".to_owned(),
        String::new(),
        "private inductive KernelOutcomeTag where".to_owned(),
        "  | returned".to_owned(),
        "  | aborted".to_owned(),
        "  | unwound".to_owned(),
        "  | ub".to_owned(),
        "  | unsupported".to_owned(),
        "  | budgetExhausted".to_owned(),
        "  | stepped".to_owned(),
        "  deriving DecidableEq".to_owned(),
        String::new(),
        "private noncomputable def execProgV2 :".to_owned(),
        "    Nat → Program → State → Option (StepResult State TerminalOut)".to_owned(),
        "  | 0, _, _ => none".to_owned(),
        "  | n + 1, p, s =>".to_owned(),
        "    match evalStepV2 p s with".to_owned(),
        "    | .step s' => execProgV2 n p s'".to_owned(),
        "    | other => some other".to_owned(),
        String::new(),
        "private noncomputable def tagV2Outcome :".to_owned(),
        "    Option (StepResult State TerminalOut) → KernelOutcomeTag".to_owned(),
        "  | none => .budgetExhausted".to_owned(),
        "  | some (.step _) => .stepped".to_owned(),
        "  | some (.fault .undefined) => .ub".to_owned(),
        "  | some (.fault .unsupported) => .unsupported".to_owned(),
        "  | some (.done (.returned _)) => .returned".to_owned(),
        "  | some (.done (.aborted _)) => .aborted".to_owned(),
        "  | some (.done (.unwound _)) => .unwound".to_owned(),
    ];
    if needs_val_eq {
        lines.extend(
            [
                "",
                "private noncomputable def optNatEq : Option Nat → Option Nat → Bool",
                "  | none, none => true",
                "  | some a, some b => Nat.beq a b",
                "  | _, _ => false",
                "",
                "private noncomputable def optUInt64Eq : Option UInt64 → Option UInt64 → Bool",
                "  | none, none => true",
                "  | some a, some b => a == b",
                "  | _, _ => false",
                "",
                "private noncomputable def ptrValEq (a b : PtrVal) : Bool :=",
                "  optNatEq a.allocId b.allocId && (a.offsetBytes == b.offsetBytes) && IntWidth.beq a.width b.width",
                "",
                "private noncomputable def allocByteEq : AllocByte → AllocByte → Bool",
                "  | .uninit, .uninit => true",
                "  | .init b1 p1, .init b2 p2 => (b1 == b2) && optNatEq p1 p2",
                "  | _, _ => false",
                "",
                "private noncomputable def allocByteListEq : List AllocByte → List AllocByte → Bool",
                "  | [], [] => true",
                "  | x :: xs, y :: ys => allocByteEq x y && allocByteListEq xs ys",
                "  | _, _ => false",
                "",
                "private noncomputable def orderingValEq : OrderingVal → OrderingVal → Bool",
                "  | .less, .less => true",
                "  | .equal, .equal => true",
                "  | .greater, .greater => true",
                "  | _, _ => false",
                "",
                "mutual",
                "private noncomputable def valEq : Val → Val → Bool",
                "  | .scalar a, .scalar b =>",
                "    IntWidth.beq a.width b.width && (a.signed == b.signed) && (a.bits == b.bits)",
                "  | .ptr a, .ptr b => ptrValEq a b",
                "  | .slicePtr p1 l1, .slicePtr p2 l2 => ptrValEq p1 p2 && (l1 == l2)",
                "  | .vec p1 c1 l1, .vec p2 c2 l2 => ptrValEq p1 p2 && (c1 == c2) && (l1 == l2)",
                "  | .boxPtr p1 l1, .boxPtr p2 l2 => ptrValEq p1 p2 && optUInt64Eq l1 l2",
                "  | .rangeTo e1, .rangeTo e2 => e1 == e2",
                "  | .rangeFrom s1, .rangeFrom s2 => s1 == s2",
                "  | .range s1 e1, .range s2 e2 => (s1 == s2) && (e1 == e2)",
                "  | .optionVal none, .optionVal none => true",
                "  | .optionVal (some a), .optionVal (some b) => valEq a b",
                "  | .bool a, .bool b => a == b",
                "  | .char a, .char b => a == b",
                "  | .ordering a, .ordering b => orderingValEq a b",
                "  | .unit, .unit => true",
                "  | .enumVal t1 v1, .enumVal t2 v2 => EnumTy.beq t1 t2 && Nat.beq v1 v2",
                "  | .adtVal v1 p1, .adtVal v2 p2 => Nat.beq v1 v2 && valEq p1 p2",
                "  | .tuple xs, .tuple ys => valListEq xs ys",
                "  | .array xs, .array ys => valListEq xs ys",
                "  | .bytes xs, .bytes ys => allocByteListEq xs ys",
                "  | _, _ => false",
                "",
                "private noncomputable def valListEq : List Val → List Val → Bool",
                "  | [], [] => true",
                "  | x :: xs, y :: ys => valEq x y && valListEq xs ys",
                "  | _, _ => false",
                "end",
            ]
            .into_iter()
            .map(str::to_owned),
        );
    }
    lines.extend([
        String::new(),
        "private noncomputable def runV2Litmus : Option (StepResult State TerminalOut) :="
            .to_owned(),
        format!(
            "  match Trusted.MirSemantics.getElem? {prog_ident}.bodies {prog_ident}.entryDefId with"
        ),
        "  | none => some (.fault .unsupported)".to_owned(),
        "  | some body =>".to_owned(),
        format!("    if !BodyStaticAdmittedV2 {prog_ident} body then"),
        "      some (.fault .unsupported)".to_owned(),
        "    else".to_owned(),
        format!("      match initStateV2 {prog_ident} {query_rendered} with"),
        "      | .error k => some (.fault k)".to_owned(),
        format!("      | .ok s0 => execProgV2 {fuel} {prog_ident} s0"),
        String::new(),
        "private noncomputable def checkV2Litmus : Bool :=".to_owned(),
        "  let r := runV2Litmus".to_owned(),
        format!("  {check_expr}"),
        String::new(),
        "theorem v2_kernel_litmus_ok : checkV2Litmus = true := by".to_owned(),
        "  decide +kernel".to_owned(),
    ]);
    Ok(lines.join("\n") + "\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matrix_enforces_unsound_accept_and_mirror_lag_and_budget() {
        // Unsound accept in Lean -> HARD_FAIL.
        let v = classify_three_way(
            &LegOutcome::Ub("ovf".into()),
            &LegOutcome::Ok("44".into()),
            &LegOutcome::Ub("ovf".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::HardFail(HardFailReason::UnsoundAcceptLean));
        assert!(v.blocks_merge);

        // Exact 3-way match -> PASS_3WAY.
        let v = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ok("10".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::Pass3Way);
        assert!(!v.blocks_merge);
        assert!(v.counts_as_3way_pass);
        assert!(v.counts_as_lean_pass);

        // Mirror unsupported on V2 Call while Miri == Lean -> MIRROR_LAG.
        let v = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Unsupported("v2 call".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::MirrorLag);
        assert!(!v.blocks_merge);
        assert!(!v.counts_as_3way_pass);
        assert!(v.counts_as_lean_pass);

        // Budget exhaustion (> 900 steps or > 10s) -> UNBRIDGED_KERNEL_BUDGET.
        let v = classify_three_way(
            &LegOutcome::Ok("400".into()),
            &LegOutcome::BudgetExhausted("fuel=900".into()),
            &LegOutcome::Ok("400".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::UnbridgedKernelBudget);
        assert!(!v.counts_as_lean_pass);

        // Mirror value mismatch hard-fails even if Lean exhausted budget.
        let v = classify_three_way(
            &LegOutcome::Ok("400".into()),
            &LegOutcome::BudgetExhausted("fuel=900".into()),
            &LegOutcome::Ok("401".into()),
            true,
            false,
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::HardFail(HardFailReason::ValueMismatchMirror)
        );
        assert!(v.blocks_merge);

        // ToolError on any leg fails closed even if Lean exhausted budget.
        let v = classify_three_way(
            &LegOutcome::ToolError("crash".into()),
            &LegOutcome::BudgetExhausted("fuel=900".into()),
            &LegOutcome::Ok("1".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::HardFail(HardFailReason::Unmapped));
        assert!(v.blocks_merge);

        // Spurious Lean UB hard-fails; intentional conservative UB is a
        // separate non-blocking disposition.
        let v = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ub("oob".into()),
            &LegOutcome::Ok("10".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::HardFail(HardFailReason::SpuriousLeanUb));
        assert!(v.blocks_merge);
        // Unintended spurious UB in both Lean and mirror reports
        // SpuriousLeanUb first (matching Lean-first priority).
        let v_both_ub = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ub("oob".into()),
            &LegOutcome::Ub("oob".into()),
            true,
            false,
        );
        assert_eq!(
            v_both_ub.disposition,
            ThreeWayDisposition::HardFail(HardFailReason::SpuriousLeanUb)
        );
        assert!(v_both_ub.blocks_merge);
        let v_cons = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ub("oob".into()),
            &LegOutcome::Ok("10".into()),
            true,
            true,
        );
        assert_eq!(v_cons.disposition, ThreeWayDisposition::ConservativeUb);
        assert!(!v_cons.blocks_merge);
        assert!(!v_cons.counts_as_3way_pass);
        assert!(!v_cons.counts_as_lean_pass);

        // Faithful mirror agreement on intentional conservative UB is also
        // ConservativeUb (not SpuriousMirrorUb).
        let v_cons_mirror = classify_three_way(
            &LegOutcome::Ok("10".into()),
            &LegOutcome::Ub("oob".into()),
            &LegOutcome::Ub("oob".into()),
            true,
            true,
        );
        assert_eq!(v_cons_mirror.disposition, ThreeWayDisposition::ConservativeUb);
        assert!(!v_cons_mirror.blocks_merge);

        // Spurious mirror UB always hard-fails, even if Lean hit budget or
        // refusal.
        let v_smub = classify_three_way(
            &LegOutcome::Ok("400".into()),
            &LegOutcome::BudgetExhausted("fuel=900".into()),
            &LegOutcome::Ub("bad mirror".into()),
            false,
            false,
        );
        assert_eq!(
            v_smub.disposition,
            ThreeWayDisposition::HardFail(HardFailReason::SpuriousMirrorUb)
        );
        assert!(v_smub.blocks_merge);

        // ToolError -> fail-closed UNMAPPED.
        let v = classify_three_way(
            &LegOutcome::ToolError("crash".into()),
            &LegOutcome::Ok("1".into()),
            &LegOutcome::Ok("1".into()),
            true,
            false,
        );
        assert_eq!(v.disposition, ThreeWayDisposition::HardFail(HardFailReason::Unmapped));
        assert!(v.blocks_merge);

        // Mirror budget exhaustion always fails closed as UNMAPPED regardless
        // of Lean's disposition (budget, refusal, or conservative UB).
        for (lean_out, exp_sup, cons_ub) in [
            (LegOutcome::BudgetExhausted("fuel=900".into()), false, false),
            (LegOutcome::Unsupported("todo".into()), false, false),
            (LegOutcome::Ub("oob".into()), true, true),
        ] {
            let v_mb = classify_three_way(
                &LegOutcome::Ok("1".into()),
                &lean_out,
                &LegOutcome::BudgetExhausted("timeout".into()),
                exp_sup,
                cons_ub,
            );
            assert_eq!(v_mb.disposition, ThreeWayDisposition::HardFail(HardFailReason::Unmapped));
            assert!(v_mb.blocks_merge);
        }
    }

    #[test]
    fn wrapper_uses_decide_kernel_and_enforces_900_step_cap() {
        let empty_query = LeanQuery::empty();
        let lean_src = render_v2_kernel_wrapper(
            "Captured",
            "Captured.program",
            &empty_query,
            DEFAULT_V2_KERNEL_STEP_CAP,
            &ExpectedKernelOutcome::BudgetExhausted,
        )
        .expect("900-step wrapper must render");
        assert!(lean_src.contains("import Trusted.MirSemantics.Boundary\n"));
        assert!(lean_src.contains("import Captured\n"));
        assert!(lean_src.contains(
            "match Trusted.MirSemantics.getElem? Captured.program.bodies Captured.program.entryDefId with\n"
        ));
        assert!(lean_src.contains("if !BodyStaticAdmittedV2 Captured.program body then\n"));
        assert!(lean_src.contains("private inductive KernelOutcomeTag where\n"));
        assert!(lean_src.contains("  | some (.done (.aborted _)) => .aborted\n"));
        assert!(lean_src.contains("  | some (.done (.unwound _)) => .unwound\n"));
        assert!(!lean_src.contains("| some _ => .unsupported"));
        assert!(lean_src.contains("private noncomputable def execProgV2 :\n"));
        assert!(lean_src.contains("\n  | 0, _, _ => none\n"));
        assert!(lean_src.contains(
            "match initStateV2 Captured.program ({ args := [], callerMem := ⟨[]⟩ } : Query) with\n"
        ));
        assert!(
            lean_src.contains("match tagV2Outcome r with | .budgetExhausted => true | _ => false")
        );
        assert!(!lean_src.contains("private noncomputable def valEq"));
        assert!(lean_src.ends_with(
            "theorem v2_kernel_litmus_ok : checkV2Litmus = true := by\n  decide +kernel\n"
        ));
        assert!(
            render_v2_kernel_wrapper(
                "Captured",
                "Captured.program",
                &empty_query,
                DEFAULT_V2_KERNEL_STEP_CAP + 1,
                &ExpectedKernelOutcome::Ub,
            )
            .is_err()
        );
        assert!(
            render_v2_kernel_wrapper(
                "Captured",
                "Captured.program",
                &empty_query,
                0,
                &ExpectedKernelOutcome::Ub,
            )
            .is_err()
        );
    }

    #[test]
    fn wrapper_structurally_renders_query_and_returned_val_without_raw_injection() {
        let query = LeanQuery {
            args: vec![
                LeanVal::Scalar(LeanScalarVal { width: LeanIntWidth::I32, signed: true, bits: 42 }),
                LeanVal::Bool(true),
                // Characters that would break raw string/paren interpolation
                // are rendered purely as Unicode scalar codepoints.
                LeanVal::Char(')'),
                LeanVal::Char('\n'),
                LeanVal::Ordering(LeanOrderingVal::Equal),
                LeanVal::Unit,
                LeanVal::Tuple(vec![LeanVal::Range { start: 1, end: 4 }, LeanVal::OptionVal(None)]),
            ],
            caller_mem: vec![LeanAllocation {
                alloc_id: 7,
                align_log2: 2,
                mutability: LeanMutability::Mut,
                bytes: vec![LeanAllocByte::Init { byte: 0x2a, prov: None }, LeanAllocByte::Uninit],
                live: true,
            }],
        };
        let expected_ret =
            LeanVal::Scalar(LeanScalarVal { width: LeanIntWidth::I32, signed: true, bits: 84 });
        let lean_src = render_v2_kernel_wrapper(
            "Captured",
            "Captured.program",
            &query,
            120,
            &ExpectedKernelOutcome::ReturnedVal(expected_ret),
        )
        .expect("structured ReturnedVal wrapper must render");
        assert!(lean_src.contains("(Val.char (Char.ofNat 41))"));
        assert!(lean_src.contains("(Val.char (Char.ofNat 10))"));
        assert!(lean_src.contains("private noncomputable def valEq : Val → Val → Bool\n"));
        assert!(lean_src.contains(
            "match r with | some (.done (.returned out)) => valEq out.ret (Val.scalar ({ width := .i32, signed := true, bits := BitVec.ofNat 128 84 } : ScalarVal)) | _ => false"
        ));
        assert!(lean_src.contains("allocId := 7, alignLog2 := 2, mutability := .mut"));

        let ret_any = render_v2_kernel_wrapper(
            "Captured",
            "Captured.program",
            &LeanQuery::empty(),
            10,
            &ExpectedKernelOutcome::ReturnedAny,
        )
        .expect("ReturnedAny wrapper must render");
        assert!(ret_any.contains("match tagV2Outcome r with | .returned => true | _ => false"));
        assert!(!ret_any.contains("private noncomputable def valEq"));
    }

    #[test]
    fn wrapper_rejects_identifier_injection_and_lean_keywords() {
        let q = LeanQuery::empty();
        for bad in [
            "",
            ".Captured",
            "Captured.",
            "Captured..program",
            "1Captured",
            "Captured\naxiom bad : False",
            "Captured) | _ => true",
            "Captured; set_option pp.all true",
            "Captured -- comment",
            "axiom",
            "sorry",
            "native_decide",
            "Captured.theorem",
            "macro_rules.program",
            "set_option",
        ] {
            assert!(
                render_v2_kernel_wrapper(
                    bad,
                    "Captured.program",
                    &q,
                    10,
                    &ExpectedKernelOutcome::Ub
                )
                .is_err(),
                "expected captured_module {bad:?} to be rejected"
            );
            assert!(
                render_v2_kernel_wrapper("Captured", bad, &q, 10, &ExpectedKernelOutcome::Ub)
                    .is_err(),
                "expected prog_ident {bad:?} to be rejected"
            );
        }
    }
}
