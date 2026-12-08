// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Differential verdict algebra and canonical C11/C++20 scalar and pointer
//! argument values for `anneal-cpp-diff`.
//!
//! Mirrors the fail-closed classification model of `tests/differential/`:
//! every corpus case evaluates to one of six verdicts:
//! - [`Verdict::DefinedMatch`] (pass),
//! - [`Verdict::StrictUbConfirmed`] (pass; confirmed by both Lean and a
//!   compiler sanitizer/hardware-fault leg),
//! - [`Verdict::StrictUbModelOnly`] (pass for expected sanitizer-blind corpus
//!   cases; Lean faulted `.undefined` without sanitizer confirmation and must
//!   never be reported as confirmed real C/C++ UB),
//! - [`Verdict::ExpectedUnsupported`] (pass),
//! - [`Verdict::DefinedMismatch`] (fail), or
//! - [`Verdict::UnexpectedError`] (fail).

use std::fmt;

use serde::{Deserialize, Serialize};

/// Fixed-width integer bit widths matching `Trusted.CppAst.CppIntWidth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CppIntWidth {
    W8,
    W16,
    W32,
    W64,
    W128,
}

impl CppIntWidth {
    /// Width in bits.
    pub const fn bits(self) -> u32 {
        match self {
            Self::W8 => 8,
            Self::W16 => 16,
            Self::W32 => 32,
            Self::W64 => 64,
            Self::W128 => 128,
        }
    }

    /// Low-bit mask for canonical two's-complement bit storage.
    pub const fn mask(self) -> u128 {
        match self.bits() {
            128 => u128::MAX,
            n => (1u128 << n) - 1,
        }
    }

    /// Lean `Trusted.CppAst.CppIntWidth` constructor name.
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::W8 => ".w8",
            Self::W16 => ".w16",
            Self::W32 => ".w32",
            Self::W64 => ".w64",
            Self::W128 => ".w128",
        }
    }

    /// Parse a Lean `CppIntWidth` constant name (qualified or bare).
    pub fn parse_lean_name(raw: &str) -> Result<Self, String> {
        let leaf = raw.rsplit('.').next().unwrap_or(raw).trim();
        match leaf {
            "w8" => Ok(Self::W8),
            "w16" => Ok(Self::W16),
            "w32" => Ok(Self::W32),
            "w64" => Ok(Self::W64),
            "w128" => Ok(Self::W128),
            other => Err(format!("unknown Lean CppIntWidth {other:?}")),
        }
    }
}

/// Integer signedness matching `Trusted.CppAst.Signedness`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CppSign {
    Signed,
    Unsigned,
}

impl CppSign {
    /// Lean `Trusted.CppAst.Signedness` constructor name.
    pub const fn lean_ctor(self) -> &'static str {
        match self {
            Self::Signed => ".signed",
            Self::Unsigned => ".unsigned",
        }
    }

    /// Parse a Lean `Signedness` constant name (qualified or bare).
    pub fn parse_lean_name(raw: &str) -> Result<Self, String> {
        let leaf = raw.rsplit('.').next().unwrap_or(raw).trim();
        match leaf {
            "signed" => Ok(Self::Signed),
            "unsigned" => Ok(Self::Unsigned),
            other => Err(format!("unknown Lean Signedness {other:?}")),
        }
    }
}

/// Serialize and deserialize `u128` as a base-10 string so JSON reports remain
/// exact beyond 53-bit IEEE-754 floats and work inside internally tagged enums.
mod u128_as_string {
    use serde::{de, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(v: &u128, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&v.to_string())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u128, D::Error> {
        let raw: String = serde::Deserialize::deserialize(d)?;
        raw.parse::<u128>().map_err(de::Error::custom)
    }
}

/// Maximum byte length permitted for a caller-allocated replay buffer argument
/// (4 KiB; bounded so balanced-tree Lean `CppQuery` literals elaborate well
/// below Lean's default `maxRecDepth`).
pub const MAX_BUFFER_BYTES: usize = 4_096;

/// Maximum byte alignment permitted for a caller-allocated replay buffer
/// argument (4 KiB page alignment; power of two and well within Lean's
/// `validAlignBytes` bound of `2^29`).
pub const MAX_BUFFER_ALIGN: usize = 4_096;

const fn default_buffer_align() -> usize {
    1
}

/// Validate that `c_type` is a syntactically safe C11/C++20 pointer type
/// spelling (for example `"const uint8_t *"` or `"struct Foo *"`), rejecting
/// injection characters and non-pointer types.
pub fn validate_c_ptr_type(c_type: &str) -> Result<(), String> {
    let trimmed = c_type.trim();
    if trimmed.is_empty() {
        return Err("pointer argument C type must not be empty".to_owned());
    }
    let mut saw_ident_before_star = false;
    let mut star_count = 0usize;
    let mut idx = 0usize;
    let bytes = trimmed.as_bytes();
    while idx < bytes.len() {
        let b = bytes[idx];
        if b.is_ascii_whitespace() {
            idx += 1;
            continue;
        }
        if b == b'*' {
            if !saw_ident_before_star {
                return Err(format!(
                    "pointer C type {c_type:?} must name a pointee type before '*'"
                ));
            }
            star_count += 1;
            idx += 1;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = idx;
            idx += 1;
            while idx < bytes.len() && (bytes[idx].is_ascii_alphanumeric() || bytes[idx] == b'_') {
                idx += 1;
            }
            // Allow C++ namespace qualification `foo::bar`.
            while idx + 1 < bytes.len() && bytes[idx] == b':' && bytes[idx + 1] == b':' {
                idx += 2;
                if idx >= bytes.len() || !(bytes[idx].is_ascii_alphabetic() || bytes[idx] == b'_') {
                    return Err(format!("malformed '::' qualifier in pointer C type {c_type:?}"));
                }
                idx += 1;
                while idx < bytes.len()
                    && (bytes[idx].is_ascii_alphanumeric() || bytes[idx] == b'_')
                {
                    idx += 1;
                }
            }
            let _token = &trimmed[start..idx];
            if star_count == 0 {
                saw_ident_before_star = true;
            }
            continue;
        }
        return Err(format!("disallowed character {:?} in pointer C type {c_type:?}", b as char));
    }
    if star_count == 0 {
        return Err(format!("pointer C type {c_type:?} must contain at least one '*'"));
    }
    Ok(())
}

/// Caller-allocated byte buffer passed by pointer to a C11/C++20 entry
/// function across both the native sanitizer harness and Lean's `CppMemory`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CppBufferArg {
    /// C11/C++20 pointer type cast applied when invoking the entry function
    /// (for example `"const uint8_t *"` or `"int32_t *"`).
    pub c_type: String,
    /// Initial byte contents of the allocation.
    pub bytes: Vec<u8>,
    /// Byte offset into `bytes` passed as the entry pointer (`<= bytes.len()`).
    #[serde(default)]
    pub offset: usize,
    /// Power-of-two byte alignment (`1 <= align <= MAX_BUFFER_ALIGN`).
    #[serde(default = "default_buffer_align")]
    pub align: usize,
    /// Whether the allocation is a `const`-defined read-only object in both
    /// Lean (`isConst := true`) and the C/C++ harness (`static const` storage).
    ///
    /// Note: `static const` storage traps writes via read-only memory
    /// (`SIGSEGV`), while ASan global instrumentation only guards trailing
    /// overflow (not left underflow) and skips globals aligned above 32 bytes;
    /// for left-underflow or >32-byte aligned OOB sanitizer tests, prefer a
    /// mutable heap buffer (`is_const = false`).
    #[serde(default)]
    pub is_const: bool,
}

impl CppBufferArg {
    /// Construct a mutable, 1-byte-aligned buffer argument starting at offset
    /// `0`.
    pub fn new(c_type: impl Into<String>, bytes: impl Into<Vec<u8>>) -> Self {
        Self { c_type: c_type.into(), bytes: bytes.into(), offset: 0, align: 1, is_const: false }
    }

    /// Set the initial pointer byte offset (`<= bytes.len()`).
    pub const fn with_offset(mut self, offset: usize) -> Self {
        self.offset = offset;
        self
    }

    /// Set the required power-of-two byte alignment.
    pub const fn with_align(mut self, align: usize) -> Self {
        self.align = align;
        self
    }

    /// Mark whether the allocation is a `const`-defined object in both Lean
    /// memory (`isConst := true`) and the native C/C++ harness
    /// (`static const`).
    pub const fn with_const(mut self, is_const: bool) -> Self {
        self.is_const = is_const;
        self
    }

    /// Effective byte alignment guaranteed by both the native harness and
    /// Lean's `CppAlloc.alignBytes`: mutable buffers use
    /// `malloc`/`aligned_alloc` (guaranteeing at least 16-byte fundamental
    /// alignment on LP64), whereas `const`-defined buffers use their exact
    /// declared `align`.
    pub const fn effective_align(&self) -> usize {
        if !self.is_const && self.align < 16 {
            16
        } else {
            self.align
        }
    }

    /// Validate pointer type syntax, buffer length, alignment, and offset
    /// invariants required by both C11/C++20 replay and `validCppMemory`.
    pub fn validate(&self) -> Result<(), String> {
        validate_c_ptr_type(&self.c_type)?;
        if self.bytes.is_empty() {
            return Err(
                "buffer bytes must be non-empty (C11/C++20 has no portable zero-sized object allocation)"
                    .to_owned(),
            );
        }
        if self.bytes.len() > MAX_BUFFER_BYTES {
            return Err(format!(
                "buffer length {} exceeds MAX_BUFFER_BYTES ({MAX_BUFFER_BYTES})",
                self.bytes.len()
            ));
        }
        if self.align == 0 || !self.align.is_power_of_two() || self.align > MAX_BUFFER_ALIGN {
            return Err(format!(
                "buffer align {} must be a power of two in 1..={MAX_BUFFER_ALIGN}",
                self.align
            ));
        }
        if self.offset > self.bytes.len() {
            return Err(format!(
                "buffer offset {} exceeds buffer length {}",
                self.offset,
                self.bytes.len()
            ));
        }
        if !self.is_const && self.align > 16 && !self.bytes.len().is_multiple_of(self.align) {
            return Err(format!(
                "mutable buffer has align={} (> 16) with non-multiple length {}; \
                 C11/C++20 aligned_alloc requires length to be a multiple of align",
                self.align,
                self.bytes.len()
            ));
        }
        Ok(())
    }
}

/// Canonical scalar return value or entry argument (including pointer/buffer
/// arguments) shared across Lean and compiler legs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CppScalarValue {
    Void,
    Bool {
        value: bool,
    },
    Int {
        width: CppIntWidth,
        sign: CppSign,
        /// Unsigned two's-complement bit representation masked to `width`.
        #[serde(with = "u128_as_string")]
        unsigned_bits: u128,
    },
    /// Typed C/C++ null pointer argument (`NULL` / `.ptr none 0 none`).
    NullPtr {
        c_type: String,
    },
    /// Caller-allocated byte buffer passed by pointer.
    Buffer(CppBufferArg),
}

impl CppScalarValue {
    /// Construct a signed `int32_t` scalar value.
    pub const fn i32(v: i32) -> Self {
        Self::Int {
            width: CppIntWidth::W32,
            sign: CppSign::Signed,
            unsigned_bits: (v as u32) as u128,
        }
    }

    /// Construct an unsigned `uint32_t` scalar value.
    pub const fn u32(v: u32) -> Self {
        Self::Int { width: CppIntWidth::W32, sign: CppSign::Unsigned, unsigned_bits: v as u128 }
    }

    /// Construct a signed `int64_t` scalar value.
    pub const fn i64(v: i64) -> Self {
        Self::Int {
            width: CppIntWidth::W64,
            sign: CppSign::Signed,
            unsigned_bits: (v as u64) as u128,
        }
    }

    /// Construct an unsigned `uint64_t` scalar value.
    pub const fn u64(v: u64) -> Self {
        Self::Int { width: CppIntWidth::W64, sign: CppSign::Unsigned, unsigned_bits: v as u128 }
    }

    /// Construct a signed `int8_t` scalar value.
    pub const fn i8(v: i8) -> Self {
        Self::Int {
            width: CppIntWidth::W8,
            sign: CppSign::Signed,
            unsigned_bits: (v as u8) as u128,
        }
    }

    /// Construct an unsigned `uint8_t` scalar value.
    pub const fn u8(v: u8) -> Self {
        Self::Int { width: CppIntWidth::W8, sign: CppSign::Unsigned, unsigned_bits: v as u128 }
    }

    /// Construct an unsigned `uint16_t` scalar value.
    pub const fn u16(v: u16) -> Self {
        Self::Int { width: CppIntWidth::W16, sign: CppSign::Unsigned, unsigned_bits: v as u128 }
    }

    /// Construct a `bool` scalar value.
    pub const fn bool_val(value: bool) -> Self {
        Self::Bool { value }
    }

    /// Construct a typed null pointer argument (`((<c_type>)0)` /
    /// `.ptr none 0 none`).
    pub fn null_ptr(c_type: impl Into<String>) -> Self {
        Self::NullPtr { c_type: c_type.into() }
    }

    /// Construct a caller-allocated byte buffer argument with default offset
    /// `0`, alignment `1`, and `is_const = false`.
    pub fn buffer(c_type: impl Into<String>, bytes: impl Into<Vec<u8>>) -> Self {
        Self::Buffer(CppBufferArg::new(c_type, bytes))
    }

    /// Construct a caller-allocated byte buffer argument from a configured
    /// [`CppBufferArg`].
    pub const fn buffer_arg(arg: CppBufferArg) -> Self {
        Self::Buffer(arg)
    }

    /// Validate that this value is a well-formed C11/C++20 entry argument.
    pub fn validate_arg(&self) -> Result<(), String> {
        match self {
            Self::Void => Err("void cannot be passed as a C/C++ argument".to_owned()),
            Self::Bool { .. } => Ok(()),
            Self::Int { width: CppIntWidth::W128, .. } => {
                Err("128-bit C argument formatting is not supported".to_owned())
            }
            Self::Int { .. } => Ok(()),
            Self::NullPtr { c_type } => validate_c_ptr_type(c_type),
            Self::Buffer(buf) => buf.validate(),
        }
    }

    /// Interpret an integer's `unsigned_bits` as a signed `i128`.
    pub const fn signed_i128(width: CppIntWidth, unsigned_bits: u128) -> i128 {
        let masked = unsigned_bits & width.mask();
        let shift = 128 - width.bits();
        ((masked << shift) as i128) >> shift
    }

    /// Fallibly render a standalone scalar or null-pointer value as a
    /// `Trusted.CppSemantics.CppVal` Lean expression.
    ///
    /// Returns `Err` for [`CppScalarValue::Buffer`], which requires allocation
    /// layout in `CppQuery.mem` via `lean_driver::render_lean_query`.
    pub fn try_to_lean_val(&self) -> Result<String, String> {
        match self {
            Self::Void => Ok(".void".to_owned()),
            Self::Bool { value } => Ok(format!(".bool {value}")),
            Self::Int { width, sign, unsigned_bits } => {
                let masked = unsigned_bits & width.mask();
                Ok(format!(".int {} {} {}", width.lean_ctor(), sign.lean_ctor(), masked))
            }
            Self::NullPtr { c_type } => {
                validate_c_ptr_type(c_type)?;
                Ok(".ptr none 0 none".to_owned())
            }
            Self::Buffer(_) => {
                Err("buffer arguments require CppMemory allocation via render_lean_query"
                    .to_owned())
            }
        }
    }

    /// Render a standalone scalar or null-pointer value as a
    /// `Trusted.CppSemantics.CppVal` Lean expression.
    ///
    /// # Panics
    ///
    /// Panics if called on [`CppScalarValue::Buffer`] (use
    /// [`Self::try_to_lean_val`] or `lean_driver::render_lean_query` for buffer
    /// arguments).
    pub fn to_lean_val(&self) -> String {
        self.try_to_lean_val().unwrap_or_else(|e| panic!("{e}"))
    }

    /// Render this value as a valid C11/C++20 argument expression.
    pub fn to_c_expr(&self) -> Result<String, String> {
        match self {
            Self::Void => Err("void cannot be passed as a C/C++ argument".to_owned()),
            Self::Bool { value } => Ok(if *value { "1" } else { "0" }.to_owned()),
            Self::Int { width, sign, unsigned_bits } => {
                let masked = unsigned_bits & width.mask();
                match (width, sign) {
                    (CppIntWidth::W8, CppSign::Signed) => {
                        Ok(format!("((int8_t)({}))", Self::signed_i128(*width, masked)))
                    }
                    (CppIntWidth::W8, CppSign::Unsigned) => Ok(format!("((uint8_t)({masked}u))")),
                    (CppIntWidth::W16, CppSign::Signed) => {
                        Ok(format!("((int16_t)({}))", Self::signed_i128(*width, masked)))
                    }
                    (CppIntWidth::W16, CppSign::Unsigned) => Ok(format!("((uint16_t)({masked}u))")),
                    (CppIntWidth::W32, CppSign::Signed) => {
                        let s = Self::signed_i128(*width, masked);
                        if s == i32::MIN as i128 {
                            Ok("(-2147483647 - 1)".to_owned())
                        } else {
                            Ok(format!("((int32_t)({s}))"))
                        }
                    }
                    (CppIntWidth::W32, CppSign::Unsigned) => Ok(format!("((uint32_t)({masked}u))")),
                    (CppIntWidth::W64, CppSign::Signed) => {
                        let s = Self::signed_i128(*width, masked);
                        if s == i64::MIN as i128 {
                            Ok("(-9223372036854775807LL - 1LL)".to_owned())
                        } else {
                            Ok(format!("((int64_t)({s}LL))"))
                        }
                    }
                    (CppIntWidth::W64, CppSign::Unsigned) => {
                        Ok(format!("((uint64_t)({masked}ULL))"))
                    }
                    (CppIntWidth::W128, _) => {
                        Err("128-bit C argument formatting is not supported".to_owned())
                    }
                }
            }
            Self::NullPtr { c_type } => {
                validate_c_ptr_type(c_type)?;
                Ok(format!("(({})0)", c_type.trim()))
            }
            Self::Buffer(_) => {
                Err("buffer arguments require harness allocation via render_harness".to_owned())
            }
        }
    }

    /// Parse a tagged value string (`void`, `bool:true`, `int:w32:signed:42`).
    pub fn parse_tagged(raw: &str) -> Result<Self, String> {
        let s = raw.trim();
        if s == "void" {
            return Ok(Self::Void);
        }
        if let Some(rest) = s.strip_prefix("bool:") {
            return match rest.trim() {
                "true" | "1" => Ok(Self::Bool { value: true }),
                "false" | "0" => Ok(Self::Bool { value: false }),
                other => Err(format!("invalid bool value {other:?}")),
            };
        }
        if let Some(rest) = s.strip_prefix("int:") {
            let parts: Vec<&str> = rest.split(':').collect();
            if parts.len() != 3 {
                return Err(format!("expected int:<width>:<sign>:<bits>, got {s:?}"));
            }
            let width = CppIntWidth::parse_lean_name(parts[0])?;
            let sign = CppSign::parse_lean_name(parts[1])?;
            let bits = parts[2]
                .trim()
                .parse::<u128>()
                .map_err(|e| format!("invalid unsigned_bits {:?}: {e}", parts[2]))?;
            if bits > width.mask() {
                return Err(format!(
                    "unsigned_bits {bits} exceeds width {:?} mask {}",
                    width,
                    width.mask()
                ));
            }
            return Ok(Self::Int { width, sign, unsigned_bits: bits });
        }
        Err(format!("unrecognized tagged scalar value {s:?}"))
    }
}

impl fmt::Display for CppScalarValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Void => write!(f, "void"),
            Self::Bool { value } => write!(f, "bool({value})"),
            Self::Int { width, sign, unsigned_bits } => {
                let bits = width.bits();
                match sign {
                    CppSign::Signed => {
                        write!(f, "i{bits}({})", Self::signed_i128(*width, *unsigned_bits))
                    }
                    CppSign::Unsigned => write!(f, "u{bits}({})", unsigned_bits & width.mask()),
                }
            }
            Self::NullPtr { c_type } => write!(f, "nullptr({c_type})"),
            Self::Buffer(buf) => write!(
                f,
                "buf({}, len={}, off={}, align={}, const={})",
                buf.c_type,
                buf.bytes.len(),
                buf.offset,
                buf.align,
                buf.is_const
            ),
        }
    }
}

/// Expected semantic outcome for a corpus case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseExpectation {
    /// Well-defined C11/C++20 execution; Lean and compiler leg(s) must agree.
    Defined,
    /// Strict Undefined Behavior; Lean must fault `.undefined` and UBSan/ASan
    /// must confirm UB unless `ubsan_detectable` is `false`.
    StrictUb,
    /// Conservative fail-closed boundary (either `anneal-lower-cpp` rejection
    /// or `Trusted.CppSemantics` `.fault .unsupported`).
    ExpectedUnsupported,
}

/// Where an `Unsupported` rejection occurred on the Lean leg.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsupportedStage {
    /// Rejected by `anneal-lower-cpp` before Lean elaboration (e.g., SSENF
    /// unsequenced side-effects, `volatile`, unions, unsupported policy).
    Lowering,
    /// Rejected by `Trusted.CppSemantics.initCppState` before stepping.
    Init,
    /// Rejected by `Trusted.CppSemantics.evalStep` during execution.
    Step,
}

/// Observed terminal outcome from either the Lean leg or a compiler/UBSan leg.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum LegOutcome {
    /// Normal return with a canonical scalar value.
    Returned { value: CppScalarValue },
    /// Undefined Behavior detected (`.fault .undefined` in Lean, or UBSan/ASan
    /// runtime trap / fatal signal on a compiler leg).
    UndefinedBehavior { detail: String },
    /// Conservative unsupported rejection on the Lean/lowering leg.
    Unsupported { stage: UnsupportedStage, detail: String },
    /// Fuel exhausted before reaching a terminal state on the Lean leg.
    OutOfFuel { fuel: usize },
    /// Compilation failed on a compiler leg.
    CompileError { detail: String },
    /// Tooling, I/O, or protocol error.
    ToolError { detail: String },
}

/// Mechanical UB-witness classification computed purely from observed sanitizer
/// and Lean model outcomes.
///
/// Only [`WitnessClass::Confirmed`] may be reported as real C/C++ UB.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WitnessClass {
    /// Both a compiler sanitizer or hardware-fault leg and Lean
    /// `.fault .undefined` triggered on the same input.
    Confirmed,
    /// A compiler sanitizer/hardware-fault leg triggered while Lean returned a
    /// defined value (model soundness/completeness gap).
    ModelGap,
    /// Lean faulted `.undefined` while the compiler leg(s) returned normally
    /// without any sanitizer trap (unconfirmed: either model over-strictness or
    /// a sanitizer blind spot).
    ModelOnly,
    /// Neither Lean nor any compiler leg observed UB, and all legs completed
    /// cleanly with defined return values.
    NotAWitness,
    /// At least one leg failed to execute cleanly (compile error, tool error,
    /// out-of-fuel, or unsupported rejection), so no UB witness conclusion can
    /// be drawn.
    Inconclusive,
}

impl WitnessClass {
    /// Returns `true` iff this classification authorizes reporting real
    /// C/C++ UB.
    pub const fn is_reportable_ub(self) -> bool {
        matches!(self, Self::Confirmed)
    }
}

/// Classify a candidate UB witness from observed Lean and compiler outcomes.
pub fn classify_witness(
    lean: &LegOutcome,
    primary_compiler: &LegOutcome,
    secondary_compiler: Option<&LegOutcome>,
) -> WitnessClass {
    let compiler_errored = |out: &LegOutcome| {
        !matches!(out, LegOutcome::Returned { .. } | LegOutcome::UndefinedBehavior { .. })
    };
    if compiler_errored(primary_compiler) || secondary_compiler.is_some_and(compiler_errored) {
        return WitnessClass::Inconclusive;
    }

    let sanitizer_fired = matches!(primary_compiler, LegOutcome::UndefinedBehavior { .. })
        || matches!(secondary_compiler, Some(LegOutcome::UndefinedBehavior { .. }));

    match lean {
        LegOutcome::UndefinedBehavior { .. } => {
            if sanitizer_fired {
                WitnessClass::Confirmed
            } else {
                WitnessClass::ModelOnly
            }
        }
        LegOutcome::Returned { .. } => {
            if sanitizer_fired {
                WitnessClass::ModelGap
            } else {
                WitnessClass::NotAWitness
            }
        }
        LegOutcome::Unsupported { .. }
        | LegOutcome::OutOfFuel { .. }
        | LegOutcome::CompileError { .. }
        | LegOutcome::ToolError { .. } => WitnessClass::Inconclusive,
    }
}

/// Six-state differential oracle verdict for one corpus case.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Verdict {
    /// Defined case where Lean and all compiler leg(s) agreed on the exact
    /// scalar return value (and optional pinned `expected_return`).
    DefinedMatch { value: CppScalarValue },
    /// Failing semantic discrepancy: value mismatch between legs, unsound
    /// missed UB (compiler trapped while Lean returned defined), false-positive
    /// UB (Lean faulted UB on a defined case), or mismatch against a pinned
    /// expected value.
    DefinedMismatch { detail: String },
    /// Strict UB case confirmed by both Lean `.fault .undefined` and at least
    /// one compiler sanitizer/hardware-fault leg.
    StrictUbConfirmed { detail: String },
    /// Strict UB case where Lean faulted `.undefined` on an expected
    /// sanitizer-blind case (`ubsan_detectable == false`) without sanitizer
    /// confirmation. Passes corpus regression checks, but is strictly
    /// unconfirmed and must never be reported as confirmed real C/C++ UB.
    StrictUbModelOnly { detail: String },
    /// Expected fail-closed `.unsupported` boundary confirmed at lowering,
    /// init, or step time.
    ExpectedUnsupported { stage: UnsupportedStage, detail: String },
    /// Failing infrastructure, fuel, unexpected-unsupported, or vacuity error.
    UnexpectedError { detail: String },
}

impl Verdict {
    /// Returns `true` iff this verdict is an admissible passing outcome.
    pub const fn is_pass(&self) -> bool {
        matches!(
            self,
            Self::DefinedMatch { .. }
                | Self::StrictUbConfirmed { .. }
                | Self::StrictUbModelOnly { .. }
                | Self::ExpectedUnsupported { .. }
        )
    }

    /// Returns `true` iff this verdict witnesses sanitizer-confirmed C/C++ UB.
    pub const fn is_sanitizer_confirmed_ub(&self) -> bool {
        matches!(self, Self::StrictUbConfirmed { .. })
    }

    /// Short uppercase tag for human-readable reports.
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::DefinedMatch { .. } => "DEFINED_MATCH",
            Self::DefinedMismatch { .. } => "DEFINED_MISMATCH",
            Self::StrictUbConfirmed { .. } => "STRICT_UB_CONFIRMED",
            Self::StrictUbModelOnly { .. } => "STRICT_UB_MODEL_ONLY",
            Self::ExpectedUnsupported { .. } => "EXPECTED_UNSUPPORTED",
            Self::UnexpectedError { .. } => "UNEXPECTED_ERROR",
        }
    }
}

/// Policy knobs for classifying a single corpus case's observed outcomes.
#[derive(Clone, Debug)]
pub struct VerdictSpec<'a> {
    pub expectation: CaseExpectation,
    pub expected_return: Option<&'a CppScalarValue>,
    /// When `expectation == StrictUb`, whether the primary compiler/UBSan leg
    /// is expected to trap. Set `false` only for UB classes that UBSan/ASan
    /// cannot instrument (such as uninitialized local reads or subobject
    /// provenance violations), where Lean's stricter `.fault .undefined` is
    /// still sound.
    pub ubsan_detectable: bool,
    /// Optional expected stage when `expectation == ExpectedUnsupported`.
    pub expected_unsupported_stage: Option<UnsupportedStage>,
}

/// Classify a case given its expectation, the Lean leg outcome, the primary
/// compiler/UBSan leg outcome, and an optional secondary compiler leg (e.g.
/// `g++`/`gcc`).
pub fn classify_case(
    spec: &VerdictSpec<'_>,
    lean: &LegOutcome,
    primary_compiler: &LegOutcome,
    secondary_compiler: Option<&LegOutcome>,
) -> Verdict {
    // Any infrastructure or fuel failure on the Lean leg fails closed first.
    match lean {
        LegOutcome::ToolError { detail } => {
            return Verdict::UnexpectedError { detail: format!("lean tool error: {detail}") };
        }
        LegOutcome::OutOfFuel { fuel } => {
            return Verdict::UnexpectedError { detail: format!("lean out of fuel ({fuel} steps)") };
        }
        LegOutcome::CompileError { detail } => {
            return Verdict::UnexpectedError {
                detail: format!("lean elaboration error: {detail}"),
            };
        }
        _ => {}
    }

    // Any infrastructure error on a compiler leg also fails closed.
    if let LegOutcome::ToolError { detail } = primary_compiler {
        return Verdict::UnexpectedError {
            detail: format!("primary compiler tool error: {detail}"),
        };
    }
    if let Some(LegOutcome::ToolError { detail }) = secondary_compiler {
        return Verdict::UnexpectedError {
            detail: format!("secondary compiler tool error: {detail}"),
        };
    }

    match spec.expectation {
        CaseExpectation::Defined => {
            classify_defined(spec.expected_return, lean, primary_compiler, secondary_compiler)
        }
        CaseExpectation::StrictUb => {
            classify_strict_ub(spec.ubsan_detectable, lean, primary_compiler, secondary_compiler)
        }
        CaseExpectation::ExpectedUnsupported => classify_expected_unsupported(
            spec.expected_unsupported_stage,
            lean,
            primary_compiler,
            secondary_compiler,
        ),
    }
}

fn classify_defined(
    expected_return: Option<&CppScalarValue>,
    lean: &LegOutcome,
    primary: &LegOutcome,
    secondary: Option<&LegOutcome>,
) -> Verdict {
    let primary_val = match primary {
        LegOutcome::Returned { value } => value,
        LegOutcome::UndefinedBehavior { detail } => match lean {
            LegOutcome::Returned { value } => {
                return Verdict::DefinedMismatch {
                    detail: format!(
                        "unsound missed UB: compiler trapped ({detail}) while Lean returned {value}"
                    ),
                };
            }
            other => {
                return Verdict::UnexpectedError {
                    detail: format!(
                        "defined case trapped in compiler ({detail}); Lean reported {other:?}"
                    ),
                };
            }
        },
        LegOutcome::CompileError { detail } => {
            return Verdict::UnexpectedError {
                detail: format!("primary compiler failed to compile defined case: {detail}"),
            };
        }
        other => {
            return Verdict::UnexpectedError {
                detail: format!("unexpected primary compiler outcome on defined case: {other:?}"),
            };
        }
    };

    if let Some(sec) = secondary {
        match sec {
            LegOutcome::Returned { value: sec_val } => {
                if sec_val != primary_val {
                    return Verdict::DefinedMismatch {
                        detail: format!(
                            "compiler legs disagreed on defined case: primary={primary_val}, secondary={sec_val}"
                        ),
                    };
                }
            }
            LegOutcome::UndefinedBehavior { detail } => {
                return Verdict::DefinedMismatch {
                    detail: format!(
                        "secondary compiler trapped ({detail}) on defined case where primary returned {primary_val}"
                    ),
                };
            }
            LegOutcome::CompileError { detail } => {
                return Verdict::UnexpectedError {
                    detail: format!("secondary compiler failed to compile defined case: {detail}"),
                };
            }
            other => {
                return Verdict::UnexpectedError {
                    detail: format!(
                        "unexpected secondary compiler outcome on defined case: {other:?}"
                    ),
                };
            }
        }
    }

    match lean {
        LegOutcome::Returned { value: lean_val } => {
            if lean_val != primary_val {
                Verdict::DefinedMismatch {
                    detail: format!(
                        "value mismatch: Lean returned {lean_val}, compiler returned {primary_val}"
                    ),
                }
            } else if let Some(exp) = expected_return {
                if lean_val != exp {
                    Verdict::DefinedMismatch {
                        detail: format!(
                            "both legs returned {lean_val}, expected pinned value {exp}"
                        ),
                    }
                } else {
                    Verdict::DefinedMatch { value: lean_val.clone() }
                }
            } else {
                Verdict::DefinedMatch { value: lean_val.clone() }
            }
        }
        LegOutcome::UndefinedBehavior { detail } => Verdict::DefinedMismatch {
            detail: format!(
                "false-positive UB in Lean ({detail}) where compiler returned {primary_val}"
            ),
        },
        LegOutcome::Unsupported { stage, detail } => Verdict::UnexpectedError {
            detail: format!("unexpected {stage:?} unsupported on defined case: {detail}"),
        },
        other => Verdict::UnexpectedError {
            detail: format!("unexpected Lean outcome on defined case: {other:?}"),
        },
    }
}

fn classify_strict_ub(
    ubsan_detectable: bool,
    lean: &LegOutcome,
    primary: &LegOutcome,
    secondary: Option<&LegOutcome>,
) -> Verdict {
    if let LegOutcome::CompileError { detail } = primary {
        return Verdict::UnexpectedError {
            detail: format!("primary compiler failed to compile strict_ub case: {detail}"),
        };
    }
    if let Some(LegOutcome::CompileError { detail }) = secondary {
        return Verdict::UnexpectedError {
            detail: format!("secondary compiler failed to compile strict_ub case: {detail}"),
        };
    }
    if !matches!(primary, LegOutcome::Returned { .. } | LegOutcome::UndefinedBehavior { .. }) {
        return Verdict::UnexpectedError {
            detail: format!("unexpected primary compiler outcome on strict_ub case: {primary:?}"),
        };
    }
    if let Some(sec) = secondary {
        if !matches!(sec, LegOutcome::Returned { .. } | LegOutcome::UndefinedBehavior { .. }) {
            return Verdict::UnexpectedError {
                detail: format!("unexpected secondary compiler outcome on strict_ub case: {sec:?}"),
            };
        }
    }

    let primary_ub = matches!(primary, LegOutcome::UndefinedBehavior { .. });
    let secondary_ub = matches!(secondary, Some(LegOutcome::UndefinedBehavior { .. }));
    let any_compiler_ub = primary_ub || secondary_ub;

    match lean {
        LegOutcome::Returned { value } => {
            if any_compiler_ub {
                Verdict::DefinedMismatch {
                    detail: format!(
                        "unsound missed UB: compiler UBSan/ASan trapped while Lean returned {value}"
                    ),
                }
            } else {
                Verdict::UnexpectedError {
                    detail: format!(
                        "vacuous strict_ub case: neither Lean ({value}) nor compiler detected UB"
                    ),
                }
            }
        }
        LegOutcome::UndefinedBehavior { detail } => {
            if ubsan_detectable && !any_compiler_ub {
                return Verdict::UnexpectedError {
                    detail: format!(
                        "Lean caught UB ({detail}), but expected UBSan/ASan trap did not fire (primary={primary:?}, secondary={secondary:?})"
                    ),
                };
            }
            if any_compiler_ub {
                Verdict::StrictUbConfirmed {
                    detail: format!("Lean UB ({detail}) confirmed by compiler sanitizer"),
                }
            } else {
                Verdict::StrictUbModelOnly {
                    detail: format!("Lean strict UB ({detail}); unconfirmed by compiler sanitizer"),
                }
            }
        }
        LegOutcome::Unsupported { stage, detail } => Verdict::UnexpectedError {
            detail: format!("unexpected {stage:?} unsupported on strict_ub case: {detail}"),
        },
        other => Verdict::UnexpectedError {
            detail: format!("unexpected Lean outcome on strict_ub case: {other:?}"),
        },
    }
}

fn classify_expected_unsupported(
    expected_stage: Option<UnsupportedStage>,
    lean: &LegOutcome,
    primary: &LegOutcome,
    secondary: Option<&LegOutcome>,
) -> Verdict {
    if let LegOutcome::CompileError { detail } = primary {
        return Verdict::UnexpectedError {
            detail: format!(
                "expected_unsupported case failed to compile in primary compiler: {detail}"
            ),
        };
    }
    if let Some(LegOutcome::CompileError { detail }) = secondary {
        return Verdict::UnexpectedError {
            detail: format!(
                "expected_unsupported case failed to compile in secondary compiler: {detail}"
            ),
        };
    }
    match lean {
        LegOutcome::Unsupported { stage, detail } => {
            if let Some(exp_stage) = expected_stage {
                if *stage != exp_stage {
                    return Verdict::UnexpectedError {
                        detail: format!(
                            "unsupported rejection happened at {stage:?}, expected {exp_stage:?}: {detail}"
                        ),
                    };
                }
            }
            Verdict::ExpectedUnsupported { stage: *stage, detail: detail.clone() }
        }
        LegOutcome::Returned { value } => Verdict::UnexpectedError {
            detail: format!("expected_unsupported case unexpectedly returned {value}"),
        },
        LegOutcome::UndefinedBehavior { detail } => Verdict::UnexpectedError {
            detail: format!("expected_unsupported case unexpectedly faulted UB ({detail})"),
        },
        other => Verdict::UnexpectedError {
            detail: format!("unexpected Lean outcome on expected_unsupported case: {other:?}"),
        },
    }
}
