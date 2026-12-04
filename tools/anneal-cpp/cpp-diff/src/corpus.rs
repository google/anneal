// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Inline C11 and C++20 differential corpus for `Trusted.CppSemantics`.
//!
//! Every fixture is stored inline so offline CI (`tools-anneal-cpp`) validates
//! corpus parsing, filtering, and driver generation with zero external files.

use serde::{Deserialize, Serialize};

use crate::verdict::{
    CaseExpectation, CppBufferArg, CppIntWidth, CppScalarValue, CppSign, UnsupportedStage,
    VerdictSpec,
};

/// Source language standard for a corpus case.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Language {
    C11,
    Cpp20,
}

impl Language {
    /// File extension for temporary source files.
    pub const fn extension(self) -> &'static str {
        match self {
            Self::C11 => "c",
            Self::Cpp20 => "cpp",
        }
    }

    /// Standard flags passed to both `anneal-clang-dump` and the host compiler.
    pub const fn default_flags(self) -> &'static [&'static str] {
        match self {
            Self::C11 => &["-std=c11", "-fno-strict-aliasing"],
            Self::Cpp20 => &["-std=c++20", "-fno-exceptions", "-fno-strict-aliasing"],
        }
    }
}

/// Scalar return type descriptor used to generate the C/C++ runner harness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReturnType {
    Void,
    Bool,
    I8,
    U8,
    U16,
    I32,
    U32,
    I64,
    U64,
}

impl ReturnType {
    /// Canonical C11/C++20 type spelling for the return-capture variable.
    pub const fn c_type(self) -> &'static str {
        match self {
            Self::Void => "void",
            Self::Bool => "bool",
            Self::I8 => "int8_t",
            Self::U8 => "uint8_t",
            Self::U16 => "uint16_t",
            Self::I32 => "int32_t",
            Self::U32 => "uint32_t",
            Self::I64 => "int64_t",
            Self::U64 => "uint64_t",
        }
    }

    /// Expected `(width, sign)` for integer returns (`None` for `Void`/`Bool`).
    pub const fn int_spec(self) -> Option<(CppIntWidth, CppSign)> {
        match self {
            Self::Void | Self::Bool => None,
            Self::I8 => Some((CppIntWidth::W8, CppSign::Signed)),
            Self::U8 => Some((CppIntWidth::W8, CppSign::Unsigned)),
            Self::U16 => Some((CppIntWidth::W16, CppSign::Unsigned)),
            Self::I32 => Some((CppIntWidth::W32, CppSign::Signed)),
            Self::U32 => Some((CppIntWidth::W32, CppSign::Unsigned)),
            Self::I64 => Some((CppIntWidth::W64, CppSign::Signed)),
            Self::U64 => Some((CppIntWidth::W64, CppSign::Unsigned)),
        }
    }
}

/// High-level semantic category for reporting and filtering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Category {
    IntPromotionsAndWrap,
    CharSignedness,
    Shifts,
    DivisionAndModulo,
    Bitfields,
    StructPaddingAndUninit,
    PointersAndBounds,
    ControlFlowShortCircuit,
    ConstQualifiers,
    Cpp20Features,
    SsenfAndPolicyBoundaries,
    UbWitnesses,
}

/// One self-contained C11/C++20 differential test case.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CorpusCase {
    pub id: String,
    pub category: Category,
    pub language: Language,
    pub entry: String,
    pub return_type: ReturnType,
    pub args: Vec<CppScalarValue>,
    pub extra_flags: Vec<String>,
    pub expectation: CaseExpectation,
    pub expected_return: Option<CppScalarValue>,
    /// For `StrictUb` cases, whether Clang/GCC `-fsanitize=undefined,address`
    /// is expected to trap.
    pub ubsan_detectable: bool,
    /// Optional expected rejection stage for `ExpectedUnsupported` cases.
    pub expected_unsupported_stage: Option<UnsupportedStage>,
    pub description: String,
    pub source: String,
}

impl CorpusCase {
    /// Build a [`VerdictSpec`] borrowing this case's expected-outcome metadata.
    pub fn verdict_spec(&self) -> VerdictSpec<'_> {
        VerdictSpec {
            expectation: self.expectation,
            expected_return: self.expected_return.as_ref(),
            ubsan_detectable: self.ubsan_detectable,
            expected_unsupported_stage: self.expected_unsupported_stage,
        }
    }

    /// Return the combined frontend/compiler flags for this case.
    pub fn all_flags(&self) -> Vec<String> {
        let mut flags: Vec<String> =
            self.language.default_flags().iter().map(|s| (*s).to_owned()).collect();
        flags.extend(self.extra_flags.iter().cloned());
        flags
    }

    /// Validate internal metadata consistency (non-empty ID, identifier safety,
    /// and matching return-type annotations).
    pub fn validate(&self) -> Result<(), String> {
        if self.id.is_empty()
            || !self.id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !self.id.as_bytes()[0].is_ascii_alphabetic()
        {
            return Err(format!("invalid case id {:?}", self.id));
        }
        if self.entry.is_empty()
            || !self.entry.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(format!("case {:?} has invalid entry {:?}", self.id, self.entry));
        }
        if self.source.trim().is_empty() {
            return Err(format!("case {:?} has empty source", self.id));
        }
        for (idx, arg) in self.args.iter().enumerate() {
            if matches!(arg, CppScalarValue::NullPtr { .. } | CppScalarValue::Buffer(_)) {
                arg.validate_arg().map_err(|e| format!("case {:?} arg {idx}: {e}", self.id))?;
            }
        }
        if let Some(exp) = &self.expected_return {
            if self.expectation != CaseExpectation::Defined {
                return Err(format!(
                    "case {:?} sets expected_return but expectation is {:?}",
                    self.id, self.expectation
                ));
            }
            let type_ok = match (self.return_type, exp) {
                (ReturnType::Void, CppScalarValue::Void) => true,
                (ReturnType::Bool, CppScalarValue::Bool { .. }) => true,
                (rt, CppScalarValue::Int { width, sign, .. }) => {
                    rt.int_spec() == Some((*width, *sign))
                }
                _ => false,
            };
            if !type_ok {
                return Err(format!(
                    "case {:?} expected_return {exp:?} disagrees with return_type {:?}",
                    self.id, self.return_type
                ));
            }
        }
        Ok(())
    }
}

struct CaseBuilder {
    case: CorpusCase,
}

impl CaseBuilder {
    fn c11(
        id: &str,
        category: Category,
        entry: &str,
        return_type: ReturnType,
        expectation: CaseExpectation,
        description: &str,
        source: &str,
    ) -> Self {
        Self {
            case: CorpusCase {
                id: id.to_owned(),
                category,
                language: Language::C11,
                entry: entry.to_owned(),
                return_type,
                args: Vec::new(),
                extra_flags: Vec::new(),
                expectation,
                expected_return: None,
                ubsan_detectable: expectation == CaseExpectation::StrictUb,
                expected_unsupported_stage: None,
                description: description.to_owned(),
                source: source.to_owned(),
            },
        }
    }

    fn cpp20(
        id: &str,
        category: Category,
        entry: &str,
        return_type: ReturnType,
        expectation: CaseExpectation,
        description: &str,
        source: &str,
    ) -> Self {
        let mut b = Self::c11(id, category, entry, return_type, expectation, description, source);
        b.case.language = Language::Cpp20;
        b
    }

    fn args(mut self, args: impl Into<Vec<CppScalarValue>>) -> Self {
        self.case.args = args.into();
        self
    }

    fn flag(mut self, flag: &str) -> Self {
        self.case.extra_flags.push(flag.to_owned());
        self
    }

    fn expect_val(mut self, val: CppScalarValue) -> Self {
        self.case.expected_return = Some(val);
        self
    }

    fn beyond_ubsan(mut self) -> Self {
        self.case.ubsan_detectable = false;
        self
    }

    fn unsupported_stage(mut self, stage: UnsupportedStage) -> Self {
        self.case.expected_unsupported_stage = Some(stage);
        self
    }

    fn build(self) -> CorpusCase {
        self.case
    }
}

/// Return the full built-in C11/C++20 differential corpus (50+ cases).
pub fn default_corpus() -> Vec<CorpusCase> {
    let mut cases = Vec::with_capacity(56);
    add_int_promotion_cases(&mut cases);
    add_char_signedness_cases(&mut cases);
    add_shift_cases(&mut cases);
    add_div_rem_cases(&mut cases);
    add_bitfield_cases(&mut cases);
    add_struct_padding_and_uninit_cases(&mut cases);
    add_pointer_and_bounds_cases(&mut cases);
    add_control_flow_cases(&mut cases);
    add_const_cases(&mut cases);
    add_cpp20_cases(&mut cases);
    add_ssenf_and_policy_cases(&mut cases);
    add_ub_witness_cases(&mut cases);
    cases
}

fn add_int_promotion_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_add_i32_defined",
            Category::IntPromotionsAndWrap,
            "add_i32",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Basic defined 32-bit signed integer addition",
            "#include <stdint.h>\nint32_t add_i32(int32_t a, int32_t b) { return a + b; }\n",
        )
        .args(vec![CppScalarValue::i32(19), CppScalarValue::i32(23)])
        .expect_val(CppScalarValue::i32(42))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i8_int_promotion",
            Category::IntPromotionsAndWrap,
            "promo_i8",
            ReturnType::I32,
            CaseExpectation::Defined,
            "int8_t addition promotes to int (100 + 100 = 200 without overflow)",
            "#include <stdint.h>\nint32_t promo_i8(int8_t a, int8_t b) { return a + b; }\n",
        )
        .args(vec![CppScalarValue::i8(100), CppScalarValue::i8(100)])
        .expect_val(CppScalarValue::i32(200))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_u16_int_promotion_sub",
            Category::IntPromotionsAndWrap,
            "promo_u16_sub",
            ReturnType::I32,
            CaseExpectation::Defined,
            "uint16_t subtraction promotes to signed int (1 - 2 = -1)",
            "#include <stdint.h>\nint32_t promo_u16_sub(uint16_t a, uint16_t b) { return a - b; }\n",
        )
        .args(vec![CppScalarValue::u16(1), CppScalarValue::u16(2)])
        .expect_val(CppScalarValue::i32(-1))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_u32_wrap_add",
            Category::IntPromotionsAndWrap,
            "wrap_u32_add",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Unsigned uint32_t addition wraps modulo 2^32",
            "#include <stdint.h>\nuint32_t wrap_u32_add(uint32_t a, uint32_t b) { return a + b; }\n",
        )
        .args(vec![CppScalarValue::u32(u32::MAX), CppScalarValue::u32(5)])
        .expect_val(CppScalarValue::u32(4))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_u32_wrap_sub",
            Category::IntPromotionsAndWrap,
            "wrap_u32_sub",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Unsigned uint32_t subtraction underflows modulo 2^32",
            "#include <stdint.h>\nuint32_t wrap_u32_sub(uint32_t a, uint32_t b) { return a - b; }\n",
        )
        .args(vec![CppScalarValue::u32(0), CppScalarValue::u32(1)])
        .expect_val(CppScalarValue::u32(u32::MAX))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i32_overflow_isoub",
            Category::IntPromotionsAndWrap,
            "ovf_i32_iso",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Signed int32_t addition overflow under isoUB is strict UB",
            "#include <stdint.h>\nint32_t ovf_i32_iso(int32_t a, int32_t b) { return a + b; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MAX), CppScalarValue::i32(1)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i32_overflow_wrapv",
            Category::IntPromotionsAndWrap,
            "ovf_i32_wrapv",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Signed int32_t overflow wraps to INT32_MIN under -fwrapv",
            "#include <stdint.h>\nint32_t ovf_i32_wrapv(int32_t a, int32_t b) { return a + b; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MAX), CppScalarValue::i32(1)])
        .flag("-fwrapv")
        .expect_val(CppScalarValue::i32(i32::MIN))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i32_neg_min_isoub",
            Category::IntPromotionsAndWrap,
            "neg_min_iso",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Negating INT32_MIN under isoUB is strict UB",
            "#include <stdint.h>\nint32_t neg_min_iso(int32_t x) { return -x; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MIN)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i32_neg_min_wrapv",
            Category::IntPromotionsAndWrap,
            "neg_min_wrapv",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Negating INT32_MIN under -fwrapv wraps to INT32_MIN",
            "#include <stdint.h>\nint32_t neg_min_wrapv(int32_t x) { return -x; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MIN)])
        .flag("-fwrapv")
        .expect_val(CppScalarValue::i32(i32::MIN))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_i32_mul_overflow_isoub",
            Category::IntPromotionsAndWrap,
            "mul_ovf_iso",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Signed int32_t multiplication overflow under isoUB is strict UB",
            "#include <stdint.h>\nint32_t mul_ovf_iso(int32_t a, int32_t b) { return a * b; }\n",
        )
        .args(vec![CppScalarValue::i32(50_000), CppScalarValue::i32(50_000)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_narrowing_cast_wrap",
            Category::IntPromotionsAndWrap,
            "narrow_cast",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Converting uint32_t 0x80000000 to int32_t wraps mod 2^32 on LP64",
            "#include <stdint.h>\nint32_t narrow_cast(uint32_t x) { return (int32_t)x; }\n",
        )
        .args(vec![CppScalarValue::u32(0x8000_0000)])
        .expect_val(CppScalarValue::i32(i32::MIN))
        .build(),
    );
}

fn add_char_signedness_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_signed_char_negative",
            Category::CharSignedness,
            "char_to_i32_s",
            ReturnType::I32,
            CaseExpectation::Defined,
            "char 0xFF widens to -1 under -fsigned-char",
            "#include <stdint.h>\nint32_t char_to_i32_s(void) { char c = (char)0xFF; return (int32_t)c; }\n",
        )
        .flag("-fsigned-char")
        .expect_val(CppScalarValue::i32(-1))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_unsigned_char_positive",
            Category::CharSignedness,
            "char_to_i32_u",
            ReturnType::I32,
            CaseExpectation::Defined,
            "char 0xFF widens to 255 under -funsigned-char",
            "#include <stdint.h>\nint32_t char_to_i32_u(void) { char c = (char)0xFF; return (int32_t)c; }\n",
        )
        .flag("-funsigned-char")
        .expect_val(CppScalarValue::i32(255))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_char_signed_cmp_flag",
            Category::CharSignedness,
            "char_is_neg",
            ReturnType::I32,
            CaseExpectation::Defined,
            "char comparison respects -fsigned-char policy",
            "#include <stdint.h>\nint32_t char_is_neg(void) { char c = (char)200; return c < 0 ? 1 : 0; }\n",
        )
        .flag("-fsigned-char")
        .expect_val(CppScalarValue::i32(1))
        .build(),
    );
}

fn add_shift_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_shl_u32_valid",
            Category::Shifts,
            "shl_u32",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Unsigned left shift by 31 sets the top bit cleanly",
            "#include <stdint.h>\nuint32_t shl_u32(uint32_t x, uint32_t s) { return x << s; }\n",
        )
        .args(vec![CppScalarValue::u32(1), CppScalarValue::u32(31)])
        .expect_val(CppScalarValue::u32(0x8000_0000))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_shr_i32_negative_arith",
            Category::Shifts,
            "shr_i32_neg",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Signed right shift of negative int32_t performs arithmetic shift",
            "#include <stdint.h>\nint32_t shr_i32_neg(int32_t x, int32_t s) { return x >> s; }\n",
        )
        .args(vec![CppScalarValue::i32(-8), CppScalarValue::i32(1)])
        .expect_val(CppScalarValue::i32(-4))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_shl_ge_width_ub",
            Category::Shifts,
            "shl_ge_width",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Shift count equal to bit width (32) is strict UB",
            "#include <stdint.h>\nint32_t shl_ge_width(int32_t x, int32_t s) { return x << s; }\n",
        )
        .args(vec![CppScalarValue::i32(1), CppScalarValue::i32(32)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_shr_negative_count_ub",
            Category::Shifts,
            "shr_neg_cnt",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Negative shift count (-1) is strict UB",
            "#include <stdint.h>\nint32_t shr_neg_cnt(int32_t x, int32_t s) { return x >> s; }\n",
        )
        .args(vec![CppScalarValue::i32(16), CppScalarValue::i32(-1)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_shl_negative_lhs_unsupported",
            Category::Shifts,
            "shl_neg_lhs",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Left-shifting a negative int is UB in C11 but defined in C++20",
            "#include <stdint.h>\nint32_t shl_neg_lhs(int32_t x, int32_t s) { return x << s; }\n",
        )
        .args(vec![CppScalarValue::i32(-1), CppScalarValue::i32(1)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_shl_into_sign_bit_unsupported",
            Category::Shifts,
            "shl_sign_bit",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Signed left shift into the sign bit diverges between C11 and C++20",
            "#include <stdint.h>\nint32_t shl_sign_bit(int32_t x, int32_t s) { return x << s; }\n",
        )
        .args(vec![CppScalarValue::i32(1), CppScalarValue::i32(31)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );
}

fn add_div_rem_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_div_rem_neg_defined",
            Category::DivisionAndModulo,
            "div_rem_neg",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Signed division and remainder truncate toward zero (-7/2=-3, -7%2=-1)",
            "#include <stdint.h>\nint32_t div_rem_neg(int32_t a, int32_t b) {\n  int32_t q = a / b;\n  int32_t r = a % b;\n  return q * 10 + r;\n}\n",
        )
        .args(vec![CppScalarValue::i32(-7), CppScalarValue::i32(2)])
        .expect_val(CppScalarValue::i32(-31))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_div_by_zero_ub",
            Category::DivisionAndModulo,
            "div_zero",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Signed integer division by zero is strict UB",
            "#include <stdint.h>\nint32_t div_zero(int32_t a, int32_t b) { return a / b; }\n",
        )
        .args(vec![CppScalarValue::i32(10), CppScalarValue::i32(0)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_rem_by_zero_ub",
            Category::DivisionAndModulo,
            "rem_zero",
            ReturnType::U32,
            CaseExpectation::StrictUb,
            "Unsigned remainder by zero is strict UB",
            "#include <stdint.h>\nuint32_t rem_zero(uint32_t a, uint32_t b) { return a % b; }\n",
        )
        .args(vec![CppScalarValue::u32(10), CppScalarValue::u32(0)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_int_min_div_neg1_ub",
            Category::DivisionAndModulo,
            "div_min_neg1",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "INT32_MIN / -1 overflows and is strict UB even under -fwrapv",
            "#include <stdint.h>\nint32_t div_min_neg1(int32_t a, int32_t b) { return a / b; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MIN), CppScalarValue::i32(-1)])
        .flag("-fwrapv")
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_int_min_rem_neg1_ub",
            Category::DivisionAndModulo,
            "rem_min_neg1",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "INT32_MIN % -1 is strict UB",
            "#include <stdint.h>\nint32_t rem_min_neg1(int32_t a, int32_t b) { return a % b; }\n",
        )
        .args(vec![CppScalarValue::i32(i32::MIN), CppScalarValue::i32(-1)])
        .build(),
    );
}

fn add_bitfield_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_bitfield_unsigned_trunc",
            Category::Bitfields,
            "bf_unsigned",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Unsigned bitfield assignment truncates modulo 2^width",
            "#include <stdint.h>\nstruct BfU { uint32_t a : 3; uint32_t b : 5; uint32_t rest : 24; };\nuint32_t bf_unsigned(uint32_t x, uint32_t y) {\n  struct BfU s = {0};\n  s.a = x;\n  s.b = y;\n  return s.a + s.b * 10u;\n}\n",
        )
        .args(vec![CppScalarValue::u32(9), CppScalarValue::u32(20)])
        .expect_val(CppScalarValue::u32(201))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_bitfield_signed_sign_ext",
            Category::Bitfields,
            "bf_signed",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Signed 4-bit bitfield sign-extends negative values on read",
            "#include <stdint.h>\nstruct BfS { int32_t a : 4; int32_t b : 4; int32_t rest : 24; };\nint32_t bf_signed(int32_t x, int32_t y) {\n  struct BfS s = {0};\n  s.a = x;\n  s.b = y;\n  return s.a * 10 + s.b;\n}\n",
        )
        .args(vec![CppScalarValue::i32(-3), CppScalarValue::i32(8)])
        .expect_val(CppScalarValue::i32(-38))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_bitfield_neighbor_preserve",
            Category::Bitfields,
            "bf_preserve",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Overwriting a middle bitfield preserves neighboring bitfields",
            "#include <stdint.h>\nstruct Bf3 { uint32_t a : 3; uint32_t b : 4; uint32_t c : 5; uint32_t rest : 20; };\nuint32_t bf_preserve(void) {\n  struct Bf3 s = {0};\n  s.a = 5u;\n  s.b = 11u;\n  s.c = 27u;\n  s.b = 3u;\n  return (s.a << 9) | (s.b << 5) | s.c;\n}\n",
        )
        .expect_val(CppScalarValue::u32((5 << 9) | (3 << 5) | 27))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_bitfield_padded_init_unsupported",
            Category::Bitfields,
            "bf_padded_init",
            ReturnType::U32,
            CaseExpectation::ExpectedUnsupported,
            "Padded bitfield struct {0}-init omits zeroInit and hits partial-byte .uninit RMW guard",
            "#include <stdint.h>\nstruct BfPad { uint32_t a : 3; uint32_t b : 5; };\nuint32_t bf_padded_init(uint32_t x) {\n  struct BfPad s = {0};\n  s.a = x;\n  return s.a;\n}\n",
        )
        .args(vec![CppScalarValue::u32(5)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );
}

fn add_struct_padding_and_uninit_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_struct_padded_member_access",
            Category::StructPaddingAndUninit,
            "padded_sum",
            ReturnType::U32,
            CaseExpectation::Defined,
            "Zero-initialized padded struct reads/writes named members cleanly",
            "#include <stdint.h>\nstruct Padded { uint8_t tag; uint32_t val; };\nuint32_t padded_sum(uint8_t t, uint32_t v) {\n  struct Padded p = {0};\n  p.tag = t;\n  p.val = v;\n  return (uint32_t)p.tag + p.val;\n}\n",
        )
        .args(vec![CppScalarValue::u8(7), CppScalarValue::u32(1000)])
        .expect_val(CppScalarValue::u32(1007))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_uninit_i32_local_read_ub",
            Category::StructPaddingAndUninit,
            "uninit_i32",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Reading an uninitialized int32_t local faults .undefined in Lean",
            "#include <stdint.h>\nint32_t uninit_i32(int32_t flag) {\n  int32_t x;\n  if (flag != 0) { x = 1; }\n  return x;\n}\n",
        )
        .args(vec![CppScalarValue::i32(0)])
        .beyond_ubsan()
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_uninit_char_local_unsupported",
            Category::StructPaddingAndUninit,
            "uninit_uchar",
            ReturnType::U8,
            CaseExpectation::ExpectedUnsupported,
            "Reading uninitialized unsigned char is .unsupported (C11 vs C++20)",
            "#include <stdint.h>\nuint8_t uninit_uchar(int32_t flag) {\n  unsigned char c;\n  if (flag != 0) { c = 1u; }\n  return c;\n}\n",
        )
        .args(vec![CppScalarValue::i32(0)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_struct_padded_subobj_addr_unsupported",
            Category::StructPaddingAndUninit,
            "padded_subobj_addr",
            ReturnType::U32,
            CaseExpectation::ExpectedUnsupported,
            "Taking address of a member inside a padded struct is .unsupported",
            "#include <stdint.h>\nstruct Padded2 { uint8_t tag; uint32_t val; };\nuint32_t padded_subobj_addr(uint32_t v) {\n  struct Padded2 p = {0};\n  p.val = v;\n  uint32_t *q = &p.val;\n  return *q;\n}\n",
        )
        .args(vec![CppScalarValue::u32(77)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );
}

fn add_pointer_and_bounds_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_array_sum_ptr_arith",
            Category::PointersAndBounds,
            "sum_arr",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Pointer arithmetic loop summing a 4-element local int32_t array",
            "#include <stdint.h>\nint32_t sum_arr(int32_t base) {\n  int32_t arr[4];\n  arr[0] = base;\n  arr[1] = base + 1;\n  arr[2] = base + 2;\n  arr[3] = base + 3;\n  int32_t *p = arr;\n  int32_t acc = 0;\n  for (int32_t i = 0; i < 4; i = i + 1) {\n    acc = acc + *(p + i);\n  }\n  return acc;\n}\n",
        )
        .args(vec![CppScalarValue::i32(10)])
        .expect_val(CppScalarValue::i32(46))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_ptr_one_past_end_cmp",
            Category::PointersAndBounds,
            "ptr_end_cmp",
            ReturnType::I32,
            CaseExpectation::Defined,
            "One-past-the-end pointer formation and relational loop termination",
            "#include <stdint.h>\nint32_t ptr_end_cmp(void) {\n  int32_t arr[3];\n  arr[0] = 3; arr[1] = 4; arr[2] = 5;\n  int32_t *p = arr;\n  int32_t *end = arr + 3;\n  int32_t sum = 0;\n  while (p < end) {\n    sum = sum + *p;\n    p = p + 1;\n  }\n  return sum;\n}\n",
        )
        .expect_val(CppScalarValue::i32(12))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_array_oob_read_ub",
            Category::PointersAndBounds,
            "oob_read",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Reading element 4 of a 4-element int32_t array is strict UB",
            "#include <stdint.h>\nint32_t oob_read(int32_t idx) {\n  int32_t arr[4];\n  arr[0] = 1; arr[1] = 2; arr[2] = 3; arr[3] = 4;\n  return arr[idx];\n}\n",
        )
        .args(vec![CppScalarValue::i32(4)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_null_deref_ub",
            Category::PointersAndBounds,
            "null_deref",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Dereferencing a null pointer is strict UB",
            "#include <stdint.h>\n#include <stddef.h>\nint32_t null_deref(int32_t take_null) {\n  int32_t x = 9;\n  int32_t *p = take_null != 0 ? (int32_t *)0 : &x;\n  return *p;\n}\n",
        )
        .args(vec![CppScalarValue::i32(1)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_ptr_cast_uchar_inspect",
            Category::PointersAndBounds,
            "le_low_byte",
            ReturnType::U8,
            CaseExpectation::Defined,
            "Casting int32_t* to unsigned char* reads little-endian low byte",
            "#include <stdint.h>\nuint8_t le_low_byte(uint32_t v) {\n  uint32_t x = v;\n  unsigned char *b = (unsigned char *)&x;\n  return b[0];\n}\n",
        )
        .args(vec![CppScalarValue::u32(0x1234_5678)])
        .expect_val(CppScalarValue::u8(0x78))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_ptr_subobject_oob_ub",
            Category::PointersAndBounds,
            "subobj_oob",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Stepping a member pointer into a sibling struct field violates subobject provenance",
            "#include <stdint.h>\nstruct TwoInts { int32_t a; int32_t b; };\nint32_t subobj_oob(void) {\n  struct TwoInts s;\n  s.a = 10;\n  s.b = 20;\n  int32_t *p = &s.a;\n  return *(p + 1);\n}\n",
        )
        .beyond_ubsan()
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_ptr_cast_smaller_to_larger_unsupported",
            Category::PointersAndBounds,
            "cast_u8_to_u32",
            ReturnType::U32,
            CaseExpectation::ExpectedUnsupported,
            "Casting uint8_t* to uint32_t* exceeds target size and fails closed",
            "#include <stdint.h>\nuint32_t cast_u8_to_u32(uint8_t v) {\n  uint8_t x = v;\n  uint32_t *p = (uint32_t *)&x;\n  return p == (uint32_t *)0 ? 0u : 1u;\n}\n",
        )
        .args(vec![CppScalarValue::u8(5)])
        .unsupported_stage(UnsupportedStage::Step)
        .build(),
    );
}

fn add_control_flow_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_short_circuit_and_guards_div0",
            Category::ControlFlowShortCircuit,
            "sc_and",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Short-circuit && prevents evaluating RHS division by zero",
            "#include <stdint.h>\nint32_t sc_and(int32_t d) {\n  return ((d != 0) && ((100 / d) > 5)) ? 1 : 0;\n}\n",
        )
        .args(vec![CppScalarValue::i32(0)])
        .expect_val(CppScalarValue::i32(0))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_short_circuit_or_guards_null",
            Category::ControlFlowShortCircuit,
            "sc_or",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Short-circuit || prevents dereferencing null pointer on RHS",
            "#include <stdint.h>\nint32_t sc_or(int32_t is_null) {\n  int32_t v = 5;\n  int32_t *p = is_null != 0 ? (int32_t *)0 : &v;\n  return ((p == (int32_t *)0) || (*p == 5)) ? 1 : 0;\n}\n",
        )
        .args(vec![CppScalarValue::i32(1)])
        .expect_val(CppScalarValue::i32(1))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_ternary_branch_loop",
            Category::ControlFlowShortCircuit,
            "collatz_steps",
            ReturnType::I32,
            CaseExpectation::Defined,
            "While loop with ternary branch computing bounded iteration count",
            "#include <stdint.h>\nint32_t collatz_steps(int32_t n) {\n  int32_t steps = 0;\n  while (n > 1) {\n    n = (n % 2 == 0) ? (n / 2) : (3 * n + 1);\n    steps = steps + 1;\n  }\n  return steps;\n}\n",
        )
        .args(vec![CppScalarValue::i32(6)])
        .expect_val(CppScalarValue::i32(8))
        .build(),
    );
}

fn add_const_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_const_local_read",
            Category::ConstQualifiers,
            "const_local_ok",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Reading a const-qualified local variable is well-defined",
            "#include <stdint.h>\nint32_t const_local_ok(int32_t x) {\n  const int32_t k = 42;\n  return k + x;\n}\n",
        )
        .args(vec![CppScalarValue::i32(8)])
        .expect_val(CppScalarValue::i32(50))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_const_local_cast_write_ub",
            Category::ConstQualifiers,
            "const_local_write",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Modifying a const local through a non-const pointer cast is strict UB",
            "#include <stdint.h>\nint32_t const_local_write(void) {\n  const int32_t k = 7;\n  int32_t *p = (int32_t *)&k;\n  *p = 9;\n  return k;\n}\n",
        )
        .beyond_ubsan()
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_const_struct_field_unsupported",
            Category::ConstQualifiers,
            "const_field_read",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Record with a const-qualified field is rejected at init admission",
            "#include <stdint.h>\nstruct WithConst { const int32_t c; int32_t v; };\nint32_t const_field_read(int32_t x) {\n  struct WithConst s = { 5, x };\n  return s.c + s.v;\n}\n",
        )
        .args(vec![CppScalarValue::i32(3)])
        .unsupported_stage(UnsupportedStage::Init)
        .build(),
    );
}

fn add_cpp20_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::cpp20(
            "cpp20_ref_param_mutate",
            Category::Cpp20Features,
            "ref_mutate_entry",
            ReturnType::I32,
            CaseExpectation::Defined,
            "C++20 non-const lvalue reference parameter mutates caller local",
            "#include <cstdint>\nstatic void bump_ref(int32_t &r) { r = r + 5; }\nextern \"C\" int32_t ref_mutate_entry(int32_t x) {\n  int32_t v = x;\n  bump_ref(v);\n  return v;\n}\n",
        )
        .args(vec![CppScalarValue::i32(37)])
        .expect_val(CppScalarValue::i32(42))
        .build(),
    );

    out.push(
        CaseBuilder::cpp20(
            "cpp20_raii_dtor_updates_acc",
            Category::Cpp20Features,
            "raii_dtor_entry",
            ReturnType::I32,
            CaseExpectation::Defined,
            "C++20 RAII destructor runs on block exit and updates accumulator",
            "#include <cstdint>\nstruct AddGuard {\n  int32_t *target;\n  int32_t delta;\n  ~AddGuard() { *target = *target + delta; }\n};\nextern \"C\" int32_t raii_dtor_entry(int32_t start) {\n  int32_t acc = start;\n  {\n    AddGuard g{&acc, 10};\n    acc = acc + 2;\n  }\n  return acc;\n}\n",
        )
        .args(vec![CppScalarValue::i32(30)])
        .expect_val(CppScalarValue::i32(42))
        .build(),
    );

    out.push(
        CaseBuilder::cpp20(
            "cpp20_raii_dtor_lifo_order",
            Category::Cpp20Features,
            "raii_lifo_entry",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Multiple C++20 RAII guards run destructors in strict LIFO order",
            "#include <cstdint>\nstruct TagGuard {\n  int32_t *log;\n  int32_t tag;\n  ~TagGuard() { *log = (*log) * 10 + tag; }\n};\nextern \"C\" int32_t raii_lifo_entry(void) {\n  int32_t log = 0;\n  {\n    TagGuard first{&log, 1};\n    TagGuard second{&log, 2};\n  }\n  return log;\n}\n",
        )
        .expect_val(CppScalarValue::i32(21))
        .build(),
    );

    out.push(
        CaseBuilder::cpp20(
            "cpp20_bit_cast_u32_to_i32",
            Category::Cpp20Features,
            "bit_cast_entry",
            ReturnType::I32,
            CaseExpectation::Defined,
            "C++20 __builtin_bit_cast reinterprets uint32_t bits as int32_t",
            "#include <cstdint>\nextern \"C\" int32_t bit_cast_entry(uint32_t u) {\n  return __builtin_bit_cast(int32_t, u);\n}\n",
        )
        .args(vec![CppScalarValue::u32(0xFFFF_FFFF)])
        .expect_val(CppScalarValue::i32(-1))
        .build(),
    );
}

fn add_ssenf_and_policy_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "c11_ssenf_unsequenced_mod_unsupported",
            Category::SsenfAndPolicyBoundaries,
            "unseq_mod",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Unsequenced modifications in one full-expression fail SSENF lowering",
            "#include <stdint.h>\nint32_t unseq_mod(void) {\n  int32_t x = 1;\n  return (x = 2) + (x = 3);\n}\n",
        )
        .unsupported_stage(UnsupportedStage::Lowering)
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_volatile_unsupported",
            Category::SsenfAndPolicyBoundaries,
            "volatile_read",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Volatile local access fails closed during lowering",
            "#include <stdint.h>\nint32_t volatile_read(int32_t x) {\n  volatile int32_t v = x;\n  return v;\n}\n",
        )
        .args(vec![CppScalarValue::i32(11)])
        .unsupported_stage(UnsupportedStage::Lowering)
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_union_unsupported",
            Category::SsenfAndPolicyBoundaries,
            "union_read",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Union type fails closed in Rung-0 C11 semantics",
            "#include <stdint.h>\nunion NumU { int32_t i; uint32_t u; };\nint32_t union_read(int32_t x) {\n  union NumU n;\n  n.i = x;\n  return n.i;\n}\n",
        )
        .args(vec![CppScalarValue::i32(7)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_strict_aliasing_policy_unsupported",
            Category::SsenfAndPolicyBoundaries,
            "strict_alias_fn",
            ReturnType::I32,
            CaseExpectation::ExpectedUnsupported,
            "Program compiled with -fstrict-aliasing fails closed at init admission",
            "#include <stdint.h>\nint32_t strict_alias_fn(int32_t x) { return x + 1; }\n",
        )
        .args(vec![CppScalarValue::i32(5)])
        .flag("-fstrict-aliasing")
        .unsupported_stage(UnsupportedStage::Init)
        .build(),
    );
}

fn add_ub_witness_cases(out: &mut Vec<CorpusCase>) {
    out.push(
        CaseBuilder::c11(
            "ub_signed_accum_overflow",
            Category::UbWitnesses,
            "accum_overflow",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Minimized signed accumulator overflow witness inside a bounded loop",
            "#include <stdint.h>\nint32_t accum_overflow(int32_t seed, int32_t step) {\n  int32_t acc = seed;\n  for (int32_t i = 0; i < 4; i = i + 1) {\n    acc = acc + step;\n  }\n  return acc;\n}\n",
        )
        .args(vec![CppScalarValue::i32(i32::MAX - 2), CppScalarValue::i32(2)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_oob_buffer_write",
            Category::UbWitnesses,
            "oob_buf_write",
            ReturnType::U8,
            CaseExpectation::StrictUb,
            "Minimized out-of-bounds byte buffer write witness",
            "#include <stdint.h>\nuint8_t oob_buf_write(int32_t idx, uint8_t val) {\n  uint8_t buf[4];\n  buf[0] = 0u; buf[1] = 0u; buf[2] = 0u; buf[3] = 0u;\n  buf[idx] = val;\n  return buf[0];\n}\n",
        )
        .args(vec![CppScalarValue::i32(4), CppScalarValue::u8(0xAA)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_unchecked_bitstream_clamp_overflow",
            Category::UbWitnesses,
            "bitstream_clamp",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Minimized unchecked signed subtraction overflow in bitstream clamp",
            "#include <stdint.h>\nint32_t bitstream_clamp(int32_t total_bits, int32_t bit_pos) {\n  int32_t remaining = total_bits - bit_pos;\n  if (remaining < 0) { return 0; }\n  return remaining;\n}\n",
        )
        .args(vec![CppScalarValue::i32(i32::MAX), CppScalarValue::i32(-10)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_flex_array_one_elem_tail_access",
            Category::UbWitnesses,
            "table_tail_read",
            ReturnType::U32,
            CaseExpectation::StrictUb,
            "Minimized 1-element struct tail array accessed past declared bound",
            "#include <stdint.h>\nstruct TailTable {\n  uint32_t count;\n  uint32_t data[1];\n};\nuint32_t table_tail_read(int32_t idx) {\n  struct TailTable t;\n  t.count = 1u;\n  t.data[0] = 99u;\n  return t.data[idx];\n}\n",
        )
        .args(vec![CppScalarValue::i32(1)])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_buf_sum_defined",
            Category::PointersAndBounds,
            "sum_bytes",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Pointer/buffer C replay summing a caller-allocated byte slice",
            "#include <stdint.h>\nint32_t sum_bytes(const uint8_t *buf, int32_t n) {\n  int32_t acc = 0;\n  for (int32_t i = 0; i < n; i = i + 1) {\n    acc = acc + (int32_t)buf[i];\n  }\n  return acc;\n}\n",
        )
        .args(vec![
            CppScalarValue::buffer_arg(
                CppBufferArg::new("const uint8_t *", vec![10, 20, 12]).with_const(true),
            ),
            CppScalarValue::i32(3),
        ])
        .expect_val(CppScalarValue::i32(42))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "c11_buf_mutate_i32_defined",
            Category::PointersAndBounds,
            "add_pair_inplace",
            ReturnType::I32,
            CaseExpectation::Defined,
            "Pointer/buffer C replay mutating an aligned caller-allocated int32_t buffer",
            "#include <stdint.h>\nint32_t add_pair_inplace(int32_t *buf) {\n  buf[0] = buf[0] + buf[1];\n  return buf[0];\n}\n",
        )
        .args(vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("int32_t *", vec![19, 0, 0, 0, 23, 0, 0, 0]).with_align(4),
        )])
        .expect_val(CppScalarValue::i32(42))
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_buf_oob_read_pointer_replay",
            Category::UbWitnesses,
            "read_byte_at",
            ReturnType::U8,
            CaseExpectation::StrictUb,
            "Caller-allocated buffer out-of-bounds read trapped by ASan and Lean",
            "#include <stdint.h>\nuint8_t read_byte_at(const uint8_t *buf, int32_t idx) {\n  return buf[idx];\n}\n",
        )
        .args(vec![
            CppScalarValue::buffer_arg(
                CppBufferArg::new("const uint8_t *", vec![1, 2, 3]).with_const(true),
            ),
            CppScalarValue::i32(3),
        ])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_nullptr_deref_replay",
            Category::UbWitnesses,
            "deref_i32",
            ReturnType::I32,
            CaseExpectation::StrictUb,
            "Typed NULL pointer argument dereference trapped by UBSan/ASan and Lean",
            "#include <stdint.h>\nint32_t deref_i32(const int32_t *p) {\n  return *p;\n}\n",
        )
        .args(vec![CppScalarValue::null_ptr("const int32_t *")])
        .build(),
    );

    out.push(
        CaseBuilder::c11(
            "ub_buf_const_write_confirmed",
            Category::ConstQualifiers,
            "write_const_buf",
            ReturnType::U8,
            CaseExpectation::StrictUb,
            "Writing through a cast-away-const pointer to a const-defined buffer faults in both legs",
            "#include <stdint.h>\nuint8_t write_const_buf(const uint8_t *buf) {\n  uint8_t *p = (uint8_t *)buf;\n  p[0] = 9u;\n  return buf[0];\n}\n",
        )
        .args(vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("const uint8_t *", vec![1, 2]).with_const(true),
        )])
        .build(),
    );
}
