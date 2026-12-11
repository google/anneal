// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Shared specification core for function contracts (`FnContract`) and
//! protocol state machines (`ProtocolSpec`).
//!
//! `FnContract` uses the typed `Expr` AST with injective canonical encoding,
//! short-circuiting boolean operators, checked narrow integer semantics outside
//! `Expr::Math` (including signed `MIN % -1` trap parity), and wide `i128`
//! arithmetic inside `Expr::Math`. Both `FnContract` and `ProtocolSpec` compute
//! exhaustive canonical SHA-256 digests serializing every semantic field
//! including pointer-sized integer widths.

use std::collections::BTreeMap;

use crate::sha256::{json_quote, sha256_prefixed};

/// Fixed-width Rust integer type metadata matching `anneal-spec-lower`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntTy {
    pub bits: u32,
    pub signed: bool,
    pub pointer_sized: bool,
}

impl IntTy {
    pub const I8: IntTy = IntTy { bits: 8, signed: true, pointer_sized: false };
    pub const U8: IntTy = IntTy { bits: 8, signed: false, pointer_sized: false };
    pub const U32: IntTy = IntTy { bits: 32, signed: false, pointer_sized: false };
    pub const U64: IntTy = IntTy { bits: 64, signed: false, pointer_sized: false };
    pub const USIZE: IntTy = IntTy { bits: 64, signed: false, pointer_sized: true };

    pub fn rust_name(self) -> String {
        match (self.signed, self.pointer_sized) {
            (false, true) => "usize".to_string(),
            (true, true) => "isize".to_string(),
            (false, false) => format!("u{}", self.bits),
            (true, false) => format!("i{}", self.bits),
        }
    }

    /// Exhaustive canonical encoding including `bits`, `signed`, and
    /// `pointer_sized` so 32-bit and 64-bit `usize` never collide in digests.
    pub fn canonical_tag(self) -> String {
        let IntTy { bits, signed, pointer_sized } = self;
        format!("{}:{bits}:{signed}:{pointer_sized}", self.rust_name())
    }

    /// Validates that `self` names a supported Rust fixed-width or
    /// pointer-sized integer type.
    pub fn validate(self) -> Result<(), String> {
        if self.pointer_sized {
            if !matches!(self.bits, 16 | 32 | 64) {
                return Err(format!("unsupported pointer-sized IntTy width {}", self.bits));
            }
        } else if !matches!(self.bits, 8 | 16 | 32 | 64 | 128) {
            return Err(format!("unsupported IntTy bit width {}", self.bits));
        }
        Ok(())
    }

    /// Inclusive mathematical range `(min, max)` without shift overflow.
    pub fn range(self) -> Result<(i128, u128), String> {
        self.validate()?;
        if self.signed {
            if self.bits == 128 {
                Ok((i128::MIN, i128::MAX as u128))
            } else {
                let half = 1u128 << (self.bits - 1);
                Ok((-(half as i128), half - 1))
            }
        } else if self.bits == 128 {
            Ok((0, u128::MAX))
        } else {
            Ok((0, (1u128 << self.bits) - 1))
        }
    }

    /// Checks whether `v` fits in this fixed-width type.
    pub fn contains(self, v: i128) -> Result<bool, String> {
        let (lo, hi) = self.range()?;
        Ok(v >= lo && (v < 0 || (v as u128) <= hi))
    }

    /// Wraps `v` into this fixed-width type's two's-complement domain.
    pub fn wrap_value(self, v: i128) -> Result<i128, String> {
        self.validate()?;
        if !matches!(self.bits, 8 | 16 | 32 | 64) {
            return Err(format!("wrapping width {} unsupported in i128", self.bits));
        }
        let modulus = 1i128 << self.bits;
        let rem = v.rem_euclid(modulus);
        if self.signed {
            let half = 1i128 << (self.bits - 1);
            if rem >= half {
                Ok(rem - modulus)
            } else {
                Ok(rem)
            }
        } else {
            Ok(rem)
        }
    }
}

/// Static value type for checking `Expr::to_rust_expr` lowering soundness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExprTy {
    Bool,
    Int(IntTy),
}

/// Executability classification assigned once by the shared core.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClauseClass {
    Executable,
    FinitelyQuantified,
    NonExecutable,
}

impl ClauseClass {
    pub fn as_str(self) -> &'static str {
        match self {
            ClauseClass::Executable => "executable",
            ClauseClass::FinitelyQuantified => "finitely_quantified",
            ClauseClass::NonExecutable => "non_executable",
        }
    }
}

/// Binary operators in the shared expression core.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    And,
    Or,
    Implies,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    WrappingAdd(IntTy),
}

/// Runtime value produced by expression evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    Bool(bool),
    Int(i128),
}

/// Core expression tree shared across function-contract emitters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Bool(bool),
    Int(i128),
    Var(String),
    Not(Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// Evaluates its operand in wide mathematical integer arithmetic (`i128`),
    /// avoiding narrow signed overflow traps such as `(-128i8) / (-1i8)`.
    Math(Box<Expr>),
    /// Checks `x > 0 && (x & (x - 1)) == 0`.
    IsPowerOfTwo(Box<Expr>),
    /// Finite universal quantifier over an explicit integer domain.
    ForAllFinite {
        var: String,
        domain: Vec<i128>,
        body: Box<Expr>,
    },
    /// Unbounded or ghost assertion accepted only by proof backends.
    NonExecutable(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StaticTy {
    Bool,
    NarrowInt(Option<IntTy>),
    WideInt,
}

fn unify_narrow_ty(a: Option<IntTy>, b: Option<IntTy>) -> Result<Option<IntTy>, String> {
    match (a, b) {
        (Some(t1), Some(t2)) if t1 == t2 => Ok(Some(t1)),
        (Some(t1), Some(t2)) => Err(format!(
            "mixed narrow integer widths `{}` vs `{}`",
            t1.canonical_tag(),
            t2.canonical_tag()
        )),
        (Some(t), None) | (None, Some(t)) => Ok(Some(t)),
        (None, None) => Ok(None),
    }
}

impl Expr {
    /// Classifies the expression's executability across all subterms.
    pub fn classify(&self) -> ClauseClass {
        match self {
            Expr::Bool(_) | Expr::Int(_) | Expr::Var(_) => ClauseClass::Executable,
            Expr::Not(inner) | Expr::Math(inner) | Expr::IsPowerOfTwo(inner) => inner.classify(),
            Expr::Binary(_, lhs, rhs) => lhs.classify().max(rhs.classify()),
            Expr::ForAllFinite { body, .. } => ClauseClass::FinitelyQuantified.max(body.classify()),
            Expr::NonExecutable(_) => ClauseClass::NonExecutable,
        }
    }

    /// Evaluates an expression under per-operator checked narrow integer
    /// semantics derived from `var_types` outside `Expr::Math`, switching to
    /// wide `i128` semantics inside `Expr::Math`. Boolean `And`, `Or`, and
    /// `Implies` short-circuit; signed narrow `MIN % -1` traps like Rust.
    pub fn eval(
        &self,
        env: &BTreeMap<String, Val>,
        var_types: &BTreeMap<String, ExprTy>,
    ) -> Result<Val, String> {
        let _ = self.check_static_ty(var_types, false, true)?;
        self.eval_inner(env, var_types, false)
    }

    fn eval_inner(
        &self,
        env: &BTreeMap<String, Val>,
        var_types: &BTreeMap<String, ExprTy>,
        in_math: bool,
    ) -> Result<Val, String> {
        match self {
            Expr::Bool(b) => Ok(Val::Bool(*b)),
            Expr::Int(n) => Ok(Val::Int(*n)),
            Expr::Var(name) => {
                let val =
                    env.get(name).copied().ok_or_else(|| format!("unbound variable `{name}`"))?;
                match (var_types.get(name), val) {
                    (Some(ExprTy::Bool), Val::Bool(b)) => Ok(Val::Bool(b)),
                    (Some(ExprTy::Int(ty)), Val::Int(n)) => {
                        if !ty.contains(n)? {
                            return Err(format!(
                                "env value {n} for `{name}` out of range for {}",
                                ty.rust_name()
                            ));
                        }
                        Ok(Val::Int(n))
                    }
                    (Some(expected), got) => Err(format!(
                        "env type mismatch for `{name}`: expected {expected:?}, got {got:?}"
                    )),
                    (None, _) => Err(format!("undeclared variable `{name}`")),
                }
            }
            Expr::Not(inner) => match inner.eval_inner(env, var_types, in_math)? {
                Val::Bool(b) => Ok(Val::Bool(!b)),
                Val::Int(_) => Err("logical not expects bool".to_string()),
            },
            Expr::Math(inner) => inner.eval_inner(env, var_types, true),
            Expr::IsPowerOfTwo(inner) => match inner.eval_inner(env, var_types, in_math)? {
                Val::Int(n) => Ok(Val::Bool(n > 0 && (n & (n - 1)) == 0)),
                Val::Bool(_) => Err("is_power_of_two expects integer".to_string()),
            },
            Expr::Binary(BinOp::And, lhs, rhs) => match lhs.eval_inner(env, var_types, in_math)? {
                Val::Bool(false) => Ok(Val::Bool(false)),
                Val::Bool(true) => match rhs.eval_inner(env, var_types, in_math)? {
                    Val::Bool(b) => Ok(Val::Bool(b)),
                    Val::Int(_) => Err("logical and rhs expects bool".to_string()),
                },
                Val::Int(_) => Err("logical and lhs expects bool".to_string()),
            },
            Expr::Binary(BinOp::Or, lhs, rhs) => match lhs.eval_inner(env, var_types, in_math)? {
                Val::Bool(true) => Ok(Val::Bool(true)),
                Val::Bool(false) => match rhs.eval_inner(env, var_types, in_math)? {
                    Val::Bool(b) => Ok(Val::Bool(b)),
                    Val::Int(_) => Err("logical or rhs expects bool".to_string()),
                },
                Val::Int(_) => Err("logical or lhs expects bool".to_string()),
            },
            Expr::Binary(BinOp::Implies, lhs, rhs) => {
                match lhs.eval_inner(env, var_types, in_math)? {
                    Val::Bool(false) => Ok(Val::Bool(true)),
                    Val::Bool(true) => match rhs.eval_inner(env, var_types, in_math)? {
                        Val::Bool(b) => Ok(Val::Bool(b)),
                        Val::Int(_) => Err("implies rhs expects bool".to_string()),
                    },
                    Val::Int(_) => Err("implies lhs expects bool".to_string()),
                }
            }
            Expr::Binary(op, lhs, rhs) => {
                let op_narrow = if in_math {
                    None
                } else if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                ) {
                    match (
                        lhs.check_static_ty(var_types, false, true)?,
                        rhs.check_static_ty(var_types, false, true)?,
                    ) {
                        (StaticTy::NarrowInt(a), StaticTy::NarrowInt(b)) => unify_narrow_ty(a, b)?,
                        _ => return Err(format!("{op:?} expects matching narrow integers")),
                    }
                } else {
                    None
                };
                let lv = lhs.eval_inner(env, var_types, in_math)?;
                let rv = rhs.eval_inner(env, var_types, in_math)?;
                match (op, lv, rv) {
                    (BinOp::Eq, Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(a == b)),
                    (BinOp::Eq, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a == b)),
                    (BinOp::Ne, Val::Bool(a), Val::Bool(b)) => Ok(Val::Bool(a != b)),
                    (BinOp::Ne, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a != b)),
                    (BinOp::Lt, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a < b)),
                    (BinOp::Le, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a <= b)),
                    (BinOp::Gt, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a > b)),
                    (BinOp::Ge, Val::Int(a), Val::Int(b)) => Ok(Val::Bool(a >= b)),
                    (BinOp::Add, Val::Int(a), Val::Int(b)) => {
                        let res =
                            a.checked_add(b).ok_or_else(|| "i128 add overflow".to_string())?;
                        check_narrow(res, op_narrow)
                    }
                    (BinOp::Sub, Val::Int(a), Val::Int(b)) => {
                        let res =
                            a.checked_sub(b).ok_or_else(|| "i128 sub overflow".to_string())?;
                        check_narrow(res, op_narrow)
                    }
                    (BinOp::Mul, Val::Int(a), Val::Int(b)) => {
                        let res =
                            a.checked_mul(b).ok_or_else(|| "i128 mul overflow".to_string())?;
                        check_narrow(res, op_narrow)
                    }
                    (BinOp::Div, Val::Int(a), Val::Int(b)) => {
                        if b == 0 {
                            Err("division by zero".to_string())
                        } else {
                            let res =
                                a.checked_div(b).ok_or_else(|| "i128 div overflow".to_string())?;
                            check_narrow(res, op_narrow)
                        }
                    }
                    (BinOp::Rem, Val::Int(a), Val::Int(b)) => {
                        if b == 0 {
                            return Err("remainder by zero".to_string());
                        }
                        if let Some(ty) = op_narrow {
                            if ty.signed && a == ty.range()?.0 && b == -1 {
                                return Err(format!("narrow {} rem overflow", ty.rust_name()));
                            }
                        }
                        let res =
                            a.checked_rem(b).ok_or_else(|| "i128 rem overflow".to_string())?;
                        check_narrow(res, op_narrow)
                    }
                    (BinOp::WrappingAdd(ty), Val::Int(a), Val::Int(b)) => {
                        let sum = ty.wrap_value(a)? + ty.wrap_value(b)?;
                        Ok(Val::Int(ty.wrap_value(sum)?))
                    }
                    _ => Err(format!("type mismatch for binary op {op:?}")),
                }
            }
            Expr::ForAllFinite { var, domain, body } => {
                let mut local = env.clone();
                let mut local_vt = var_types.clone();
                local_vt.insert(
                    var.clone(),
                    ExprTy::Int(IntTy { bits: 128, signed: true, pointer_sized: false }),
                );
                for &v in domain {
                    local.insert(var.clone(), Val::Int(v));
                    match body.eval_inner(&local, &local_vt, in_math)? {
                        Val::Bool(true) => {}
                        Val::Bool(false) => return Ok(Val::Bool(false)),
                        Val::Int(_) => return Err("forall body expects bool".to_string()),
                    }
                }
                Ok(Val::Bool(true))
            }
            Expr::NonExecutable(desc) => Err(format!("non_executable_clause: {desc}")),
        }
    }

    /// Static type check mirroring `Expr::eval`'s operand/result typing rules:
    /// carries exact narrow `IntTy` to reject mixed-width narrow operands and
    /// signed narrow `IsPowerOfTwo`, rejects out-of-range narrow literals, and
    /// rejects `u128` variables in wide `Expr::Math` (`i128`) mode.
    fn check_static_ty(
        &self,
        var_types: &BTreeMap<String, ExprTy>,
        in_math: bool,
        allow_quant: bool,
    ) -> Result<StaticTy, String> {
        match self {
            Expr::Bool(_) => Ok(StaticTy::Bool),
            Expr::Int(_) => Ok(if in_math { StaticTy::WideInt } else { StaticTy::NarrowInt(None) }),
            Expr::Var(v) => match var_types.get(v) {
                Some(ExprTy::Bool) => Ok(StaticTy::Bool),
                Some(ExprTy::Int(ty)) => {
                    ty.validate()?;
                    if !ty.signed && ty.bits >= 128 {
                        return Err(format!(
                            "unsigned {}-bit var `{v}` is outside i128 eval/lowering domain",
                            ty.bits
                        ));
                    }
                    Ok(if in_math { StaticTy::WideInt } else { StaticTy::NarrowInt(Some(*ty)) })
                }
                None => Err(format!("undeclared variable `{v}` in type check")),
            },
            Expr::Not(e) => {
                if e.check_static_ty(var_types, in_math, allow_quant)? != StaticTy::Bool {
                    return Err("logical not expects bool".to_string());
                }
                Ok(StaticTy::Bool)
            }
            Expr::Math(e) => e.check_static_ty(var_types, true, allow_quant),
            Expr::IsPowerOfTwo(e) => {
                match (in_math, e.check_static_ty(var_types, in_math, allow_quant)?) {
                    (true, StaticTy::WideInt) => Ok(StaticTy::Bool),
                    (false, StaticTy::NarrowInt(Some(ty))) if !ty.signed => Ok(StaticTy::Bool),
                    _ => {
                        Err("is_power_of_two requires wide int or unsigned narrow int".to_string())
                    }
                }
            }
            Expr::Binary(op, l, r) => {
                let lt = l.check_static_ty(var_types, in_math, allow_quant)?;
                let rt = r.check_static_ty(var_types, in_math, allow_quant)?;
                let check_lit_fit = |expr: &Expr, ty: Option<IntTy>| -> Result<(), String> {
                    if let (Expr::Int(n), Some(t)) = (expr, ty) {
                        if !t.contains(*n)? {
                            return Err(format!("literal {n} out of range for {}", t.rust_name()));
                        }
                    }
                    Ok(())
                };
                match op {
                    BinOp::And | BinOp::Or | BinOp::Implies => {
                        if lt != StaticTy::Bool || rt != StaticTy::Bool {
                            return Err(format!("{op:?} expects bool operands"));
                        }
                        Ok(StaticTy::Bool)
                    }
                    BinOp::Eq | BinOp::Ne => match (lt, rt) {
                        (StaticTy::Bool, StaticTy::Bool)
                        | (StaticTy::WideInt, StaticTy::WideInt) => Ok(StaticTy::Bool),
                        (StaticTy::NarrowInt(a), StaticTy::NarrowInt(b)) => {
                            let unified = unify_narrow_ty(a, b)?;
                            if unified.is_none() {
                                return Err(
                                    "narrow comparison requires typed operand (use Expr::Math for constants)"
                                        .to_string(),
                                );
                            }
                            check_lit_fit(l, unified)?;
                            check_lit_fit(r, unified)?;
                            Ok(StaticTy::Bool)
                        }
                        _ => Err(format!("{op:?} requires matching operand types")),
                    },
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => match (in_math, lt, rt) {
                        (true, StaticTy::WideInt, StaticTy::WideInt) => Ok(StaticTy::Bool),
                        (false, StaticTy::NarrowInt(a), StaticTy::NarrowInt(b)) => {
                            let unified = unify_narrow_ty(a, b)?;
                            if unified.is_none() {
                                return Err(
                                    "narrow comparison requires typed operand (use Expr::Math for constants)"
                                        .to_string(),
                                );
                            }
                            check_lit_fit(l, unified)?;
                            check_lit_fit(r, unified)?;
                            Ok(StaticTy::Bool)
                        }
                        _ => Err(format!("{op:?} expects matching integer operands")),
                    },
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        match (in_math, lt, rt) {
                            (true, StaticTy::WideInt, StaticTy::WideInt) => Ok(StaticTy::WideInt),
                            (false, StaticTy::NarrowInt(a), StaticTy::NarrowInt(b)) => {
                                let unified = unify_narrow_ty(a, b)?;
                                if unified.is_none() {
                                    return Err(
                                        "narrow arithmetic requires typed operand".to_string()
                                    );
                                }
                                check_lit_fit(l, unified)?;
                                check_lit_fit(r, unified)?;
                                Ok(StaticTy::NarrowInt(unified))
                            }
                            _ => Err(format!("{op:?} expects matching integer operands")),
                        }
                    }
                    BinOp::WrappingAdd(ty) => {
                        ty.validate()?;
                        if !matches!(ty.bits, 8 | 16 | 32 | 64) {
                            return Err(format!("WrappingAdd width {} unsupported", ty.bits));
                        }
                        match (in_math, lt, rt) {
                            (true, StaticTy::WideInt, StaticTy::WideInt) => Ok(StaticTy::WideInt),
                            (false, StaticTy::NarrowInt(a), StaticTy::NarrowInt(b)) => {
                                let unified = unify_narrow_ty(a, b)?;
                                let _ = unify_narrow_ty(unified, Some(*ty))?;
                                check_lit_fit(l, Some(*ty))?;
                                check_lit_fit(r, Some(*ty))?;
                                Ok(StaticTy::NarrowInt(Some(*ty)))
                            }
                            _ => Err("WrappingAdd expects matching integer operands".to_string()),
                        }
                    }
                }
            }
            Expr::ForAllFinite { var, body, .. } => {
                if !allow_quant {
                    return Err("clause is not lowerable to quantifier-free Rust".to_string());
                }
                let mut local_vt = var_types.clone();
                local_vt.insert(
                    var.clone(),
                    ExprTy::Int(IntTy { bits: 128, signed: true, pointer_sized: false }),
                );
                if body.check_static_ty(&local_vt, in_math, true)? != StaticTy::Bool {
                    return Err("forall body expects bool".to_string());
                }
                Ok(StaticTy::Bool)
            }
            Expr::NonExecutable(desc) => Err(format!("non_executable_clause: {desc}")),
        }
    }

    /// Lowers an executable `Expr` into checked Rust code aligned with
    /// `Expr::eval`:
    /// - Static type checks operand/result types (Bool vs NarrowInt vs WideInt)
    ///   and rejects lossless-cast violations (`u128` in `Expr::Math`).
    /// - Uses `var_types` so only integer variables are widened (`as i128`)
    ///   inside `Expr::Math` (boolean variables stay `bool`).
    /// - Threads `wide` through `IsPowerOfTwo` (wide mode evaluates in `i128`).
    /// - Lowers narrow arithmetic via `checked_*().expect(...)` so overflow
    ///   traps identically even when `-C overflow-checks=no`.
    pub fn to_rust_expr(&self, var_types: &BTreeMap<String, ExprTy>) -> Result<String, String> {
        let _ = self.check_static_ty(var_types, false, false)?;
        self.to_rust_inner(false, var_types)
    }

    /// Lowers a boolean clause `Expr`, rejecting non-boolean top-level terms.
    pub fn to_rust_bool_expr(
        &self,
        var_types: &BTreeMap<String, ExprTy>,
    ) -> Result<String, String> {
        if self.check_static_ty(var_types, false, false)? != StaticTy::Bool {
            return Err("clause must have boolean type".to_string());
        }
        self.to_rust_inner(false, var_types)
    }

    fn to_rust_inner(
        &self,
        wide: bool,
        var_types: &BTreeMap<String, ExprTy>,
    ) -> Result<String, String> {
        match self {
            Expr::Bool(b) => Ok(b.to_string()),
            Expr::Int(n) => {
                if wide {
                    Ok(format!("{n}_i128"))
                } else {
                    Ok(n.to_string())
                }
            }
            Expr::Var(v) => {
                validate_ident(v)?;
                let ty = var_types
                    .get(v)
                    .copied()
                    .ok_or_else(|| format!("undeclared variable `{v}` in lowering"))?;
                if wide {
                    match ty {
                        ExprTy::Bool => Ok(v.clone()),
                        ExprTy::Int(_) => Ok(format!("({v} as i128)")),
                    }
                } else {
                    Ok(v.clone())
                }
            }
            Expr::Not(e) => Ok(format!("(!({}))", e.to_rust_inner(wide, var_types)?)),
            Expr::Math(e) => e.to_rust_inner(true, var_types),
            Expr::IsPowerOfTwo(e) => {
                let inner = e.to_rust_inner(wide, var_types)?;
                if wide {
                    Ok(format!("{{ let __v: i128 = {inner}; __v > 0 && (__v & (__v - 1)) == 0 }}"))
                } else {
                    Ok(format!("({inner}).is_power_of_two()"))
                }
            }
            Expr::Binary(op, l, r) => {
                let ls = l.to_rust_inner(wide, var_types)?;
                let rs = r.to_rust_inner(wide, var_types)?;
                let typed_ls = |ls_str: String| -> String {
                    if !wide {
                        if let Expr::Int(n) = l.as_ref() {
                            if let Some(ty) = r.infer_int_ty(var_types) {
                                return format!("{n}_{}", ty.rust_name());
                            }
                        }
                    }
                    ls_str
                };
                match op {
                    BinOp::And => Ok(format!("(({ls}) && ({rs}))")),
                    BinOp::Or => Ok(format!("(({ls}) || ({rs}))")),
                    BinOp::Implies => Ok(format!("((!({ls})) || ({rs}))")),
                    BinOp::Eq => Ok(format!("(({ls}) == ({rs}))")),
                    BinOp::Ne => Ok(format!("(({ls}) != ({rs}))")),
                    BinOp::Lt => Ok(format!("(({ls}) < ({rs}))")),
                    BinOp::Le => Ok(format!("(({ls}) <= ({rs}))")),
                    BinOp::Gt => Ok(format!("(({ls}) > ({rs}))")),
                    BinOp::Ge => Ok(format!("(({ls}) >= ({rs}))")),
                    BinOp::Add => {
                        Ok(format!("({}).checked_add({rs}).expect(\"add overflow\")", typed_ls(ls)))
                    }
                    BinOp::Sub => {
                        Ok(format!("({}).checked_sub({rs}).expect(\"sub overflow\")", typed_ls(ls)))
                    }
                    BinOp::Mul => {
                        Ok(format!("({}).checked_mul({rs}).expect(\"mul overflow\")", typed_ls(ls)))
                    }
                    BinOp::Div => {
                        Ok(format!("({}).checked_div({rs}).expect(\"div overflow\")", typed_ls(ls)))
                    }
                    BinOp::Rem => {
                        Ok(format!("({}).checked_rem({rs}).expect(\"rem overflow\")", typed_ls(ls)))
                    }
                    BinOp::WrappingAdd(ty) => {
                        if wide {
                            Ok(format!(
                                "(((({ls}) as {}).wrapping_add(({rs}) as {})) as i128)",
                                ty.rust_name(),
                                ty.rust_name()
                            ))
                        } else {
                            let fmt_side = |expr: &Expr, rendered: String| match expr {
                                Expr::Int(n) => format!("{n}_{}", ty.rust_name()),
                                _ => rendered,
                            };
                            let lt = fmt_side(l, ls);
                            let rt = fmt_side(r, rs);
                            Ok(format!("(({lt}).wrapping_add({rt}))"))
                        }
                    }
                }
            }
            Expr::ForAllFinite { .. } | Expr::NonExecutable(_) => {
                Err("clause is not lowerable to quantifier-free Rust".to_string())
            }
        }
    }

    fn infer_int_ty(&self, var_types: &BTreeMap<String, ExprTy>) -> Option<IntTy> {
        match self {
            Expr::Var(v) => match var_types.get(v) {
                Some(ExprTy::Int(ty)) => Some(*ty),
                _ => None,
            },
            Expr::Binary(BinOp::WrappingAdd(ty), _, _) => Some(*ty),
            Expr::Binary(_, l, r) => {
                l.infer_int_ty(var_types).or_else(|| r.infer_int_ty(var_types))
            }
            _ => None,
        }
    }

    /// Injective canonical representation for SHA-256 hashing. Every variant
    /// carries an explicit tag, quoted identifier, and exhaustive `IntTy` tag.
    pub fn canonical_repr(&self) -> String {
        match self {
            Expr::Bool(b) => format!("bool({b})"),
            Expr::Int(n) => format!("int({n})"),
            Expr::Var(v) => format!("var({})", json_quote(v)),
            Expr::Not(e) => format!("not({})", e.canonical_repr()),
            Expr::Math(e) => format!("math({})", e.canonical_repr()),
            Expr::IsPowerOfTwo(e) => {
                format!("is_power_of_two({})", e.canonical_repr())
            }
            Expr::Binary(op, l, r) => {
                let op_tag = match op {
                    BinOp::WrappingAdd(ty) => {
                        format!("WrappingAdd({})", ty.canonical_tag())
                    }
                    other => format!("{other:?}"),
                };
                format!("bin({op_tag},{},{})", l.canonical_repr(), r.canonical_repr())
            }
            Expr::ForAllFinite { var, domain, body } => {
                let dom: Vec<String> = domain.iter().map(|d| d.to_string()).collect();
                format!("forall({},[{}],{})", json_quote(var), dom.join(","), body.canonical_repr())
            }
            Expr::NonExecutable(s) => format!("non_exec({})", json_quote(s)),
        }
    }
}

fn check_narrow(val: i128, narrow_ty: Option<IntTy>) -> Result<Val, String> {
    if let Some(ty) = narrow_ty {
        if !ty.contains(val)? {
            return Err(format!("narrow {} overflow for value {val}", ty.rust_name()));
        }
    }
    Ok(Val::Int(val))
}

const RUST_KEYWORDS: &[&str] = &[
    "Err", "None", "Ok", "Self", "Some", "abstract", "as", "async", "await", "become", "box",
    "break", "const", "continue", "crate", "do", "dyn", "else", "enum", "extern", "false", "final",
    "fn", "for", "gen", "if", "impl", "in", "let", "loop", "macro", "match", "mod", "move", "mut",
    "override", "priv", "pub", "ref", "return", "self", "static", "struct", "super", "trait",
    "true", "try", "type", "typeof", "unsafe", "unsized", "use", "virtual", "where", "while",
    "yield",
];

/// Validates that `s` is a safe non-keyword ASCII Rust identifier containing
/// at least one ASCII letter (rejecting `_`, `_1`, and Rust keywords).
pub fn validate_ident(s: &str) -> Result<(), String> {
    let mut chars = s.chars();
    let first = chars.next().ok_or_else(|| "identifier must not be empty".to_string())?;
    if !(first.is_ascii_alphabetic() || first == '_') {
        return Err(format!("invalid identifier `{s}`"));
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(format!("invalid identifier `{s}`"));
    }
    if !s.bytes().any(|b| b.is_ascii_alphabetic()) {
        return Err(format!("identifier `{s}` must contain an ASCII letter"));
    }
    if RUST_KEYWORDS.contains(&s) {
        return Err(format!("identifier `{s}` is a reserved Rust keyword"));
    }
    Ok(())
}

/// Validates a `::`-separated Rust path (`foo`, `super::extend`, or `a::b`).
/// Enforces Rust's path-prefix grammar: `crate` only at index 0, `self` only
/// at index 0 (optionally followed by `super` segments), `super` only within
/// that leading prefix, and at least one normal identifier segment at the end.
pub fn validate_rust_path(path: &str) -> Result<(), String> {
    if path.is_empty() {
        return Err("Rust path must not be empty".to_string());
    }
    let segs: Vec<&str> = path.split("::").collect();
    let mut idx = 0usize;
    if segs[0] == "crate" {
        idx = 1;
    } else {
        if segs[0] == "self" {
            idx = 1;
        }
        while idx < segs.len() && segs[idx] == "super" {
            idx += 1;
        }
    }
    if idx >= segs.len() {
        return Err(format!("Rust path `{path}` must end with a normal identifier"));
    }
    for seg in &segs[idx..] {
        validate_ident(seg)?;
    }
    Ok(())
}

/// Named specification clause carrying its expression and derived class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedClause {
    pub name: String,
    pub expr: Expr,
}

impl NamedClause {
    pub fn new(name: impl Into<String>, expr: Expr) -> Self {
        Self { name: name.into(), expr }
    }

    pub fn class(&self) -> ClauseClass {
        self.expr.classify()
    }
}

/// Typed function parameter with optional unsigned power-of-two hint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSpec {
    pub name: String,
    pub ty: IntTy,
    pub power_of_two_guard: bool,
}

/// Single-authored function contract keyed by `spec_closure_sha256`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnContract {
    pub fn_path: String,
    pub params: Vec<ParamSpec>,
    pub return_ty: IntTy,
    pub requires: Vec<NamedClause>,
    pub ensures: Vec<NamedClause>,
}

impl FnContract {
    /// Builds the variable type environment for `requires` (`params` only;
    /// `ret` is out of scope in preconditions).
    pub fn requires_var_types(&self) -> BTreeMap<String, ExprTy> {
        self.params.iter().map(|p| (p.name.clone(), ExprTy::Int(p.ty))).collect()
    }

    /// Builds the variable type environment (`params` + `ret`) for `ensures`.
    pub fn var_types(&self) -> BTreeMap<String, ExprTy> {
        let mut map = self.requires_var_types();
        map.insert("ret".to_string(), ExprTy::Int(self.return_ty));
        map
    }

    /// Exhaustively serializes every field of `FnContract` (including
    /// `IntTy::{bits, signed, pointer_sized}`) and computes
    /// `spec_closure_sha256`.
    pub fn spec_closure_sha256(&self) -> String {
        let FnContract { fn_path, params, return_ty, requires, ensures } = self;
        let params_j: Vec<String> = params
            .iter()
            .map(|ParamSpec { name, ty, power_of_two_guard }| {
                format!(
                    "{{\"name\":{},\"ty\":{},\"pow2\":{}}}",
                    json_quote(name),
                    json_quote(&ty.canonical_tag()),
                    power_of_two_guard
                )
            })
            .collect();
        let clause_j = |cs: &[NamedClause]| -> String {
            cs.iter()
                .map(|NamedClause { name, expr }| {
                    format!(
                        "{{\"name\":{},\"expr\":{}}}",
                        json_quote(name),
                        json_quote(&expr.canonical_repr())
                    )
                })
                .collect::<Vec<_>>()
                .join(",")
        };
        let s = format!(
            "{{\"fn_path\":{},\"return_ty\":{},\"params\":[{}],\"requires\":[{}],\"ensures\":[{}]}}",
            json_quote(fn_path), json_quote(&return_ty.canonical_tag()),
            params_j.join(","), clause_j(requires), clause_j(ensures)
        );
        sha256_prefixed(s.as_bytes())
    }
}

/// Explicit state-bridge mode for binding a `ProtocolSpec` to an opaque or
/// out-of-crate Rust type `T`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateBridgeMode {
    InCrateView,
    ModelViewTrait,
    ShadowWrapper,
}

impl StateBridgeMode {
    pub fn as_str(self) -> &'static str {
        match self {
            StateBridgeMode::InCrateView => "in_crate_view",
            StateBridgeMode::ModelViewTrait => "model_view_trait",
            StateBridgeMode::ShadowWrapper => "shadow_wrapper",
        }
    }

    pub fn full_field_observability(self) -> bool {
        !matches!(self, StateBridgeMode::ShadowWrapper)
    }
}

/// Field declaration in a protocol's abstract state record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateField {
    pub name: String,
    pub ty: String,
    pub init_expr: String,
    pub rust_init_expr: String,
}

/// Finite parameter domain for bounded model checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionArg {
    pub name: String,
    pub rust_ty: String,
    pub finite_values: Vec<i64>,
}

/// One named protocol action contract (guard + relational effect + optional
/// Rust guard/handler and optional discrimination mutant effect).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionContract {
    pub name: String,
    pub args: Vec<ActionArg>,
    pub guard_tla: String,
    pub effect_tla: String,
    pub bug_effect_tla: Option<String>,
    pub rust_guard: Option<String>,
    pub rust_handler: Option<String>,
    pub clause_class: ClauseClass,
}

/// Named protocol invariant with TLA+ body and optional Rust predicate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtocolInvariant {
    pub name: String,
    pub tla_body: String,
    pub rust_predicate: Option<String>,
}

/// Single-authored protocol specification keyed by `protocol_spec_sha256`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtocolSpec {
    pub name: String,
    pub state_type: String,
    pub state_bridge: StateBridgeMode,
    pub state_fields: Vec<StateField>,
    pub params: BTreeMap<String, i64>,
    pub actions: Vec<ActionContract>,
    pub invariants: Vec<ProtocolInvariant>,
}

impl ProtocolSpec {
    /// Exhaustively serializes every field of `ProtocolSpec` and computes
    /// `protocol_spec_sha256`.
    pub fn protocol_spec_sha256(&self) -> String {
        let ProtocolSpec {
            name,
            state_type,
            state_bridge,
            state_fields,
            params,
            actions,
            invariants,
        } = self;
        let opt_q =
            |o: &Option<String>| o.as_deref().map_or_else(|| "null".to_string(), json_quote);
        let params_j: Vec<String> =
            params.iter().map(|(k, v)| format!("{}:{v}", json_quote(k))).collect();
        let fields_j: Vec<String> = state_fields
            .iter()
            .map(|StateField { name, ty, init_expr, rust_init_expr }| {
                format!(
                    "{{\"name\":{},\"ty\":{},\"init\":{},\"rust_init\":{}}}",
                    json_quote(name),
                    json_quote(ty),
                    json_quote(init_expr),
                    json_quote(rust_init_expr)
                )
            })
            .collect();
        let actions_j: Vec<String> = actions
            .iter()
            .map(
                |ActionContract {
                     name,
                     args,
                     guard_tla,
                     effect_tla,
                     bug_effect_tla,
                     rust_guard,
                     rust_handler,
                     clause_class,
                 }| {
                    let args_j: Vec<String> = args
                        .iter()
                        .map(|ActionArg { name, rust_ty, finite_values }| {
                            let vals: Vec<String> =
                                finite_values.iter().map(|v| v.to_string()).collect();
                            format!(
                                "{{\"name\":{},\"rust_ty\":{},\"finite_values\":[{}]}}",
                                json_quote(name),
                                json_quote(rust_ty),
                                vals.join(",")
                            )
                        })
                        .collect();
                    format!(
                        concat!(
                        "{{\"name\":{},\"args\":[{}],\"guard\":{},\"effect\":{},",
                        "\"bug_effect\":{},\"rust_guard\":{},\"rust_handler\":{},\"class\":{}}}"
                    ),
                        json_quote(name),
                        args_j.join(","),
                        json_quote(guard_tla),
                        json_quote(effect_tla),
                        opt_q(bug_effect_tla),
                        opt_q(rust_guard),
                        opt_q(rust_handler),
                        json_quote(clause_class.as_str())
                    )
                },
            )
            .collect();
        let invs_j: Vec<String> = invariants
            .iter()
            .map(|ProtocolInvariant { name, tla_body, rust_predicate }| {
                format!(
                    "{{\"name\":{},\"tla_body\":{},\"rust_predicate\":{}}}",
                    json_quote(name),
                    json_quote(tla_body),
                    opt_q(rust_predicate)
                )
            })
            .collect();
        let s = format!(
            "{{\"name\":{},\"state_type\":{},\"state_bridge\":{},\"params\":{{{}}},\"fields\":[{}],\"actions\":[{}],\"invariants\":[{}]}}",
            json_quote(name), json_quote(state_type), json_quote(state_bridge.as_str()),
            params_j.join(","), fields_j.join(","), actions_j.join(","), invs_j.join(",")
        );
        sha256_prefixed(s.as_bytes())
    }
}
