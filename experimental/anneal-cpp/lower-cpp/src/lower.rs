// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lowering from the structured Clang AST in a `RawCppBundle` to the
//! basic-block CFG of `Trusted.CppAst`.
//!
//! Invariants of the output:
//!
//! * Local `0` is the return slot, locals `1..=K` are the `K` parameters, and
//!   user locals and compiler temporaries follow.
//! * All control flow (`if`, loops, `switch`, `goto`, `&&`, `||`, `?:`, calls)
//!   is explicit in block terminators; `CppExpr` is side-effect free.
//! * Every full-expression has passed the SSENF gate (`crate::ssenf`), so the
//!   single evaluation order chosen here is observationally equivalent to
//!   every order C11 permits. Expressions returned by `rvalue` read places
//!   lazily (when the consuming statement executes); the gate guarantees no
//!   intervening write to those places, and values that a later sequenced
//!   effect could change (`x++`, `++x` and assignments used as values, call
//!   results, `&&`/`||`/`?:` results) are materialized into fresh temporaries.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::{
    error::{malformed, unsupported, LowerError, Result},
    ir::{
        AbiAlignTable, BinOp, Block, Body, Expr, FieldDecl, LangPolicy, LocalDecl, Place, Program,
        Proj, RecordDef, Sign, Signature, SignedOverflowMode, Stmt, Terminator, Ty, UnOp, Width,
    },
    raw::{
        ArithOp, BinaryOp, CastKind, MethodKind, RawBundle, RawCtorInit, RawExpr, RawExprKind,
        RawFunction, RawJniNativeMethodTable, RawLangPolicy, RawPassing, RawStmt, RawType,
        RawVtableSlot, UnaryOp,
    },
    ssenf::{
        children, collect_escaped_with_ref_fields, collect_glvalue_root_vars,
        collect_written_vars_expr, collect_written_vars_stmt, Ssenf,
    },
    vtable::{DirectVariadicRule, JniEnvOrigin, LazyGetKind, VtableLiftConfig, VtableSlotKind},
};

#[derive(Debug, Clone, Default)]
pub struct Options {
    /// Symbol of the entry function. Defaults to the bundle's first function
    /// (the extractor lists `--entry` roots first).
    pub entry: Option<String>,
}

/// Extended lowering options including configurable fixed-vtable host-call
/// lifting, call-site C-variadic monomorphization, and 4-origin `JNIEnv*`
/// provenance tracking.
#[derive(Debug, Clone, Default)]
pub struct LowerOptions {
    /// Symbol of the entry function. Defaults to the bundle's first function.
    pub entry: Option<String>,
    /// Configurable allowlists for fixed-vtable host-call lifting, call-site
    /// C-variadic monomorphization, and 4-origin `JNIEnv*` provenance.
    pub vtables: VtableLiftConfig,
}

impl From<&Options> for LowerOptions {
    fn from(o: &Options) -> Self {
        Self { entry: o.entry.clone(), vtables: VtableLiftConfig::default() }
    }
}

// -------------------------------------------------------------------------
// Policy, types, ABI
// -------------------------------------------------------------------------

/// Enforces the admission policy on the sealed `LangOptions`: Rung-0 C11, or
/// Rung-1 C++ (`-std=c++17`/`c++20`) without exceptions, and validates that
/// `target_triple` belongs to an LP64 little-endian natural-alignment target
/// family whose Clang ABI alignments match `AbiAlignTable::LP64_NATURAL`.
pub fn check_policy(lp: &RawLangPolicy, target_triple: &str) -> Result<LangPolicy> {
    let reject = |detail: String| Err(LowerError::UnsupportedLangPolicy { detail });
    if lp.exceptions_enabled {
        return reject(
            "exceptions are enabled (-fexceptions); Rungs 0 and 1 require -fno-exceptions".into(),
        );
    }
    if lp.fast_math {
        return reject("fast-math is enabled".into());
    }
    if lp.is_cplusplus {
        if !matches!(lp.lang_standard.as_str(), "c++17" | "c++20" | "gnu++17" | "gnu++20") {
            return reject(format!(
                "C++ dialect `{}` (Rung 1 admits C++17 and C++20)",
                lp.lang_standard
            ));
        }
    } else if !matches!(lp.lang_standard.as_str(), "c11" | "gnu11") {
        return reject(format!(
            "C dialect `{}` (Rung 0 admits C11: c11 or gnu11)",
            lp.lang_standard
        ));
    }
    if lp.pointer_width_bits != 64 {
        return reject(format!("pointer width {} (Rung 0 requires 64)", lp.pointer_width_bits));
    }
    if !lp.little_endian {
        return reject("big-endian target (Rungs 0 and 1 require little-endian)".into());
    }
    let arch = target_triple.split('-').next().unwrap_or("");
    let int_aligns = match arch {
        "x86_64" | "aarch64" | "arm64" | "riscv64" | "loongarch64" => AbiAlignTable::LP64_NATURAL,
        _ => {
            return reject(format!(
                "target triple `{target_triple}` has unattested ABI integer alignments \
                 (schema v1 admits only x86_64, aarch64, arm64, riscv64, and loongarch64)"
            ));
        }
    };
    let signed_overflow = match lp.signed_overflow.as_str() {
        "iso_ub" => SignedOverflowMode::IsoUB,
        "wrapv" => SignedOverflowMode::Wrapv,
        other => return reject(format!("signed overflow behavior `{other}`")),
    };
    Ok(LangPolicy {
        pointer_width_bits: lp.pointer_width_bits,
        char_is_signed: lp.char_is_signed,
        strict_aliasing: lp.strict_aliasing,
        signed_overflow,
        exceptions_off: true,
        little_endian: lp.little_endian,
        int_aligns,
    })
}

pub fn lower_ty(t: &RawType, used: &mut BTreeSet<String>) -> Result<Ty> {
    lower_ty_inner(t, used, None, false)
}

fn lower_ty_with_incomplete(
    t: &RawType,
    used: &mut BTreeSet<String>,
    incomplete: &mut BTreeSet<String>,
) -> Result<Ty> {
    lower_ty_inner(t, used, Some(incomplete), false)
}

fn lower_ty_inner(
    t: &RawType,
    used: &mut BTreeSet<String>,
    mut incomplete: Option<&mut BTreeSet<String>>,
    allow_incomplete: bool,
) -> Result<Ty> {
    Ok(match t {
        RawType::Void => Ty::Void,
        RawType::Bool => Ty::Bool,
        RawType::Int { bits, signed, is_char_like } => match Width::from_bits(*bits) {
            Some(w) => {
                Ty::Int(w, if *signed { Sign::Signed } else { Sign::Unsigned }, *is_char_like)
            }
            None => return unsupported(format!("{bits}-bit integer type")),
        },
        RawType::Ptr { pointee, is_const, is_restrict, may_alias } => {
            if *is_restrict {
                return unsupported("`restrict`-qualified pointer");
            }
            Ty::Ptr(
                Box::new(lower_ty_inner(pointee, used, incomplete, true)?),
                *is_const,
                false,
                *may_alias,
            )
        }
        RawType::Array { elem, len } => {
            Ty::Array(Box::new(lower_ty_inner(elem, used, incomplete, false)?), *len)
        }
        RawType::Record { id } => {
            used.insert(id.clone());
            Ty::Record(id.clone())
        }
        RawType::IncompleteRecord { id } => {
            if !allow_incomplete {
                return unsupported(format!("incomplete record `{id}` used by value or reference"));
            }
            used.insert(id.clone());
            if let Some(inc) = incomplete.as_deref_mut() {
                inc.insert(id.clone());
            }
            Ty::Record(id.clone())
        }
        // C++ references are non-null pointers; every use dereferences them.
        RawType::Ref { pointee, is_const, may_alias, .. } => Ty::Ptr(
            Box::new(lower_ty_inner(pointee, used, incomplete, false)?),
            *is_const,
            false,
            *may_alias,
        ),
        // `std::nullptr_t` has the size and alignment of `void *`; reads of
        // it never access memory (see `FnLower::cast`).
        RawType::NullPtrT => Ty::Ptr(Box::new(Ty::Void), false, false, false),
        RawType::Unsupported { desc } => return unsupported(format!("type `{desc}`")),
    })
}

fn ptr_to(ty: &Ty) -> Ty {
    Ty::Ptr(Box::new(ty.clone()), false, false, false)
}

/// The extractor marks destructors it cannot name with `<...>`.
fn checked_dtor(sym: &str) -> Result<String> {
    if sym.starts_with('<') {
        return unsupported(format!("non-trivial destructor `{sym}` cannot be called"));
    }
    Ok(sym.to_owned())
}

/// The destructor of the temporary that `e` initializes, if it is bound.
fn bound_dtor(e: &RawExpr) -> Option<&str> {
    match &e.kind {
        RawExprKind::Paren { sub } | RawExprKind::ExprWithCleanups { sub } => bound_dtor(sub),
        RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
            if !e.is_lvalue =>
        {
            bound_dtor(sub)
        }
        RawExprKind::BindTemporary { dtor_symbol, .. } => Some(dtor_symbol),
        _ => None,
    }
}

/// Returns `true` if `e` (or a wrapped expression peeled during temporary
/// materialization) designates a `const`-qualified object or prvalue.
fn expr_is_const(e: &RawExpr) -> bool {
    if e.is_const {
        return true;
    }
    match &e.kind {
        RawExprKind::BindTemporary { sub, .. }
        | RawExprKind::ExprWithCleanups { sub }
        | RawExprKind::MaterializeTemporary { sub, .. }
        | RawExprKind::Paren { sub } => expr_is_const(sub),
        RawExprKind::Cast {
            kind:
                CastKind::Noop
                | CastKind::ConstructorConversion
                | CastKind::UserDefinedConversion
                | CastKind::ToVoid,
            sub,
        } => expr_is_const(sub),
        _ => false,
    }
}

fn passing_matches(ty: &Ty, p: &RawPassing) -> bool {
    match (ty, p) {
        (Ty::Void, RawPassing::Ignore) => true,
        (Ty::Int(w, ..), RawPassing::DirectInt { bits }) => u64::from(w.bits()) == *bits,
        (Ty::Int(w, ..), RawPassing::ExtendInt { bits }) => {
            u64::from(w.bits()) == *bits && w.bits() < 32
        }
        (Ty::Bool, RawPassing::ExtendInt { bits: 1 } | RawPassing::DirectInt { bits: 1 }) => true,
        (Ty::Ptr(..), RawPassing::DirectPtr) => true,
        _ => false,
    }
}

/// Cross-checks Clang CodeGen's ABI classification against the declared
/// signature: scalars must be passed directly in registers. C admits no
/// by-value aggregates; C++ admits by-value records only if they are
/// trivially copyable (`not_copyable` lists the others), because a call
/// copies the callee's `_0` into the caller's destination instead of
/// constructing the result in place.
pub fn check_abi(
    f: &RawFunction,
    params: &[Ty],
    ret: &Ty,
    cxx: bool,
    not_copyable: &HashSet<String>,
) -> Result<()> {
    let mismatch = |detail: String| Err(LowerError::AbiMismatch { detail });
    let w = &f.abi_witness;
    if w.cc != "c" {
        return mismatch(format!("`{}`: calling convention `{}`", f.symbol, w.cc));
    }
    for (i, t) in params.iter().chain(std::iter::once(ret)).enumerate() {
        // C++ passes trivially copyable records (spans, views, PODs) by value;
        // their CodeGen classification (coerced registers or memory) does not
        // change the by-value semantics, so it is not cross-checked.
        if let (true, Ty::Record(id)) = (cxx, t) {
            if not_copyable.contains(id) {
                return unsupported(format!(
                    "`{}`: by-value record `{id}` that is not trivially copyable or has an address-dependent constructor",
                    f.symbol
                ));
            }
            continue;
        }
        if matches!(t, Ty::Record(_) | Ty::Array(..)) {
            return unsupported(format!(
                "`{}`: by-value aggregate in signature position {i}",
                f.symbol
            ));
        }
    }
    if w.param_passing.len() != params.len() {
        return mismatch(format!(
            "`{}`: {} parameters but {} ABI classifications",
            f.symbol,
            params.len(),
            w.param_passing.len()
        ));
    }
    for (i, (t, p)) in params.iter().zip(&w.param_passing).enumerate() {
        if !passing_matches(t, p) && !(cxx && matches!(t, Ty::Record(_))) {
            return mismatch(format!(
                "`{}`: parameter {i} of type {t:?} classified as {p:?}",
                f.symbol
            ));
        }
    }
    if !passing_matches(ret, &w.return_passing) && !(cxx && matches!(ret, Ty::Record(_))) {
        return mismatch(format!(
            "`{}`: return type {ret:?} classified as {:?}",
            f.symbol, w.return_passing
        ));
    }
    Ok(())
}

fn int_fits(v: i128, w: Width, s: Sign) -> bool {
    let bits = w.bits();
    match (s, bits) {
        (_, 128) => s == Sign::Signed || v >= 0,
        (Sign::Signed, b) => {
            let lim = 1i128 << (b - 1);
            v >= -lim && v < lim
        }
        (Sign::Unsigned, b) => v >= 0 && v < (1i128 << b),
    }
}

/// Inserts the C conversion from `from` to `to` (integer, bool, or identity).
fn convert(e: Expr, from: &Ty, to: &Ty) -> Result<Expr> {
    if from == to {
        return Ok(e);
    }
    match (from, to) {
        (Ty::Int(fw, fs, _), Ty::Int(tw, ts, tc)) => {
            Ok(Expr::IntCast(*fw, *fs, *tw, *ts, *tc, Box::new(e)))
        }
        (Ty::Int(..), Ty::Bool) => Ok(Expr::IntToBool(Box::new(e))),
        (Ty::Bool, Ty::Int(w, s, _)) => Ok(Expr::BoolToInt(*w, *s, Box::new(e))),
        _ => unsupported(format!("implicit conversion from {from:?} to {to:?}")),
    }
}

fn expect_same(what: &str, got: &Ty, want: &Ty) -> Result<()> {
    if got == want {
        Ok(())
    } else {
        malformed(format!("{what}: operand type {got:?} differs from expected {want:?}"))
    }
}

/// True iff `a` and `b` represent the same type modulo pointer qualification
/// flags (`is_const`, `is_restrict`, `may_alias`) at any nesting depth.
fn same_type_modulo_ptr_quals(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Ptr(pa, ..), Ty::Ptr(pb, ..)) => same_type_modulo_ptr_quals(pa, pb),
        (Ty::Array(ea, na), Ty::Array(eb, nb)) => na == nb && same_type_modulo_ptr_quals(ea, eb),
        _ => a == b,
    }
}

/// True if `sym` is an Itanium-mangled `std::<name><...>` (or
/// `std::__1::<name><...>` / `std::__u::<name><...>`) template function,
/// allowing optional libc++ ABI tags (`B<len><tag>`) before `I`.
fn matches_std_template_builtin(sym: &str, names: &[&str]) -> bool {
    let Some(rest) = sym
        .strip_prefix("_ZSt")
        .or_else(|| sym.strip_prefix("_ZNSt3__1"))
        .or_else(|| sym.strip_prefix("_ZNSt3__u"))
    else {
        return false;
    };
    names.iter().any(|name| {
        let Some(mut after) = rest.strip_prefix(name) else {
            return false;
        };
        while let Some(tag) = after.strip_prefix('B') {
            let digits = tag.bytes().take_while(u8::is_ascii_digit).count();
            let Ok(len) = tag[..digits].parse::<usize>() else {
                return false;
            };
            if digits == 0 || len == 0 {
                return false;
            }
            let Some(end) = digits.checked_add(len) else {
                return false;
            };
            let Some(tag_body) = tag.get(digits..end) else {
                return false;
            };
            if !tag_body.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return false;
            }
            after = &tag[end..];
        }
        after.starts_with('I')
    })
}

/// True for C++ standard-library reference-cast builtins that Clang classifies
/// as compiler builtins (`std::move`, `std::forward`, `std::move_if_noexcept`,
/// `std::as_const`) under libstdc++ and libc++ Itanium mangling.
fn is_cxx_ref_cast_builtin(sym: &str) -> bool {
    matches_std_template_builtin(sym, &["4move", "7forward", "15move_if_noexcept", "8as_const"])
}

/// True for C++ `std::addressof` / `std::__addressof` builtins under libstdc++
/// and libc++ Itanium mangling.
fn is_cxx_addressof_builtin(sym: &str) -> bool {
    matches_std_template_builtin(sym, &["9addressof", "11__addressof"])
}

fn arith_binop(a: ArithOp) -> BinOp {
    match a {
        ArithOp::Add => BinOp::Add,
        ArithOp::Sub => BinOp::Sub,
        ArithOp::Mul => BinOp::Mul,
        ArithOp::Div => BinOp::Div,
        ArithOp::Rem => BinOp::Rem,
        ArithOp::Shl => BinOp::Shl,
        ArithOp::Shr => BinOp::Shr,
        ArithOp::BitAnd => BinOp::BitAnd,
        ArithOp::BitOr => BinOp::BitOr,
        ArithOp::BitXor => BinOp::BitXor,
    }
}

/// Pure integer constant expressions (as accepted for the ignored second
/// argument of `__builtin_expect`).
fn is_pure_int_const(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::IntLit { .. } | RawExprKind::SizeofOrAlignof { .. } => true,
        RawExprKind::Paren { sub } => is_pure_int_const(sub),
        RawExprKind::Cast { kind: CastKind::IntegralCast | CastKind::Noop, sub } => {
            is_pure_int_const(sub)
        }
        RawExprKind::Unary { op: UnaryOp::Minus | UnaryOp::Plus | UnaryOp::BitNot, sub } => {
            is_pure_int_const(sub)
        }
        _ => false,
    }
}

fn strip_parens(e: &RawExpr) -> &RawExpr {
    match &e.kind {
        RawExprKind::Paren { sub } => strip_parens(sub),
        _ => e,
    }
}

/// `p - n` as `p + (-n)`: the offset is widened to `int64_t` and negated.
/// An unsigned 64-bit or a 128-bit offset is rejected, since widening could
/// change its value (`(size_t)-1` would become `-1`) and so turn an
/// out-of-bounds subtraction into an in-bounds one. Negating `INT64_MIN`
/// overflows (undefined under ISO rules), and under `-fwrapv` yields an
/// offset of the same magnitude, which no allocation can accommodate in
/// either direction.
fn negated_offset(n: Expr, nt: &Ty) -> Result<Expr> {
    match nt {
        Ty::Int(Width::W128, ..) | Ty::Int(Width::W64, Sign::Unsigned, _) => {
            unsupported(format!("pointer subtraction of a {nt:?} offset"))
        }
        _ => Ok(Expr::Unary(UnOp::Neg, Ty::I64, Box::new(convert(n, nt, &Ty::I64)?))),
    }
}

/// A null pointer constant with no side effects: `nullptr`, a pure integer
/// constant, or such a constant under no-op or null conversions.
fn is_null_pointer_constant(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::NullptrLit => true,
        RawExprKind::Paren { sub }
        | RawExprKind::Cast { kind: CastKind::Noop | CastKind::NullToPointer, sub } => {
            is_null_pointer_constant(sub)
        }
        _ => is_pure_int_const(e),
    }
}

/// The comparison operator of a relational or equality expression.
fn comparison_op(op: BinaryOp) -> Option<BinOp> {
    Some(match op {
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Ge => BinOp::Ge,
        _ => return None,
    })
}

/// Initializers a function-local `static` may have: literals combined by
/// pure operators and conversions, possibly in (nested) initializer lists.
/// The extractor already requires a constant initializer; this re-checks
/// that the lowered initializer reads no object and calls nothing.
fn is_constant_init(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::IntLit { .. }
        | RawExprKind::BoolLit { .. }
        | RawExprKind::SizeofOrAlignof { .. }
        | RawExprKind::NullptrLit
        | RawExprKind::ImplicitValueInit => true,
        RawExprKind::Paren { sub } => is_constant_init(sub),
        RawExprKind::Cast {
            kind:
                CastKind::IntegralCast
                | CastKind::IntToBool
                | CastKind::BoolToInt
                | CastKind::NullToPointer
                | CastKind::Noop,
            sub,
        } => !e.is_lvalue && is_constant_init(sub),
        RawExprKind::Unary {
            op: UnaryOp::Plus | UnaryOp::Minus | UnaryOp::BitNot | UnaryOp::LogNot,
            sub,
        } => is_constant_init(sub),
        RawExprKind::Binary { op, lhs, rhs, .. } => {
            !matches!(op, BinaryOp::Assign | BinaryOp::CompoundAssign(_) | BinaryOp::Comma)
                && is_constant_init(lhs)
                && is_constant_init(rhs)
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            is_constant_init(cond) && is_constant_init(then_expr) && is_constant_init(else_expr)
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            inits.iter().all(is_constant_init)
                && array_filler.as_deref().is_none_or(is_constant_init)
        }
        _ => false,
    }
}

/// Function-local `static const` declarations of a body, in source order.
fn collect_static_consts<'r>(s: &'r RawStmt, out: &mut Vec<&'r RawStmt>) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_static_consts(s, out);
            }
        }
        RawStmt::Decl { is_static_const: true, .. } => out.push(s),
        RawStmt::If { then_branch, else_branch, .. } => {
            collect_static_consts(then_branch, out);
            if let Some(b) = else_branch {
                collect_static_consts(b, out);
            }
        }
        RawStmt::For { init, body, .. } => {
            if let Some(i) = init {
                collect_static_consts(i, out);
            }
            collect_static_consts(body, out);
        }
        RawStmt::While { body, .. }
        | RawStmt::DoWhile { body, .. }
        | RawStmt::Switch { body, .. }
        | RawStmt::Case { sub: body, .. }
        | RawStmt::Default { sub: body }
        | RawStmt::Label { sub: body, .. } => collect_static_consts(body, out),
        RawStmt::Decl { .. }
        | RawStmt::Expr(_)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Return(_)
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

fn raw_type_has_mutable(ty: &RawType, mutable_records: &HashSet<String>) -> bool {
    match ty {
        RawType::Record { id } => mutable_records.contains(id),
        RawType::Array { elem, .. } => raw_type_has_mutable(elem, mutable_records),
        _ => false,
    }
}

fn raw_type_record_ids(ty: &RawType, out: &mut Vec<String>) {
    match ty {
        RawType::Record { id } => out.push(id.clone()),
        RawType::Array { elem, .. } => raw_type_record_ids(elem, out),
        _ => {}
    }
}

fn contains_cxx_this(e: &RawExpr) -> bool {
    matches!(e.kind, RawExprKind::CxxThis) || children(e).into_iter().any(contains_cxx_this)
}

/// Whether `e` inside a constructor may observe `this` as an address (rather
/// than reading or writing direct `this->field` subobjects by value).
fn expr_observes_this(e: &RawExpr, named_ref_fields: &HashMap<String, Vec<bool>>) -> bool {
    match &e.kind {
        RawExprKind::CxxThis => true,
        RawExprKind::Member { base, is_arrow: true, .. }
            if matches!(strip_parens(base).kind, RawExprKind::CxxThis) =>
        {
            false
        }
        RawExprKind::ArraySubscript { base, idx } => {
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                &strip_parens(base).kind
            {
                return expr_observes_this(sub, named_ref_fields)
                    || expr_observes_this(idx, named_ref_fields);
            }
            expr_observes_this(base, named_ref_fields) || expr_observes_this(idx, named_ref_fields)
        }
        RawExprKind::Unary { op: UnaryOp::AddrOf, sub }
        | RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
            contains_cxx_this(sub) || expr_observes_this(sub, named_ref_fields)
        }
        RawExprKind::Cast { kind: CastKind::DerivedToBase { .. }, sub } if e.is_lvalue => {
            contains_cxx_this(sub) || expr_observes_this(sub, named_ref_fields)
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } if e.is_lvalue => {
            // C++ lvalue conditionals lower both arms through `Expr::AddrOf`.
            expr_observes_this(cond, named_ref_fields)
                || contains_cxx_this(then_expr)
                || contains_cxx_this(else_expr)
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            let ref_flags = match &e.ty {
                RawType::Record { id } => named_ref_fields.get(id).map(Vec::as_slice),
                _ => None,
            };
            for (i, el) in inits.iter().enumerate() {
                if ref_flags.and_then(|f| f.get(i)).copied().unwrap_or(false)
                    && contains_cxx_this(el)
                {
                    return true;
                }
                if expr_observes_this(el, named_ref_fields) {
                    return true;
                }
            }
            array_filler.as_deref().is_some_and(|f| expr_observes_this(f, named_ref_fields))
        }
        RawExprKind::Call {
            is_indirect,
            implicit_object,
            implicit_object_is_ptr,
            args,
            param_is_ref,
            vtable_slot,
            ..
        } => {
            if let Some(vs) = vtable_slot {
                if (!vs.is_arrow && contains_cxx_this(&vs.base))
                    || expr_observes_this(&vs.base, named_ref_fields)
                {
                    return true;
                }
            }
            if *is_indirect && args.iter().any(contains_cxx_this) {
                return true;
            }
            if let Some(o) = implicit_object {
                if !*implicit_object_is_ptr && contains_cxx_this(o) {
                    return true;
                }
                if *implicit_object_is_ptr && expr_observes_this(o, named_ref_fields) {
                    return true;
                }
            }
            for (i, a) in args.iter().enumerate() {
                if param_is_ref.get(i).copied().unwrap_or(false) && contains_cxx_this(a) {
                    return true;
                }
                if expr_observes_this(a, named_ref_fields) {
                    return true;
                }
            }
            false
        }
        RawExprKind::Construct { args, param_is_ref, .. } => {
            for (i, a) in args.iter().enumerate() {
                if param_is_ref.get(i).copied().unwrap_or(false) && contains_cxx_this(a) {
                    return true;
                }
                if expr_observes_this(a, named_ref_fields) {
                    return true;
                }
            }
            false
        }
        _ => children(e).into_iter().any(|c| expr_observes_this(c, named_ref_fields)),
    }
}

fn stmt_observes_this(s: &RawStmt, named_ref_fields: &HashMap<String, Vec<bool>>) -> bool {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            v.iter().any(|st| stmt_observes_this(st, named_ref_fields))
        }
        RawStmt::Decl { init: Some(i), is_ref, .. } => {
            (*is_ref && contains_cxx_this(i)) || expr_observes_this(i, named_ref_fields)
        }
        RawStmt::Expr(x) | RawStmt::Return(Some(x)) => expr_observes_this(x, named_ref_fields),
        RawStmt::If { cond, then_branch, else_branch } => {
            expr_observes_this(cond, named_ref_fields)
                || stmt_observes_this(then_branch, named_ref_fields)
                || else_branch.as_deref().is_some_and(|e| stmt_observes_this(e, named_ref_fields))
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            expr_observes_this(cond, named_ref_fields) || stmt_observes_this(body, named_ref_fields)
        }
        RawStmt::For { init, cond, inc, body } => {
            init.as_deref().is_some_and(|s| stmt_observes_this(s, named_ref_fields))
                || cond.as_ref().is_some_and(|e| expr_observes_this(e, named_ref_fields))
                || inc.as_ref().is_some_and(|e| expr_observes_this(e, named_ref_fields))
                || stmt_observes_this(body, named_ref_fields)
        }
        RawStmt::Switch { cond, body } => {
            expr_observes_this(cond, named_ref_fields) || stmt_observes_this(body, named_ref_fields)
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            stmt_observes_this(sub, named_ref_fields)
        }
        RawStmt::Decl { init: None, .. }
        | RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => false,
    }
}

fn expr_invokes_escaping_ctor(
    e: &RawExpr,
    defined_fns: &HashSet<&str>,
    escaping: &HashSet<String>,
) -> bool {
    if let RawExprKind::Construct { ctor_symbol, is_trivial: false, .. } = &e.kind {
        if !defined_fns.contains(ctor_symbol.as_str()) || escaping.contains(ctor_symbol) {
            return true;
        }
    }
    children(e).into_iter().any(|c| expr_invokes_escaping_ctor(c, defined_fns, escaping))
}

/// Whether a constructor in `bundle.functions` may observe `this` (or has no
/// body to inspect), making by-value copies unfaithful to C++17/C++20
/// guaranteed copy elision.
fn ctor_observes_this(
    f: &RawFunction,
    rec_id: Option<&str>,
    ref_fields: &HashMap<String, HashSet<u32>>,
    named_ref_fields: &HashMap<String, Vec<bool>>,
    defined_fns: &HashSet<&str>,
    escaping_fns: &HashSet<String>,
) -> bool {
    if f.method_kind != MethodKind::Ctor || f.is_trivial {
        return false;
    }
    if escaping_fns.contains(&f.symbol) {
        return true;
    }
    let Some(body) = &f.body else {
        return true;
    };
    for ci in &f.ctor_inits {
        match ci {
            RawCtorInit::Field { field_idx, init, .. } => {
                let is_ref_field =
                    rec_id.and_then(|id| ref_fields.get(id)).is_some_and(|s| s.contains(field_idx));
                if (is_ref_field && contains_cxx_this(init))
                    || expr_observes_this(init, named_ref_fields)
                    || expr_invokes_escaping_ctor(init, defined_fns, escaping_fns)
                {
                    return true;
                }
            }
            RawCtorInit::Base { offset_bytes: 0, init, .. } => {
                if expr_observes_this(init, named_ref_fields)
                    || expr_invokes_escaping_ctor(init, defined_fns, escaping_fns)
                {
                    return true;
                }
            }
            _ => return true,
        }
    }
    stmt_observes_this(body, named_ref_fields)
}

// -------------------------------------------------------------------------
// Function lowering
// -------------------------------------------------------------------------

struct FnSig {
    params: Vec<Ty>,
    ret: Ty,
    is_variadic: bool,
    abi_cxx: bool,
    param_non_null: Vec<bool>,
}

struct Shared<'a> {
    /// The translation unit is C++ (Rung 1): scopes run destructors and
    /// C++-only constructs are admitted.
    cxx: bool,
    /// Non-trivial destructor of each C++ record, by record id.
    record_dtors: &'a HashMap<String, Option<String>>,
    /// Records that contain a `mutable` field in themselves or a subobject.
    mutable_records: &'a HashSet<String>,
    /// Records that cannot be copied bitwise (non-trivially copyable,
    /// non-trivial destructor, or address-dependent constructor).
    not_copyable: &'a HashSet<String>,
    /// Record fields of C++ reference type, keyed by `record_id -> field_idx`.
    ref_fields: &'a HashMap<String, HashSet<u32>>,
    /// Per record id, whether each named field (excluding unnamed bit-fields)
    /// is a C++ reference member, matching `InitList` order.
    record_named_ref_fields: &'a HashMap<String, Vec<bool>>,
    records: &'a HashMap<String, Result<(RecordDef, BTreeSet<String>)>>,
    sigs: &'a HashMap<String, FnSig>,
    /// Why a function's signature could not be lowered; reported only if
    /// the function is lowered or called.
    sig_errors: &'a HashMap<String, LowerError>,
    used_records: BTreeSet<String>,
    /// Incomplete forward-declared records referenced behind pointers.
    incomplete_records: BTreeSet<String>,
    /// Synthesized external load stubs for scalar globals, by stub symbol.
    global_stubs: BTreeMap<String, Ty>,
    /// Synthesized external stubs for lifted vtable slots, monomorphized
    /// variadic calls, `LazyGet`, `RegisterNatives`, TLS getters, and constant
    /// C string literals.
    lifted_stubs: BTreeMap<String, Signature>,
    /// Static `LazyGet*` cache slot symbols mapped to
    /// `(resolved_kind, name, desc)` so conflicting lookups on the same cache
    /// slot fail closed.
    lazy_get_slots: BTreeMap<String, (LazyGetKind, String, String)>,
    /// Synthesized `LazyGet*` stub identities mapped to
    /// `(slot_sym, resolved_kind, name, desc)` so FNV-1a hash collisions fail
    /// closed.
    lazy_get_stub_meta: BTreeMap<String, (String, LazyGetKind, String, String)>,
    /// Synthesized constant string literal stubs mapped to `(ty, value)` so
    /// FNV-1a hash collisions fail closed instead of silently aliasing.
    cstr_values: BTreeMap<String, (Ty, String)>,
    /// Configurable vtable/variadic/JNI lifting allowlists.
    vtable_config: &'a VtableLiftConfig,
    /// File-scope `JNINativeMethod` tables indexed by `table_symbol`.
    jni_native_methods: &'a HashMap<String, &'a RawJniNativeMethodTable>,
    /// Map from function symbol to unmangled name.
    unmangled_names: &'a HashMap<String, String>,
    /// Map from function symbol to C++ qualified name (when present).
    qualified_names: &'a HashMap<String, String>,
    /// Map from function symbol to Clang-printed template argument list (when
    /// present).
    template_args: &'a HashMap<String, String>,
    /// Map from function symbol to `is_definition`.
    is_definition_map: &'a HashMap<String, bool>,
    /// Defined non-escaping constructors -> `JNIEnv*` field indices initialized
    /// directly from a `JNIEnv*` parameter.
    verified_raii_ctors: &'a HashMap<String, BTreeSet<u32>>,
    /// Non-JNI records -> `JNIEnv*` field indices guaranteed initialized by
    /// verified constructors (or aggregate initialization when no constructors
    /// exist).
    verified_raii_record_fields: &'a HashMap<String, BTreeSet<u32>>,
    /// Non-JNI records -> all `JNIEnv*` field indices declared on the record.
    record_jni_env_fields: &'a HashMap<String, BTreeSet<u32>>,
    /// Transitive closure of non-JNI records containing a `JNIEnv*` field
    /// directly, inside a by-value member/array, or in a base subobject.
    records_containing_jni_env: &'a HashSet<String>,
    /// Transitive closure of records containing ANY JNI handle/vtable/wrapper
    /// surface (`JNIEnv*`, `JavaVM*`, JNI vtables/wrappers, arrays, pointers,
    /// references, bases, or unlowerable fields) for confinement checks.
    records_containing_jni_surface: &'a HashSet<String>,
    /// Transitive set of methods/destructors (plus all non-definitions) that
    /// may escape `this` (directly or via callees), forbidden on stack-local
    /// JNI RAII wrappers.
    raii_this_escaping_fns: &'a HashSet<String>,
}

impl Shared<'_> {
    fn sig(&self, sym: &str) -> Result<&FnSig> {
        match (self.sigs.get(sym), self.sig_errors.get(sym)) {
            (Some(s), _) => Ok(s),
            (None, Some(e)) => Err(e.clone()),
            (None, None) => malformed(format!("callee `{sym}` is not declared in the bundle")),
        }
    }

    fn is_ref_field(&self, record_id: &str, field_idx: u32) -> bool {
        self.ref_fields.get(record_id).is_some_and(|fs| fs.contains(&field_idx))
    }

    fn lookup_by_fn_name<'b, T>(
        &'b self,
        map: &'b BTreeMap<String, T>,
        sym: &str,
    ) -> Option<&'b T> {
        if let Some(v) = map.get(sym) {
            return Some(v);
        }
        if let Some(q) = self.qualified_names.get(sym) {
            return map.get(q);
        }
        if self.cxx {
            return None;
        }
        self.unmangled_names.get(sym).and_then(|u| map.get(u))
    }

    fn record_has_jni_env_field(&self, record_id: &str) -> bool {
        self.record_jni_env_fields.get(record_id).is_some_and(|fs| !fs.is_empty())
    }

    fn record_contains_jni_env(&self, record_id: &str) -> bool {
        self.records_containing_jni_env.contains(record_id)
    }

    fn record_contains_jni_surface(&self, record_id: &str) -> bool {
        self.records_containing_jni_surface.contains(record_id)
    }
}

/// Flow-sensitive must-provenance state for `JNIEnv*` / `JavaVM*` handles and
/// non-escaping stack-scoped RAII wrappers.
#[derive(Debug, Clone, Default)]
struct JniProvState {
    /// Tracked `JNIEnv*` local slots -> verified provenance origin.
    env_locals: HashMap<usize, JniEnvOrigin>,
    /// Tracked `JavaVM*` local slots.
    vm_locals: HashSet<usize>,
    /// Local `void*` slots populated by fused `JavaVM::GetEnv` or
    /// `AttachCurrentThread*`, awaiting a verified `static_cast<JNIEnv*>`.
    /// Must-provenance: intersected at joins and reset at labels/loops.
    out_void_locals: HashMap<usize, JniEnvOrigin>,
    /// Monotonic may-taint set of local `void*` slots that may hold a
    /// `GetEnv`/`AttachCurrentThread*` out-parameter pointer on some path.
    /// Unioned across all joins, labels, loops, and switches so confinement
    /// guards never shed taint across control-flow merges.
    may_out_void_locals: HashSet<usize>,
    /// Non-escaping stack-scoped RAII wrapper fields `(local, field_idx)`
    /// initialized from a verified `JNIEnv*`.
    raii_fields: HashMap<(usize, u32), JniEnvOrigin>,
    /// Stack locals whose address escaped or may have escaped.
    raii_escaped: HashSet<usize>,
    /// Stack locals whose address was taken outside a fused JNI out-parameter
    /// slot (never eligible for `out_void_locals`/`env_locals`/`vm_locals`).
    aliased_locals: HashSet<usize>,
}

impl JniProvState {
    fn clear_local(&mut self, l: usize) {
        self.env_locals.remove(&l);
        self.vm_locals.remove(&l);
        self.out_void_locals.remove(&l);
        self.raii_fields.retain(|(base, _), _| *base != l);
    }

    fn mark_escaped(&mut self, l: usize) {
        self.raii_escaped.insert(l);
        self.aliased_locals.insert(l);
        self.clear_local(l);
    }

    fn invalidate_locals(&mut self, written: &HashSet<usize>, escaped: &HashSet<usize>) {
        for &l in written {
            self.clear_local(l);
        }
        for &l in escaped {
            self.mark_escaped(l);
        }
    }

    fn merge_monotone_taints(&mut self, other: &Self) {
        self.raii_escaped.extend(&other.raii_escaped);
        self.aliased_locals.extend(&other.aliased_locals);
        self.may_out_void_locals.extend(&other.may_out_void_locals);
        let aliased = &self.aliased_locals;
        self.env_locals.retain(|k, _| !aliased.contains(k));
        self.vm_locals.retain(|k| !aliased.contains(k));
        self.out_void_locals.retain(|k, _| !aliased.contains(k));
        let escaped = &self.raii_escaped;
        self.raii_fields.retain(|k, _| !escaped.contains(&k.0));
    }

    fn intersect_join(&mut self, other: &Self) {
        self.raii_escaped.extend(&other.raii_escaped);
        self.aliased_locals.extend(&other.aliased_locals);
        self.may_out_void_locals.extend(&other.may_out_void_locals);
        let aliased = &self.aliased_locals;
        self.env_locals.retain(|k, _| !aliased.contains(k) && other.env_locals.contains_key(k));
        self.vm_locals.retain(|k| !aliased.contains(k) && other.vm_locals.contains(k));
        self.out_void_locals
            .retain(|k, v| !aliased.contains(k) && other.out_void_locals.get(k) == Some(v));
        let escaped = &self.raii_escaped;
        self.raii_fields
            .retain(|k, _| !escaped.contains(&k.0) && other.raii_fields.contains_key(k));
    }
}

/// Prefix of the synthesized external callee that models reading a global.
pub const GLOBAL_LOAD_STUB_PREFIX: &str = "anneal.global_load.";
/// Prefix of synthesized external callees yielding constant C string pointers
/// inside allowlisted lifted host calls.
pub const CSTR_STUB_PREFIX: &str = "anneal.cstr.";

struct Targets {
    brk: usize,
    cont: Option<usize>,
    /// Number of enclosing scopes outside the loop or switch; a jump to
    /// `brk`/`cont` ends the lifetimes of the scopes above it.
    depth: usize,
}

struct SwitchCtx {
    blocks: Vec<usize>,
    labels: Vec<Option<i128>>,
    next: usize,
    /// Number of scopes open outside the `switch` body.
    depth: usize,
    /// Conservative JNI provenance state entering every `case`/`default`.
    jni_entry: JniProvState,
}

/// A `goto` whose target is resolved once every label is known. It jumps to
/// `block`, which `finish` fills with the `storageDead`s of the scopes the
/// jump leaves and a jump to the label.
struct PendingGoto {
    block: usize,
    label: String,
    /// Open scopes at the `goto` (outermost first), with their live locals.
    scopes: Vec<(usize, Vec<usize>)>,
}

struct FnLower<'s, 'a> {
    shared: &'s mut Shared<'a>,
    symbol: String,
    ret_ty: Ty,
    num_params: usize,
    locals: Vec<LocalDecl>,
    var_map: HashMap<u32, usize>,
    blocks: Vec<(Vec<Stmt>, Option<Terminator>)>,
    cur: usize,
    targets: Vec<Targets>,
    switches: Vec<SwitchCtx>,
    labels: HashMap<String, usize>,
    defined_labels: HashSet<String>,
    /// Open scopes at each label (outermost first), with how many locals
    /// each had declared before the label.
    label_scopes: HashMap<String, Vec<(usize, usize)>>,
    pending_gotos: Vec<PendingGoto>,
    /// A unique id for each entry of `scopes`.
    scope_ids: Vec<usize>,
    next_scope_id: usize,
    escaped: HashSet<u32>,
    written_vars: HashSet<u32>,
    top_level_vars: HashSet<u32>,
    temp_counter: usize,
    /// Locals of each open scope in declaration order, with their
    /// non-trivial destructors (always `None` in C).
    scopes: Vec<Vec<(usize, Option<String>)>>,
    /// C++ temporaries of the current full-expression.
    fe_temps: Vec<(usize, Option<String>)>,
    /// Dominating entry block of the current full-expression.
    fe_entry_bb: Option<usize>,
    /// Nesting depth of conditionally evaluated operands (`&&`, `||`, `?:`).
    cond_depth: usize,
    /// True while lowering a branch/switch controlling expression.
    in_cond: bool,
    has_this: bool,
    method_kind: MethodKind,
    ret_is_ref: bool,
    /// Destructors only: member and base destructor calls that follow the
    /// body on every exit.
    dtor_epilogue: Vec<(Expr, String)>,
    abi_cxx: bool,
    param_non_null: Vec<bool>,
    /// Flow-sensitive JNI handle/wrapper provenance state at `self.cur`.
    jni_prov: JniProvState,
    /// Immutable entry-parameter provenance safe across arbitrary `goto` jumps.
    jni_entry_immutable: JniProvState,
    /// Flow-insensitively pre-computed `var_id`s whose address is taken
    /// outside a fused JNI out-parameter slot or stack-local RAII receiver.
    jni_aliased_vars: HashSet<u32>,
    /// Flow-insensitively pre-computed `var_id`s populated as fused JNI
    /// `GetEnv`/`AttachCurrentThread*` out-parameters in this function.
    jni_fused_out_vars: HashSet<u32>,
    /// True only while lowering the fused out-parameter of `JavaVM::GetEnv`,
    /// `AttachCurrentThread*`, or `JNIEnv::GetJavaVM`.
    allow_jni_out_param_addr: bool,
    /// Local id holding the cast base pointer during `RawCtorInit::Base` so
    /// `construct_into` detects subobject constructors targeting `*this`.
    raii_ctor_this_base: Option<usize>,
    /// True after `jump()` moved `self.cur` into a dead synthetic block.
    dead_cur: bool,
}

/// Whether initializing an object from `e` (as `FnLower::init_into` does)
/// calls a non-trivial constructor on the object or one of its subobjects,
/// which receives its address as `this` and may store it anywhere.
fn init_constructs_in_place(e: &RawExpr) -> bool {
    match &e.kind {
        RawExprKind::Construct { is_trivial, .. } => !*is_trivial,
        RawExprKind::Paren { sub }
        | RawExprKind::ExprWithCleanups { sub }
        | RawExprKind::BindTemporary { sub, .. } => init_constructs_in_place(sub),
        RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
            if !e.is_lvalue =>
        {
            init_constructs_in_place(sub)
        }
        RawExprKind::CompoundLiteral { init, is_file_scope: false, .. } if !e.is_lvalue => {
            init_constructs_in_place(init)
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            inits.iter().any(init_constructs_in_place)
                || array_filler.as_deref().is_some_and(init_constructs_in_place)
        }
        RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. } => {
            init_constructs_in_place(lhs) || init_constructs_in_place(rhs)
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            init_constructs_in_place(cond)
                || init_constructs_in_place(then_expr)
                || init_constructs_in_place(else_expr)
        }
        _ => false,
    }
}

fn collect_escaped_stmt(
    s: &RawStmt,
    ret_is_ref: bool,
    record_named_ref_fields: &HashMap<String, Vec<bool>>,
    out: &mut HashSet<u32>,
) {
    let mut e = |x: &RawExpr| collect_escaped_with_ref_fields(x, record_named_ref_fields, out);
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_escaped_stmt(s, ret_is_ref, record_named_ref_fields, out);
            }
        }
        RawStmt::Decl { var_id, init, is_ref, dtor_symbol, .. } => {
            if let Some(i) = init {
                e(i);
                // C++: a reference aliases its referent, and a constructor
                // receives the object's address.
                if *is_ref {
                    collect_glvalue_root_vars(i, out);
                }
                if init_constructs_in_place(i) {
                    out.insert(*var_id);
                }
            }
            if dtor_symbol.is_some() {
                out.insert(*var_id);
            }
        }
        RawStmt::Expr(x) => e(x),
        RawStmt::If { cond, then_branch, else_branch } => {
            e(cond);
            collect_escaped_stmt(then_branch, ret_is_ref, record_named_ref_fields, out);
            if let Some(b) = else_branch {
                collect_escaped_stmt(b, ret_is_ref, record_named_ref_fields, out);
            }
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            e(cond);
            collect_escaped_stmt(body, ret_is_ref, record_named_ref_fields, out);
        }
        RawStmt::For { init, cond, inc, body } => {
            if let Some(c) = cond {
                e(c);
            }
            if let Some(i) = inc {
                e(i);
            }
            if let Some(i) = init {
                collect_escaped_stmt(i, ret_is_ref, record_named_ref_fields, out);
            }
            collect_escaped_stmt(body, ret_is_ref, record_named_ref_fields, out);
        }
        RawStmt::Switch { cond, body } => {
            e(cond);
            collect_escaped_stmt(body, ret_is_ref, record_named_ref_fields, out);
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            collect_escaped_stmt(sub, ret_is_ref, record_named_ref_fields, out)
        }
        RawStmt::Return(Some(x)) => {
            e(x);
            if ret_is_ref {
                collect_glvalue_root_vars(x, out);
            }
        }
        RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

/// Flow-insensitively collects every `var_id` whose address is taken outside a
/// fused JNI out-parameter slot (`GetJavaVM`, `GetEnv`, `AttachCurrentThread*`)
/// or a direct stack-local RAII wrapper receiver. Used to seed monotonic
/// `aliased_locals` / `raii_escaped` sets before lowering so backward `goto`s
/// and labels can never launder pre- or post-aliased locals.
fn is_pure_raw_addr_of_var(mut e: &RawExpr) -> bool {
    loop {
        e = strip_parens(e);
        match &e.kind {
            RawExprKind::Cast {
                kind: CastKind::PointerCast | CastKind::BitCast | CastKind::Noop,
                sub,
            } => e = sub,
            RawExprKind::Unary { op: UnaryOp::AddrOf, sub } => {
                return matches!(
                    strip_parens(sub).kind,
                    RawExprKind::VarRef { is_ref_binding: false, .. }
                );
            }
            _ => return false,
        }
    }
}

fn collect_jni_aliased_vars_expr(
    e: &RawExpr,
    record_named_ref_fields: &HashMap<String, Vec<bool>>,
    record_jni_env_fields: &HashMap<String, BTreeSet<u32>>,
    vtable_cfg: &VtableLiftConfig,
    out: &mut HashSet<u32>,
) {
    match &e.kind {
        RawExprKind::Unary { op: UnaryOp::AddrOf, sub } => {
            collect_glvalue_root_vars(sub, out);
            collect_jni_aliased_vars_expr(
                sub,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
            collect_glvalue_root_vars(sub, out);
            collect_jni_aliased_vars_expr(
                sub,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawExprKind::Cast { kind: CastKind::DerivedToBase { .. }, sub } if e.is_lvalue => {
            collect_glvalue_root_vars(sub, out);
            collect_jni_aliased_vars_expr(
                sub,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawExprKind::Conditional { cond, then_expr, else_expr } => {
            if e.is_lvalue {
                collect_glvalue_root_vars(then_expr, out);
                collect_glvalue_root_vars(else_expr, out);
            }
            collect_jni_aliased_vars_expr(
                cond,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            collect_jni_aliased_vars_expr(
                then_expr,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            collect_jni_aliased_vars_expr(
                else_expr,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawExprKind::InitList { inits, array_filler, .. } => {
            let ref_flags = match &e.ty {
                RawType::Record { id } => record_named_ref_fields.get(id).map(Vec::as_slice),
                _ => None,
            };
            for (i, el) in inits.iter().enumerate() {
                if ref_flags.and_then(|f| f.get(i)).copied().unwrap_or(false) {
                    collect_glvalue_root_vars(el, out);
                }
                collect_jni_aliased_vars_expr(
                    el,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            if let Some(f) = array_filler {
                collect_jni_aliased_vars_expr(
                    f,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
        RawExprKind::Call {
            is_indirect,
            implicit_object,
            implicit_object_is_ptr,
            args,
            param_is_ref,
            vtable_slot,
            ..
        } => {
            let is_fused_out_slot = *is_indirect
                && vtable_slot.as_ref().is_some_and(|vs| {
                    vtable_cfg.lookup_slot(&vs.record_id, &vs.slot_name).is_some_and(|rule| {
                        (rule.kind == VtableSlotKind::JniEnv
                            && vs.slot_name == "GetJavaVM"
                            && args.len() == 2)
                            || (rule.kind == VtableSlotKind::JniInvoke
                                && matches!(
                                    vs.slot_name.as_str(),
                                    "GetEnv"
                                        | "AttachCurrentThread"
                                        | "AttachCurrentThreadAsDaemon"
                                )
                                && args.len() == 3)
                    })
                });
            if let Some(vs) = vtable_slot {
                collect_jni_aliased_vars_expr(
                    &vs.base,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            if let Some(obj) = implicit_object {
                let is_direct_raii_recv = !*implicit_object_is_ptr
                    && matches!(
                        strip_parens(obj).kind,
                        RawExprKind::VarRef { is_ref_binding: false, .. }
                    )
                    && matches!(
                        &strip_parens(obj).ty,
                        RawType::Record { id } if record_jni_env_fields.contains_key(id)
                    );
                if !*implicit_object_is_ptr && !is_direct_raii_recv {
                    collect_glvalue_root_vars(obj, out);
                }
                collect_jni_aliased_vars_expr(
                    obj,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            for (i, a) in args.iter().enumerate() {
                if is_fused_out_slot && i == 1 && is_pure_raw_addr_of_var(a) {
                    continue;
                }
                if param_is_ref.get(i).copied().unwrap_or(false) {
                    collect_glvalue_root_vars(a, out);
                }
                collect_jni_aliased_vars_expr(
                    a,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
        RawExprKind::Construct { args, param_is_ref, .. } => {
            for (i, a) in args.iter().enumerate() {
                if param_is_ref.get(i).copied().unwrap_or(false) {
                    collect_glvalue_root_vars(a, out);
                }
                collect_jni_aliased_vars_expr(
                    a,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
        _ => {
            for c in children(e) {
                collect_jni_aliased_vars_expr(
                    c,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
    }
}

fn collect_jni_aliased_vars_stmt(
    s: &RawStmt,
    ret_is_ref: bool,
    record_named_ref_fields: &HashMap<String, Vec<bool>>,
    record_jni_env_fields: &HashMap<String, BTreeSet<u32>>,
    vtable_cfg: &VtableLiftConfig,
    out: &mut HashSet<u32>,
) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for st in v {
                collect_jni_aliased_vars_stmt(
                    st,
                    ret_is_ref,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
        RawStmt::Decl { init: Some(i), is_ref, .. } => {
            if *is_ref {
                collect_glvalue_root_vars(i, out);
            }
            collect_jni_aliased_vars_expr(
                i,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::Expr(x) => collect_jni_aliased_vars_expr(
            x,
            record_named_ref_fields,
            record_jni_env_fields,
            vtable_cfg,
            out,
        ),
        RawStmt::If { cond, then_branch, else_branch } => {
            collect_jni_aliased_vars_expr(
                cond,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            collect_jni_aliased_vars_stmt(
                then_branch,
                ret_is_ref,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            if let Some(b) = else_branch {
                collect_jni_aliased_vars_stmt(
                    b,
                    ret_is_ref,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            collect_jni_aliased_vars_expr(
                cond,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            collect_jni_aliased_vars_stmt(
                body,
                ret_is_ref,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::For { init, cond, inc, body } => {
            if let Some(i) = init {
                collect_jni_aliased_vars_stmt(
                    i,
                    ret_is_ref,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            if let Some(c) = cond {
                collect_jni_aliased_vars_expr(
                    c,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            if let Some(i) = inc {
                collect_jni_aliased_vars_expr(
                    i,
                    record_named_ref_fields,
                    record_jni_env_fields,
                    vtable_cfg,
                    out,
                );
            }
            collect_jni_aliased_vars_stmt(
                body,
                ret_is_ref,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::Switch { cond, body } => {
            collect_jni_aliased_vars_expr(
                cond,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
            collect_jni_aliased_vars_stmt(
                body,
                ret_is_ref,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            collect_jni_aliased_vars_stmt(
                sub,
                ret_is_ref,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::Return(Some(x)) => {
            if ret_is_ref {
                collect_glvalue_root_vars(x, out);
            }
            collect_jni_aliased_vars_expr(
                x,
                record_named_ref_fields,
                record_jni_env_fields,
                vtable_cfg,
                out,
            );
        }
        RawStmt::Decl { init: None, .. }
        | RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

/// Extracts the `var_id` from a pure `&var` (ignoring parens and pointer casts)
/// used as a fused JNI out-parameter (`GetJavaVM`, `GetEnv`,
/// `AttachCurrentThread*`) so loop/switch invalidation treats it as written
/// without permanently poisoning `aliased_locals` / `raii_escaped`.
fn pure_raw_addr_of_var_id(mut e: &RawExpr) -> Option<u32> {
    loop {
        e = strip_parens(e);
        match &e.kind {
            RawExprKind::Cast {
                kind: CastKind::PointerCast | CastKind::BitCast | CastKind::Noop,
                sub,
            } => e = sub,
            RawExprKind::Unary { op: UnaryOp::AddrOf, sub } => {
                if let RawExprKind::VarRef { var_id, is_ref_binding: false, .. } =
                    &strip_parens(sub).kind
                {
                    return Some(*var_id);
                }
                return None;
            }
            _ => return None,
        }
    }
}

fn collect_jni_fused_out_vars_expr(
    e: &RawExpr,
    vtable_cfg: &VtableLiftConfig,
    out: &mut HashSet<u32>,
) {
    if let RawExprKind::Call { is_indirect: true, args, vtable_slot: Some(vs), .. } = &e.kind {
        let is_fused = vtable_cfg.lookup_slot(&vs.record_id, &vs.slot_name).is_some_and(|rule| {
            (rule.kind == VtableSlotKind::JniEnv && vs.slot_name == "GetJavaVM" && args.len() == 2)
                || (rule.kind == VtableSlotKind::JniInvoke
                    && matches!(
                        vs.slot_name.as_str(),
                        "GetEnv" | "AttachCurrentThread" | "AttachCurrentThreadAsDaemon"
                    )
                    && args.len() == 3)
        });
        if is_fused {
            if let Some(vid) = pure_raw_addr_of_var_id(&args[1]) {
                out.insert(vid);
            }
        }
    }
    for c in children(e) {
        collect_jni_fused_out_vars_expr(c, vtable_cfg, out);
    }
}

fn collect_jni_fused_out_vars_stmt(
    s: &RawStmt,
    vtable_cfg: &VtableLiftConfig,
    out: &mut HashSet<u32>,
) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for st in v {
                collect_jni_fused_out_vars_stmt(st, vtable_cfg, out);
            }
        }
        RawStmt::Decl { init: Some(e), .. } | RawStmt::Expr(e) | RawStmt::Return(Some(e)) => {
            collect_jni_fused_out_vars_expr(e, vtable_cfg, out);
        }
        RawStmt::If { cond, then_branch, else_branch } => {
            collect_jni_fused_out_vars_expr(cond, vtable_cfg, out);
            collect_jni_fused_out_vars_stmt(then_branch, vtable_cfg, out);
            if let Some(eb) = else_branch {
                collect_jni_fused_out_vars_stmt(eb, vtable_cfg, out);
            }
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            collect_jni_fused_out_vars_expr(cond, vtable_cfg, out);
            collect_jni_fused_out_vars_stmt(body, vtable_cfg, out);
        }
        RawStmt::For { init, cond, inc, body } => {
            if let Some(i) = init {
                collect_jni_fused_out_vars_stmt(i, vtable_cfg, out);
            }
            if let Some(c) = cond {
                collect_jni_fused_out_vars_expr(c, vtable_cfg, out);
            }
            if let Some(i) = inc {
                collect_jni_fused_out_vars_expr(i, vtable_cfg, out);
            }
            collect_jni_fused_out_vars_stmt(body, vtable_cfg, out);
        }
        RawStmt::Switch { cond, body } => {
            collect_jni_fused_out_vars_expr(cond, vtable_cfg, out);
            collect_jni_fused_out_vars_stmt(body, vtable_cfg, out);
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            collect_jni_fused_out_vars_stmt(sub, vtable_cfg, out);
        }
        RawStmt::Decl { init: None, .. }
        | RawStmt::Return(None)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

/// True when a glvalue expression designates `*this` or a subobject thereof.
fn glvalue_roots_at_cxx_this(e: &RawExpr) -> bool {
    let e = strip_parens(e);
    match &e.kind {
        RawExprKind::Unary { op: UnaryOp::Deref, sub } => expr_is_cxx_this_ptr(sub),
        RawExprKind::Member { base, is_arrow: true, .. } => expr_is_cxx_this_ptr(base),
        RawExprKind::Member { base, is_arrow: false, .. } => glvalue_roots_at_cxx_this(base),
        RawExprKind::ArraySubscript { base, .. } => {
            let b = strip_parens(base);
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } = &b.kind {
                glvalue_roots_at_cxx_this(sub)
            } else {
                expr_is_cxx_this_ptr(b) || glvalue_roots_at_cxx_this(b)
            }
        }
        RawExprKind::Cast { kind: CastKind::DerivedToBase { .. } | CastKind::Noop, sub } => {
            glvalue_roots_at_cxx_this(sub)
        }
        RawExprKind::Conditional { then_expr, else_expr, .. } => {
            glvalue_roots_at_cxx_this(then_expr) || glvalue_roots_at_cxx_this(else_expr)
        }
        RawExprKind::Binary { op: BinaryOp::Comma, rhs, .. } => glvalue_roots_at_cxx_this(rhs),
        RawExprKind::Binary { op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, .. } => {
            glvalue_roots_at_cxx_this(lhs)
        }
        _ => false,
    }
}

/// True when a pointer expression evaluates to or derives from `this` (through
/// parens, casts, pointer arithmetic, conditionals, or comma expressions).
fn expr_is_cxx_this_ptr(e: &RawExpr) -> bool {
    let e = strip_parens(e);
    match &e.kind {
        RawExprKind::CxxThis => true,
        RawExprKind::Cast {
            kind:
                CastKind::Noop
                | CastKind::PointerCast
                | CastKind::BitCast
                | CastKind::DerivedToBase { .. }
                | CastKind::LvalueToRvalue,
            sub,
        } => expr_is_cxx_this_ptr(sub),
        RawExprKind::Binary { op: BinaryOp::Add | BinaryOp::Sub, lhs, rhs, .. } => {
            expr_is_cxx_this_ptr(lhs) || expr_is_cxx_this_ptr(rhs)
        }
        RawExprKind::Binary { op: BinaryOp::Comma, rhs, .. } => expr_is_cxx_this_ptr(rhs),
        RawExprKind::Conditional { then_expr, else_expr, .. } => {
            expr_is_cxx_this_ptr(then_expr) || expr_is_cxx_this_ptr(else_expr)
        }
        _ => false,
    }
}

/// True when `e` directly writes a field of `*this`.
fn expr_writes_cxx_this_field(e: &RawExpr) -> bool {
    if let RawExprKind::Binary { op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, .. } =
        &e.kind
    {
        if glvalue_roots_at_cxx_this(lhs) {
            return true;
        }
    }
    children(e).into_iter().any(expr_writes_cxx_this_field)
}

fn stmt_writes_cxx_this_field(s: &RawStmt) -> bool {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => v.iter().any(stmt_writes_cxx_this_field),
        RawStmt::Decl { init: Some(e), .. } | RawStmt::Expr(e) | RawStmt::Return(Some(e)) => {
            expr_writes_cxx_this_field(e)
        }
        RawStmt::If { cond, then_branch, else_branch } => {
            expr_writes_cxx_this_field(cond)
                || stmt_writes_cxx_this_field(then_branch)
                || else_branch.as_deref().is_some_and(stmt_writes_cxx_this_field)
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            expr_writes_cxx_this_field(cond) || stmt_writes_cxx_this_field(body)
        }
        RawStmt::For { init, cond, inc, body } => {
            init.as_deref().is_some_and(stmt_writes_cxx_this_field)
                || cond.as_ref().is_some_and(expr_writes_cxx_this_field)
                || inc.as_ref().is_some_and(expr_writes_cxx_this_field)
                || stmt_writes_cxx_this_field(body)
        }
        RawStmt::Switch { cond, body } => {
            expr_writes_cxx_this_field(cond) || stmt_writes_cxx_this_field(body)
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            stmt_writes_cxx_this_field(sub)
        }
        _ => false,
    }
}

/// True when `e` may escape `this` (address of `this->field`, `this->arr`
/// array decay, binding `*this` to a reference, passing `this`/`*this` to a
/// call or constructor, assigning/returning `this`, etc.). When
/// `escaping_callees` is `Some(set)`, direct member calls on `this` only count
/// as escaping when the callee symbol is in `set`.
fn expr_escapes_cxx_this(
    e: &RawExpr,
    record_named_ref_fields: &HashMap<String, Vec<bool>>,
    escaping_callees: Option<&HashSet<String>>,
) -> bool {
    match &e.kind {
        RawExprKind::ArraySubscript { base, idx } => {
            if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                &strip_parens(base).kind
            {
                return expr_escapes_cxx_this(sub, record_named_ref_fields, escaping_callees)
                    || expr_escapes_cxx_this(idx, record_named_ref_fields, escaping_callees);
            }
        }
        RawExprKind::Unary { op: UnaryOp::AddrOf, sub }
        | RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } => {
            if glvalue_roots_at_cxx_this(sub) {
                return true;
            }
        }
        RawExprKind::Cast { kind: CastKind::DerivedToBase { .. }, sub } if e.is_lvalue => {
            if glvalue_roots_at_cxx_this(sub) {
                return true;
            }
        }
        RawExprKind::Conditional { then_expr, else_expr, .. } if e.is_lvalue => {
            if glvalue_roots_at_cxx_this(then_expr) || glvalue_roots_at_cxx_this(else_expr) {
                return true;
            }
        }
        RawExprKind::InitList { inits, .. } => {
            let ref_flags = match &e.ty {
                RawType::Record { id } => record_named_ref_fields.get(id).map(Vec::as_slice),
                _ => None,
            };
            for (i, el) in inits.iter().enumerate() {
                if (ref_flags.and_then(|f| f.get(i)).copied().unwrap_or(false)
                    && glvalue_roots_at_cxx_this(el))
                    || expr_is_cxx_this_ptr(el)
                {
                    return true;
                }
            }
        }
        RawExprKind::Binary { op: BinaryOp::Assign, rhs, .. } => {
            if expr_is_cxx_this_ptr(rhs) {
                return true;
            }
        }
        RawExprKind::Call {
            callee_symbol,
            is_indirect,
            implicit_object,
            implicit_object_is_ptr,
            args,
            param_is_ref,
            ..
        } => {
            if let Some(obj) = implicit_object {
                let passes_this = (*implicit_object_is_ptr && expr_is_cxx_this_ptr(obj))
                    || (!*implicit_object_is_ptr && glvalue_roots_at_cxx_this(obj));
                if passes_this {
                    let callee_escapes = match (escaping_callees, *is_indirect, callee_symbol) {
                        (Some(set), false, Some(csym)) => set.contains(csym),
                        _ => true,
                    };
                    if callee_escapes {
                        return true;
                    }
                }
            }
            for (i, a) in args.iter().enumerate() {
                if (param_is_ref.get(i).copied().unwrap_or(false) && glvalue_roots_at_cxx_this(a))
                    || expr_is_cxx_this_ptr(a)
                {
                    return true;
                }
            }
        }
        RawExprKind::Construct { args, param_is_ref, .. } => {
            for (i, a) in args.iter().enumerate() {
                if (param_is_ref.get(i).copied().unwrap_or(false) && glvalue_roots_at_cxx_this(a))
                    || expr_is_cxx_this_ptr(a)
                {
                    return true;
                }
            }
        }
        _ => {}
    }
    children(e)
        .into_iter()
        .any(|c| expr_escapes_cxx_this(c, record_named_ref_fields, escaping_callees))
}

fn stmt_escapes_cxx_this(
    s: &RawStmt,
    ret_is_ref: bool,
    record_named_ref_fields: &HashMap<String, Vec<bool>>,
    escaping_callees: Option<&HashSet<String>>,
) -> bool {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => v.iter().any(|st| {
            stmt_escapes_cxx_this(st, ret_is_ref, record_named_ref_fields, escaping_callees)
        }),
        RawStmt::Decl { init: Some(i), is_ref, .. } => {
            (*is_ref && glvalue_roots_at_cxx_this(i))
                || expr_is_cxx_this_ptr(i)
                || expr_escapes_cxx_this(i, record_named_ref_fields, escaping_callees)
        }
        RawStmt::Expr(e) => expr_escapes_cxx_this(e, record_named_ref_fields, escaping_callees),
        RawStmt::If { cond, then_branch, else_branch } => {
            expr_escapes_cxx_this(cond, record_named_ref_fields, escaping_callees)
                || stmt_escapes_cxx_this(
                    then_branch,
                    ret_is_ref,
                    record_named_ref_fields,
                    escaping_callees,
                )
                || else_branch.as_deref().is_some_and(|eb| {
                    stmt_escapes_cxx_this(eb, ret_is_ref, record_named_ref_fields, escaping_callees)
                })
        }
        RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
            expr_escapes_cxx_this(cond, record_named_ref_fields, escaping_callees)
                || stmt_escapes_cxx_this(
                    body,
                    ret_is_ref,
                    record_named_ref_fields,
                    escaping_callees,
                )
        }
        RawStmt::For { init, cond, inc, body } => {
            init.as_deref().is_some_and(|i| {
                stmt_escapes_cxx_this(i, ret_is_ref, record_named_ref_fields, escaping_callees)
            }) || cond.as_ref().is_some_and(|c| {
                expr_escapes_cxx_this(c, record_named_ref_fields, escaping_callees)
            }) || inc.as_ref().is_some_and(|i| {
                expr_escapes_cxx_this(i, record_named_ref_fields, escaping_callees)
            }) || stmt_escapes_cxx_this(body, ret_is_ref, record_named_ref_fields, escaping_callees)
        }
        RawStmt::Switch { cond, body } => {
            expr_escapes_cxx_this(cond, record_named_ref_fields, escaping_callees)
                || stmt_escapes_cxx_this(
                    body,
                    ret_is_ref,
                    record_named_ref_fields,
                    escaping_callees,
                )
        }
        RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
            stmt_escapes_cxx_this(sub, ret_is_ref, record_named_ref_fields, escaping_callees)
        }
        RawStmt::Return(Some(x)) => {
            (ret_is_ref && glvalue_roots_at_cxx_this(x))
                || expr_is_cxx_this_ptr(x)
                || expr_escapes_cxx_this(x, record_named_ref_fields, escaping_callees)
        }
        _ => false,
    }
}

/// Case labels of a `switch` body in source order (not descending into nested
/// switches); `None` denotes `default`.
fn collect_case_labels(s: &RawStmt, out: &mut Vec<Option<i128>>) {
    match s {
        RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
            for s in v {
                collect_case_labels(s, out);
            }
        }
        RawStmt::Case { value, sub } => {
            out.push(Some(*value));
            collect_case_labels(sub, out);
        }
        RawStmt::Default { sub } => {
            out.push(None);
            collect_case_labels(sub, out);
        }
        RawStmt::If { then_branch, else_branch, .. } => {
            collect_case_labels(then_branch, out);
            if let Some(b) = else_branch {
                collect_case_labels(b, out);
            }
        }
        RawStmt::While { body, .. } | RawStmt::DoWhile { body, .. } | RawStmt::For { body, .. } => {
            collect_case_labels(body, out)
        }
        RawStmt::Label { sub, .. } => collect_case_labels(sub, out),
        RawStmt::Switch { .. }
        | RawStmt::Decl { .. }
        | RawStmt::Expr(_)
        | RawStmt::Break
        | RawStmt::Continue
        | RawStmt::Goto { .. }
        | RawStmt::Return(_)
        | RawStmt::Null
        | RawStmt::Unsupported { .. } => {}
    }
}

impl<'s, 'a> FnLower<'s, 'a> {
    fn ty(&mut self, t: &RawType) -> Result<Ty> {
        lower_ty_with_incomplete(
            t,
            &mut self.shared.used_records,
            &mut self.shared.incomplete_records,
        )
    }

    fn new_block(&mut self) -> usize {
        self.blocks.push((Vec::new(), None));
        self.blocks.len() - 1
    }

    fn emit(&mut self, s: Stmt) {
        if self.shared.vtable_config.jni_provenance {
            if let Stmt::ZeroInit(ref p, _) = s {
                match p.projs.as_slice() {
                    [] => self.jni_prov.clear_local(p.base),
                    [Proj::Field(_, fidx, _)] => {
                        self.jni_prov.raii_fields.remove(&(p.base, *fidx));
                    }
                    [Proj::Deref, Proj::Field(_, fidx, _)] if p.base == 1 && self.has_this => {
                        self.jni_prov.raii_fields.remove(&(1, *fidx));
                    }
                    _ => {}
                }
            }
        }
        self.blocks[self.cur].0.push(s);
    }

    fn terminate(&mut self, t: Terminator) -> Result<()> {
        let slot = &mut self.blocks[self.cur].1;
        if slot.is_some() {
            return malformed(format!("internal: block bb{} terminated twice", self.cur));
        }
        *slot = Some(t);
        Ok(())
    }

    /// Terminates the current block with a jump and continues in a fresh,
    /// unreachable block (pruned later).
    fn jump(&mut self, t: Terminator) -> Result<()> {
        self.terminate(t)?;
        self.cur = self.new_block();
        self.dead_cur = true;
        Ok(())
    }

    fn new_temp(&mut self, ty: Ty) -> usize {
        self.new_temp_with_const(ty, false)
    }

    fn new_temp_with_const(&mut self, ty: Ty, is_const: bool) -> usize {
        self.temp_counter += 1;
        self.locals.push(LocalDecl {
            ty,
            is_param: false,
            is_const,
            debug_name: format!("tmp{}", self.temp_counter),
        });
        self.locals.len() - 1
    }

    fn materialize(&mut self, ty: Ty, e: Expr) -> usize {
        let t = self.new_temp(ty.clone());
        if self.shared.vtable_config.jni_provenance && ty.pointee() == Some(&Ty::Void) {
            if let Some(origin) = self.ir_expr_out_void_origin(&e) {
                self.jni_prov.out_void_locals.insert(t, origin);
                self.jni_prov.may_out_void_locals.insert(t);
            } else if self.ir_expr_reads_out_void(&e) {
                self.jni_prov.may_out_void_locals.insert(t);
            }
        }
        self.emit(Stmt::Assign(Place::local(t), ty, e));
        t
    }

    fn record_field(&mut self, rid: &str, idx: u32, name: &str) -> Result<Ty> {
        let rec = match self.shared.records.get(rid) {
            None => return malformed(format!("unknown record `{rid}`")),
            Some(Err(e)) => return Err(e.clone()),
            Some(Ok((r, _))) => r,
        };
        let f = match rec.fields.get(idx as usize) {
            None => return malformed(format!("record `{rid}` has no field #{idx}")),
            Some(f) => f,
        };
        if f.name != name {
            return malformed(format!("record `{rid}` field #{idx} is `{}`, not `{name}`", f.name));
        }
        if f.bit_width.is_some() {
            return unsupported(format!("bit-field access `{rid}.{name}`"));
        }
        self.shared.used_records.insert(rid.to_owned());
        Ok(f.ty.clone())
    }

    fn ssenf(&self, e: &RawExpr) -> Result<()> {
        Ssenf::new(&self.escaped)
            .with_ref_fields(self.shared.ref_fields)
            .check_full_expr(e)
            .map(|_| ())
    }

    // --------------------- C++ objects and lifetimes ---------------------

    fn record_def(&mut self, rid: &str) -> Result<RecordDef> {
        match self.shared.records.get(rid) {
            None => malformed(format!("unknown record `{rid}`")),
            Some(Err(e)) => Err(e.clone()),
            Some(Ok((r, _))) => {
                self.shared.used_records.insert(rid.to_owned());
                Ok(r.clone())
            }
        }
    }

    fn record_dtor(&self, rid: &str) -> Result<Option<String>> {
        match self.shared.record_dtors.get(rid) {
            Some(Some(d)) => Ok(Some(checked_dtor(d)?)),
            _ => Ok(None),
        }
    }

    /// Returns the non-trivial destructor symbol for `ty` if `ty` is a record,
    /// or fails closed if `ty` is an array (possibly nested) whose elements
    /// require non-trivial destruction.
    fn ty_dtor(&self, ty: &Ty) -> Result<Option<String>> {
        match ty {
            Ty::Record(rid) => self.record_dtor(rid),
            Ty::Array(elem, _) => {
                if self.ty_dtor(elem)?.is_some() {
                    return unsupported("array of non-trivially-destructible class");
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Rejects bitwise value copies (`Stmt::Assign`) of records (or arrays of
    /// records) that are non-trivially copyable, have non-trivial destructors,
    /// or have address-dependent constructors.
    fn require_copyable_value(&self, ty: &Ty) -> Result<()> {
        match ty {
            Ty::Record(rid) if self.shared.not_copyable.contains(rid) => unsupported(format!(
                "by-value copy of record `{rid}` that is not trivially copyable or has an address-dependent constructor"
            )),
            Ty::Array(elem, _) => self.require_copyable_value(elem),
            _ => Ok(()),
        }
    }

    /// The place of field `idx` of the record object at `base`; bit-fields
    /// become a final `Bitfield` projection.
    fn field_place(&mut self, base: Place, rid: &str, idx: u32) -> Result<(Place, Ty)> {
        let rec = self.record_def(rid)?;
        let f = match rec.fields.get(idx as usize) {
            Some(f) => f.clone(),
            None => return malformed(format!("record `{rid}` has no field #{idx}")),
        };
        match f.bit_width {
            None => Ok((base.with(Proj::Field(rid.to_owned(), idx, f.ty.clone())), f.ty)),
            Some(w) => match f.ty {
                Ty::Int(_, sign, _) => Ok((
                    base.with(Proj::Bitfield(
                        rid.to_owned(),
                        idx,
                        f.offset_bits,
                        w,
                        sign == Sign::Signed,
                    )),
                    f.ty,
                )),
                _ => unsupported(format!("non-integer bit-field `{rid}.{}`", f.name)),
            },
        }
    }

    /// Size in bits of `ty` if every bit belongs to some scalar value (no
    /// padding), so zero-filling it first and then initializing each member
    /// is exactly C++ aggregate initialization.
    fn dense_bits(&mut self, ty: &Ty) -> Option<u64> {
        match ty {
            Ty::Void => None,
            Ty::Bool => Some(8),
            Ty::Int(w, ..) => Some(u64::from(w.bits())),
            Ty::Ptr(..) => Some(64),
            Ty::Array(e, n) => self.dense_bits(e).map(|b| b * n),
            Ty::Record(rid) => {
                let rec = self.record_def(rid).ok()?;
                if rec.is_union {
                    return None;
                }
                let mut spans = Vec::with_capacity(rec.fields.len());
                for f in &rec.fields {
                    let len = match f.bit_width {
                        Some(_) if f.name.is_empty() => continue,
                        Some(w) => w,
                        None => self.dense_bits(&f.ty)?,
                    };
                    spans.push((f.offset_bits, f.offset_bits + len));
                }
                spans.sort_unstable();
                let mut end = 0;
                for (start, stop) in spans {
                    if start != end {
                        return None;
                    }
                    end = stop;
                }
                (end == rec.size_bytes * 8).then_some(end)
            }
        }
    }

    fn emit_dtor_call(&mut self, this_arg: Expr, dtor: &str) -> Result<()> {
        let next = self.new_block();
        self.terminate(Terminator::Call(dtor.to_owned(), vec![this_arg], None, next))?;
        self.cur = next;
        Ok(())
    }

    /// Ends the lifetimes of `entries` in reverse declaration order: each
    /// object's destructor (if any) runs, then its storage dies.
    fn cleanup(&mut self, entries: Vec<(usize, Option<String>)>) -> Result<()> {
        for (l, dtor) in entries.into_iter().rev() {
            if let Some(d) = dtor {
                let ty = self.locals[l].ty.clone();
                if !self.dead_cur && self.shared.vtable_config.jni_provenance {
                    if let Ty::Record(rid) = &ty {
                        if self.shared.record_has_jni_env_field(rid) {
                            self.verify_raii_local_receiver(l, rid, &d)?;
                        } else if self.shared.record_contains_jni_env(rid) {
                            return unsupported(format!(
                                "destroying nested/derived JNIEnv*-holding wrapper `{rid}` via `{d}` is forbidden"
                            ));
                        }
                    }
                }
                self.emit_dtor_call(Expr::AddrOf(Place::local(l), ptr_to(&ty)), &d)?;
            }
            self.emit(Stmt::StorageDead(l));
        }
        Ok(())
    }

    /// Cleans up (without closing) every open scope at index `depth` or
    /// deeper, innermost first.
    fn cleanup_scopes_from(&mut self, depth: usize) -> Result<()> {
        let scopes: Vec<_> = self.scopes[depth..].iter().rev().cloned().collect();
        for s in scopes {
            self.cleanup(s)?;
        }
        Ok(())
    }

    /// Starts lowering a full-expression, recording its dominating entry block
    /// and running the SSENF gate.
    fn begin_full_expr(&mut self, e: &RawExpr) -> Result<()> {
        self.fe_entry_bb = Some(self.cur);
        self.ssenf(e)
    }

    /// End of a full-expression: its temporaries are destroyed in reverse
    /// order of construction.
    fn end_full_expr(&mut self) -> Result<()> {
        self.fe_entry_bb = None;
        let temps = std::mem::take(&mut self.fe_temps);
        self.cleanup(temps)
    }

    /// A condition ends in a branch, so its temporaries could not be cleaned
    /// up on a single path; Rung 1 rejects them.
    fn no_cond_temps(&mut self) -> Result<()> {
        self.fe_entry_bb = None;
        if self.fe_temps.is_empty() {
            Ok(())
        } else {
            unsupported("C++ temporary in a condition")
        }
    }

    fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
        self.scope_ids.push(self.next_scope_id);
        self.next_scope_id += 1;
    }

    fn pop_scope(&mut self) -> Vec<(usize, Option<String>)> {
        self.scope_ids.pop();
        self.scopes.pop().expect("scope pushed by push_scope")
    }

    fn register(&mut self, l: usize, dtor: Option<String>) {
        if let Some(s) = self.scopes.last_mut() {
            s.push((l, dtor));
        }
    }

    fn epilogue(&mut self) -> Result<()> {
        for (arg, d) in self.dtor_epilogue.clone() {
            self.emit_dtor_call(arg, &d)?;
        }
        Ok(())
    }

    fn this_ty(&self) -> Result<Ty> {
        if self.has_this {
            Ok(self.locals[1].ty.clone())
        } else {
            malformed("`this` outside a non-static member function")
        }
    }

    /// Creates a temporary initialized by the prvalue `sub`. Unless its
    /// lifetime is extended to the enclosing scope, it dies at the end of the
    /// full-expression.
    fn materialize_temp(
        &mut self,
        sub: &RawExpr,
        is_const: bool,
        lifetime_extended: bool,
        mt_dtor: Option<&str>,
    ) -> Result<(Place, Ty)> {
        let is_const = is_const || expr_is_const(sub);
        let ty = self.ty(&sub.ty)?;
        let ty_dtor = self.ty_dtor(&ty)?;
        let dtor = match mt_dtor.or_else(|| bound_dtor(sub)) {
            Some(d) => Some(checked_dtor(d)?),
            None => ty_dtor,
        };
        if is_const && raw_type_has_mutable(&sub.ty, self.shared.mutable_records) {
            return unsupported("const temporary has a `mutable` subobject");
        }
        if is_const && dtor.is_some() {
            return unsupported("const temporary has a non-trivial destructor");
        }
        if self.cond_depth > 0 && (dtor.is_some() || lifetime_extended) {
            return unsupported(if lifetime_extended {
                "conditionally evaluated lifetime-extended C++ temporary"
            } else {
                "conditionally evaluated C++ temporary with a destructor"
            });
        }
        let t = self.new_temp_with_const(ty.clone(), is_const);
        if self.cond_depth > 0 {
            let entry_bb = self.fe_entry_bb.ok_or_else(|| LowerError::Malformed {
                detail: "internal: conditional temporary outside a full-expression".into(),
            })?;
            self.blocks[entry_bb].0.push(Stmt::StorageLive(t));
        } else {
            self.emit(Stmt::StorageLive(t));
        }
        self.init_into(Place::local(t), &ty, sub)?;
        if lifetime_extended {
            self.register(t, dtor);
        } else {
            self.fe_temps.push((t, dtor));
        }
        Ok((Place::local(t), ty))
    }

    /// A prvalue of class type used as a value: a temporary that dies at the
    /// end of the full-expression.
    fn temp_value(&mut self, e: &RawExpr, ty: &Ty) -> Result<Expr> {
        self.temp_value_with_const(e, ty, false)
    }

    fn temp_value_with_const(
        &mut self,
        e: &RawExpr,
        ty: &Ty,
        outer_is_const: bool,
    ) -> Result<Expr> {
        self.require_copyable_value(ty)?;
        let is_const = outer_is_const || expr_is_const(e);
        let (p, _) = self.materialize_temp(e, is_const, false, None)?;
        Ok(Expr::ReadPlace(p, ty.clone()))
    }

    /// Initializes the object at `place` (of type `ty`) from `e`.
    fn init_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        match &e.kind {
            // A bound temporary that directly initializes an object is elided
            // into it (C++17 guaranteed copy elision); the object's own
            // lifetime owns the destructor.
            RawExprKind::Paren { sub }
            | RawExprKind::ExprWithCleanups { sub }
            | RawExprKind::BindTemporary { sub, .. } => self.init_into(place, ty, sub),
            RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
                if !e.is_lvalue && matches!(ty, Ty::Record(_)) =>
            {
                self.init_into(place, ty, sub)
            }
            RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. }
                if self.shared.cxx
                    && !e.is_lvalue
                    && matches!(ty, Ty::Record(_) | Ty::Array(..)) =>
            {
                self.discard(lhs)?;
                self.init_into(place, ty, rhs)
            }
            RawExprKind::Conditional { cond, then_expr, else_expr }
                if self.shared.cxx
                    && !e.is_lvalue
                    && matches!(ty, Ty::Record(_) | Ty::Array(..)) =>
            {
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                let before = self.jni_prov.clone();
                let mut arm_states = Vec::with_capacity(2);
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.dead_cur = false;
                    self.jni_prov = before.clone();
                    self.cond_depth += 1;
                    expect_same("conditional initializer arm", &self.ty(&arm.ty)?, ty)?;
                    self.init_into(place.clone(), ty, arm)?;
                    self.cond_depth -= 1;
                    self.terminate(Terminator::Goto(join))?;
                    arm_states.push(self.jni_prov.clone());
                }
                self.jni_prov = arm_states.remove(0);
                self.jni_prov.intersect_join(&arm_states[0]);
                self.cur = join;
                self.dead_cur = false;
                Ok(())
            }
            RawExprKind::Construct { .. } => self.construct_into(place, ty, e),
            RawExprKind::InitList { .. } => self.init_list_into(place, ty, e),
            RawExprKind::CompoundLiteral { init, is_file_scope: false, .. } if !e.is_lvalue => {
                self.init_into(place, ty, init)
            }
            RawExprKind::ImplicitValueInit => {
                self.emit(Stmt::ZeroInit(place, ty.clone()));
                Ok(())
            }
            _ => {
                self.require_copyable_value(ty)?;
                let v = self.rvalue(e)?;
                expect_same("initializer", &self.ty(&e.ty)?, ty)?;
                self.record_jni_store(&place, ty, &v)?;
                self.emit(Stmt::Assign(place, ty.clone(), v));
                Ok(())
            }
        }
    }

    fn construct_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        let RawExprKind::Construct {
            ctor_symbol,
            args,
            param_is_ref,
            is_trivial,
            is_copy_or_move,
            is_default,
            zero_init,
            is_array_construct,
            is_complete,
            ..
        } = &e.kind
        else {
            return malformed("internal: construct_into on a non-construct");
        };
        if *is_array_construct || !*is_complete {
            return unsupported(format!(
                "constructor `{ctor_symbol}` for an array element, base, or delegation"
            ));
        }
        if self.shared.vtable_config.jni_provenance && self.ty_contains_jni_handle_or_raii(ty) {
            if !place.projs.is_empty() {
                return unsupported(format!(
                    "constructing JNIEnv*-holding wrapper `{ctor_symbol}` in non-local place is forbidden"
                ));
            }
            if self.jni_prov.raii_escaped.contains(&place.base)
                || self.jni_prov.aliased_locals.contains(&place.base)
            {
                return unsupported(format!(
                    "constructing JNIEnv*-holding wrapper `{ctor_symbol}` into escaped or aliased local is forbidden"
                ));
            }
        }
        if *is_trivial {
            if args.is_empty() || *is_default {
                if *zero_init {
                    self.emit(Stmt::ZeroInit(place, ty.clone()));
                }
                return Ok(());
            }
            if *is_copy_or_move && args.len() == 1 {
                let (sp, sty) = self.place(&args[0])?;
                expect_same("trivial copy", &sty, ty)?;
                let rhs = Expr::ReadPlace(sp, sty);
                self.record_jni_store(&place, ty, &rhs)?;
                self.emit(Stmt::Assign(place, ty.clone(), rhs));
                return Ok(());
            }
            return unsupported(format!("trivial constructor `{ctor_symbol}` with arguments"));
        }
        if self.shared.vtable_config.jni_provenance
            && self.this_is_jni_raii()
            && (place.base == 1 || self.raii_ctor_this_base == Some(place.base))
            && (!self.shared.is_definition_map.get(ctor_symbol).copied().unwrap_or(false)
                || self.shared.raii_this_escaping_fns.contains(ctor_symbol))
        {
            return unsupported(format!(
                "subobject constructor `{ctor_symbol}` on JNI RAII wrapper escapes `this` or is external"
            ));
        }
        if *zero_init {
            // Value-initialization zero-fills before the constructor runs.
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        let this_ty = match self.shared.sig(ctor_symbol)?.params.first() {
            Some(t) => t.clone(),
            None => return malformed(format!("constructor `{ctor_symbol}` without `this`")),
        };
        let mut vals = vec![Expr::AddrOf(place.clone(), this_ty)];
        let arg_vals = self.call_args(ctor_symbol, args, param_is_ref, 1)?;
        vals.extend(arg_vals);
        let next = self.new_block();
        self.terminate(Terminator::Call(ctor_symbol.clone(), vals, None, next))?;
        self.cur = next;
        if self.shared.vtable_config.jni_provenance && place.projs.is_empty() {
            self.jni_prov.raii_fields.retain(|(l, _), _| *l != place.base);
            if !self.jni_prov.raii_escaped.contains(&place.base) {
                if let Some(inited_fields) = self.shared.verified_raii_ctors.get(ctor_symbol) {
                    for &fidx in inited_fields {
                        self.jni_prov
                            .raii_fields
                            .insert((place.base, fidx), JniEnvOrigin::StackRaiiWrapper);
                    }
                } else if let Ty::Record(rid) = ty {
                    if self.shared.record_has_jni_env_field(rid) {
                        self.jni_prov.raii_escaped.insert(place.base);
                    }
                }
            }
        }
        Ok(())
    }

    fn is_escaped_local(&self, local: usize) -> bool {
        self.var_map.iter().any(|(vid, &lid)| lid == local && self.escaped.contains(vid))
    }

    fn expr_mentions_local(&self, e: &RawExpr, local: usize) -> bool {
        if let RawExprKind::VarRef { var_id, is_param, param_idx, .. } = &e.kind {
            let mapped = if *is_param {
                param_idx.map(|i| (i as usize) + 1)
            } else {
                self.var_map.get(var_id).copied()
            };
            if mapped == Some(local) {
                return true;
            }
        }
        children(e).into_iter().any(|c| self.expr_mentions_local(c, local))
    }

    /// True if evaluating `inits` might read `place` before `place` is
    /// initialized (e.g. `struct S s = { s.y };` or `int a[3] = { 1, a[2] };`).
    fn can_aliased_read_occur(&self, place: &Place, inits: &[RawExpr]) -> bool {
        if inits.iter().all(|i| matches!(i.kind, RawExprKind::ImplicitValueInit)) {
            return false;
        }
        if inits.iter().any(|i| self.expr_mentions_local(i, place.base)) {
            return true;
        }
        if !place.projs.is_empty() || self.is_escaped_local(place.base) {
            return inits.iter().any(|i| {
                Ssenf::new(&self.escaped)
                    .with_ref_fields(self.shared.ref_fields)
                    .check_full_expr(i)
                    .map_or(true, |fp| fp.mem_reads || fp.calls > 0)
            });
        }
        false
    }

    /// True if `init_into` for `e` may leave some subobject bytes unwritten
    /// (indeterminate), so a surrounding whole-object `Stmt::ZeroInit` would
    /// mask uninitialized-read UB.
    fn init_may_leave_uninit(e: &RawExpr) -> bool {
        match &e.kind {
            RawExprKind::Paren { sub }
            | RawExprKind::ExprWithCleanups { sub }
            | RawExprKind::BindTemporary { sub, .. }
            | RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub } => {
                Self::init_may_leave_uninit(sub)
            }
            RawExprKind::CompoundLiteral { init, is_file_scope: false, .. } => {
                Self::init_may_leave_uninit(init)
            }
            RawExprKind::Binary { op: BinaryOp::Comma, rhs, .. } => {
                Self::init_may_leave_uninit(rhs)
            }
            RawExprKind::Conditional { then_expr, else_expr, .. } => {
                Self::init_may_leave_uninit(then_expr) || Self::init_may_leave_uninit(else_expr)
            }
            RawExprKind::InitList { inits, array_filler, .. } => {
                inits.iter().any(Self::init_may_leave_uninit)
                    || array_filler.as_deref().is_some_and(Self::init_may_leave_uninit)
            }
            RawExprKind::Construct {
                is_trivial,
                is_copy_or_move,
                is_default,
                args,
                zero_init,
                ..
            } => {
                // Trivial non-default copy/move overwrites all destination
                // bytes via `Stmt::Assign`, and `zero_init` emits its own
                // `ZeroInit`. Any other constructor (user-provided or trivial
                // default-init) may leave subobjects indeterminate.
                !(*zero_init
                    || (*is_trivial && !*is_default && *is_copy_or_move && args.len() == 1))
            }
            _ => false,
        }
    }

    fn init_list_into(&mut self, place: Place, ty: &Ty, e: &RawExpr) -> Result<()> {
        let RawExprKind::InitList { inits, is_transparent, has_union_field, array_filler } =
            &e.kind
        else {
            return malformed("internal: init_list_into on a non-initializer-list");
        };
        if *is_transparent && inits.len() == 1 {
            return self.init_into(place, ty, &inits[0]);
        }
        let rid = match ty {
            Ty::Record(r) => r.clone(),
            Ty::Array(elem, len) if !*has_union_field => {
                return self.array_init_into(place, ty, elem, *len, inits, array_filler.as_deref())
            }
            _ => return unsupported(format!("initializer list for {ty:?}")),
        };
        if *has_union_field || array_filler.is_some() {
            return unsupported(format!("initializer list for `{rid}` (union or array filler)"));
        };
        let rec = self.record_def(&rid)?;
        if rec.is_union {
            return unsupported(format!("initializer list for union `{rid}`"));
        }
        // Unnamed bit-fields are padding and take no initializer.
        let named: Vec<u32> = (0..rec.fields.len() as u32)
            .filter(|i| {
                let f = &rec.fields[*i as usize];
                !(f.name.is_empty() && f.bit_width.is_some())
            })
            .collect();
        if named.len() != inits.len() {
            return malformed(format!(
                "initializer list for `{rid}` has {} elements for {} members",
                inits.len(),
                named.len()
            ));
        }
        let any_implicit = inits.iter().any(|i| matches!(i.kind, RawExprKind::ImplicitValueInit));
        let has_bitfield = rec.fields.iter().any(|f| f.bit_width.is_some());
        let may_leave_uninit = inits.iter().any(Self::init_may_leave_uninit);
        let aliased = self.can_aliased_read_occur(&place, inits);
        let is_dense = self.dense_bits(ty) == Some(rec.size_bytes * 8);
        if any_implicit && aliased {
            if !is_dense {
                return unsupported("self-referential partial initializer on padded record");
            }
            if has_bitfield {
                return unsupported("self-referential partial initializer on bit-field record");
            }
        }
        let dense = !aliased && !may_leave_uninit && is_dense && (any_implicit || has_bitfield);
        if dense {
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        for (idx, init) in named.into_iter().zip(inits) {
            let is_ref = self.shared.is_ref_field(&rid, idx);
            if dense && !is_ref && matches!(init.kind, RawExprKind::ImplicitValueInit) {
                continue;
            }
            let (fp, fty) = self.field_place(place.clone(), &rid, idx)?;
            if is_ref {
                let addr = self.bind_ref_expr(
                    &fty,
                    init,
                    &format!("reference member `{rid}` field #{idx}"),
                )?;
                self.emit(Stmt::Assign(fp, fty, addr));
            } else if matches!(fp.projs.last(), Some(Proj::Bitfield(..))) {
                let v = self.rvalue(init)?;
                expect_same("bit-field initializer", &self.ty(&init.ty)?, &fty)?;
                self.emit(Stmt::Assign(fp, fty, v));
            } else {
                self.init_into(fp, &fty, init)?;
            }
        }
        Ok(())
    }

    /// Initializes the array at `place` element by element in index order
    /// (any order is equivalent: the SSENF gate rejects initializer lists
    /// whose elements conflict). Elements after `inits` are
    /// value-initialized (C11 6.7.9p21, C++ [dcl.init.aggr]p5), which zeroes
    /// their padding too.
    fn array_init_into(
        &mut self,
        place: Place,
        ty: &Ty,
        elem: &Ty,
        len: u64,
        inits: &[RawExpr],
        filler: Option<&RawExpr>,
    ) -> Result<()> {
        let explicit = inits.len() as u64;
        if explicit > len {
            return malformed(format!("{explicit} initializers for an array of {len}"));
        }
        let fill = explicit < len;
        match filler {
            Some(f) if fill && matches!(f.kind, RawExprKind::ImplicitValueInit) => {}
            Some(_) if fill => return unsupported("array filler other than value-initialization"),
            None if fill => return malformed("short array initializer list without a filler"),
            _ => {}
        }
        // Without padding, non-zeroing constructors, or potential self-reads,
        // zero-filling first and then storing each explicit element is the
        // required initialization.
        let aliased = self.can_aliased_read_occur(&place, inits);
        let may_leave_uninit = inits.iter().any(Self::init_may_leave_uninit);
        let dense = fill && !aliased && !may_leave_uninit && self.dense_bits(ty).is_some();
        if dense {
            self.emit(Stmt::ZeroInit(place.clone(), ty.clone()));
        }
        let idx = self.new_temp(Ty::I64);
        let at = |fl: &mut Self, i: u64| {
            let k = i128::from(i);
            fl.emit(Stmt::Assign(
                Place::local(idx),
                Ty::I64,
                Expr::ConstInt(Width::W64, Sign::Signed, false, k),
            ));
            place.clone().with(Proj::Index(elem.clone(), idx))
        };
        for (i, init) in (0u64..).zip(inits) {
            if dense && matches!(init.kind, RawExprKind::ImplicitValueInit) {
                continue;
            }
            let ep = at(self, i);
            self.init_into(ep, elem, init)?;
        }
        if fill && !dense {
            for i in explicit..len {
                let ep = at(self, i);
                self.emit(Stmt::ZeroInit(ep, elem.clone()));
            }
        }
        Ok(())
    }

    /// Hoists a function-local `static const` object to the start of the
    /// body. It is constant-initialized and never written (const, and its
    /// address never escapes), so a per-call copy initialized on entry is
    /// observationally equivalent to the single static object.
    fn hoist_static_const(&mut self, s: &RawStmt) -> Result<()> {
        let RawStmt::Decl { var_id, name, ty, init, is_const, is_ref, dtor_symbol, .. } = s else {
            return malformed("internal: hoist_static_const on a non-declaration");
        };
        if !*is_const {
            return malformed(format!(
                "static local `{name}` marked is_static_const without is_const"
            ));
        }
        if *is_ref {
            return unsupported(format!("static local reference `{name}`"));
        }
        if raw_type_has_mutable(ty, self.shared.mutable_records) {
            return unsupported(format!("static local `{name}` has a `mutable` subobject"));
        }
        let lt = self.ty(ty)?;
        if lt == Ty::Void {
            return malformed(format!("local `{name}` of void type"));
        }
        if dtor_symbol.is_some() || self.ty_dtor(&lt)?.is_some() {
            return unsupported(format!("static local `{name}` has a non-trivial destructor"));
        }
        if self.written_vars.contains(var_id) {
            return unsupported(format!("static local `{name}` is modified"));
        }
        if self.escaped.contains(var_id) {
            return unsupported(format!("address of static local `{name}` escapes"));
        }
        let init = match init {
            Some(i) if is_constant_init(i) => i,
            _ => {
                return unsupported(format!("static local `{name}` without a constant initializer"))
            }
        };
        self.locals.push(LocalDecl {
            ty: lt.clone(),
            is_param: false,
            is_const: true,
            debug_name: name.clone(),
        });
        let l = self.locals.len() - 1;
        if self.var_map.insert(*var_id, l).is_some() {
            return malformed(format!("local #{var_id} declared twice"));
        }
        self.emit(Stmt::StorageLive(l));
        self.begin_full_expr(init)?;
        self.init_into(Place::local(l), &lt, init)?;
        self.end_full_expr()
    }

    /// Binds a C++ reference slot of lowered pointer type `ref_ty` to the
    /// glvalue `e`, verifying pointee type parity and rejecting bit-fields.
    fn bind_ref_expr(&mut self, ref_ty: &Ty, e: &RawExpr, what: &str) -> Result<Expr> {
        let (p, pty) = self.place(e)?;
        if matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
            return malformed(format!("{what} bound directly to a bit-field"));
        }
        if ref_ty.pointee() != Some(&pty) {
            return malformed(format!("{what} bound to {pty:?} (expected {ref_ty:?})"));
        }
        self.check_jni_addr_of(&p, &pty, false)?;
        Ok(Expr::AddrOf(p, ref_ty.clone()))
    }

    /// Lowers call arguments for parameters `offset..` of `sym`, binding
    /// reference parameters to the addresses of their glvalue arguments.
    fn call_args(
        &mut self,
        sym: &str,
        args: &[RawExpr],
        param_is_ref: &[bool],
        offset: usize,
    ) -> Result<Vec<Expr>> {
        let (params, is_variadic) = {
            let s = self.shared.sig(sym)?;
            (s.params.clone(), s.is_variadic)
        };
        if is_variadic {
            return unsupported(format!("call to variadic function `{sym}`"));
        }
        if params.len() != args.len() + offset {
            return malformed(format!(
                "call to `{sym}` with {} arguments, expected {}",
                args.len() + offset,
                params.len()
            ));
        }
        let mut vals = Vec::with_capacity(args.len());
        for (i, (a, pt)) in args.iter().zip(&params[offset..]).enumerate() {
            if param_is_ref.get(i).copied().unwrap_or(false) {
                let addr = self.bind_ref_expr(pt, a, "reference argument")?;
                self.check_jni_call_arg(sym, pt, &addr)?;
                vals.push(addr);
            } else {
                let v = self.rvalue(a)?;
                expect_same("call argument", &self.ty(&a.ty)?, pt)?;
                self.check_jni_call_arg(sym, pt, &v)?;
                vals.push(v);
            }
        }
        Ok(vals)
    }

    fn ctor_inits(&mut self, inits: &[RawCtorInit]) -> Result<()> {
        let this_ty = self.this_ty()?;
        for ci in inits {
            match ci {
                RawCtorInit::Field { record_id, field_idx, init } => {
                    self.begin_full_expr(init)?;
                    let base = Place::local(1).with(Proj::Deref);
                    let (fp, fty) = self.field_place(base, record_id, *field_idx)?;
                    if self.shared.is_ref_field(record_id, *field_idx) {
                        let addr = self.bind_ref_expr(
                            &fty,
                            init,
                            &format!("reference member `{record_id}` field #{field_idx}"),
                        )?;
                        self.emit(Stmt::Assign(fp, fty, addr));
                    } else if matches!(fp.projs.last(), Some(Proj::Bitfield(..))) {
                        let v = self.rvalue(init)?;
                        expect_same("bit-field initializer", &self.ty(&init.ty)?, &fty)?;
                        self.emit(Stmt::Assign(fp, fty, v));
                    } else {
                        self.init_into(fp, &fty, init)?;
                    }
                    self.end_full_expr()?;
                }
                RawCtorInit::Base { record_id, offset_bytes, init } => {
                    if *offset_bytes != 0 {
                        return unsupported(format!("base `{record_id}` at a non-zero offset"));
                    }
                    self.begin_full_expr(init)?;
                    let bty = Ty::Record(record_id.clone());
                    let addr = Expr::PtrCast(
                        ptr_to(&bty),
                        Box::new(Expr::ReadPlace(Place::local(1), this_ty.clone())),
                    );
                    let (bp, _) = self.place_of_ptr(addr, &ptr_to(&bty))?;
                    let prev_base = self.raii_ctor_this_base;
                    self.raii_ctor_this_base = Some(bp.base);
                    let res = self.init_into(bp, &bty, init);
                    self.raii_ctor_this_base = prev_base;
                    res?;
                    self.end_full_expr()?;
                }
                RawCtorInit::Unsupported { desc } => {
                    return unsupported(format!("constructor initializer: {desc}"))
                }
            }
        }
        Ok(())
    }

    /// Materialize the final dereferenced pointer and any trailing array index
    /// locals of `p` into fresh unaliased temporaries so mutating `p` cannot
    /// change which object `p` designates on a subsequent read or `&p`.
    fn pin_place(&mut self, p: Place) -> Result<Place> {
        let last_deref = p.projs.iter().rposition(|pr| matches!(pr, Proj::Deref));
        let (base, mut tail) = match last_deref {
            Some(k) => {
                let mut cur_ty = self.locals[p.base].ty.clone();
                for pr in &p.projs[..k] {
                    cur_ty = match pr {
                        Proj::Deref => match cur_ty.pointee() {
                            Some(ptee) => ptee.clone(),
                            None => return malformed(format!("deref of non-pointer {cur_ty:?}")),
                        },
                        Proj::Field(_, _, fty) => fty.clone(),
                        Proj::Index(elem_ty, _) => elem_ty.clone(),
                        Proj::Bitfield(..) => return malformed("projection past bit-field"),
                    };
                }
                let ptr_place = Place { base: p.base, projs: p.projs[..k].to_vec() };
                let tmp = self.materialize(cur_ty.clone(), Expr::ReadPlace(ptr_place, cur_ty));
                (tmp, p.projs[k..].to_vec())
            }
            None => (p.base, p.projs),
        };
        for pr in &mut tail {
            if let Proj::Index(_, idx_local) = pr {
                let ity = self.locals[*idx_local].ty.clone();
                let tmp =
                    self.materialize(ity.clone(), Expr::ReadPlace(Place::local(*idx_local), ity));
                *idx_local = tmp;
            }
        }
        Ok(Place { base, projs: tail })
    }

    /// Assignment used as an lvalue (C++): performs the store and designates
    /// the assigned object.
    fn assign_place(&mut self, lhs: &RawExpr, rhs: &RawExpr) -> Result<(Place, Ty)> {
        let (p, pty) = self.place(lhs)?;
        if matches!(pty, Ty::Array(..) | Ty::Void) {
            return unsupported(format!("assignment to {pty:?}"));
        }
        self.require_copyable_value(&pty)?;
        let p = self.pin_place(p)?;
        let v = self.rvalue(rhs)?;
        expect_same("assignment", &self.ty(&rhs.ty)?, &pty)?;
        self.record_jni_store(&p, &pty, &v)?;
        self.emit(Stmt::Assign(p.clone(), pty.clone(), v));
        Ok((p, pty))
    }

    // ----------------------------- places -----------------------------

    fn place_of_ptr(&mut self, pv: Expr, pty: &Ty) -> Result<(Place, Ty)> {
        let pointee = match pty.pointee() {
            Some(Ty::Void) | None => {
                return unsupported(format!("dereference of non-object pointer {pty:?}"))
            }
            Some(Ty::Record(id)) if self.shared.incomplete_records.contains(id) => {
                return unsupported(format!("dereference of pointer to incomplete record `{id}`"));
            }
            Some(p) => p.clone(),
        };
        let place = match pv {
            Expr::ReadPlace(p, _) => p.with(Proj::Deref),
            other => Place::local(self.materialize(pty.clone(), other)).with(Proj::Deref),
        };
        Ok((place, pointee))
    }

    fn local_of(&mut self, v: Expr, ty: &Ty) -> usize {
        match v {
            Expr::ReadPlace(Place { base, projs }, _) if projs.is_empty() => base,
            other => self.materialize(ty.clone(), other),
        }
    }

    fn var_local(&mut self, var_id: u32, is_param: bool, param_idx: Option<u32>) -> Result<usize> {
        if is_param {
            let idx = match param_idx {
                Some(i) if (i as usize) < self.num_params => i as usize,
                _ => {
                    return malformed(format!("parameter reference #{var_id} without valid index"))
                }
            };
            let local = idx + 1;
            match self.var_map.insert(var_id, local) {
                Some(prev) if prev != local => {
                    malformed(format!("variable #{var_id} maps to two parameters"))
                }
                _ => Ok(local),
            }
        } else {
            match self.var_map.get(&var_id) {
                Some(l) => Ok(*l),
                None => malformed(format!("reference to undeclared local #{var_id}")),
            }
        }
    }

    /// Re-types an lvalue place `(p, pty)` to `ety` for a no-op or reference
    /// qualification conversion when `pty` and `ety` differ only in pointer
    /// qualifiers (`is_const`, `is_restrict`, `may_alias`).
    fn retype_lvalue_place(
        &mut self,
        p: Place,
        pty: Ty,
        ety: Ty,
        what: &str,
    ) -> Result<(Place, Ty)> {
        if pty == ety {
            Ok((p, pty))
        } else if same_type_modulo_ptr_quals(&pty, &ety) {
            self.check_jni_addr_of(&p, &pty, false)?;
            let addr = Expr::PtrCast(ptr_to(&ety), Box::new(Expr::AddrOf(p, ptr_to(&pty))));
            self.place_of_ptr(addr, &ptr_to(&ety))
        } else {
            malformed(format!("{what} from {pty:?} to {ety:?}"))
        }
    }

    fn place(&mut self, e: &RawExpr) -> Result<(Place, Ty)> {
        match &e.kind {
            RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: false } => {
                let l = self.var_local(*var_id, *is_param, *param_idx)?;
                Ok((Place::local(l), self.locals[l].ty.clone()))
            }
            RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: true } => {
                let l = self.var_local(*var_id, *is_param, *param_idx)?;
                let rty = self.locals[l].ty.clone();
                match rty.pointee() {
                    Some(p) => Ok((Place::local(l).with(Proj::Deref), p.clone())),
                    None => malformed(format!("reference variable #{var_id} of type {rty:?}")),
                }
            }
            RawExprKind::Paren { sub } => self.place(sub),
            RawExprKind::Cast { kind: CastKind::Noop, sub } if e.is_lvalue => {
                let (p, pty) = self.place(sub)?;
                let ety = self.ty(&e.ty)?;
                self.retype_lvalue_place(p, pty, ety, "no-op lvalue cast")
            }
            RawExprKind::Cast { kind: CastKind::UserDefinedConversion, sub }
                if self.shared.cxx && e.is_lvalue =>
            {
                let (p, pty) = self.place(sub)?;
                let ety = self.ty(&e.ty)?;
                self.retype_lvalue_place(p, pty, ety, "user-defined reference conversion")
            }
            RawExprKind::Cast { kind: CastKind::DerivedToBase { offset_bytes }, sub }
                if e.is_lvalue =>
            {
                if *offset_bytes != 0 {
                    return unsupported("base subobject at a non-zero offset");
                }
                let (p, dty) = self.place(sub)?;
                let bty = self.ty(&e.ty)?;
                self.check_jni_addr_of(&p, &dty, false)?;
                let addr = Expr::PtrCast(ptr_to(&bty), Box::new(Expr::AddrOf(p, ptr_to(&dty))));
                self.place_of_ptr(addr, &ptr_to(&bty))
            }
            RawExprKind::ExprWithCleanups { sub } => self.place(sub),
            RawExprKind::MaterializeTemporary { sub, lifetime_extended, dtor_symbol } => {
                self.materialize_temp(sub, e.is_const, *lifetime_extended, dtor_symbol.as_deref())
            }
            RawExprKind::Call {
                callee_symbol,
                args,
                is_indirect,
                is_builtin,
                implicit_object,
                param_is_ref,
                returns_ref: true,
                trivial_assign,
                vtable_slot,
                ..
            } => {
                if *is_indirect {
                    if vtable_slot.as_ref().is_some_and(|vs| {
                        self.shared
                            .vtable_config
                            .lookup_slot(&vs.record_id, &vs.slot_name)
                            .is_some()
                    }) {
                        let rty = ptr_to(&self.ty(&e.ty)?);
                        return match self.call(e, true)? {
                            Some(v) => self.place_of_ptr(v, &rty),
                            None => malformed("reference-returning call without a result"),
                        };
                    }
                    return unsupported("indirect call through a function pointer");
                }
                let sym = match callee_symbol {
                    Some(s) => s,
                    None => return unsupported("indirect call through a function pointer"),
                };
                if *is_builtin {
                    if self.shared.cxx
                        && implicit_object.is_none()
                        && is_cxx_ref_cast_builtin(sym)
                        && args.len() == 1
                        && param_is_ref.as_slice() == [true]
                    {
                        let (p, pty) = self.place(&args[0])?;
                        if matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
                            return malformed(format!(
                                "reference cast builtin `{sym}` bound directly to a bit-field"
                            ));
                        }
                        let ety = self.ty(&e.ty)?;
                        return self.retype_lvalue_place(
                            p,
                            pty,
                            ety,
                            &format!("reference cast builtin `{sym}`"),
                        );
                    }
                    return unsupported(format!("compiler builtin `{sym}`"));
                }
                let rty = if *trivial_assign {
                    ptr_to(&self.ty(&e.ty)?)
                } else {
                    self.shared.sig(sym)?.ret.clone()
                };
                match self.call(e, true)? {
                    Some(v) => self.place_of_ptr(v, &rty),
                    None => malformed("reference-returning call without a result"),
                }
            }
            RawExprKind::Binary { op: BinaryOp::Assign, lhs, rhs, .. } if self.shared.cxx => {
                self.assign_place(lhs, rhs)
            }
            RawExprKind::Binary { op: BinaryOp::CompoundAssign(a), lhs, rhs, compute_tys }
                if self.shared.cxx && e.is_lvalue =>
            {
                self.compound_assign_place(*a, lhs, rhs, compute_tys.as_ref())
            }
            RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. }
                if self.shared.cxx && e.is_lvalue =>
            {
                self.discard(lhs)?;
                self.place(rhs)
            }
            RawExprKind::Unary { op: op @ (UnaryOp::PreInc | UnaryOp::PreDec), sub }
                if self.shared.cxx && e.is_lvalue =>
            {
                self.incdec_place(*op, sub)
            }
            RawExprKind::Conditional { cond, then_expr, else_expr }
                if self.shared.cxx && e.is_lvalue =>
            {
                let ty = self.ty(&e.ty)?;
                if ty == Ty::Void {
                    return malformed("void conditional lvalue");
                }
                let pty = ptr_to(&ty);
                let t = self.new_temp(pty.clone());
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                let before = self.jni_prov.clone();
                let mut arm_states = Vec::with_capacity(2);
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.dead_cur = false;
                    self.jni_prov = before.clone();
                    self.cond_depth += 1;
                    let (ap, aty) = self.place(arm)?;
                    self.cond_depth -= 1;
                    if matches!(ap.projs.last(), Some(Proj::Bitfield(..))) {
                        return unsupported("conditional lvalue selecting a bit-field");
                    }
                    expect_same("conditional lvalue arm", &aty, &ty)?;
                    self.check_jni_addr_of(&ap, &aty, false)?;
                    self.emit(Stmt::Assign(
                        Place::local(t),
                        pty.clone(),
                        Expr::AddrOf(ap, pty.clone()),
                    ));
                    self.terminate(Terminator::Goto(join))?;
                    arm_states.push(self.jni_prov.clone());
                }
                self.jni_prov = arm_states.remove(0);
                self.jni_prov.intersect_join(&arm_states[0]);
                self.cur = join;
                self.dead_cur = false;
                Ok((Place::local(t).with(Proj::Deref), ty))
            }
            RawExprKind::Unary { op: UnaryOp::Deref, sub } => {
                let _ = self.ty(&e.ty)?;
                let pty = self.ty(&sub.ty)?;
                let pv = self.rvalue(sub)?;
                self.place_of_ptr(pv, &pty)
            }
            RawExprKind::ArraySubscript { base, idx } => {
                let _ = self.ty(&e.ty)?;
                let ity = self.ty(&idx.ty)?;
                if ity.int_parts().is_none() {
                    return unsupported(format!("array index of type {ity:?}"));
                }
                if let RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub } =
                    &strip_parens(base).kind
                {
                    let (ap, aty) = self.place(sub)?;
                    let elem = match aty {
                        Ty::Array(elem, _) => *elem,
                        other => return malformed(format!("array decay of {other:?}")),
                    };
                    let iv = self.rvalue(idx)?;
                    let il = self.local_of(iv, &ity);
                    return Ok((ap.with(Proj::Index(elem.clone(), il)), elem));
                }
                let bty = self.ty(&base.ty)?;
                if self.shared.vtable_config.jni_provenance
                    && (bty.is_jni_env_ptr()
                        || bty.is_java_vm_ptr()
                        || self.ty_points_to_jni_handle_or_raii(&bty))
                {
                    return unsupported(
                        "pointer subscripting on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                    );
                }
                let elem = match bty.pointee() {
                    Some(Ty::Void) | None => return unsupported(format!("subscript of {bty:?}")),
                    Some(p) => p.clone(),
                };
                let bv = self.rvalue(base)?;
                let iv = self.rvalue(idx)?;
                let addr = match iv {
                    Expr::ConstInt(_, _, _, 0) => bv,
                    iv => Expr::PtrAdd(elem, bty.clone(), Box::new(bv), Box::new(iv)),
                };
                self.place_of_ptr(addr, &bty)
            }
            RawExprKind::Member {
                base,
                is_arrow,
                field_name,
                record_id,
                field_idx,
                is_bitfield,
            } => {
                let is_ref_field = self.shared.is_ref_field(record_id, *field_idx);
                if *is_bitfield && is_ref_field {
                    return malformed(format!(
                        "reference member `{record_id}.{field_name}` marked as bit-field"
                    ));
                }
                let fty = if *is_bitfield {
                    match self.record_def(record_id)?.fields.get(*field_idx as usize) {
                        Some(f) if &f.name == field_name => f.ty.clone(),
                        _ => {
                            return malformed(format!(
                                "record `{record_id}` has no bit-field `{field_name}`"
                            ))
                        }
                    }
                } else {
                    self.record_field(record_id, *field_idx, field_name)?
                };
                let bp = if *is_arrow {
                    let pty = self.ty(&base.ty)?;
                    match pty.pointee() {
                        Some(Ty::Record(r)) if r == record_id => {}
                        _ => return malformed(format!("`->{field_name}` on {pty:?}")),
                    }
                    let pv = self.rvalue(base)?;
                    self.place_of_ptr(pv, &pty)?.0
                } else {
                    let (bp, bty) = self.place(base)?;
                    if bty != Ty::Record(record_id.clone()) {
                        return malformed(format!("`.{field_name}` on {bty:?}"));
                    }
                    bp
                };
                if *is_bitfield {
                    return self.field_place(bp, record_id, *field_idx);
                }
                let fp = bp.with(Proj::Field(record_id.clone(), *field_idx, fty.clone()));
                if is_ref_field {
                    match fty.pointee() {
                        Some(pointee) => Ok((fp.with(Proj::Deref), pointee.clone())),
                        None => malformed(format!(
                            "reference member `{record_id}.{field_name}` of type {fty:?}"
                        )),
                    }
                } else {
                    Ok((fp, fty))
                }
            }
            RawExprKind::GlobalRef { symbol } => {
                unsupported(format!("address of, or store to, global `{symbol}`"))
            }
            RawExprKind::CompoundLiteral { init, is_file_scope } if e.is_lvalue => {
                if *is_file_scope {
                    return unsupported("file-scope compound literal");
                }
                if self.cond_depth > 0 {
                    return unsupported("conditionally evaluated compound literal");
                }
                if self.in_cond {
                    return unsupported("compound literal in a condition");
                }
                let ty = self.ty(&e.ty)?;
                if self.ty_dtor(&ty)?.is_some() {
                    return unsupported("compound literal with a non-trivial destructor");
                }
                if e.is_const && raw_type_has_mutable(&e.ty, self.shared.mutable_records) {
                    return unsupported("const compound literal has a `mutable` subobject");
                }
                // C11 6.5.2.5p5: an unnamed object whose lifetime is the
                // enclosing block.
                let t = self.new_temp_with_const(ty.clone(), e.is_const);
                self.emit(Stmt::StorageLive(t));
                self.init_into(Place::local(t), &ty, init)?;
                self.register(t, None);
                Ok((Place::local(t), ty))
            }
            RawExprKind::Unsupported { desc } => unsupported(desc.clone()),
            _ => unsupported(format!("lvalue form {:?}", std::mem::discriminant(&e.kind))),
        }
    }

    // ----------------------------- rvalues -----------------------------

    fn rvalue(&mut self, e: &RawExpr) -> Result<Expr> {
        if let RawExprKind::Unsupported { desc } = &e.kind {
            return unsupported(desc.clone());
        }
        if e.is_lvalue {
            return malformed("lvalue used as a value without lvalue-to-rvalue conversion");
        }
        let ty = self.ty(&e.ty)?;
        match &e.kind {
            RawExprKind::IntLit { value } => match ty {
                Ty::Int(w, s, c) if int_fits(*value, w, s) => Ok(Expr::ConstInt(w, s, c, *value)),
                _ => malformed(format!("integer literal {value} does not fit {ty:?}")),
            },
            RawExprKind::BoolLit { value } => Ok(Expr::ConstBool(*value)),
            RawExprKind::SizeofOrAlignof { value_bytes } => match ty {
                Ty::Int(w, s, c) if int_fits(i128::from(*value_bytes), w, s) => {
                    Ok(Expr::ConstInt(w, s, c, i128::from(*value_bytes)))
                }
                _ => malformed("sizeof/alignof of non-integer type"),
            },
            RawExprKind::Paren { sub } => self.rvalue(sub),
            RawExprKind::Cast { kind, sub } => self.cast(e.is_const, &e.ty, *kind, sub, &ty),
            RawExprKind::Unary { op, sub } => match op {
                UnaryOp::Plus => {
                    let v = self.rvalue(sub)?;
                    expect_same("unary +", &self.ty(&sub.ty)?, &ty)?;
                    Ok(v)
                }
                UnaryOp::Minus | UnaryOp::BitNot => {
                    if ty.int_parts().is_none() {
                        return unsupported(format!("unary arithmetic on {ty:?}"));
                    }
                    let v = self.rvalue(sub)?;
                    expect_same("unary operator", &self.ty(&sub.ty)?, &ty)?;
                    let op = if *op == UnaryOp::Minus { UnOp::Neg } else { UnOp::BitNot };
                    Ok(Expr::Unary(op, ty, Box::new(v)))
                }
                UnaryOp::LogNot if ty == Ty::Bool => {
                    // C++: `!` yields `bool`.
                    let b = self.cond_bool(sub)?;
                    Ok(Expr::Unary(UnOp::LogNot, Ty::Bool, Box::new(b)))
                }
                UnaryOp::LogNot => {
                    let (w, s, _) = match ty.int_parts() {
                        Some(p) => p,
                        None => return malformed("`!` result is not an integer"),
                    };
                    let b = self.cond_bool(sub)?;
                    Ok(Expr::BoolToInt(
                        w,
                        s,
                        Box::new(Expr::Unary(UnOp::LogNot, Ty::Bool, Box::new(b))),
                    ))
                }
                UnaryOp::AddrOf => {
                    let (p, pty) = self.place(sub)?;
                    self.check_jni_addr_of(&p, &pty, false)?;
                    Ok(Expr::AddrOf(p, ty))
                }
                UnaryOp::Deref => malformed("dereference used as a prvalue"),
                UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
                    Ok(self.incdec(*op, sub, true)?.expect("value requested"))
                }
            },
            RawExprKind::Binary { op, lhs, rhs, compute_tys } => match op {
                BinaryOp::LogAnd | BinaryOp::LogOr => {
                    // C11 yields `int`; C++ yields `bool`.
                    let (one, zero) = match ty.int_parts() {
                        Some((w, s, c)) => (Expr::ConstInt(w, s, c, 1), Expr::ConstInt(w, s, c, 0)),
                        None if ty == Ty::Bool => (Expr::ConstBool(true), Expr::ConstBool(false)),
                        None => return malformed("`&&`/`||` result is not an integer"),
                    };
                    let t = self.new_temp(ty.clone());
                    let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                    self.lower_branch(e, tb, fb)?;
                    self.cur = tb;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), one));
                    self.terminate(Terminator::Goto(join))?;
                    self.cur = fb;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), zero));
                    self.terminate(Terminator::Goto(join))?;
                    self.cur = join;
                    Ok(Expr::ReadPlace(Place::local(t), ty))
                }
                BinaryOp::Comma => {
                    self.discard(lhs)?;
                    self.rvalue(rhs)
                }
                BinaryOp::Assign => Ok(self.assign(lhs, rhs, true)?.expect("value requested")),
                BinaryOp::CompoundAssign(a) => Ok(self
                    .compound_assign(*a, lhs, rhs, compute_tys.as_ref(), true)?
                    .expect("value requested")),
                _ => self.arith(*op, lhs, rhs, ty),
            },
            RawExprKind::Conditional { cond, then_expr, else_expr } => {
                if ty == Ty::Void {
                    return malformed("void conditional used as a value");
                }
                self.require_copyable_value(&ty)?;
                let t = self.new_temp(ty.clone());
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                let before = self.jni_prov.clone();
                let mut arm_states = Vec::with_capacity(2);
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.dead_cur = false;
                    self.jni_prov = before.clone();
                    self.cond_depth += 1;
                    let v = self.rvalue(arm)?;
                    self.cond_depth -= 1;
                    expect_same("conditional arm", &self.ty(&arm.ty)?, &ty)?;
                    self.record_jni_store(&Place::local(t), &ty, &v)?;
                    self.emit(Stmt::Assign(Place::local(t), ty.clone(), v));
                    self.terminate(Terminator::Goto(join))?;
                    arm_states.push(self.jni_prov.clone());
                }
                self.jni_prov = arm_states.remove(0);
                self.jni_prov.intersect_join(&arm_states[0]);
                self.cur = join;
                self.dead_cur = false;
                Ok(Expr::ReadPlace(Place::local(t), ty))
            }
            RawExprKind::Call { .. } => match self.call(e, true)? {
                Some(v) => Ok(v),
                None => malformed("void call used as a value"),
            },
            RawExprKind::InitList { .. } | RawExprKind::CompoundLiteral { .. }
                if self.shared.cxx && matches!(ty, Ty::Record(_)) =>
            {
                self.temp_value(e, &ty)
            }
            RawExprKind::InitList { .. } => unsupported("initializer list used as a value"),
            RawExprKind::CompoundLiteral { .. } => unsupported("compound literal used as a value"),
            RawExprKind::CxxThis => Ok(Expr::ReadPlace(Place::local(1), self.this_ty()?)),
            RawExprKind::NullptrLit => match &e.ty {
                RawType::NullPtrT => Ok(Expr::NullPtr(ty)),
                _ => malformed("`nullptr` literal whose type is not `std::nullptr_t`"),
            },
            RawExprKind::ImplicitValueInit => match &ty {
                Ty::Int(w, s, c) => Ok(Expr::ConstInt(*w, *s, *c, 0)),
                Ty::Bool => Ok(Expr::ConstBool(false)),
                Ty::Ptr(..) => Ok(Expr::NullPtr(ty.clone())),
                Ty::Record(_) => self.temp_value(e, &ty),
                other => unsupported(format!("value-initialization of {other:?}")),
            },
            RawExprKind::ExprWithCleanups { sub } => self.rvalue(sub),
            RawExprKind::BindTemporary { .. } | RawExprKind::Construct { .. } => {
                self.temp_value(e, &ty)
            }
            RawExprKind::BuiltinBitCast { sub, from_ty } => {
                let from = self.ty(from_ty)?;
                if self.shared.vtable_config.jni_provenance
                    && (self.ty_contains_jni_handle_or_raii(&from)
                        || self.ty_contains_jni_handle_or_raii(&ty))
                {
                    return unsupported(
                        "bit_cast involving JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                    );
                }
                let (p, pty) = self.place(sub)?;
                if self.shared.vtable_config.jni_provenance
                    && p.projs.is_empty()
                    && (self.jni_prov.may_out_void_locals.contains(&p.base)
                        || self.jni_prov.out_void_locals.contains_key(&p.base))
                {
                    return unsupported("bit_cast of JNI out-parameter void* is forbidden");
                }
                expect_same("bit_cast operand", &pty, &from)?;
                Ok(Expr::BitCast(from.clone(), ty, Box::new(Expr::ReadPlace(p, from))))
            }
            RawExprKind::MaterializeTemporary { .. } => {
                malformed("materialized temporary with prvalue category")
            }
            RawExprKind::StringLit { .. } => {
                unsupported("string literal outside an allowlisted host-call slot")
            }
            RawExprKind::VarRef { .. }
            | RawExprKind::GlobalRef { .. }
            | RawExprKind::ArraySubscript { .. }
            | RawExprKind::Member { .. } => malformed("lvalue node with prvalue category"),
            RawExprKind::Unsupported { .. } => unreachable!("handled above"),
        }
    }

    /// A relational or equality comparison as a `CppTy.bool`-valued
    /// expression (`Trusted.CppAst` comparisons always produce `bool`).
    fn compare(&mut self, bop: BinOp, lhs: &RawExpr, rhs: &RawExpr) -> Result<Expr> {
        let lt = self.ty(&lhs.ty)?;
        let rt = self.ty(&rhs.ty)?;
        let l = self.rvalue(lhs)?;
        let r = self.rvalue(rhs)?;
        match (&lt, &rt) {
            (Ty::Ptr(..), Ty::Ptr(..)) => {}
            (Ty::Int(..), Ty::Int(..)) => expect_same("comparison", &rt, &lt)?,
            _ => return unsupported(format!("comparison {bop:?} of {lt:?} and {rt:?}")),
        }
        Ok(Expr::Binary(bop, Ty::Bool, Box::new(l), Box::new(r)))
    }

    fn arith(&mut self, op: BinaryOp, lhs: &RawExpr, rhs: &RawExpr, ty: Ty) -> Result<Expr> {
        if let Some(bop) = comparison_op(op) {
            let c = self.compare(bop, lhs, rhs)?;
            // C11 6.5.8p6 / 6.5.9p3: the result has type `int` (0 or 1); in
            // C++ it is `bool`.
            return match ty {
                Ty::Bool => Ok(c),
                Ty::Int(w, s, _) => Ok(Expr::BoolToInt(w, s, Box::new(c))),
                _ => malformed("comparison result is neither an integer nor bool"),
            };
        }
        let lt = self.ty(&lhs.ty)?;
        let rt = self.ty(&rhs.ty)?;
        let l = self.rvalue(lhs)?;
        let r = self.rvalue(rhs)?;
        let bop = match op {
            BinaryOp::Add => BinOp::Add,
            BinaryOp::Sub => BinOp::Sub,
            BinaryOp::Mul => BinOp::Mul,
            BinaryOp::Div => BinOp::Div,
            BinaryOp::Rem => BinOp::Rem,
            BinaryOp::Shl => BinOp::Shl,
            BinaryOp::Shr => BinOp::Shr,
            BinaryOp::BitAnd => BinOp::BitAnd,
            BinaryOp::BitOr => BinOp::BitOr,
            BinaryOp::BitXor => BinOp::BitXor,
            _ => return malformed(format!("unexpected operator {op:?}")),
        };
        match (&lt, &rt) {
            (Ty::Ptr(..), Ty::Ptr(..)) => unsupported("pointer difference"),
            (Ty::Ptr(..), Ty::Int(..)) | (Ty::Int(..), Ty::Ptr(..)) => {
                let (p, pt, n, nt) =
                    if lt.pointee().is_some() { (l, &lt, r, &rt) } else { (r, &rt, l, &lt) };
                if self.shared.vtable_config.jni_provenance
                    && (pt.is_jni_env_ptr()
                        || pt.is_java_vm_ptr()
                        || self.ty_points_to_jni_handle_or_raii(pt))
                {
                    return unsupported(
                        "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                    );
                }
                let elem = match pt.pointee() {
                    Some(Ty::Void) | None => return unsupported("arithmetic on `void *`"),
                    Some(e) => e.clone(),
                };
                expect_same("pointer arithmetic", pt, &ty)?;
                match bop {
                    BinOp::Add => Ok(Expr::PtrAdd(elem, ty, Box::new(p), Box::new(n))),
                    BinOp::Sub if lt.pointee().is_some() => {
                        let neg = negated_offset(n, nt)?;
                        Ok(Expr::PtrAdd(elem, ty, Box::new(p), Box::new(neg)))
                    }
                    _ => unsupported(format!("pointer operator {bop:?}")),
                }
            }
            (Ty::Int(..), Ty::Int(..)) => {
                if matches!(bop, BinOp::Shl | BinOp::Shr) {
                    expect_same("shift", &lt, &ty)?;
                } else {
                    expect_same("arithmetic lhs", &lt, &ty)?;
                    expect_same("arithmetic rhs", &rt, &ty)?;
                }
                Ok(Expr::Binary(bop, ty, Box::new(l), Box::new(r)))
            }
            _ => unsupported(format!("operator {bop:?} on {lt:?} and {rt:?}")),
        }
    }

    fn cast(
        &mut self,
        outer_is_const: bool,
        outer_raw_ty: &RawType,
        kind: CastKind,
        sub: &RawExpr,
        ty: &Ty,
    ) -> Result<Expr> {
        match kind {
            CastKind::LvalueToRvalue => {
                // Unwrap any qualification-only no-op lvalue casts so reading
                // a pointer value does not need to take the place's address
                // (preserving reads of members inside padded structs), while
                // validating every intermediate type against unsupported
                // qualifiers (such as `volatile`/`restrict`) and mismatches.
                let mut inner = strip_parens(sub);
                let mut unwrapped_noop = false;
                let mut prev_ty = ty.clone();
                let mut all_nullptr_t = *outer_raw_ty == RawType::NullPtrT;
                while let RawExprKind::Cast { kind: CastKind::Noop, sub: s } = &inner.kind {
                    if !inner.is_lvalue {
                        break;
                    }
                    let mid_ty = self.ty(&inner.ty)?;
                    if mid_ty != prev_ty && !same_type_modulo_ptr_quals(&mid_ty, &prev_ty) {
                        return malformed(format!(
                            "no-op lvalue cast from {mid_ty:?} to {prev_ty:?}"
                        ));
                    }
                    all_nullptr_t &= inner.ty == RawType::NullPtrT;
                    prev_ty = mid_ty;
                    inner = strip_parens(s);
                    unwrapped_noop = true;
                }
                if let RawExprKind::GlobalRef { symbol } = &inner.kind {
                    let gty = self.ty(&inner.ty)?;
                    if unwrapped_noop && gty != *ty && same_type_modulo_ptr_quals(&gty, ty) {
                        let v = self.global_load(symbol, &gty)?;
                        return Ok(Expr::PtrCast(ty.clone(), Box::new(v)));
                    }
                    expect_same("global load", &gty, ty)?;
                    return self.global_load(symbol, ty);
                }
                if inner.ty == RawType::NullPtrT {
                    // C++ [conv.lval]p3.1: converting a `std::nullptr_t`
                    // glvalue yields a null pointer constant without
                    // accessing the object.
                    if !all_nullptr_t {
                        return malformed(format!(
                            "lvalue-to-rvalue of `std::nullptr_t` at incompatible type {ty:?}"
                        ));
                    }
                    if !matches!(inner.kind, RawExprKind::VarRef { is_ref_binding: false, .. }) {
                        return unsupported("read of a `std::nullptr_t` that is not a variable");
                    }
                    self.place(inner)?;
                    return Ok(Expr::NullPtr(ty.clone()));
                }
                let (p, pty) = self.place(inner)?;
                if matches!(pty, Ty::Array(..) | Ty::Void) {
                    return malformed(format!("lvalue-to-rvalue of {pty:?}"));
                }
                self.require_copyable_value(&pty)?;
                if unwrapped_noop && pty != *ty && same_type_modulo_ptr_quals(&pty, ty) {
                    return Ok(Expr::PtrCast(ty.clone(), Box::new(Expr::ReadPlace(p, pty))));
                }
                expect_same("lvalue-to-rvalue", &pty, ty)?;
                Ok(Expr::ReadPlace(p, pty))
            }
            CastKind::IntegralCast | CastKind::IntToBool | CastKind::BoolToInt => {
                let st = self.ty(&sub.ty)?;
                let v = self.rvalue(sub)?;
                match (&st, ty) {
                    (Ty::Int(..) | Ty::Bool, Ty::Int(..) | Ty::Bool) => convert(v, &st, ty),
                    _ => unsupported(format!("integral cast from {st:?} to {ty:?}")),
                }
            }
            CastKind::PointerCast | CastKind::BitCast | CastKind::Noop => {
                let st = self.ty(&sub.ty)?;
                if kind == CastKind::Noop
                    && outer_is_const
                    && !sub.is_lvalue
                    && matches!(ty, Ty::Record(_))
                {
                    expect_same("noop cast", &st, ty)?;
                    return self.temp_value_with_const(sub, ty, true);
                }
                if self.shared.vtable_config.jni_provenance {
                    if ty.is_jni_env_ptr()
                        && !st.is_jni_env_ptr()
                        && st.pointee() == Some(&Ty::Void)
                    {
                        if let Some(origin) = self.expr_jni_out_void_origin(sub) {
                            let v = self.rvalue(sub)?;
                            let cast_expr = Expr::PtrCast(ty.clone(), Box::new(v));
                            let tmp = self.materialize(ty.clone(), cast_expr);
                            self.jni_prov.env_locals.insert(tmp, origin);
                            return Ok(Expr::ReadPlace(Place::local(tmp), ty.clone()));
                        }
                    }
                    self.check_jni_ptr_cast(&st, ty)?;
                }
                let v = self.rvalue(sub)?;
                if self.shared.vtable_config.jni_provenance
                    && !same_type_modulo_ptr_quals(&st, ty)
                    && self.ir_expr_reads_out_void(&v)
                {
                    return unsupported(
                        "casting JNI out-parameter void* to a non-JNIEnv* pointer type is forbidden",
                    );
                }
                if &st == ty {
                    Ok(v)
                } else if st.pointee().is_some() && ty.pointee().is_some() {
                    Ok(Expr::PtrCast(ty.clone(), Box::new(v)))
                } else {
                    unsupported(format!("{kind:?} cast from {st:?} to {ty:?}"))
                }
            }
            CastKind::PointerToInt => {
                unsupported("pointer-to-integer cast is not supported in CppAst lowering")
            }
            CastKind::IntToPointer => {
                unsupported("integer-to-pointer cast is not supported in CppAst lowering")
            }
            CastKind::NullToPointer => {
                let s = strip_parens(sub);
                if s.ty == RawType::NullPtrT
                    && matches!(s.kind, RawExprKind::VarRef { is_ref_binding: false, .. })
                {
                    // Converting a `std::nullptr_t` variable reads nothing
                    // (C++ [conv.ptr]p1, [conv.lval]p3.1).
                    self.place(sub)?;
                } else if !is_null_pointer_constant(sub) {
                    return unsupported("null pointer constant with side effects");
                }
                if ty.pointee().is_none() {
                    return malformed("null-to-pointer cast to non-pointer type");
                }
                Ok(Expr::NullPtr(ty.clone()))
            }
            CastKind::ArrayToPointerDecay => {
                let (p, aty) = self.place(sub)?;
                self.check_jni_addr_of(&p, &aty, false)?;
                let is_const = matches!(ty, Ty::Ptr(_, true, ..));
                match &aty {
                    Ty::Array(elem, _) if ty.pointee() == Some(&**elem) => {}
                    _ => return malformed(format!("array decay of {aty:?} to {ty:?}")),
                }
                let arr_ptr = Ty::Ptr(Box::new(aty), is_const, false, false);
                Ok(Expr::PtrCast(ty.clone(), Box::new(Expr::AddrOf(p, arr_ptr))))
            }
            CastKind::PtrToBool => {
                let st = self.ty(&sub.ty)?;
                let v = self.rvalue(sub)?;
                if st.pointee().is_none() || ty != &Ty::Bool {
                    return malformed("pointer-to-bool cast on non-pointer");
                }
                Ok(Expr::Binary(BinOp::Ne, Ty::Bool, Box::new(v), Box::new(Expr::NullPtr(st))))
            }
            CastKind::ToVoid => malformed("cast to void used as a value"),
            CastKind::DerivedToBase { offset_bytes } => {
                if offset_bytes != 0 {
                    return unsupported("base subobject at a non-zero offset");
                }
                let st = self.ty(&sub.ty)?;
                if self.shared.vtable_config.jni_provenance {
                    self.check_jni_ptr_cast(&st, ty)?;
                }
                let v = self.rvalue(sub)?;
                if ty.pointee().is_none() {
                    return malformed("derived-to-base prvalue cast of a non-pointer");
                }
                Ok(Expr::PtrCast(ty.clone(), Box::new(v)))
            }
            CastKind::ConstructorConversion | CastKind::UserDefinedConversion => {
                let st = self.ty(&sub.ty)?;
                expect_same("conversion", &st, ty)?;
                if outer_is_const && !sub.is_lvalue && matches!(ty, Ty::Record(_)) {
                    return self.temp_value_with_const(sub, ty, true);
                }
                self.rvalue(sub)
            }
        }
    }

    /// Converts a scalar expression to a `CppTy.bool`-valued branch condition
    /// (C11 6.8.4.1p2: compares unequal to 0).
    fn cond_bool(&mut self, e: &RawExpr) -> Result<Expr> {
        // A comparison already is a truth value; skip the C `int` round trip.
        if let RawExprKind::Binary { op, lhs, rhs, .. } = &strip_parens(e).kind {
            if let Some(bop) = comparison_op(*op) {
                return self.compare(bop, lhs, rhs);
            }
        }
        let t = self.ty(&e.ty)?;
        let v = self.rvalue(e)?;
        match &t {
            Ty::Bool => Ok(v),
            Ty::Int(..) => Ok(Expr::IntToBool(Box::new(v))),
            Ty::Ptr(..) => Ok(Expr::Binary(
                BinOp::Ne,
                Ty::Bool,
                Box::new(v),
                Box::new(Expr::NullPtr(t.clone())),
            )),
            other => unsupported(format!("condition of type {other:?}")),
        }
    }

    /// Lowers `e` as a branch condition, terminating the current block with
    /// edges to `t` (nonzero) and `f` (zero); short-circuits `&&`, `||`, `!`.
    fn lower_branch(&mut self, e: &RawExpr, t: usize, f: usize) -> Result<()> {
        match &e.kind {
            RawExprKind::Paren { sub } => self.lower_branch(sub, t, f),
            RawExprKind::Binary { op: BinaryOp::LogAnd, lhs, rhs, .. } => {
                let mid = self.new_block();
                self.lower_branch(lhs, mid, f)?;
                let before = self.jni_prov.clone();
                self.cur = mid;
                self.dead_cur = false;
                self.cond_depth += 1;
                self.lower_branch(rhs, t, f)?;
                self.cond_depth -= 1;
                self.jni_prov.intersect_join(&before);
                Ok(())
            }
            RawExprKind::Binary { op: BinaryOp::LogOr, lhs, rhs, .. } => {
                let mid = self.new_block();
                self.lower_branch(lhs, t, mid)?;
                let before = self.jni_prov.clone();
                self.cur = mid;
                self.dead_cur = false;
                self.cond_depth += 1;
                self.lower_branch(rhs, t, f)?;
                self.cond_depth -= 1;
                self.jni_prov.intersect_join(&before);
                Ok(())
            }
            RawExprKind::Unary { op: UnaryOp::LogNot, sub } => self.lower_branch(sub, f, t),
            _ => {
                let c = self.cond_bool(e)?;
                self.terminate(Terminator::Branch(c, t, f))
            }
        }
    }

    fn store(&mut self, p: Place, ty: Ty, v: Expr, want_value: bool) -> Option<Expr> {
        if want_value {
            if matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
                self.emit(Stmt::Assign(p.clone(), ty.clone(), v));
                let t = self.materialize(ty.clone(), Expr::ReadPlace(p, ty.clone()));
                Some(Expr::ReadPlace(Place::local(t), ty))
            } else {
                let t = self.materialize(ty.clone(), v);
                self.emit(Stmt::Assign(
                    p,
                    ty.clone(),
                    Expr::ReadPlace(Place::local(t), ty.clone()),
                ));
                Some(Expr::ReadPlace(Place::local(t), ty))
            }
        } else {
            self.emit(Stmt::Assign(p, ty, v));
            None
        }
    }

    fn assign(&mut self, lhs: &RawExpr, rhs: &RawExpr, want_value: bool) -> Result<Option<Expr>> {
        let (p, pty) = self.place(lhs)?;
        if matches!(pty, Ty::Array(..) | Ty::Void) {
            return unsupported(format!("assignment to {pty:?}"));
        }
        self.require_copyable_value(&pty)?;
        let p = if want_value && matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
            self.pin_place(p)?
        } else {
            p
        };
        let v = self.rvalue(rhs)?;
        expect_same("assignment", &self.ty(&rhs.ty)?, &pty)?;
        self.record_jni_store(&p, &pty, &v)?;
        Ok(self.store(p, pty, v, want_value))
    }

    fn compound_assign_step(
        &mut self,
        a: ArithOp,
        lhs: &RawExpr,
        rhs: &RawExpr,
        compute: Option<&(RawType, RawType)>,
    ) -> Result<(Place, Ty, Expr)> {
        let (p, pty) = self.place(lhs)?;
        let p = self.pin_place(p)?;
        let rty = self.ty(&rhs.ty)?;
        let r = self.rvalue(rhs)?;
        let old = Expr::ReadPlace(p.clone(), pty.clone());
        let new = match &pty {
            Ty::Ptr(elem, ..) => {
                if self.shared.vtable_config.jni_provenance
                    && (pty.is_jni_env_ptr()
                        || pty.is_java_vm_ptr()
                        || self.ty_points_to_jni_handle_or_raii(&pty))
                {
                    return unsupported(
                        "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                    );
                }
                if matches!(**elem, Ty::Void) || rty.int_parts().is_none() {
                    return unsupported(
                        "compound assignment on `void *` or with non-integer offset",
                    );
                }
                let off = match a {
                    ArithOp::Add => r,
                    ArithOp::Sub => negated_offset(r, &rty)?,
                    _ => return unsupported(format!("pointer compound assignment {a:?}")),
                };
                Expr::PtrAdd((**elem).clone(), pty.clone(), Box::new(old), Box::new(off))
            }
            Ty::Int(..) => {
                let (cl, cr) = match compute {
                    Some((cl, cr)) => (self.ty(cl)?, self.ty(cr)?),
                    None => return malformed("compound assignment without computation types"),
                };
                if cl != cr {
                    return unsupported(format!("compound assignment computing {cl:?} in {cr:?}"));
                }
                let lv = convert(old, &pty, &cl)?;
                let rv = if matches!(a, ArithOp::Shl | ArithOp::Shr) {
                    if rty.int_parts().is_none() {
                        return malformed("shift count is not an integer");
                    }
                    r
                } else {
                    expect_same("compound assignment rhs", &rty, &cr)?;
                    r
                };
                let res = Expr::Binary(arith_binop(a), cr.clone(), Box::new(lv), Box::new(rv));
                convert(res, &cr, &pty)?
            }
            other => return unsupported(format!("compound assignment to {other:?}")),
        };
        Ok((p, pty, new))
    }

    fn compound_assign(
        &mut self,
        a: ArithOp,
        lhs: &RawExpr,
        rhs: &RawExpr,
        compute: Option<&(RawType, RawType)>,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        let (p, pty, new) = self.compound_assign_step(a, lhs, rhs, compute)?;
        self.record_jni_store(&p, &pty, &new)?;
        Ok(self.store(p, pty, new, want_value))
    }

    /// Compound assignment used as a C++ lvalue: performs the store and
    /// designates the assigned object.
    fn compound_assign_place(
        &mut self,
        a: ArithOp,
        lhs: &RawExpr,
        rhs: &RawExpr,
        compute: Option<&(RawType, RawType)>,
    ) -> Result<(Place, Ty)> {
        let (p, pty, new) = self.compound_assign_step(a, lhs, rhs, compute)?;
        self.record_jni_store(&p, &pty, &new)?;
        self.emit(Stmt::Assign(p.clone(), pty.clone(), new));
        Ok((p, pty))
    }

    fn incdec_step(
        cxx: bool,
        is_inc: bool,
        pty: &Ty,
        bf_proj: Option<(u64, bool)>,
        old: Expr,
    ) -> Result<Expr> {
        match pty {
            Ty::Int(w, s, c) => {
                let bop = if is_inc { BinOp::Add } else { BinOp::Sub };
                let prom_ty = match bf_proj {
                    // C11 6.7.2.1p5 leaves bit-field types wider than `int`
                    // implementation-defined, and GCC (`-std=c11`) and Clang
                    // CodeGen disagree on whether `++`/`--` on a >32-bit
                    // declared bit-field of width <= 32 promotes to
                    // `int`/`unsigned int` (causing signed-overflow UB at
                    // `INT32_MAX` under GCC) or computes in the declared
                    // width. Fail closed rather than under-approximating GCC
                    // UB or contradicting `+= 1`.
                    Some((bf_w, _)) if !cxx && w.bits() > 32 && bf_w <= 32 => {
                        return unsupported(format!(
                            "C11 increment/decrement of {bf_w}-bit bit-field \
                             with {}-bit declared type",
                            w.bits()
                        ));
                    }
                    Some((bf_w, bf_signed)) => {
                        if bf_w < 32 || (bf_w == 32 && bf_signed) {
                            Some(Ty::I32)
                        } else if bf_w == 32 && !bf_signed {
                            Some(Ty::U32)
                        } else {
                            None
                        }
                    }
                    None if w.bits() < 32 => Some(Ty::I32),
                    None => None,
                };
                if let Some(prom) = prom_ty {
                    // C11 6.3.1.1p2, 6.5.2.4p2 / 6.5.3.1p2, C++20
                    // [conv.prom]p5: `E++` is `E += 1`, computed after integer
                    // promotion (using the bit-field width when applicable).
                    let (pw, ps, pc) = prom.int_parts().expect("integer promotion type");
                    let sum = Expr::Binary(
                        bop,
                        prom.clone(),
                        Box::new(convert(old, pty, &prom)?),
                        Box::new(Expr::ConstInt(pw, ps, pc, 1)),
                    );
                    convert(sum, &prom, pty)
                } else {
                    Ok(Expr::Binary(
                        bop,
                        pty.clone(),
                        Box::new(old),
                        Box::new(Expr::ConstInt(*w, *s, *c, 1)),
                    ))
                }
            }
            Ty::Ptr(elem, ..) if !matches!(**elem, Ty::Void) => Ok(Expr::PtrAdd(
                (**elem).clone(),
                pty.clone(),
                Box::new(old),
                Box::new(Expr::ConstInt(
                    Width::W64,
                    Sign::Signed,
                    false,
                    if is_inc { 1 } else { -1 },
                )),
            )),
            other => unsupported(format!("increment/decrement of {other:?}")),
        }
    }

    fn incdec(&mut self, op: UnaryOp, sub: &RawExpr, want_value: bool) -> Result<Option<Expr>> {
        let (p, pty) = self.place(sub)?;
        if self.shared.vtable_config.jni_provenance
            && (pty.is_jni_env_ptr()
                || pty.is_java_vm_ptr()
                || self.ty_points_to_jni_handle_or_raii(&pty))
        {
            return unsupported(
                "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
            );
        }
        if self.shared.vtable_config.jni_provenance && p.projs.is_empty() {
            self.jni_prov.out_void_locals.remove(&p.base);
        }
        let is_inc = matches!(op, UnaryOp::PreInc | UnaryOp::PostInc);
        let is_post = matches!(op, UnaryOp::PostInc | UnaryOp::PostDec);
        let bf_proj = match p.projs.last() {
            Some(&Proj::Bitfield(_, _, _, bf_w, bf_signed)) => Some((bf_w, bf_signed)),
            _ => None,
        };
        if !want_value {
            let new = Self::incdec_step(
                self.shared.cxx,
                is_inc,
                &pty,
                bf_proj,
                Expr::ReadPlace(p.clone(), pty.clone()),
            )?;
            self.record_jni_store(&p, &pty, &new)?;
            self.emit(Stmt::Assign(p, pty, new));
            return Ok(None);
        }
        if is_post {
            let p = self.pin_place(p)?;
            let t = self.materialize(pty.clone(), Expr::ReadPlace(p.clone(), pty.clone()));
            let new = Self::incdec_step(
                self.shared.cxx,
                is_inc,
                &pty,
                bf_proj,
                Expr::ReadPlace(Place::local(t), pty.clone()),
            )?;
            self.record_jni_store(&p, &pty, &new)?;
            self.emit(Stmt::Assign(p, pty.clone(), new));
            Ok(Some(Expr::ReadPlace(Place::local(t), pty)))
        } else {
            let p = if bf_proj.is_some() { self.pin_place(p)? } else { p };
            let new = Self::incdec_step(
                self.shared.cxx,
                is_inc,
                &pty,
                bf_proj,
                Expr::ReadPlace(p.clone(), pty.clone()),
            )?;
            self.record_jni_store(&p, &pty, &new)?;
            Ok(self.store(p, pty, new, true))
        }
    }

    /// Prefix `++`/`--` used as a C++ lvalue: performs the update and
    /// designates the updated object.
    fn incdec_place(&mut self, op: UnaryOp, sub: &RawExpr) -> Result<(Place, Ty)> {
        let (p, pty) = self.place(sub)?;
        if self.shared.vtable_config.jni_provenance
            && (pty.is_jni_env_ptr()
                || pty.is_java_vm_ptr()
                || self.ty_points_to_jni_handle_or_raii(&pty))
        {
            return unsupported(
                "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
            );
        }
        if self.shared.vtable_config.jni_provenance && p.projs.is_empty() {
            self.jni_prov.out_void_locals.remove(&p.base);
        }
        let p = self.pin_place(p)?;
        let is_inc = matches!(op, UnaryOp::PreInc);
        let bf_proj = match p.projs.last() {
            Some(&Proj::Bitfield(_, _, _, bf_w, bf_signed)) => Some((bf_w, bf_signed)),
            _ => None,
        };
        let new = Self::incdec_step(
            self.shared.cxx,
            is_inc,
            &pty,
            bf_proj,
            Expr::ReadPlace(p.clone(), pty.clone()),
        )?;
        self.record_jni_store(&p, &pty, &new)?;
        self.emit(Stmt::Assign(p.clone(), pty.clone(), new));
        Ok((p, pty))
    }

    /// `Trusted.CppAst` has no global objects, so a read of a scalar global
    /// is lowered to a call of a synthesized, bodiless external callee
    /// `anneal.global_load.<symbol>` returning the global's type. This is a
    /// disclosed over-approximation: the program becomes `isPartial`, the
    /// semantics cannot execute the stub until a contract (any value of the
    /// type, no memory effects) is linked, and two reads are not assumed
    /// equal. Writes to, and addresses of, globals remain unsupported.
    fn global_load(&mut self, symbol: &str, ty: &Ty) -> Result<Expr> {
        if self.shared.vtable_config.jni_provenance && (ty.is_jni_env_ptr() || ty.is_java_vm_ptr())
        {
            return unsupported(format!(
                "loading thread-confined JNIEnv*/JavaVM* from global `{symbol}` is forbidden"
            ));
        }
        if !matches!(ty, Ty::Int(..) | Ty::Bool | Ty::Ptr(..)) {
            return unsupported(format!("read of non-scalar global `{symbol}`"));
        }
        let stub = format!("{GLOBAL_LOAD_STUB_PREFIX}{symbol}");
        match self.shared.global_stubs.get(&stub) {
            Some(prev) if prev != ty => {
                return malformed(format!("global `{symbol}` read at two types"))
            }
            Some(_) => {}
            None => {
                self.shared.global_stubs.insert(stub.clone(), ty.clone());
            }
        }
        let t = self.new_temp(ty.clone());
        let next = self.new_block();
        self.terminate(Terminator::Call(stub, vec![], Some((Place::local(t), ty.clone())), next))?;
        self.cur = next;
        Ok(Expr::ReadPlace(Place::local(t), ty.clone()))
    }

    // ---------- fixed-vtable lifting, variadics & JNI provenance ----------

    fn register_lifted_stub(&mut self, sym: String, sig: Signature) -> Result<()> {
        match self.shared.lifted_stubs.get(&sym) {
            Some(prev) if prev != &sig => {
                malformed(format!("lifted stub `{sym}` used with two incompatible signatures"))
            }
            Some(_) => Ok(()),
            None => {
                self.shared.lifted_stubs.insert(sym, sig);
                Ok(())
            }
        }
    }

    fn resolve_existing_local(
        &self,
        var_id: u32,
        is_param: bool,
        param_idx: Option<u32>,
    ) -> Option<usize> {
        if is_param {
            let idx = param_idx? as usize;
            (idx < self.num_params).then_some(idx + 1)
        } else {
            self.var_map.get(&var_id).copied()
        }
    }

    fn ir_expr_jni_env_origin(&self, e: &Expr) -> Option<JniEnvOrigin> {
        match e {
            Expr::ReadPlace(Place { base, projs }, _) => match projs.as_slice() {
                [] => self.jni_prov.env_locals.get(base).copied(),
                [Proj::Field(_, fidx, _)] if !self.jni_prov.raii_escaped.contains(base) => {
                    self.jni_prov.raii_fields.get(&(*base, *fidx)).copied()
                }
                [Proj::Deref, Proj::Field(_, fidx, _)]
                    if *base == 1 && self.has_this && !self.jni_prov.raii_escaped.contains(&1) =>
                {
                    self.jni_prov.raii_fields.get(&(1, *fidx)).copied()
                }
                _ => None,
            },
            Expr::PtrCast(_, sub) => self.ir_expr_jni_env_origin(sub),
            _ => None,
        }
    }

    fn ir_expr_is_java_vm(&self, e: &Expr) -> bool {
        match e {
            Expr::ReadPlace(Place { base, projs }, _) if projs.is_empty() => {
                self.jni_prov.vm_locals.contains(base)
            }
            Expr::PtrCast(_, sub) => self.ir_expr_is_java_vm(sub),
            _ => false,
        }
    }

    fn expr_jni_out_void_origin(&self, mut sub: &RawExpr) -> Option<JniEnvOrigin> {
        loop {
            sub = strip_parens(sub);
            match &sub.kind {
                RawExprKind::Cast {
                    kind: CastKind::LvalueToRvalue | CastKind::Noop,
                    sub: inner,
                } => sub = inner,
                RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: false } => {
                    let l = self.resolve_existing_local(*var_id, *is_param, *param_idx)?;
                    return self.jni_prov.out_void_locals.get(&l).copied();
                }
                _ => return None,
            }
        }
    }

    fn is_jni_vtable_or_wrapper_record(rec: &str) -> bool {
        matches!(
            rec,
            "struct._JNIEnv"
                | "struct.JNIEnv_"
                | "struct._JavaVM"
                | "struct.JavaVM_"
                | "struct.JNINativeInterface_"
                | "struct.JNINativeInterface"
                | "struct.JNIInvokeInterface_"
                | "struct.JNIInvokeInterface"
        )
    }

    fn ty_contains_jni_handle_or_raii(&self, t: &Ty) -> bool {
        if t.is_jni_env_ptr() || t.is_java_vm_ptr() {
            return true;
        }
        match t {
            Ty::Record(rid) => {
                Self::is_jni_vtable_or_wrapper_record(rid)
                    || self.shared.record_contains_jni_surface(rid)
            }
            Ty::Ptr(ptee, ..) => self.ty_contains_jni_handle_or_raii(ptee),
            Ty::Array(elem, _) => self.ty_contains_jni_handle_or_raii(elem),
            _ => false,
        }
    }

    fn ty_points_to_jni_handle_or_raii(&self, t: &Ty) -> bool {
        match t.pointee() {
            Some(p) => self.ty_contains_jni_handle_or_raii(p),
            None => false,
        }
    }

    fn this_is_jni_raii(&self) -> bool {
        self.shared.vtable_config.jni_provenance
            && self.has_this
            && matches!(
                self.locals[1].ty.pointee(),
                Some(Ty::Record(rid)) if self.shared.record_contains_jni_env(rid)
            )
    }

    fn ir_expr_out_void_origin(&self, e: &Expr) -> Option<JniEnvOrigin> {
        match e {
            Expr::ReadPlace(Place { base, projs }, _) if projs.is_empty() => {
                self.jni_prov.out_void_locals.get(base).copied()
            }
            Expr::PtrCast(_, sub) => self.ir_expr_out_void_origin(sub),
            _ => None,
        }
    }

    fn ir_expr_reads_out_void(&self, e: &Expr) -> bool {
        match e {
            Expr::ReadPlace(Place { base, projs }, _) => {
                projs.is_empty()
                    && (self.jni_prov.may_out_void_locals.contains(base)
                        || self.jni_prov.out_void_locals.contains_key(base))
            }
            Expr::AddrOf(Place { base, .. }, _) => {
                self.jni_prov.may_out_void_locals.contains(base)
                    || self.jni_prov.out_void_locals.contains_key(base)
            }
            Expr::PtrCast(_, sub)
            | Expr::BitCast(_, _, sub)
            | Expr::Unary(_, _, sub)
            | Expr::IntCast(_, _, _, _, _, sub)
            | Expr::IntToBool(.., sub)
            | Expr::BoolToInt(.., sub) => self.ir_expr_reads_out_void(sub),
            Expr::Binary(_, _, l, r) | Expr::PtrAdd(_, _, l, r) => {
                self.ir_expr_reads_out_void(l) || self.ir_expr_reads_out_void(r)
            }
            _ => false,
        }
    }

    fn expr_reads_local_this(&self, e: &Expr) -> bool {
        if !self.has_this {
            return false;
        }
        match e {
            Expr::ReadPlace(Place { base: 1, projs }, _) => projs.is_empty(),
            Expr::PtrCast(_, sub) | Expr::BitCast(_, _, sub) => self.expr_reads_local_this(sub),
            Expr::PtrAdd(_, _, ptr, _) => self.expr_reads_local_this(ptr),
            _ => false,
        }
    }

    fn check_jni_ptr_cast(&self, st: &Ty, ty: &Ty) -> Result<()> {
        if ty.is_jni_env_ptr() && !st.is_jni_env_ptr() {
            return unsupported(
                "unverified pointer cast to JNIEnv* (only fused GetEnv/AttachCurrentThread out-parameter casts are admitted)",
            );
        }
        if ty.is_java_vm_ptr() && !st.is_java_vm_ptr() {
            return unsupported("unverified pointer cast to JavaVM*");
        }
        if st.is_jni_env_ptr() && !ty.is_jni_env_ptr() {
            return unsupported("casting away from JNIEnv* is forbidden");
        }
        if st.is_java_vm_ptr() && !ty.is_java_vm_ptr() {
            return unsupported("casting away from JavaVM* is forbidden");
        }
        if !self.allow_jni_out_param_addr
            && !same_type_modulo_ptr_quals(st, ty)
            && (self.ty_points_to_jni_handle_or_raii(st)
                || self.ty_points_to_jni_handle_or_raii(ty))
        {
            return unsupported(
                "pointer cast aliasing JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
            );
        }
        Ok(())
    }

    fn check_jni_addr_of(&mut self, p: &Place, pty: &Ty, allow_raii_this: bool) -> Result<()> {
        if !self.shared.vtable_config.jni_provenance {
            return Ok(());
        }
        if self.allow_jni_out_param_addr {
            return Ok(());
        }
        if pty.is_jni_env_ptr()
            || pty.is_java_vm_ptr()
            || self.locals[p.base].ty.is_jni_env_ptr()
            || self.locals[p.base].ty.is_java_vm_ptr()
        {
            return unsupported("taking address of JNIEnv*/JavaVM* is forbidden");
        }
        if !allow_raii_this {
            if self.jni_prov.may_out_void_locals.contains(&p.base)
                || self.jni_prov.out_void_locals.contains_key(&p.base)
            {
                return unsupported("taking address of JNI out-parameter void* is forbidden");
            }
            self.jni_prov.aliased_locals.insert(p.base);
            self.jni_prov.out_void_locals.remove(&p.base);
            let is_raii_local = self.jni_prov.raii_fields.keys().any(|(l, _)| *l == p.base)
                || self.ty_contains_jni_handle_or_raii(&self.locals[p.base].ty)
                || self.ty_contains_jni_handle_or_raii(pty);
            if is_raii_local {
                self.jni_prov.mark_escaped(p.base);
                return unsupported(
                    "taking address of JNIEnv*/JavaVM*-holding RAII wrapper or subobject is forbidden",
                );
            }
        }
        Ok(())
    }

    fn verify_raii_local_receiver(&self, local: usize, rid: &str, callee: &str) -> Result<()> {
        if !self.shared.is_definition_map.get(callee).copied().unwrap_or(false) {
            return unsupported(format!(
                "calling external method/destructor `{callee}` on JNI RAII wrapper `{rid}` is forbidden"
            ));
        }
        if self.shared.raii_this_escaping_fns.contains(callee) {
            return unsupported(format!(
                "calling `this`-escaping method/destructor `{callee}` on JNI RAII wrapper `{rid}` is forbidden"
            ));
        }
        if self.jni_prov.raii_escaped.contains(&local) {
            return unsupported(format!(
                "calling `{callee}` on escaped JNI RAII wrapper `{rid}` is forbidden"
            ));
        }
        let Some(fields) = self.shared.record_jni_env_fields.get(rid) else {
            return Ok(());
        };
        if !fields.iter().all(|&fidx| self.jni_prov.raii_fields.contains_key(&(local, fidx))) {
            return unsupported(format!(
                "calling `{callee}` on JNI RAII wrapper `{rid}` without verified JNIEnv* fields is forbidden"
            ));
        }
        Ok(())
    }

    fn check_jni_call_arg(&mut self, sym: &str, pt: &Ty, arg: &Expr) -> Result<()> {
        if !self.shared.vtable_config.jni_provenance {
            return Ok(());
        }
        if pt.is_jni_env_ptr() && self.ir_expr_jni_env_origin(arg).is_none() {
            return unsupported(format!(
                "passing untracked JNIEnv* to callee `{sym}` is forbidden"
            ));
        }
        if pt.is_java_vm_ptr() && !self.ir_expr_is_java_vm(arg) {
            return unsupported(format!(
                "passing untracked JavaVM* to callee `{sym}` is forbidden"
            ));
        }
        if let Ty::Record(rid) = pt {
            if self.shared.record_contains_jni_surface(rid)
                || Self::is_jni_vtable_or_wrapper_record(rid)
            {
                return unsupported(format!(
                    "passing JNI handle/wrapper `{rid}` by value to `{sym}` is forbidden"
                ));
            }
        }
        if matches!(pt, Ty::Array(..)) && self.ty_contains_jni_handle_or_raii(pt) {
            return unsupported(format!(
                "passing array containing JNI handles/wrappers to `{sym}` is forbidden"
            ));
        }
        if self.this_is_jni_raii() && self.expr_reads_local_this(arg) {
            return unsupported(format!(
                "escaping JNI RAII wrapper `this` to callee `{sym}` is forbidden"
            ));
        }
        if self.ir_expr_reads_out_void(arg) {
            return unsupported(format!(
                "escaping JNI out-parameter void* to callee `{sym}` is forbidden"
            ));
        }
        if !pt.is_jni_env_ptr() && !pt.is_java_vm_ptr() && self.ty_points_to_jni_handle_or_raii(pt)
        {
            return unsupported(format!(
                "passing pointer to JNIEnv*/JavaVM* or JNI RAII wrapper to callee `{sym}` is forbidden"
            ));
        }
        self.check_jni_arg_escape(sym, arg)
    }

    fn propagate_raii_copy(&mut self, dst: &Place, src: &Place) {
        if !self.shared.vtable_config.jni_provenance || !dst.projs.is_empty() {
            return;
        }
        self.jni_prov.raii_fields.retain(|(l, _), _| *l != dst.base);
        if !src.projs.is_empty()
            || self.jni_prov.raii_escaped.contains(&src.base)
            || self.jni_prov.raii_escaped.contains(&dst.base)
        {
            return;
        }
        let copied: Vec<(u32, JniEnvOrigin)> = self
            .jni_prov
            .raii_fields
            .iter()
            .filter_map(|(&(l, fidx), &origin)| (l == src.base).then_some((fidx, origin)))
            .collect();
        for (fidx, origin) in copied {
            self.jni_prov.raii_fields.insert((dst.base, fidx), origin);
        }
    }

    fn record_jni_store(&mut self, p: &Place, pty: &Ty, rhs: &Expr) -> Result<()> {
        if !self.shared.vtable_config.jni_provenance {
            return Ok(());
        }
        // Walk projections from `self.locals[p.base].ty` and fail closed on
        // any dereference of `JNIEnv*`/`JavaVM*`, any write into a JNI
        // wrapper/vtable record, or any write producing a JNI vtable pointer.
        let mut cur_ty = self.locals[p.base].ty.clone();
        for proj in &p.projs {
            match proj {
                Proj::Deref => {
                    if cur_ty.is_jni_env_ptr() || cur_ty.is_java_vm_ptr() {
                        return unsupported("overwriting JNI vtable pointer is forbidden");
                    }
                    if let Some(ptee) = cur_ty.pointee() {
                        cur_ty = ptee.clone();
                    }
                }
                Proj::Field(rec, _, fty) => {
                    if Self::is_jni_vtable_or_wrapper_record(rec) {
                        return unsupported("overwriting JNI vtable pointer is forbidden");
                    }
                    cur_ty = fty.clone();
                }
                Proj::Index(elem_ty, _) => {
                    cur_ty = elem_ty.clone();
                }
                Proj::Bitfield(..) => {}
            }
        }
        if matches!(pty, Ty::Record(rid) if Self::is_jni_vtable_or_wrapper_record(rid))
            || matches!(
                pty.pointee(),
                Some(Ty::Record(rid))
                    if matches!(
                        rid.as_str(),
                        "struct.JNINativeInterface_"
                            | "struct.JNINativeInterface"
                            | "struct.JNIInvokeInterface_"
                            | "struct.JNIInvokeInterface"
                    )
            )
        {
            return unsupported("overwriting JNI vtable pointer is forbidden");
        }
        if self.this_is_jni_raii() && self.expr_reads_local_this(rhs) {
            return unsupported("storing or aliasing JNI RAII wrapper `this` pointer is forbidden");
        }
        if !pty.is_jni_env_ptr()
            && !pty.is_java_vm_ptr()
            && !p.projs.is_empty()
            && self.ty_contains_jni_handle_or_raii(pty)
        {
            return unsupported(
                "storing JNIEnv*-holding wrapper or handle through non-local pointer is forbidden",
            );
        }
        if pty.is_jni_env_ptr() {
            let origin = self.ir_expr_jni_env_origin(rhs);
            match p.projs.as_slice() {
                [] => {
                    if self.jni_prov.aliased_locals.contains(&p.base) {
                        self.jni_prov.env_locals.remove(&p.base);
                    } else if let Some(o) = origin {
                        self.jni_prov.env_locals.insert(p.base, o);
                    } else {
                        self.jni_prov.env_locals.remove(&p.base);
                    }
                }
                [Proj::Field(_, fidx, _)] => {
                    if self.jni_prov.raii_escaped.contains(&p.base) {
                        return unsupported(
                            "escaping JNIEnv* through escaped wrapper is forbidden",
                        );
                    }
                    if let Some(o) = origin {
                        self.jni_prov.raii_fields.insert((p.base, *fidx), o);
                    } else {
                        self.jni_prov.raii_fields.remove(&(p.base, *fidx));
                    }
                }
                [Proj::Deref, Proj::Field(_, fidx, _)] if p.base == 1 && self.has_this => {
                    if self.method_kind != MethodKind::Ctor {
                        return unsupported(
                            "mutating JNIEnv* field inside RAII method/destructor is forbidden",
                        );
                    }
                    let Some(o) = origin else {
                        return unsupported(
                            "storing untracked JNIEnv* into this->field in RAII constructor is forbidden",
                        );
                    };
                    self.jni_prov.raii_fields.insert((1, *fidx), o);
                }
                _ => {
                    return unsupported(
                        "escaping JNIEnv* through non-local pointer store is forbidden",
                    );
                }
            }
        } else if pty.is_java_vm_ptr() {
            if p.projs.is_empty() {
                if !self.jni_prov.aliased_locals.contains(&p.base) && self.ir_expr_is_java_vm(rhs) {
                    self.jni_prov.vm_locals.insert(p.base);
                } else {
                    self.jni_prov.vm_locals.remove(&p.base);
                }
            } else {
                return unsupported(
                    "escaping JavaVM* through non-local pointer store is forbidden",
                );
            }
        } else if matches!(pty, Ty::Record(_)) && p.projs.is_empty() {
            if self.ty_contains_jni_handle_or_raii(pty)
                && (self.jni_prov.raii_escaped.contains(&p.base)
                    || self.jni_prov.aliased_locals.contains(&p.base))
            {
                return unsupported(
                    "escaping JNIEnv*-holding wrapper into escaped or aliased local is forbidden",
                );
            }
            self.jni_prov.raii_fields.retain(|(l, _), _| *l != p.base);
            if let Expr::ReadPlace(src, _) = rhs {
                self.propagate_raii_copy(p, src);
            }
        }
        let out_void_origin = if self.ir_expr_reads_out_void(rhs) {
            if !p.projs.is_empty() {
                return unsupported(
                    "escaping JNI out-parameter void* through non-local store is forbidden",
                );
            }
            if self.jni_prov.aliased_locals.contains(&p.base) {
                return unsupported(
                    "storing JNI out-parameter void* into aliased local is forbidden",
                );
            }
            if pty.pointee() == Some(&Ty::Void) {
                match self.ir_expr_out_void_origin(rhs) {
                    Some(o) => Some(o),
                    None => {
                        return unsupported(
                            "derived expression from JNI out-parameter void* cannot be stored",
                        );
                    }
                }
            } else {
                return unsupported(
                    "storing JNI out-parameter void* into non-void* local is forbidden",
                );
            }
        } else {
            None
        };
        if p.projs.is_empty() {
            if let Some(o) = out_void_origin {
                self.jni_prov.out_void_locals.insert(p.base, o);
                self.jni_prov.may_out_void_locals.insert(p.base);
            } else {
                self.jni_prov.out_void_locals.remove(&p.base);
            }
        }
        Ok(())
    }

    fn check_jni_arg_escape(&mut self, _sym: &str, arg: &Expr) -> Result<()> {
        if !self.shared.vtable_config.jni_provenance {
            return Ok(());
        }
        let mut cur = arg;
        while let Expr::PtrCast(_, sub) = cur {
            cur = sub;
        }
        if let Expr::AddrOf(Place { base, .. }, _) = cur {
            if self.locals[*base].ty.is_jni_env_ptr() || self.locals[*base].ty.is_java_vm_ptr() {
                return unsupported("escaping JNIEnv*/JavaVM* address to callee is forbidden");
            }
            self.jni_prov.aliased_locals.insert(*base);
            self.jni_prov.out_void_locals.remove(base);
            let is_raii = self.jni_prov.raii_fields.keys().any(|(l, _)| l == base)
                || self.ty_contains_jni_handle_or_raii(&self.locals[*base].ty);
            if is_raii {
                self.jni_prov.mark_escaped(*base);
            }
        }
        Ok(())
    }

    fn collect_written_and_escaped_locals_expr(
        &self,
        e: &RawExpr,
        written: &mut HashSet<usize>,
        escaped: &mut HashSet<usize>,
    ) {
        let mut w_vars = HashSet::new();
        let mut e_vars = HashSet::new();
        collect_written_vars_expr(e, &mut w_vars);
        collect_jni_fused_out_vars_expr(e, self.shared.vtable_config, &mut w_vars);
        collect_jni_aliased_vars_expr(
            e,
            self.shared.record_named_ref_fields,
            self.shared.record_jni_env_fields,
            self.shared.vtable_config,
            &mut e_vars,
        );
        self.map_raw_vars_to_locals_expr(e, &w_vars, &e_vars, written, escaped);
        if self.has_this
            && expr_escapes_cxx_this(
                e,
                self.shared.record_named_ref_fields,
                Some(self.shared.raii_this_escaping_fns),
            )
        {
            escaped.insert(1);
        }
    }

    fn collect_written_and_escaped_locals_stmt(
        &self,
        s: &RawStmt,
        written: &mut HashSet<usize>,
        escaped: &mut HashSet<usize>,
    ) {
        let mut w_vars = HashSet::new();
        let mut e_vars = HashSet::new();
        collect_written_vars_stmt(s, &mut w_vars);
        collect_jni_fused_out_vars_stmt(s, self.shared.vtable_config, &mut w_vars);
        collect_jni_aliased_vars_stmt(
            s,
            self.ret_is_ref,
            self.shared.record_named_ref_fields,
            self.shared.record_jni_env_fields,
            self.shared.vtable_config,
            &mut e_vars,
        );
        self.map_raw_vars_to_locals_stmt(s, &w_vars, &e_vars, written, escaped);
        if self.has_this
            && stmt_escapes_cxx_this(
                s,
                self.ret_is_ref,
                self.shared.record_named_ref_fields,
                Some(self.shared.raii_this_escaping_fns),
            )
        {
            escaped.insert(1);
        }
    }

    fn map_raw_vars_to_locals_expr(
        &self,
        e: &RawExpr,
        w_vars: &HashSet<u32>,
        e_vars: &HashSet<u32>,
        written: &mut HashSet<usize>,
        escaped: &mut HashSet<usize>,
    ) {
        if let RawExprKind::VarRef { var_id, is_param, param_idx, .. } = &e.kind {
            if let Some(l) = self.resolve_existing_local(*var_id, *is_param, *param_idx) {
                if w_vars.contains(var_id) {
                    written.insert(l);
                }
                if e_vars.contains(var_id) {
                    escaped.insert(l);
                }
            }
        }
        if self.has_this {
            if let RawExprKind::Binary {
                op: BinaryOp::Assign | BinaryOp::CompoundAssign(_),
                lhs,
                ..
            } = &e.kind
            {
                if glvalue_roots_at_cxx_this(lhs) {
                    written.insert(1);
                }
            }
        }
        for c in children(e) {
            self.map_raw_vars_to_locals_expr(c, w_vars, e_vars, written, escaped);
        }
    }

    fn map_raw_vars_to_locals_stmt(
        &self,
        s: &RawStmt,
        w_vars: &HashSet<u32>,
        e_vars: &HashSet<u32>,
        written: &mut HashSet<usize>,
        escaped: &mut HashSet<usize>,
    ) {
        match s {
            RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
                for st in v {
                    self.map_raw_vars_to_locals_stmt(st, w_vars, e_vars, written, escaped);
                }
            }
            RawStmt::Decl { init: Some(e), .. } | RawStmt::Expr(e) | RawStmt::Return(Some(e)) => {
                self.map_raw_vars_to_locals_expr(e, w_vars, e_vars, written, escaped);
            }
            RawStmt::If { cond, then_branch, else_branch } => {
                self.map_raw_vars_to_locals_expr(cond, w_vars, e_vars, written, escaped);
                self.map_raw_vars_to_locals_stmt(then_branch, w_vars, e_vars, written, escaped);
                if let Some(eb) = else_branch {
                    self.map_raw_vars_to_locals_stmt(eb, w_vars, e_vars, written, escaped);
                }
            }
            RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
                self.map_raw_vars_to_locals_expr(cond, w_vars, e_vars, written, escaped);
                self.map_raw_vars_to_locals_stmt(body, w_vars, e_vars, written, escaped);
            }
            RawStmt::For { init, cond, inc, body } => {
                if let Some(i) = init {
                    self.map_raw_vars_to_locals_stmt(i, w_vars, e_vars, written, escaped);
                }
                if let Some(c) = cond {
                    self.map_raw_vars_to_locals_expr(c, w_vars, e_vars, written, escaped);
                }
                if let Some(i) = inc {
                    self.map_raw_vars_to_locals_expr(i, w_vars, e_vars, written, escaped);
                }
                self.map_raw_vars_to_locals_stmt(body, w_vars, e_vars, written, escaped);
            }
            RawStmt::Switch { cond, body } => {
                self.map_raw_vars_to_locals_expr(cond, w_vars, e_vars, written, escaped);
                self.map_raw_vars_to_locals_stmt(body, w_vars, e_vars, written, escaped);
            }
            RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
                self.map_raw_vars_to_locals_stmt(sub, w_vars, e_vars, written, escaped);
            }
            RawStmt::Decl { init: None, .. }
            | RawStmt::Return(None)
            | RawStmt::Break
            | RawStmt::Continue
            | RawStmt::Goto { .. }
            | RawStmt::Null
            | RawStmt::Unsupported { .. } => {}
        }
    }

    fn extract_const_cstr<'e>(&mut self, mut e: &'e RawExpr) -> Result<Option<&'e str>> {
        let mut cast_pairs: Vec<(&RawType, &RawType)> = Vec::new();
        loop {
            e = strip_parens(e);
            match &e.kind {
                RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay | CastKind::Noop, sub } => {
                    cast_pairs.push((&sub.ty, &e.ty));
                    e = sub;
                }
                RawExprKind::StringLit { value: Some(s), is_valid_utf8: true, .. } => {
                    for (inner_raw, outer_raw) in cast_pairs {
                        let outer_t = self.ty(outer_raw)?;
                        let inner_t = self.ty(inner_raw)?;
                        if self.shared.vtable_config.jni_provenance {
                            self.check_jni_ptr_cast(&inner_t, &outer_t)?;
                        }
                    }
                    return Ok(Some(s.as_str()));
                }
                _ => return Ok(None),
            }
        }
    }

    fn extract_global_symbol(mut e: &RawExpr, require_addr_of: bool) -> Option<&str> {
        let mut saw_addr_of = false;
        loop {
            e = strip_parens(e);
            match &e.kind {
                RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay | CastKind::Noop, sub } => {
                    e = sub
                }
                // C11 §6.3.2.3p1 permits widening any object pointer directly
                // to `void*` (alignment 1, no incomplete-record pointee, no
                // bounds narrowing), as emitted by Clang for `LazyGet` slots
                // (`&kSlot` passed to `void *atomic_slot`). Arbitrary
                // intermediate pointer/bit casts are never peeled.
                RawExprKind::Cast { kind: CastKind::PointerCast | CastKind::BitCast, sub }
                    if require_addr_of
                        && matches!(
                            &e.ty,
                            RawType::Ptr { pointee, .. } if matches!(pointee.as_ref(), RawType::Void)
                        ) =>
                {
                    e = sub;
                }
                RawExprKind::Unary { op: UnaryOp::AddrOf, sub } => {
                    saw_addr_of = true;
                    e = sub;
                }
                RawExprKind::GlobalRef { symbol } => {
                    if !require_addr_of || saw_addr_of {
                        return Some(symbol.as_str());
                    }
                    return None;
                }
                _ => return None,
            }
        }
    }

    fn extract_local_out_var(&self, mut e: &RawExpr) -> Option<usize> {
        loop {
            e = strip_parens(e);
            match &e.kind {
                RawExprKind::Cast {
                    kind: CastKind::PointerCast | CastKind::BitCast | CastKind::Noop,
                    sub,
                } => e = sub,
                RawExprKind::Unary { op: UnaryOp::AddrOf, sub } => {
                    if let RawExprKind::VarRef {
                        var_id,
                        is_param,
                        param_idx,
                        is_ref_binding: false,
                    } = &strip_parens(sub).kind
                    {
                        return self.resolve_existing_local(*var_id, *is_param, *param_idx);
                    }
                    return None;
                }
                _ => return None,
            }
        }
    }

    fn eval_const_int_expr(mut e: &RawExpr) -> Option<i128> {
        loop {
            e = strip_parens(e);
            match &e.kind {
                RawExprKind::IntLit { value } => return Some(*value),
                RawExprKind::SizeofOrAlignof { value_bytes } => {
                    return Some(i128::from(*value_bytes))
                }
                RawExprKind::Cast { kind: CastKind::Noop, sub } => {
                    e = sub;
                }
                RawExprKind::Cast { kind: CastKind::IntegralCast, sub } => {
                    let v = Self::eval_const_int_expr(sub)?;
                    let RawType::Int { bits, signed, .. } = &e.ty else { return None };
                    let w = match *bits {
                        8 => Width::W8,
                        16 => Width::W16,
                        32 => Width::W32,
                        64 => Width::W64,
                        128 => Width::W128,
                        _ => return None,
                    };
                    let s = if *signed { Sign::Signed } else { Sign::Unsigned };
                    return int_fits(v, w, s).then_some(v);
                }
                RawExprKind::Unary { op: UnaryOp::Plus, sub } => e = sub,
                RawExprKind::Unary { op: UnaryOp::Minus, sub } => {
                    return Self::eval_const_int_expr(sub)?.checked_neg();
                }
                _ => return None,
            }
        }
    }

    fn cstr_stub(&mut self, value: &str, ty: &Ty) -> Result<Expr> {
        // Deterministic FNV-1a 64-bit hash over `(ty_key, value)` so identical
        // string literals share one external stub without extra crate deps.
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for b in ty.monomorph_key().as_bytes().iter().chain(&[0u8]).chain(value.as_bytes()) {
            hash ^= u64::from(*b);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        let stub = format!("{CSTR_STUB_PREFIX}{hash:016x}");
        match self.shared.cstr_values.get(&stub) {
            Some((prev_ty, prev_val)) if prev_ty != ty || prev_val != value => {
                return unsupported(format!("constant string stub hash collision for `{stub}`"));
            }
            Some(_) => {}
            None => {
                self.shared.cstr_values.insert(stub.clone(), (ty.clone(), value.to_owned()));
            }
        }
        self.register_lifted_stub(stub.clone(), Signature::c(vec![], ty.clone()))?;
        let t = self.new_temp(ty.clone());
        let next = self.new_block();
        self.terminate(Terminator::Call(stub, vec![], Some((Place::local(t), ty.clone())), next))?;
        self.cur = next;
        Ok(Expr::ReadPlace(Place::local(t), ty.clone()))
    }

    fn promote_variadic_arg(v: Expr, ty: Ty) -> Result<(Expr, Ty)> {
        match ty {
            Ty::Bool => Ok((Expr::BoolToInt(Width::W32, Sign::Signed, Box::new(v)), Ty::I32)),
            Ty::Int(w @ (Width::W8 | Width::W16), s, _) => {
                Ok((Expr::IntCast(w, s, Width::W32, Sign::Signed, false, Box::new(v)), Ty::I32))
            }
            Ty::Int(Width::W32 | Width::W64, ..) | Ty::Ptr(..) => Ok((v, ty)),
            other => unsupported(format!("variadic argument of unsupported type {other:?}")),
        }
    }

    fn monomorphized_stub_name(base: &str, variadic_tys: &[Ty]) -> String {
        if variadic_tys.is_empty() {
            format!("{base}_0")
        } else {
            let keys: Vec<String> = variadic_tys.iter().map(Ty::monomorph_key).collect();
            format!("{base}_{}__{}", variadic_tys.len(), keys.join("_"))
        }
    }

    fn raw_handle_key(&self, mut e: &RawExpr) -> Option<(usize, Option<u32>)> {
        loop {
            e = strip_parens(e);
            match &e.kind {
                RawExprKind::Cast {
                    kind:
                        CastKind::LvalueToRvalue
                        | CastKind::Noop
                        | CastKind::PointerCast
                        | CastKind::BitCast,
                    sub,
                } => e = sub,
                RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: false } => {
                    let l = self.resolve_existing_local(*var_id, *is_param, *param_idx)?;
                    return Some((l, None));
                }
                RawExprKind::CxxThis if self.has_this => return Some((1, None)),
                RawExprKind::Member { base, field_idx, is_arrow: false, .. } => {
                    let (l, None) = self.raw_handle_key(base)? else { return None };
                    return Some((l, Some(*field_idx)));
                }
                RawExprKind::Member { base, field_idx, is_arrow: true, .. }
                    if matches!(strip_parens(base).kind, RawExprKind::CxxThis) && self.has_this =>
                {
                    return Some((1, Some(*field_idx)));
                }
                _ => return None,
            }
        }
    }

    fn check_jni_vtable_receiver_match(
        &self,
        base: &RawExpr,
        is_arrow: bool,
        arg0: &RawExpr,
    ) -> bool {
        let mut b = strip_parens(base);
        if !is_arrow {
            if let RawExprKind::Unary { op: UnaryOp::Deref, sub } = &b.kind {
                b = strip_parens(sub);
            } else {
                return false;
            }
        }
        while let RawExprKind::Cast { kind: CastKind::LvalueToRvalue | CastKind::Noop, sub } =
            &b.kind
        {
            b = strip_parens(sub);
        }
        let handle = match &b.kind {
            RawExprKind::Unary { op: UnaryOp::Deref, sub } => sub.as_ref(),
            RawExprKind::Member { base: mb, is_arrow: true, field_name, .. }
                if field_name == "functions" =>
            {
                mb.as_ref()
            }
            RawExprKind::Member { base: mb, is_arrow: false, field_name, .. }
                if field_name == "functions" =>
            {
                match &strip_parens(mb).kind {
                    RawExprKind::Unary { op: UnaryOp::Deref, sub } => sub.as_ref(),
                    _ => return false,
                }
            }
            _ => return false,
        };
        matches!(
            (self.raw_handle_key(handle), self.raw_handle_key(arg0)),
            (Some(a), Some(b)) if a == b
        )
    }

    fn lower_lifted_arg(
        &mut self,
        a: &RawExpr,
        allow_const_cstr: bool,
        promote_variadic: bool,
    ) -> Result<(Expr, Ty)> {
        let ty = self.ty(&a.ty)?;
        let (v, ty) = if allow_const_cstr && ty.is_c_char_ptr() {
            if let Some(s) = self.extract_const_cstr(a)? {
                (self.cstr_stub(s, &ty)?, ty)
            } else {
                (self.rvalue(a)?, ty)
            }
        } else {
            (self.rvalue(a)?, ty)
        };
        if promote_variadic {
            Self::promote_variadic_arg(v, ty)
        } else {
            Ok((v, ty))
        }
    }

    fn check_lifted_abi_ty(&self, ty: &Ty, what: &str) -> Result<()> {
        if self.shared.cxx {
            if let Ty::Record(id) = ty {
                if self.shared.not_copyable.contains(id) {
                    return unsupported(format!(
                        "{what}: by-value record `{id}` that is not trivially copyable or has an address-dependent constructor"
                    ));
                }
                return Ok(());
            }
        }
        if matches!(ty, Ty::Record(_) | Ty::Array(..)) {
            return unsupported(format!("{what}: by-value aggregate `{ty:?}`"));
        }
        Ok(())
    }

    fn normalize_param_non_null(mut param_non_null: Vec<bool>) -> Vec<bool> {
        if param_non_null.iter().all(|&b| !b) {
            param_non_null.clear();
        }
        param_non_null
    }

    fn mark_complete_pointee_layout(&mut self, ty: &Ty) -> bool {
        match ty {
            Ty::Void => false,
            Ty::Bool | Ty::Int(..) | Ty::Ptr(..) => true,
            Ty::Array(elem, _) => self.mark_complete_pointee_layout(elem),
            Ty::Record(id) => {
                if matches!(self.shared.records.get(id), Some(Ok(_))) {
                    self.shared.used_records.insert(id.clone());
                    true
                } else {
                    false
                }
            }
        }
    }

    fn emit_vtable_non_null_guard(&mut self, ptr_val: Expr, ptr_ty: Ty) -> Result<Expr> {
        let Some(pointee) = ptr_ty.pointee().cloned() else {
            return malformed(format!("vtable non-null guard on non-pointer type {ptr_ty:?}"));
        };
        let local = self.materialize(ptr_ty.clone(), ptr_val);
        let call_bb = self.new_block();
        let trap_bb = self.new_block();
        let non_null = Expr::Binary(
            BinOp::Ne,
            Ty::Bool,
            Box::new(Expr::ReadPlace(Place::local(local), ptr_ty.clone())),
            Box::new(Expr::NullPtr(ptr_ty.clone())),
        );
        self.terminate(Terminator::Branch(non_null, call_bb, trap_bb))?;
        self.cur = trap_bb;
        self.terminate(Terminator::Unreachable)?;
        self.cur = call_bb;
        self.dead_cur = false;
        // When the pointee has a complete layout in `prog.records` (for
        // example `_JNIEnv`, `JavaVM`, or a complete wrapper/pointer type),
        // also emit `AddrOf(Deref(local))` so `Trusted.CppSemantics` checks
        // allocation liveness, bounds, and alignment alongside the null guard.
        // Opaque/incomplete vtable records omitted from `prog.records` (because
        // `Trusted.CppAst` excludes function-pointer fields) cannot be passed
        // to `derefCheck`; for those, the evaluated table pointer is passed to
        // the lifted external stub (as arg0 for JNI via receiver matching, or
        // as a synthetic leading arg0 for generic vtable rules) so the stub
        // contract states validity/alignment/bounds/non-null-slot preconditions
        // on the table pointer.
        if self.mark_complete_pointee_layout(&pointee) {
            let deref_place = Place { base: local, projs: vec![Proj::Deref] };
            self.materialize(ptr_ty.clone(), Expr::AddrOf(deref_place, ptr_ty.clone()));
        }
        Ok(Expr::ReadPlace(Place::local(local), ptr_ty))
    }

    fn emit_place_deref_non_null_guards(&mut self, p: &Place) -> Result<Option<(Expr, Ty)>> {
        let mut cur_ty = self.locals[p.base].ty.clone();
        let mut prefix_projs = Vec::with_capacity(p.projs.len());
        let mut last_deref: Option<(Expr, Ty)> = None;
        for (idx, proj) in p.projs.iter().enumerate() {
            match proj {
                Proj::Deref => {
                    let Some(ptee) = cur_ty.pointee().cloned() else {
                        return malformed(format!(
                            "vtable base place dereferences non-pointer type {cur_ty:?}"
                        ));
                    };
                    let ptr_val = Expr::ReadPlace(
                        Place { base: p.base, projs: prefix_projs.clone() },
                        cur_ty.clone(),
                    );
                    let guarded = self.emit_vtable_non_null_guard(ptr_val, cur_ty.clone())?;
                    if idx + 1 == p.projs.len() {
                        last_deref = Some((guarded, cur_ty));
                    }
                    cur_ty = ptee;
                }
                Proj::Field(_, _, fty) => cur_ty = fty.clone(),
                Proj::Index(elem_ty, _) => cur_ty = elem_ty.clone(),
                Proj::Bitfield(..) => {
                    return unsupported("vtable base projected through a bit-field");
                }
            }
            prefix_projs.push(proj.clone());
        }
        Ok(last_deref)
    }

    fn lift_vtable_call(
        &mut self,
        e: &RawExpr,
        vs: &RawVtableSlot,
        args: &[RawExpr],
        param_is_ref: &[bool],
        returns_ref: bool,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        let Some(rule) =
            self.shared.vtable_config.lookup_slot(&vs.record_id, &vs.slot_name).cloned()
        else {
            if self.shared.vtable_config.has_record(&vs.record_id) {
                return unsupported(format!(
                    "unmodeled vtable slot `{}::{}`",
                    vs.record_id, vs.slot_name
                ));
            }
            return unsupported("indirect call through a function pointer");
        };
        if crate::vtable::is_jni_interface_record(&vs.record_id)
            && (rule.kind == VtableSlotKind::Generic || !self.shared.vtable_config.jni_provenance)
        {
            return unsupported(format!(
                "JNI interface vtable slot `{}::{}` cannot be lifted without JNI provenance enforcement",
                vs.record_id, vs.slot_name
            ));
        }
        if vs.is_variadic && !rule.is_variadic {
            return unsupported(format!(
                "variadic vtable slot `{}::{}` is not allowlisted for variadic monomorphization",
                vs.record_id, vs.slot_name
            ));
        }
        let fixed_count = vs.fixed_param_count as usize;
        if vs.is_variadic {
            if args.len() < fixed_count {
                return malformed(format!(
                    "variadic vtable call `{}::{}` has {} args, fewer than {} fixed params",
                    vs.record_id,
                    vs.slot_name,
                    args.len(),
                    fixed_count
                ));
            }
        } else if args.len() != fixed_count {
            return malformed(format!(
                "vtable call `{}::{}` has {} args, expected {}",
                vs.record_id,
                vs.slot_name,
                args.len(),
                fixed_count
            ));
        }

        // Validate JNI receiver/arg0 correspondence before emitting code.
        if matches!(rule.kind, VtableSlotKind::JniEnv | VtableSlotKind::JniInvoke)
            && (args.is_empty()
                || !self.check_jni_vtable_receiver_match(&vs.base, vs.is_arrow, &args[0]))
        {
            return unsupported(format!(
                "JNI vtable call `{}::{}` receiver does not match first argument",
                vs.record_id, vs.slot_name
            ));
        }

        // Materialize the vtable base pointer and emit the null-pointer guard
        // (plus `AddrOf(Deref)` whenever the pointee has a complete layout in
        // `prog.records`; for generic vtable rules, the evaluated table pointer
        // is also passed as synthetic leading parameter 0 of the lifted stub so
        // the stub contract can state validity/alignment/non-null-slot
        // preconditions on the table pointer).
        let (table_ptr_expr, table_ptr_ty) = if vs.is_arrow {
            let bty = self.ty(&vs.base.ty)?;
            if bty.pointee() != Some(&Ty::Record(vs.record_id.clone())) {
                return malformed(format!(
                    "vtable call `{}::{}` arrow base has incompatible type {bty:?}",
                    vs.record_id, vs.slot_name
                ));
            }
            let bv = self.rvalue(&vs.base)?;
            let guarded = self.emit_vtable_non_null_guard(bv, bty.clone())?;
            (guarded, bty)
        } else if let RawExprKind::Unary { op: UnaryOp::Deref, sub } = &strip_parens(&vs.base).kind
        {
            let pty = self.ty(&sub.ty)?;
            if pty.pointee() != Some(&Ty::Record(vs.record_id.clone())) {
                return malformed(format!(
                    "vtable call `{}::{}` deref base has incompatible type {pty:?}",
                    vs.record_id, vs.slot_name
                ));
            }
            let pv = self.rvalue(sub)?;
            let guarded = self.emit_vtable_non_null_guard(pv, pty.clone())?;
            (guarded, pty)
        } else {
            let (p, base_ty) = self.place(&vs.base)?;
            if base_ty != Ty::Record(vs.record_id.clone()) {
                return malformed(format!(
                    "vtable call `{}::{}` base has incompatible type {base_ty:?}",
                    vs.record_id, vs.slot_name
                ));
            }
            if let Some((guarded_ptr, pty)) = self.emit_place_deref_non_null_guards(&p)? {
                (guarded_ptr, pty)
            } else {
                let pty = ptr_to(&base_ty);
                let local = self.materialize(pty.clone(), Expr::AddrOf(p, pty.clone()));
                (Expr::ReadPlace(Place::local(local), pty.clone()), pty)
            }
        };

        let slot_param_tys = if let Some(raw_params) = &vs.param_tys {
            if raw_params.len() != fixed_count {
                return malformed(format!(
                    "vtable call `{}::{}` has {} declared param_tys, expected {}",
                    vs.record_id,
                    vs.slot_name,
                    raw_params.len(),
                    fixed_count
                ));
            }
            let mut lowered = Vec::with_capacity(raw_params.len());
            for raw_pt in raw_params {
                lowered.push(self.ty(raw_pt)?);
            }
            Some((raw_params.as_slice(), lowered))
        } else {
            None
        };

        let ret_ty = if let Some(slot_ret_raw) = &vs.return_ty {
            let slot_ret = self.ty(slot_ret_raw)?;
            if returns_ref != matches!(slot_ret_raw, RawType::Ref { .. }) {
                return malformed(format!(
                    "vtable call `{}::{}` return reference mismatch",
                    vs.record_id, vs.slot_name
                ));
            }
            let e_ty = self.ty(&e.ty)?;
            let ret_matches =
                if returns_ref { slot_ret.pointee() == Some(&e_ty) } else { slot_ret == e_ty };
            if !ret_matches {
                return malformed(format!(
                    "vtable call `{}::{}` return type {slot_ret:?} disagrees with call expression \
                     type {e_ty:?}",
                    vs.record_id, vs.slot_name
                ));
            }
            slot_ret
        } else if returns_ref {
            ptr_to(&self.ty(&e.ty)?)
        } else {
            self.ty(&e.ty)?
        };
        self.check_lifted_abi_ty(
            &ret_ty,
            &format!("vtable call `{}::{}` return", vs.record_id, vs.slot_name),
        )?;

        // Special case: `(*env)->RegisterNatives(env, cls, kMethods, n)`.
        if rule.kind == VtableSlotKind::JniEnv && vs.slot_name == "RegisterNatives" {
            if vs.is_variadic {
                return malformed("JNI RegisterNatives cannot be variadic");
            }
            if args.len() != 4 {
                return malformed("JNI RegisterNatives expects 4 arguments");
            }
            if let Some((raw_params, _)) = &slot_param_tys {
                for (i, raw_pt) in raw_params.iter().enumerate() {
                    let is_ref = param_is_ref.get(i).copied().unwrap_or(false);
                    if is_ref != matches!(raw_pt, RawType::Ref { .. }) {
                        return malformed(format!(
                            "vtable call `{}::{}` arg {i} reference mismatch",
                            vs.record_id, vs.slot_name
                        ));
                    }
                }
            }
            if param_is_ref.iter().any(|&r| r) {
                return unsupported("JNI RegisterNatives does not accept reference parameters");
            }
            let (env_v, env_ty) = self.lower_lifted_arg(&args[0], false, false)?;
            if let Some((_, lowered_params)) = &slot_param_tys {
                expect_same("JNI RegisterNatives argument 0", &env_ty, &lowered_params[0])?;
            }
            self.check_lifted_abi_ty(&env_ty, "JNI RegisterNatives argument 0")?;
            if self.shared.vtable_config.jni_provenance
                && (!env_ty.is_jni_env_ptr() || self.ir_expr_jni_env_origin(&env_v).is_none())
            {
                return unsupported("JNI RegisterNatives called on untracked JNIEnv*");
            }
            let (cls_v, cls_ty) = self.lower_lifted_arg(&args[1], false, false)?;
            if let Some((_, lowered_params)) = &slot_param_tys {
                expect_same("JNI RegisterNatives argument 1", &cls_ty, &lowered_params[1])?;
            }
            if cls_ty.pointee().is_none() {
                return malformed("JNI RegisterNatives class argument must be a pointer");
            }
            self.check_lifted_abi_ty(&cls_ty, "JNI RegisterNatives argument 1")?;
            self.check_jni_call_arg("jni::RegisterNatives", &cls_ty, &cls_v)?;
            let methods_ty = self.ty(&args[2].ty)?;
            if let Some((_, lowered_params)) = &slot_param_tys {
                expect_same("JNI RegisterNatives argument 2", &methods_ty, &lowered_params[2])?;
            }
            if methods_ty.pointee().is_none() {
                return malformed("JNI RegisterNatives methods argument must be a pointer");
            }
            if self.shared.vtable_config.jni_provenance
                && self.ty_points_to_jni_handle_or_raii(&methods_ty)
            {
                return unsupported(
                    "JNI RegisterNatives methods argument cannot alias JNIEnv*/JavaVM* or JNI wrapper",
                );
            }
            {
                let mut cur = strip_parens(&args[2]);
                while let RawExprKind::Cast {
                    kind: CastKind::Noop | CastKind::ArrayToPointerDecay,
                    sub,
                } = &cur.kind
                {
                    let outer_t = self.ty(&cur.ty)?;
                    let inner_t = self.ty(&sub.ty)?;
                    if self.shared.vtable_config.jni_provenance {
                        self.check_jni_ptr_cast(&inner_t, &outer_t)?;
                    }
                    cur = strip_parens(sub);
                }
                let inner_t = self.ty(&cur.ty)?;
                if self.shared.vtable_config.jni_provenance
                    && self.ty_contains_jni_handle_or_raii(&inner_t)
                {
                    return unsupported(
                        "JNI RegisterNatives table cannot contain JNIEnv*/JavaVM* or JNI wrapper",
                    );
                }
            }
            let Some(table_sym) = Self::extract_global_symbol(&args[2], false) else {
                return unsupported("JNI RegisterNatives requires a static JNINativeMethod table");
            };
            let Some(table) = self.shared.jni_native_methods.get(table_sym) else {
                return unsupported(format!(
                    "JNI RegisterNatives table `{table_sym}` is missing from bundle metadata"
                ));
            };
            if !table.is_const {
                return unsupported(format!(
                    "JNI RegisterNatives table `{table_sym}` must be const-qualified"
                ));
            }
            let Some(n_val) = Self::eval_const_int_expr(&args[3]) else {
                return unsupported("JNI RegisterNatives requires a constant method count");
            };
            let n_usize =
                usize::try_from(n_val).ok().filter(|&n| n > 0 && n <= table.entries.len());
            let Some(n_usize) = n_usize else {
                return unsupported(format!(
                    "JNI RegisterNatives count {n_val} is out of bounds for `{table_sym}` (len {})",
                    table.entries.len()
                ));
            };
            if !table.entries[..n_usize].iter().all(|entry| entry.resolved) {
                return unsupported(format!(
                    "JNI RegisterNatives table `{table_sym}` has unresolved entries"
                ));
            }
            let (n_v, n_ty) = self.lower_lifted_arg(&args[3], false, false)?;
            if let Some((_, lowered_params)) = &slot_param_tys {
                expect_same("JNI RegisterNatives argument 3", &n_ty, &lowered_params[3])?;
            }
            self.check_lifted_abi_ty(&n_ty, "JNI RegisterNatives argument 3")?;
            self.check_jni_call_arg("jni::RegisterNatives", &n_ty, &n_v)?;
            let stub_sym = format!("jni::RegisterNatives::{table_sym}");
            self.register_lifted_stub(
                stub_sym.clone(),
                Signature::c(vec![env_ty, cls_ty, n_ty], ret_ty.clone()),
            )?;
            let next = self.new_block();
            let (dst, result) = if ret_ty != Ty::Void && want_value {
                let t = self.new_temp(ret_ty.clone());
                (
                    Some((Place::local(t), ret_ty.clone())),
                    Some(Expr::ReadPlace(Place::local(t), ret_ty)),
                )
            } else {
                (None, None)
            };
            self.terminate(Terminator::Call(stub_sym, vec![env_v, cls_v, n_v], dst, next))?;
            self.cur = next;
            return Ok(result);
        }

        let is_get_java_vm = self.shared.vtable_config.jni_provenance
            && rule.kind == VtableSlotKind::JniEnv
            && vs.slot_name == "GetJavaVM"
            && args.len() == 2;
        let is_vm_env_out = self.shared.vtable_config.jni_provenance
            && rule.kind == VtableSlotKind::JniInvoke
            && matches!(
                vs.slot_name.as_str(),
                "GetEnv" | "AttachCurrentThread" | "AttachCurrentThreadAsDaemon"
            )
            && args.len() == 3;
        let generic_prefix_len = usize::from(rule.kind == VtableSlotKind::Generic);
        let mut vals = Vec::with_capacity(args.len() + generic_prefix_len);
        let mut param_tys = Vec::with_capacity(args.len() + generic_prefix_len);
        let mut param_non_null = Vec::with_capacity(args.len() + generic_prefix_len);
        if rule.kind == VtableSlotKind::Generic {
            self.check_lifted_abi_ty(
                &table_ptr_ty,
                &format!("vtable call `{}::{}` table receiver", vs.record_id, vs.slot_name),
            )?;
            self.check_jni_call_arg(&rule.stub_name, &table_ptr_ty, &table_ptr_expr)?;
            vals.push(table_ptr_expr);
            param_tys.push(table_ptr_ty);
            param_non_null.push(false);
        }
        for (i, a) in args.iter().enumerate() {
            let is_vararg = vs.is_variadic && i >= fixed_count;
            let is_ref = !is_vararg && param_is_ref.get(i).copied().unwrap_or(false);
            if let Some((raw_params, _)) = &slot_param_tys {
                if !is_vararg && is_ref != matches!(raw_params[i], RawType::Ref { .. }) {
                    return malformed(format!(
                        "vtable call `{}::{}` arg {i} reference mismatch",
                        vs.record_id, vs.slot_name
                    ));
                }
            }
            if is_ref {
                if i == 1 && (is_get_java_vm || is_vm_env_out) {
                    return unsupported(format!(
                        "JNI vtable call `{}::{}` out-parameter cannot be passed by reference",
                        vs.record_id, vs.slot_name
                    ));
                }
                let ref_ty = if let Some((_, lowered_params)) = &slot_param_tys {
                    let _ = self.ty(&a.ty)?;
                    lowered_params[i].clone()
                } else {
                    let arg_ty = self.ty(&a.ty)?;
                    ptr_to(&arg_ty)
                };
                let addr = self.bind_ref_expr(&ref_ty, a, "vtable call reference argument")?;
                self.check_jni_call_arg(&rule.stub_name, &ref_ty, &addr)?;
                vals.push(addr);
                param_tys.push(ref_ty);
                param_non_null.push(true);
            } else {
                let raw_out_local = if i == 1 && (is_get_java_vm || is_vm_env_out) {
                    self.extract_local_out_var(a)
                } else {
                    None
                };
                let valid_out_local = raw_out_local.filter(|&out_l| {
                    !self.jni_prov.aliased_locals.contains(&out_l)
                        && if is_get_java_vm {
                            self.locals[out_l].ty.is_java_vm_ptr()
                        } else {
                            self.locals[out_l].ty.pointee() == Some(&Ty::Void)
                                || self.locals[out_l].ty.is_jni_env_ptr()
                        }
                });
                if i == 1
                    && (is_get_java_vm || is_vm_env_out)
                    && raw_out_local.is_some_and(|l| self.jni_prov.aliased_locals.contains(&l))
                {
                    return unsupported(format!(
                        "JNI vtable call `{}::{}` out-parameter must be the address of an unaliased stack local",
                        vs.record_id, vs.slot_name
                    ));
                }
                let prev_allow = self.allow_jni_out_param_addr;
                if valid_out_local.is_some() {
                    self.allow_jni_out_param_addr = true;
                }
                let lowered = self.lower_lifted_arg(a, rule.allow_const_cstr, is_vararg);
                self.allow_jni_out_param_addr = prev_allow;
                let (v, ty) = lowered?;
                let sig_ty = if let Some((_, lowered_params)) = &slot_param_tys {
                    if !is_vararg {
                        expect_same("vtable call argument", &ty, &lowered_params[i])?;
                        lowered_params[i].clone()
                    } else {
                        ty.clone()
                    }
                } else {
                    ty.clone()
                };
                self.check_lifted_abi_ty(
                    &sig_ty,
                    &format!("vtable call `{}::{}` arg {i}", vs.record_id, vs.slot_name),
                )?;
                if i == 1 && (is_get_java_vm || is_vm_env_out) {
                    let outer_ok = if is_get_java_vm {
                        ty.pointee().is_some_and(Ty::is_java_vm_ptr)
                    } else {
                        ty.pointee()
                            .is_some_and(|p| p.pointee() == Some(&Ty::Void) || p.is_jni_env_ptr())
                    };
                    if valid_out_local.is_none() || !outer_ok {
                        return unsupported(format!(
                            "JNI vtable call `{}::{}` out-parameter must be the address of an unaliased stack local with compatible out-parameter pointer type",
                            vs.record_id, vs.slot_name
                        ));
                    }
                }
                if valid_out_local.is_none()
                    && !(i == 0
                        && matches!(rule.kind, VtableSlotKind::JniEnv | VtableSlotKind::JniInvoke))
                {
                    self.check_jni_call_arg(&rule.stub_name, &sig_ty, &v)?;
                }
                vals.push(v);
                param_tys.push(sig_ty);
                param_non_null.push(false);
            }
        }

        // Enforce 4-origin JNIEnv* / JavaVM* provenance on arg0.
        if self.shared.vtable_config.jni_provenance {
            match rule.kind {
                VtableSlotKind::JniEnv => {
                    if !param_tys[0].is_jni_env_ptr()
                        || self.ir_expr_jni_env_origin(&vals[0]).is_none()
                    {
                        return unsupported(format!(
                            "JNI vtable call `{}::{}` on untracked JNIEnv*",
                            vs.record_id, vs.slot_name
                        ));
                    }
                    if is_get_java_vm {
                        if let Some(vm_l) = self.extract_local_out_var(&args[1]) {
                            if !self.jni_prov.aliased_locals.contains(&vm_l)
                                && self.locals[vm_l].ty.is_java_vm_ptr()
                            {
                                self.jni_prov.vm_locals.insert(vm_l);
                            }
                        }
                    }
                }
                VtableSlotKind::JniInvoke => {
                    if !param_tys[0].is_java_vm_ptr() || !self.ir_expr_is_java_vm(&vals[0]) {
                        return unsupported(format!(
                            "JNI vtable call `{}::{}` on untracked JavaVM*",
                            vs.record_id, vs.slot_name
                        ));
                    }
                    let out_origin = match vs.slot_name.as_str() {
                        "GetEnv" => Some(JniEnvOrigin::VmGetEnv),
                        "AttachCurrentThread" | "AttachCurrentThreadAsDaemon" => {
                            Some(JniEnvOrigin::VmAttachCurrentThread)
                        }
                        _ => None,
                    };
                    if let (Some(origin), true) = (out_origin, is_vm_env_out) {
                        if let Some(out_l) = self.extract_local_out_var(&args[1]) {
                            if self.locals[out_l].ty.pointee() == Some(&Ty::Void) {
                                self.jni_prov.may_out_void_locals.insert(out_l);
                            }
                            if !self.jni_prov.aliased_locals.contains(&out_l) {
                                if self.locals[out_l].ty.pointee() == Some(&Ty::Void) {
                                    self.jni_prov.out_void_locals.insert(out_l, origin);
                                } else if self.locals[out_l].ty.is_jni_env_ptr() {
                                    self.jni_prov.env_locals.insert(out_l, origin);
                                }
                            }
                        }
                    }
                }
                VtableSlotKind::Generic => {}
            }
        }

        let stub_sym = if vs.is_variadic {
            Self::monomorphized_stub_name(
                &rule.stub_name,
                &param_tys[fixed_count + generic_prefix_len..],
            )
        } else {
            rule.stub_name.clone()
        };
        let param_non_null = Self::normalize_param_non_null(param_non_null);
        let stub_sig = Signature {
            params: param_tys,
            ret: ret_ty.clone(),
            abi_cxx: self.shared.cxx && !param_non_null.is_empty(),
            param_non_null,
        };
        self.register_lifted_stub(stub_sym.clone(), stub_sig)?;
        let next = self.new_block();
        let (dst, result) = if ret_ty != Ty::Void && want_value {
            let t = self.new_temp(ret_ty.clone());
            (
                Some((Place::local(t), ret_ty.clone())),
                Some(Expr::ReadPlace(Place::local(t), ret_ty)),
            )
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(stub_sym, vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    fn lift_tls_env_getter(
        &mut self,
        sym: &str,
        stub_name: &str,
        args: &[RawExpr],
        param_is_ref: &[bool],
        ret_ty: Ty,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        if self.shared.is_definition_map.get(sym).copied().unwrap_or(false) {
            return unsupported(format!(
                "TLS JNIEnv* getter `{sym}` must be an external declaration"
            ));
        }
        let decl_sig = self.shared.sig(sym)?;
        if decl_sig.is_variadic || decl_sig.params.len() != args.len() || decl_sig.ret != ret_ty {
            return malformed(format!("TLS JNIEnv* getter `{sym}` signature mismatch"));
        }
        let decl_params = decl_sig.params.clone();
        if !ret_ty.is_jni_env_ptr() {
            return unsupported(format!(
                "TLS JNIEnv* getter `{stub_name}` must return JNIEnv*, got {ret_ty:?}"
            ));
        }
        let mut vals = Vec::with_capacity(args.len());
        let mut param_tys = Vec::with_capacity(args.len());
        let mut param_non_null = Vec::with_capacity(args.len());
        for (i, (a, pt)) in args.iter().zip(&decl_params).enumerate() {
            if param_is_ref.get(i).copied().unwrap_or(false) {
                let addr = self.bind_ref_expr(pt, a, "TLS getter reference argument")?;
                self.check_jni_call_arg(stub_name, pt, &addr)?;
                vals.push(addr);
                param_tys.push(pt.clone());
                param_non_null.push(true);
            } else {
                let (v, ty) = self.lower_lifted_arg(a, false, false)?;
                expect_same("TLS getter argument", &ty, pt)?;
                self.check_jni_call_arg(stub_name, &ty, &v)?;
                vals.push(v);
                param_tys.push(ty);
                param_non_null.push(false);
            }
        }
        let param_non_null = Self::normalize_param_non_null(param_non_null);
        self.register_lifted_stub(
            stub_name.to_owned(),
            Signature {
                params: param_tys,
                ret: ret_ty.clone(),
                abi_cxx: self.shared.cxx && !param_non_null.is_empty(),
                param_non_null,
            },
        )?;
        let next = self.new_block();
        let (dst, result) = if want_value {
            let t = self.new_temp(ret_ty.clone());
            self.jni_prov.env_locals.insert(t, JniEnvOrigin::ThreadLocalCache);
            (
                Some((Place::local(t), ret_ty.clone())),
                Some(Expr::ReadPlace(Place::local(t), ret_ty)),
            )
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(stub_name.to_owned(), vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    fn resolve_lazy_get_kind(&self, sym: &str, kind: LazyGetKind) -> Result<LazyGetKind> {
        let is_method = match kind {
            LazyGetKind::MethodId
            | LazyGetKind::StaticMethodId
            | LazyGetKind::FieldId
            | LazyGetKind::StaticFieldId => return Ok(kind),
            LazyGetKind::TemplatedMethodId => true,
            LazyGetKind::TemplatedFieldId => false,
        };
        let from_targs = if let Some(targs) = self.shared.template_args.get(sym) {
            let inner =
                targs.trim().strip_prefix('<').and_then(|s| s.strip_suffix('>')).unwrap_or("");
            let first = inner.split(',').next().map(str::trim).unwrap_or("");
            let is_static = first == "TYPE_STATIC"
                || first.ends_with("::TYPE_STATIC")
                || (first.starts_with('(') && first.ends_with("::Type)0"));
            let is_instance = first == "TYPE_INSTANCE"
                || first.ends_with("::TYPE_INSTANCE")
                || (first.starts_with('(') && first.ends_with("::Type)1"));
            match (is_static, is_instance) {
                (true, false) => Some(true),
                (false, true) => Some(false),
                _ => {
                    return unsupported(format!(
                        "templated LazyGet helper `{sym}` has unrecognized template_args `{targs}`"
                    ));
                }
            }
        } else {
            None
        };
        let has_mangled_static = sym.contains("4TypeE0E");
        let has_mangled_instance = sym.contains("4TypeE1E");
        let from_mangled = match (has_mangled_static, has_mangled_instance) {
            (true, false) => Some(true),
            (false, true) => Some(false),
            (true, true) => {
                return unsupported(format!(
                    "templated LazyGet helper `{sym}` has ambiguous static/instance mangling"
                ));
            }
            (false, false) => None,
        };
        let is_static = match (from_targs, from_mangled) {
            (Some(a), Some(b)) if a != b => {
                return unsupported(format!(
                    "templated LazyGet helper `{sym}` template_args disagrees with mangled symbol"
                ));
            }
            (Some(a), _) | (None, Some(a)) => a,
            (None, None) => {
                return unsupported(format!(
                    "templated LazyGet helper `{sym}` cannot determine TYPE_STATIC vs TYPE_INSTANCE"
                ));
            }
        };
        Ok(match (is_method, is_static) {
            (true, true) => LazyGetKind::StaticMethodId,
            (true, false) => LazyGetKind::MethodId,
            (false, true) => LazyGetKind::StaticFieldId,
            (false, false) => LazyGetKind::FieldId,
        })
    }

    fn fnv1a_pair(name: &str, desc: &str) -> u64 {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        let encoded = format!("{}:{name}:{}:{desc}", name.len(), desc.len());
        for b in encoded.as_bytes() {
            hash ^= u64::from(*b);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        hash
    }

    fn lift_lazy_get_call(
        &mut self,
        sym: &str,
        kind: LazyGetKind,
        args: &[RawExpr],
        param_is_ref: &[bool],
        ret_ty: Ty,
        want_value: bool,
    ) -> Result<Option<Expr>> {
        if self.shared.is_definition_map.get(sym).copied().unwrap_or(false) {
            return unsupported(format!("LazyGet helper `{sym}` must be an external declaration"));
        }
        let resolved_kind = self.resolve_lazy_get_kind(sym, kind)?;
        let Some(stub_prefix) = resolved_kind.stub_prefix() else {
            return unsupported(format!("LazyGet helper `{sym}` has unresolved kind"));
        };
        let decl_sig = self.shared.sig(sym)?;
        if decl_sig.is_variadic
            || decl_sig.params.len() != args.len()
            || decl_sig.ret != ret_ty
            || param_is_ref.iter().any(|&r| r)
        {
            return malformed(format!("LazyGet helper `{sym}` signature mismatch"));
        }
        let decl_params = decl_sig.params.clone();
        if args.len() != 4 && args.len() != 5 {
            return unsupported(format!(
                "LazyGet helper expects 4 or 5 arguments, got {}",
                args.len()
            ));
        }
        let (env_v, env_ty) = self.lower_lifted_arg(&args[0], false, false)?;
        expect_same("LazyGet env argument", &env_ty, &decl_params[0])?;
        if self.shared.vtable_config.jni_provenance
            && (!env_ty.is_jni_env_ptr() || self.ir_expr_jni_env_origin(&env_v).is_none())
        {
            return unsupported("LazyGet helper called on untracked JNIEnv*");
        }
        let mut vals = vec![env_v];
        let mut param_tys = vec![env_ty];
        let (name_idx, desc_idx, slot_idx) = if args.len() == 5 {
            let (cls_v, cls_ty) = self.lower_lifted_arg(&args[1], false, false)?;
            expect_same("LazyGet class argument", &cls_ty, &decl_params[1])?;
            self.check_jni_call_arg(sym, &cls_ty, &cls_v)?;
            vals.push(cls_v);
            param_tys.push(cls_ty);
            (2, 3, 4)
        } else {
            (1, 2, 3)
        };
        let name_ty = self.ty(&args[name_idx].ty)?;
        expect_same("LazyGet name argument", &name_ty, &decl_params[name_idx])?;
        let desc_ty = self.ty(&args[desc_idx].ty)?;
        expect_same("LazyGet descriptor argument", &desc_ty, &decl_params[desc_idx])?;
        let slot_ty = self.ty(&args[slot_idx].ty)?;
        expect_same("LazyGet slot argument", &slot_ty, &decl_params[slot_idx])?;
        if self.shared.vtable_config.jni_provenance
            && self.ty_points_to_jni_handle_or_raii(&slot_ty)
        {
            return unsupported("LazyGet slot cannot alias JNIEnv*/JavaVM* or JNI RAII wrapper");
        }
        {
            let mut cur = strip_parens(&args[slot_idx]);
            loop {
                let next = match &cur.kind {
                    RawExprKind::Cast {
                        kind: CastKind::Noop | CastKind::ArrayToPointerDecay,
                        sub,
                    } => Some(sub.as_ref()),
                    RawExprKind::Cast { kind: CastKind::PointerCast | CastKind::BitCast, sub }
                        if matches!(
                            &cur.ty,
                            RawType::Ptr { pointee, .. } if matches!(pointee.as_ref(), RawType::Void)
                        ) =>
                    {
                        Some(sub.as_ref())
                    }
                    _ => None,
                };
                let Some(sub) = next else {
                    break;
                };
                let outer_t = self.ty(&cur.ty)?;
                let inner_t = self.ty(&sub.ty)?;
                if self.shared.vtable_config.jni_provenance {
                    self.check_jni_ptr_cast(&inner_t, &outer_t)?;
                }
                cur = strip_parens(sub);
            }
        }
        let (Some(name_str), Some(desc_str)) =
            (self.extract_const_cstr(&args[name_idx])?, self.extract_const_cstr(&args[desc_idx])?)
        else {
            return unsupported(
                "LazyGet helper requires constant UTF-8 name and descriptor strings",
            );
        };
        let Some(slot_sym) = Self::extract_global_symbol(&args[slot_idx], true) else {
            return unsupported(
                "LazyGet helper requires the address of a static cache slot global",
            );
        };
        let meta = (resolved_kind, name_str.to_owned(), desc_str.to_owned());
        match self.shared.lazy_get_slots.get(slot_sym) {
            Some(prev) if prev != &meta => {
                return unsupported(format!(
                    "LazyGet cache slot `{slot_sym}` used with conflicting lookup metadata"
                ));
            }
            Some(_) => {}
            None => {
                self.shared.lazy_get_slots.insert(slot_sym.to_owned(), meta);
            }
        }
        let meta_hash = Self::fnv1a_pair(name_str, desc_str);
        let stub_sym = format!("{stub_prefix}{slot_sym}::{meta_hash:016x}");
        let stub_meta =
            (slot_sym.to_owned(), resolved_kind, name_str.to_owned(), desc_str.to_owned());
        match self.shared.lazy_get_stub_meta.get(&stub_sym) {
            Some(prev) if prev != &stub_meta => {
                return unsupported(format!("LazyGet stub hash collision for `{stub_sym}`"));
            }
            Some(_) => {}
            None => {
                self.shared.lazy_get_stub_meta.insert(stub_sym.clone(), stub_meta);
            }
        }
        self.register_lifted_stub(stub_sym.clone(), Signature::c(param_tys, ret_ty.clone()))?;
        let next = self.new_block();
        let (dst, result) = if ret_ty != Ty::Void && want_value {
            let t = self.new_temp(ret_ty.clone());
            (
                Some((Place::local(t), ret_ty.clone())),
                Some(Expr::ReadPlace(Place::local(t), ret_ty)),
            )
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(stub_sym, vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    fn lift_direct_variadic_call(
        &mut self,
        sym: &str,
        rule: &DirectVariadicRule,
        implicit_object: Option<(&RawExpr, bool)>,
        args: &[RawExpr],
        param_is_ref: &[bool],
        want_value: bool,
    ) -> Result<Option<Expr>> {
        if self.shared.is_definition_map.get(sym).copied().unwrap_or(false) {
            return unsupported(format!("call to defined variadic function `{sym}`"));
        }
        let (fixed_params, ret_ty, decl_abi_cxx) = {
            let s = self.shared.sig(sym)?;
            (s.params.clone(), s.ret.clone(), s.abi_cxx)
        };
        self.check_lifted_abi_ty(&ret_ty, &format!("variadic call `{sym}` return"))?;
        let offset = usize::from(implicit_object.is_some());
        if fixed_params.len() < offset || args.len() + offset < fixed_params.len() {
            return malformed(format!(
                "variadic call to `{sym}` with {} args, fewer than {} fixed params",
                args.len() + offset,
                fixed_params.len()
            ));
        }
        let fixed_arg_count = fixed_params.len() - offset;
        let mut vals = Vec::with_capacity(args.len() + offset);
        let mut param_tys = Vec::with_capacity(args.len() + offset);
        let mut param_non_null = Vec::with_capacity(args.len() + offset);
        if let Some((obj, implicit_object_is_ptr)) = implicit_object {
            let this_ty = fixed_params[0].clone();
            let ov = if implicit_object_is_ptr {
                let oty = self.ty(&obj.ty)?;
                expect_same("member call receiver", &oty, &this_ty)?;
                self.rvalue(obj)?
            } else {
                self.bind_ref_expr(&this_ty, obj, &format!("member call `{sym}` receiver"))?
            };
            if rule.requires_jni_env_arg0 {
                // Enforce C++ `this` non-null UB via an explicit branch guard
                // while keeping the shared `jni::Call*` stub signature
                // identical to C vtable calls (`(*env)->Call*`).
                if implicit_object_is_ptr {
                    let origin = self.ir_expr_jni_env_origin(&ov);
                    let t = self.materialize(this_ty.clone(), ov);
                    if let Some(o) = origin {
                        self.jni_prov.env_locals.insert(t, o);
                    }
                    let guarded = Expr::ReadPlace(Place::local(t), this_ty.clone());
                    self.emit_vtable_non_null_guard(guarded.clone(), this_ty.clone())?;
                    vals.push(guarded);
                } else {
                    vals.push(ov);
                }
                param_non_null.push(false);
            } else {
                self.check_jni_call_arg(sym, &this_ty, &ov)?;
                vals.push(ov);
                param_non_null.push(true);
            }
            param_tys.push(this_ty);
        }
        for (i, a) in args.iter().enumerate() {
            if i < fixed_arg_count {
                let pt = &fixed_params[offset + i];
                if param_is_ref.get(i).copied().unwrap_or(false) {
                    let addr = self.bind_ref_expr(pt, a, "reference argument")?;
                    self.check_jni_call_arg(sym, pt, &addr)?;
                    vals.push(addr);
                    param_tys.push(pt.clone());
                    param_non_null.push(true);
                } else {
                    let (v, aty) = self.lower_lifted_arg(a, rule.allow_const_cstr, false)?;
                    expect_same("call argument", &aty, pt)?;
                    self.check_lifted_abi_ty(&aty, &format!("variadic call `{sym}` arg {i}"))?;
                    if !(rule.requires_jni_env_arg0 && offset == 0 && i == 0) {
                        self.check_jni_call_arg(sym, &aty, &v)?;
                    }
                    vals.push(v);
                    param_tys.push(aty);
                    param_non_null.push(false);
                }
            } else {
                let (v, aty) = self.lower_lifted_arg(a, rule.allow_const_cstr, true)?;
                self.check_lifted_abi_ty(&aty, &format!("variadic call `{sym}` vararg {i}"))?;
                self.check_jni_call_arg(sym, &aty, &v)?;
                vals.push(v);
                param_tys.push(aty);
                param_non_null.push(false);
            }
        }
        if rule.requires_jni_env_arg0
            && self.shared.vtable_config.jni_provenance
            && (param_tys.is_empty()
                || !param_tys[0].is_jni_env_ptr()
                || self.ir_expr_jni_env_origin(&vals[0]).is_none())
        {
            return unsupported(format!(
                "variadic JNI call `{sym}` requires tracked JNIEnv* receiver"
            ));
        }
        let stub_sym =
            Self::monomorphized_stub_name(&rule.stub_name, &param_tys[fixed_params.len()..]);
        let param_non_null = Self::normalize_param_non_null(param_non_null);
        let abi_cxx = if rule.requires_jni_env_arg0 {
            self.shared.cxx && !param_non_null.is_empty()
        } else {
            decl_abi_cxx
        };
        self.register_lifted_stub(
            stub_sym.clone(),
            Signature { params: param_tys, ret: ret_ty.clone(), abi_cxx, param_non_null },
        )?;
        let next = self.new_block();
        let (dst, result) = if ret_ty != Ty::Void && want_value {
            let t = self.new_temp(ret_ty.clone());
            (
                Some((Place::local(t), ret_ty.clone())),
                Some(Expr::ReadPlace(Place::local(t), ret_ty)),
            )
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(stub_sym, vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    fn call(&mut self, e: &RawExpr, want_value: bool) -> Result<Option<Expr>> {
        let RawExprKind::Call {
            callee_symbol: callee,
            args,
            is_indirect,
            is_builtin,
            implicit_object,
            implicit_object_is_ptr,
            is_virtual,
            param_is_ref,
            returns_ref,
            trivial_assign,
            vtable_slot,
            ..
        } = &e.kind
        else {
            return malformed("internal: call() on non-call");
        };
        let (is_indirect, is_builtin) = (*is_indirect, *is_builtin);
        if is_indirect {
            if let Some(vs) = vtable_slot {
                return self.lift_vtable_call(e, vs, args, param_is_ref, *returns_ref, want_value);
            }
            return unsupported("indirect call through a function pointer");
        }
        let sym = match callee {
            Some(s) => s.clone(),
            None => return unsupported("indirect call through a function pointer"),
        };
        if *is_virtual {
            return unsupported(format!("virtual call to `{sym}` (Rung 2)"));
        }
        if !is_builtin && !*trivial_assign {
            if implicit_object.is_none() {
                if let Some(tls_stub) = self
                    .shared
                    .lookup_by_fn_name(&self.shared.vtable_config.tls_env_getters, &sym)
                    .cloned()
                {
                    let ret_ty = self.ty(&e.ty)?;
                    return self.lift_tls_env_getter(
                        &sym,
                        &tls_stub,
                        args,
                        param_is_ref,
                        ret_ty,
                        want_value,
                    );
                }
                if let Some(&lazy_kind) =
                    self.shared.lookup_by_fn_name(&self.shared.vtable_config.lazy_get_helpers, &sym)
                {
                    let ret_ty = self.ty(&e.ty)?;
                    return self.lift_lazy_get_call(
                        &sym,
                        lazy_kind,
                        args,
                        param_is_ref,
                        ret_ty,
                        want_value,
                    );
                }
            }
            if let Some(vrule) = self
                .shared
                .lookup_by_fn_name(&self.shared.vtable_config.direct_variadics, &sym)
                .cloned()
            {
                if self.shared.sig(&sym).is_ok_and(|s| s.is_variadic) {
                    return self.lift_direct_variadic_call(
                        &sym,
                        &vrule,
                        implicit_object.as_deref().map(|o| (o, *implicit_object_is_ptr)),
                        args,
                        param_is_ref,
                        want_value,
                    );
                }
            }
        }
        if *trivial_assign {
            // A trivial copy/move assignment operator copies the object
            // representation. Pin the destination place first so overwriting a
            // pointer traversed to reach it (e.g., `((*a.self) = b).v`) cannot
            // retarget the returned reference.
            let obj = match (implicit_object, args.as_slice()) {
                (Some(o), [_]) if !*implicit_object_is_ptr => o,
                _ => return malformed(format!("trivial assignment `{sym}` without an object")),
            };
            let (op, oty) = self.place(obj)?;
            let op = self.pin_place(op)?;
            let (sp, sty) = self.place(&args[0])?;
            expect_same("trivial assignment", &sty, &oty)?;
            let rhs = Expr::ReadPlace(sp, sty);
            self.record_jni_store(&op, &oty, &rhs)?;
            self.emit(Stmt::Assign(op.clone(), oty.clone(), rhs));
            return Ok((want_value && *returns_ref).then(|| Expr::AddrOf(op, ptr_to(&oty))));
        }
        if is_builtin {
            if sym == "__builtin_expect" && args.len() == 2 && is_pure_int_const(&args[1]) {
                // `__builtin_expect(e, c)` evaluates to `e`; `c` is a pure
                // hint.
                return Ok(Some(self.rvalue(&args[0])?));
            }
            if self.shared.cxx
                && implicit_object.is_none()
                && args.len() == 1
                && param_is_ref.as_slice() == [true]
            {
                if is_cxx_addressof_builtin(&sym) && !*returns_ref {
                    let rty = self.ty(&e.ty)?;
                    let addr = self.bind_ref_expr(&rty, &args[0], &format!("`{sym}`"))?;
                    if want_value {
                        return Ok(Some(addr));
                    }
                    // Keep the `AddrOf` evaluation so null, misaligned, or
                    // out-of-bounds reference-binding checks still run when
                    // the result is discarded.
                    self.materialize(rty, addr);
                    return Ok(None);
                }
                if is_cxx_ref_cast_builtin(&sym) && *returns_ref && !want_value {
                    let (p, pty) = self.place(&args[0])?;
                    if matches!(p.projs.last(), Some(Proj::Bitfield(..))) {
                        return malformed(format!(
                            "reference cast builtin `{sym}` bound directly to a bit-field"
                        ));
                    }
                    let ety = self.ty(&e.ty)?;
                    let (p, ety) = self.retype_lvalue_place(
                        p,
                        pty,
                        ety,
                        &format!("reference cast builtin `{sym}`"),
                    )?;
                    let rty = ptr_to(&ety);
                    self.materialize(rty.clone(), Expr::AddrOf(p, rty));
                    return Ok(None);
                }
            }
            return unsupported(format!("compiler builtin `{sym}`"));
        }
        let (this_ty, ret) = {
            let s = self.shared.sig(&sym)?;
            (s.params.first().cloned(), s.ret.clone())
        };
        let mut vals = Vec::with_capacity(args.len() + 1);
        if let Some(obj) = implicit_object {
            let this_ty = match this_ty {
                Some(t) => t,
                None => return malformed(format!("member call to `{sym}` without `this`")),
            };
            let raii_rid = if self.shared.vtable_config.jni_provenance {
                match this_ty.pointee() {
                    Some(Ty::Record(rid)) if self.shared.record_has_jni_env_field(rid) => {
                        Some(rid.clone())
                    }
                    Some(Ty::Record(rid)) if self.shared.record_contains_jni_env(rid) => {
                        return unsupported(format!(
                            "calling method `{sym}` on nested/derived JNIEnv*-holding wrapper `{rid}` is forbidden"
                        ));
                    }
                    _ => None,
                }
            } else {
                None
            };
            if let Some(rid) = raii_rid {
                let recv = if *implicit_object_is_ptr {
                    if matches!(strip_parens(obj).kind, RawExprKind::CxxThis) && self.has_this {
                        self.verify_raii_local_receiver(1, &rid, &sym)?;
                        self.rvalue(obj)?
                    } else {
                        return unsupported(format!(
                            "calling `{sym}` on JNI RAII wrapper `{rid}` through non-stack pointer is forbidden"
                        ));
                    }
                } else {
                    let (op, oty) = self.place(obj)?;
                    if !op.projs.is_empty() {
                        return unsupported(format!(
                            "calling `{sym}` on non-local JNI RAII wrapper `{rid}` is forbidden"
                        ));
                    }
                    if this_ty.pointee() != Some(&oty) {
                        return malformed(format!(
                            "member call `{sym}` receiver bound to {oty:?} (expected {this_ty:?})"
                        ));
                    }
                    self.verify_raii_local_receiver(op.base, &rid, &sym)?;
                    Expr::AddrOf(op, this_ty.clone())
                };
                vals.push(recv);
            } else {
                let recv = if *implicit_object_is_ptr {
                    self.rvalue(obj)?
                } else {
                    self.bind_ref_expr(&this_ty, obj, &format!("member call `{sym}` receiver"))?
                };
                self.check_jni_call_arg(&sym, &this_ty, &recv)?;
                vals.push(recv);
            }
        }
        let offset = usize::from(implicit_object.is_some());
        vals.extend(self.call_args(&sym, args, param_is_ref, offset)?);
        let next = self.new_block();
        // `t` is a compiler-internal SSA return-value holder whose address is
        // never taken; it has no `StorageLive`/`StorageDead`, so keeping it
        // non-const avoids false UB if the call re-executes in a loop. Any C++
        // `const` object initialized or materialized from the call result
        // (`Decl`, `MaterializeTemporary`, `BindTemporary`) gets its own
        // `is_const` local with paired `StorageLive`/`StorageDead`.
        let (dst, result) = if ret != Ty::Void && want_value {
            let t = self.new_temp(ret.clone());
            (Some((Place::local(t), ret.clone())), Some(Expr::ReadPlace(Place::local(t), ret)))
        } else {
            (None, None)
        };
        self.terminate(Terminator::Call(sym, vals, dst, next))?;
        self.cur = next;
        Ok(result)
    }

    /// Evaluates `e` for its side effects only.
    fn discard(&mut self, e: &RawExpr) -> Result<()> {
        match &e.kind {
            RawExprKind::Paren { sub } | RawExprKind::Cast { kind: CastKind::ToVoid, sub } => {
                self.discard(sub)
            }
            RawExprKind::Binary { op: BinaryOp::Assign, lhs, rhs, .. } => {
                self.assign(lhs, rhs, false).map(|_| ())
            }
            RawExprKind::Binary { op: BinaryOp::CompoundAssign(a), lhs, rhs, compute_tys } => {
                self.compound_assign(*a, lhs, rhs, compute_tys.as_ref(), false).map(|_| ())
            }
            RawExprKind::Binary { op: BinaryOp::Comma, lhs, rhs, .. } => {
                self.discard(lhs)?;
                self.discard(rhs)
            }
            RawExprKind::Binary {
                op: op @ (BinaryOp::LogAnd | BinaryOp::LogOr), lhs, rhs, ..
            } => {
                let (rhs_bb, join) = (self.new_block(), self.new_block());
                if *op == BinaryOp::LogAnd {
                    self.lower_branch(lhs, rhs_bb, join)?;
                } else {
                    self.lower_branch(lhs, join, rhs_bb)?;
                }
                let before = self.jni_prov.clone();
                self.cur = rhs_bb;
                self.dead_cur = false;
                self.cond_depth += 1;
                self.discard(rhs)?;
                self.cond_depth -= 1;
                self.terminate(Terminator::Goto(join))?;
                self.jni_prov.intersect_join(&before);
                self.cur = join;
                self.dead_cur = false;
                Ok(())
            }
            RawExprKind::Unary {
                op: op @ (UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec),
                sub,
            } => self.incdec(*op, sub, false).map(|_| ()),
            RawExprKind::Call { .. } => self.call(e, false).map(|_| ()),
            RawExprKind::ExprWithCleanups { sub } => self.discard(sub),
            // `void()` (for example, what a disabled assertion macro expands
            // to) does nothing.
            RawExprKind::ImplicitValueInit if e.ty == RawType::Void => Ok(()),
            RawExprKind::BindTemporary { .. }
            | RawExprKind::Construct { .. }
            | RawExprKind::InitList { .. }
            | RawExprKind::CompoundLiteral { is_file_scope: false, .. }
                if self.shared.cxx && !e.is_lvalue =>
            {
                self.materialize_temp(e, expr_is_const(e), false, None).map(|_| ())
            }
            RawExprKind::Cast { kind: CastKind::Noop | CastKind::ConstructorConversion, sub }
                if self.shared.cxx && !e.is_lvalue && matches!(self.ty(&e.ty)?, Ty::Record(_)) =>
            {
                self.materialize_temp(sub, e.is_const || expr_is_const(sub), false, None)
                    .map(|_| ())
            }
            RawExprKind::Conditional { cond, then_expr, else_expr } => {
                let (tb, fb, join) = (self.new_block(), self.new_block(), self.new_block());
                self.lower_branch(cond, tb, fb)?;
                let before = self.jni_prov.clone();
                let mut arm_states = Vec::with_capacity(2);
                for (bb, arm) in [(tb, then_expr), (fb, else_expr)] {
                    self.cur = bb;
                    self.dead_cur = false;
                    self.jni_prov = before.clone();
                    self.cond_depth += 1;
                    self.discard(arm)?;
                    self.cond_depth -= 1;
                    self.terminate(Terminator::Goto(join))?;
                    arm_states.push(self.jni_prov.clone());
                }
                self.jni_prov = arm_states.remove(0);
                self.jni_prov.intersect_join(&arm_states[0]);
                self.cur = join;
                self.dead_cur = false;
                Ok(())
            }
            _ if e.is_lvalue => self.place(e).map(|_| ()),
            _ => {
                // Keep the evaluation (and any undefined behavior it has).
                let ty = self.ty(&e.ty)?;
                if ty == Ty::Void {
                    return malformed("discarded void expression without effects");
                }
                let v = self.rvalue(e)?;
                self.materialize(ty, v);
                Ok(())
            }
        }
    }

    // ----------------------------- statements -----------------------------

    fn label_block(&mut self, label: &str) -> usize {
        if let Some(b) = self.labels.get(label) {
            return *b;
        }
        let b = self.new_block();
        self.labels.insert(label.to_owned(), b);
        b
    }

    fn lower_cond_branch(&mut self, cond: &RawExpr, t: usize, f: usize) -> Result<()> {
        self.begin_full_expr(cond)?;
        self.in_cond = true;
        let res = self.lower_branch(cond, t, f);
        self.in_cond = false;
        res?;
        self.no_cond_temps()
    }

    /// Lowers a selection or iteration substatement, which forms its own block
    /// scope even without `{ ... }` braces (C11 6.8.4p3, 6.8.5p5; C++20
    /// [stmt.select]p1, [stmt.iter]p1).
    fn scoped_stmt(&mut self, s: &RawStmt) -> Result<()> {
        if matches!(s, RawStmt::Compound(_)) {
            self.stmt(s)
        } else {
            self.push_scope();
            self.stmt(s)?;
            let scope = self.pop_scope();
            self.cleanup(scope)
        }
    }

    fn stmt(&mut self, s: &RawStmt) -> Result<()> {
        match s {
            RawStmt::Compound(v) => {
                // Leaving a block ends the lifetimes of its locals (C11
                // 6.2.4p6), so a block re-entered on every loop iteration
                // reuses rather than accumulates their storage.
                self.push_scope();
                for s in v {
                    self.stmt(s)?;
                }
                let scope = self.pop_scope();
                self.cleanup(scope)
            }
            RawStmt::DeclGroup(v) => {
                for s in v {
                    self.stmt(s)?;
                }
                Ok(())
            }
            RawStmt::Decl { var_id, is_static_const: true, .. } => {
                // Hoisted to the start of the body by `hoist_static_const`.
                if self.var_map.contains_key(var_id) {
                    Ok(())
                } else {
                    malformed(format!("static local #{var_id} was not hoisted"))
                }
            }
            RawStmt::Decl {
                var_id,
                name,
                ty,
                init,
                is_const,
                is_ref,
                dtor_symbol,
                is_nrvo,
                ..
            } if self.shared.cxx => {
                let lt = self.ty(ty)?;
                if lt == Ty::Void {
                    return malformed(format!("local `{name}` of void type"));
                }
                let ty_dtor = if *is_ref { None } else { self.ty_dtor(&lt)? };
                let dtor = match dtor_symbol {
                    Some(d) => Some(checked_dtor(d)?),
                    None => ty_dtor,
                };
                if *is_const && raw_type_has_mutable(ty, self.shared.mutable_records) {
                    return unsupported(format!("const local `{name}` has a `mutable` subobject"));
                }
                if *is_const && dtor.is_some() {
                    return unsupported(format!(
                        "const local `{name}` has a non-trivial destructor"
                    ));
                }
                if *is_nrvo && dtor.is_some() {
                    return unsupported(format!(
                        "named-return-value local `{name}` with a non-trivial destructor"
                    ));
                }
                self.locals.push(LocalDecl {
                    ty: lt.clone(),
                    is_param: false,
                    is_const: *is_const,
                    debug_name: name.clone(),
                });
                let l = self.locals.len() - 1;
                if self.var_map.insert(*var_id, l).is_some() {
                    return malformed(format!("local #{var_id} declared twice"));
                }
                if self.shared.vtable_config.jni_provenance
                    && self.jni_aliased_vars.contains(var_id)
                {
                    self.jni_prov.aliased_locals.insert(l);
                    self.jni_entry_immutable.aliased_locals.insert(l);
                    if self.ty_contains_jni_handle_or_raii(&lt) {
                        self.jni_prov.mark_escaped(l);
                        self.jni_entry_immutable.mark_escaped(l);
                    }
                }
                self.emit(Stmt::StorageLive(l));
                match init {
                    Some(init) => {
                        self.begin_full_expr(init)?;
                        if *is_ref {
                            let addr =
                                self.bind_ref_expr(&lt, init, &format!("reference `{name}`"))?;
                            self.emit(Stmt::Assign(Place::local(l), lt, addr));
                        } else {
                            self.init_into(Place::local(l), &lt, init)?;
                        }
                        self.end_full_expr()?;
                    }
                    None if *is_ref => {
                        return malformed(format!("reference `{name}` without initializer"))
                    }
                    None => {}
                }
                // The object's lifetime (and destructor obligation) starts
                // once it is initialized.
                self.register(l, dtor);
                Ok(())
            }
            RawStmt::Decl { var_id, name, ty, init, is_const, .. } => {
                let lt = self.ty(ty)?;
                if lt == Ty::Void {
                    return malformed(format!("local `{name}` of void type"));
                }
                if self.escaped.contains(var_id) && !self.top_level_vars.contains(var_id) {
                    return unsupported(format!(
                        "address-taken local `{name}` declared in a nested scope"
                    ));
                }
                self.locals.push(LocalDecl {
                    ty: lt.clone(),
                    is_param: false,
                    is_const: *is_const,
                    debug_name: name.clone(),
                });
                let l = self.locals.len() - 1;
                if self.var_map.insert(*var_id, l).is_some() {
                    return malformed(format!("local #{var_id} declared twice"));
                }
                if self.shared.vtable_config.jni_provenance
                    && self.jni_aliased_vars.contains(var_id)
                {
                    self.jni_prov.aliased_locals.insert(l);
                    self.jni_entry_immutable.aliased_locals.insert(l);
                    if self.ty_contains_jni_handle_or_raii(&lt) {
                        self.jni_prov.mark_escaped(l);
                        self.jni_entry_immutable.mark_escaped(l);
                    }
                }
                self.emit(Stmt::StorageLive(l));
                if let Some(init) = init {
                    self.begin_full_expr(init)?;
                    self.init_into(Place::local(l), &lt, init)?;
                    self.end_full_expr()?;
                }
                self.register(l, None);
                Ok(())
            }
            RawStmt::Expr(e) => {
                self.begin_full_expr(e)?;
                self.discard(e)?;
                self.end_full_expr()
            }
            RawStmt::If { cond, then_branch, else_branch } => {
                let tb = self.new_block();
                let join = self.new_block();
                let fb = if else_branch.is_some() { self.new_block() } else { join };
                self.lower_cond_branch(cond, tb, fb)?;
                let before = self.jni_prov.clone();
                self.cur = tb;
                self.dead_cur = false;
                self.scoped_stmt(then_branch)?;
                let then_alive = !self.dead_cur;
                let then_state = self.jni_prov.clone();
                self.terminate(Terminator::Goto(join))?;
                self.jni_prov = before.clone();
                let (else_alive, else_state) = if let Some(e) = else_branch {
                    self.cur = fb;
                    self.dead_cur = false;
                    self.scoped_stmt(e)?;
                    let alive = !self.dead_cur;
                    let st = self.jni_prov.clone();
                    self.terminate(Terminator::Goto(join))?;
                    (alive, st)
                } else {
                    (true, before)
                };
                match (then_alive, else_alive) {
                    (true, true) => {
                        self.jni_prov = then_state;
                        self.jni_prov.intersect_join(&else_state);
                    }
                    (true, false) => {
                        self.jni_prov = then_state;
                        self.jni_prov.merge_monotone_taints(&else_state);
                    }
                    (false, true) => {
                        self.jni_prov = else_state;
                        self.jni_prov.merge_monotone_taints(&then_state);
                    }
                    (false, false) => {
                        let mut merged = JniProvState::default();
                        merged.merge_monotone_taints(&then_state);
                        merged.merge_monotone_taints(&else_state);
                        self.jni_prov = merged;
                    }
                }
                self.cur = join;
                self.dead_cur = !then_alive && !else_alive;
                Ok(())
            }
            RawStmt::While { cond, body } => {
                if self.shared.vtable_config.jni_provenance {
                    let (mut w, mut esc) = (HashSet::new(), HashSet::new());
                    self.collect_written_and_escaped_locals_expr(cond, &mut w, &mut esc);
                    self.collect_written_and_escaped_locals_stmt(body, &mut w, &mut esc);
                    self.jni_prov.invalidate_locals(&w, &esc);
                    let mut fused = HashSet::new();
                    collect_jni_fused_out_vars_expr(cond, self.shared.vtable_config, &mut fused);
                    collect_jni_fused_out_vars_stmt(body, self.shared.vtable_config, &mut fused);
                    if !fused.is_empty()
                        || !self.jni_prov.may_out_void_locals.is_empty()
                        || !self.jni_fused_out_vars.is_empty()
                    {
                        for &l in &w {
                            if self.locals[l].ty.pointee() == Some(&Ty::Void) {
                                self.jni_prov.may_out_void_locals.insert(l);
                            }
                        }
                    }
                }
                let pre_loop = self.jni_prov.clone();
                let (header, body_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(header))?;
                self.cur = header;
                self.dead_cur = false;
                self.lower_cond_branch(cond, body_bb, exit)?;
                self.cur = body_bb;
                self.dead_cur = false;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(header), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(header))?;
                self.jni_prov.intersect_join(&pre_loop);
                self.cur = exit;
                self.dead_cur = false;
                Ok(())
            }
            RawStmt::DoWhile { body, cond } => {
                if self.shared.vtable_config.jni_provenance {
                    let (mut w, mut esc) = (HashSet::new(), HashSet::new());
                    self.collect_written_and_escaped_locals_stmt(body, &mut w, &mut esc);
                    self.collect_written_and_escaped_locals_expr(cond, &mut w, &mut esc);
                    self.jni_prov.invalidate_locals(&w, &esc);
                    let mut fused = HashSet::new();
                    collect_jni_fused_out_vars_stmt(body, self.shared.vtable_config, &mut fused);
                    collect_jni_fused_out_vars_expr(cond, self.shared.vtable_config, &mut fused);
                    if !fused.is_empty()
                        || !self.jni_prov.may_out_void_locals.is_empty()
                        || !self.jni_fused_out_vars.is_empty()
                    {
                        for &l in &w {
                            if self.locals[l].ty.pointee() == Some(&Ty::Void) {
                                self.jni_prov.may_out_void_locals.insert(l);
                            }
                        }
                    }
                }
                let pre_loop = self.jni_prov.clone();
                let (body_bb, cond_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(body_bb))?;
                self.cur = body_bb;
                self.dead_cur = false;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(cond_bb), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(cond_bb))?;
                self.jni_prov.intersect_join(&pre_loop);
                self.cur = cond_bb;
                self.dead_cur = false;
                self.lower_cond_branch(cond, body_bb, exit)?;
                self.jni_prov.intersect_join(&pre_loop);
                self.cur = exit;
                self.dead_cur = false;
                Ok(())
            }
            RawStmt::For { init, cond, inc, body } => {
                // The init-statement's variables live until the loop ends.
                self.push_scope();
                if let Some(i) = init {
                    self.stmt(i)?;
                }
                if self.shared.vtable_config.jni_provenance {
                    let (mut w, mut esc) = (HashSet::new(), HashSet::new());
                    let mut fused = HashSet::new();
                    if let Some(c) = cond {
                        self.collect_written_and_escaped_locals_expr(c, &mut w, &mut esc);
                        collect_jni_fused_out_vars_expr(c, self.shared.vtable_config, &mut fused);
                    }
                    if let Some(i) = inc {
                        self.collect_written_and_escaped_locals_expr(i, &mut w, &mut esc);
                        collect_jni_fused_out_vars_expr(i, self.shared.vtable_config, &mut fused);
                    }
                    self.collect_written_and_escaped_locals_stmt(body, &mut w, &mut esc);
                    collect_jni_fused_out_vars_stmt(body, self.shared.vtable_config, &mut fused);
                    self.jni_prov.invalidate_locals(&w, &esc);
                    if !fused.is_empty()
                        || !self.jni_prov.may_out_void_locals.is_empty()
                        || !self.jni_fused_out_vars.is_empty()
                    {
                        for &l in &w {
                            if self.locals[l].ty.pointee() == Some(&Ty::Void) {
                                self.jni_prov.may_out_void_locals.insert(l);
                            }
                        }
                    }
                }
                let pre_loop = self.jni_prov.clone();
                let (header, body_bb, inc_bb, exit) =
                    (self.new_block(), self.new_block(), self.new_block(), self.new_block());
                self.terminate(Terminator::Goto(header))?;
                self.cur = header;
                self.dead_cur = false;
                match cond {
                    Some(c) => self.lower_cond_branch(c, body_bb, exit)?,
                    None => self.terminate(Terminator::Goto(body_bb))?,
                }
                self.cur = body_bb;
                self.dead_cur = false;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: Some(inc_bb), depth });
                self.scoped_stmt(body)?;
                self.targets.pop();
                self.terminate(Terminator::Goto(inc_bb))?;
                self.jni_prov.intersect_join(&pre_loop);
                self.cur = inc_bb;
                self.dead_cur = false;
                if let Some(i) = inc {
                    self.push_scope();
                    self.begin_full_expr(i)?;
                    self.discard(i)?;
                    self.end_full_expr()?;
                    let inc_scope = self.pop_scope();
                    self.cleanup(inc_scope)?;
                }
                self.terminate(Terminator::Goto(header))?;
                self.jni_prov.intersect_join(&pre_loop);
                self.cur = exit;
                self.dead_cur = false;
                let scope = self.pop_scope();
                self.cleanup(scope)
            }
            RawStmt::Switch { cond, body } => {
                self.begin_full_expr(cond)?;
                let cty = self.ty(&cond.ty)?;
                let (w, sg, ch) = match cty.int_parts() {
                    Some(p) => p,
                    None => return malformed("switch on a non-integer"),
                };
                self.in_cond = true;
                let v = self.rvalue(cond);
                self.in_cond = false;
                let v = v?;
                self.no_cond_temps()?;
                let t = self.materialize(cty.clone(), v);
                if self.shared.vtable_config.jni_provenance {
                    let (mut wr, mut esc) = (HashSet::new(), HashSet::new());
                    self.collect_written_and_escaped_locals_stmt(body, &mut wr, &mut esc);
                    self.jni_prov.invalidate_locals(&wr, &esc);
                }
                let pre_switch = self.jni_prov.clone();
                let mut labels = Vec::new();
                collect_case_labels(body, &mut labels);
                let blocks: Vec<usize> = labels.iter().map(|_| self.new_block()).collect();
                let exit = self.new_block();
                let mut default = None;
                for (i, lab) in labels.iter().enumerate() {
                    match lab {
                        None => {
                            if default.replace(blocks[i]).is_some() {
                                return malformed("switch with two default labels");
                            }
                        }
                        Some(val) => {
                            if !int_fits(*val, w, sg) {
                                return malformed(format!("case value {val} does not fit {cty:?}"));
                            }
                            let test = Expr::Binary(
                                BinOp::Eq,
                                Ty::Bool,
                                Box::new(Expr::ReadPlace(Place::local(t), cty.clone())),
                                Box::new(Expr::ConstInt(w, sg, ch, *val)),
                            );
                            let next = self.new_block();
                            self.terminate(Terminator::Branch(test, blocks[i], next))?;
                            self.cur = next;
                        }
                    }
                }
                self.jump(Terminator::Goto(default.unwrap_or(exit)))?;
                let depth = self.scopes.len();
                self.targets.push(Targets { brk: exit, cont: None, depth });
                self.switches.push(SwitchCtx {
                    blocks,
                    labels,
                    next: 0,
                    depth,
                    jni_entry: pre_switch.clone(),
                });
                self.scoped_stmt(body)?;
                let ctx = self.switches.pop().expect("pushed above");
                self.targets.pop();
                if ctx.next != ctx.labels.len() {
                    return malformed("switch case labels visited out of order");
                }
                self.terminate(Terminator::Goto(exit))?;
                self.jni_prov.intersect_join(&pre_switch);
                self.cur = exit;
                self.dead_cur = false;
                Ok(())
            }
            RawStmt::Case { value, sub } => self.case_label(Some(*value), sub),
            RawStmt::Default { sub } => self.case_label(None, sub),
            RawStmt::Break => match self.targets.last() {
                Some(t) => {
                    let (b, depth) = (t.brk, t.depth);
                    self.cleanup_scopes_from(depth)?;
                    self.jump(Terminator::Goto(b))
                }
                None => malformed("`break` outside a loop or switch"),
            },
            RawStmt::Continue => {
                match self.targets.iter().rev().find_map(|t| t.cont.map(|c| (c, t.depth))) {
                    Some((c, depth)) => {
                        self.cleanup_scopes_from(depth)?;
                        self.jump(Terminator::Goto(c))
                    }
                    None => malformed("`continue` outside a loop"),
                }
            }
            RawStmt::Goto { .. }
                if self.scopes.iter().flatten().any(|(_, dtor)| dtor.is_some()) =>
            {
                unsupported("`goto` while an object with a non-trivial destructor is live")
            }
            RawStmt::Goto { label } => {
                let block = self.new_block();
                let scopes = self
                    .scope_ids
                    .iter()
                    .zip(&self.scopes)
                    .map(|(id, s)| (*id, s.iter().map(|(l, _)| *l).collect()))
                    .collect();
                self.pending_gotos.push(PendingGoto { block, label: label.clone(), scopes });
                self.jump(Terminator::Goto(block))
            }
            RawStmt::Label { label, sub } => {
                if !self.defined_labels.insert(label.clone()) {
                    return malformed(format!("label `{label}` defined twice"));
                }
                let at = self.scope_ids.iter().zip(&self.scopes).map(|(id, s)| (*id, s.len()));
                self.label_scopes.insert(label.clone(), at.collect());
                let b = self.label_block(label);
                self.terminate(Terminator::Goto(b))?;
                self.cur = b;
                self.dead_cur = false;
                if self.shared.vtable_config.jni_provenance {
                    let prev_escaped = std::mem::take(&mut self.jni_prov.raii_escaped);
                    let prev_aliased = std::mem::take(&mut self.jni_prov.aliased_locals);
                    let prev_may_out_void = std::mem::take(&mut self.jni_prov.may_out_void_locals);
                    self.jni_prov = self.jni_entry_immutable.clone();
                    self.jni_prov.raii_escaped.extend(prev_escaped);
                    self.jni_prov.aliased_locals.extend(prev_aliased);
                    self.jni_prov.may_out_void_locals.extend(prev_may_out_void);
                    if !self.jni_fused_out_vars.is_empty() {
                        for l in 1..=self.num_params {
                            if self.locals[l].ty.pointee() == Some(&Ty::Void) {
                                self.jni_prov.may_out_void_locals.insert(l);
                            }
                        }
                        for (&vid, &l) in &self.var_map {
                            if self.locals[l].ty.pointee() == Some(&Ty::Void)
                                && (self.jni_fused_out_vars.contains(&vid)
                                    || self.written_vars.contains(&vid))
                            {
                                self.jni_prov.may_out_void_locals.insert(l);
                            }
                        }
                    }
                    let esc = &self.jni_prov.raii_escaped;
                    let aliased = &self.jni_prov.aliased_locals;
                    self.jni_prov.env_locals.retain(|l, _| !aliased.contains(l));
                    self.jni_prov.vm_locals.retain(|l| !aliased.contains(l));
                    self.jni_prov.out_void_locals.retain(|l, _| !aliased.contains(l));
                    self.jni_prov.raii_fields.retain(|(l, _), _| !esc.contains(l));
                }
                self.stmt(sub)
            }
            RawStmt::Return(e) if self.shared.cxx => {
                // Return-slot normalization: initialize `_0` while every
                // local is still alive, destroy the full-expression's
                // temporaries, then end every open scope innermost first
                // (destructor, then storage), and only then return.
                if let Some(e) = e {
                    self.begin_full_expr(e)?;
                    let rt = self.ret_ty.clone();
                    if rt == Ty::Void {
                        self.discard(e)?;
                    } else if self.ret_is_ref {
                        if self.shared.vtable_config.jni_provenance
                            && self.ty_contains_jni_handle_or_raii(&rt)
                        {
                            return unsupported(
                                "returning reference to JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                            );
                        }
                        let addr = self.bind_ref_expr(&rt, e, "returned reference")?;
                        self.emit(Stmt::Assign(Place::local(0), rt, addr));
                    } else if matches!(rt, Ty::Record(_)) {
                        if self.shared.vtable_config.jni_provenance
                            && self.ty_contains_jni_handle_or_raii(&rt)
                        {
                            return unsupported(
                                "returning JNIEnv*-holding wrapper by value is forbidden",
                            );
                        }
                        self.init_into(Place::local(0), &rt, e)?;
                    } else {
                        let v = self.rvalue(e)?;
                        expect_same("return value", &self.ty(&e.ty)?, &rt)?;
                        if self.shared.vtable_config.jni_provenance {
                            if rt.is_jni_env_ptr() && self.ir_expr_jni_env_origin(&v).is_none() {
                                return unsupported("returning untracked JNIEnv* is forbidden");
                            }
                            if rt.is_java_vm_ptr() && !self.ir_expr_is_java_vm(&v) {
                                return unsupported("returning untracked JavaVM* is forbidden");
                            }
                            if self.this_is_jni_raii() && self.expr_reads_local_this(&v) {
                                return unsupported(
                                    "returning JNI RAII wrapper `this` pointer is forbidden",
                                );
                            }
                            if self.ir_expr_reads_out_void(&v) {
                                return unsupported(
                                    "returning JNI out-parameter void* is forbidden",
                                );
                            }
                            if !rt.is_jni_env_ptr()
                                && !rt.is_java_vm_ptr()
                                && self.ty_points_to_jni_handle_or_raii(&rt)
                            {
                                return unsupported(
                                    "returning pointer to JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                                );
                            }
                        }
                        self.emit(Stmt::Assign(Place::local(0), rt, v));
                    }
                    self.end_full_expr()?;
                }
                self.cleanup_scopes_from(0)?;
                self.epilogue()?;
                self.jump(Terminator::Ret)
            }
            RawStmt::Return(e) => {
                if let Some(e) = e {
                    self.begin_full_expr(e)?;
                    if self.ret_ty == Ty::Void {
                        self.discard(e)?;
                    } else {
                        let v = self.rvalue(e)?;
                        expect_same("return value", &self.ty(&e.ty)?, &self.ret_ty.clone())?;
                        let rt = self.ret_ty.clone();
                        if self.shared.vtable_config.jni_provenance {
                            if rt.is_jni_env_ptr() && self.ir_expr_jni_env_origin(&v).is_none() {
                                return unsupported("returning untracked JNIEnv* is forbidden");
                            }
                            if rt.is_java_vm_ptr() && !self.ir_expr_is_java_vm(&v) {
                                return unsupported("returning untracked JavaVM* is forbidden");
                            }
                            if self.ir_expr_reads_out_void(&v) {
                                return unsupported(
                                    "returning JNI out-parameter void* is forbidden",
                                );
                            }
                            if !rt.is_jni_env_ptr()
                                && !rt.is_java_vm_ptr()
                                && self.ty_points_to_jni_handle_or_raii(&rt)
                            {
                                return unsupported(
                                    "returning pointer to JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
                                );
                            }
                        }
                        self.emit(Stmt::Assign(Place::local(0), rt, v));
                    }
                    self.end_full_expr()?;
                }
                self.cleanup_scopes_from(0)?;
                self.jump(Terminator::Ret)
            }
            RawStmt::Null => Ok(()),
            RawStmt::Unsupported { desc } => unsupported(desc.clone()),
        }
    }

    fn case_label(&mut self, value: Option<i128>, sub: &RawStmt) -> Result<()> {
        let depth = match self.switches.last() {
            Some(c) => c.depth,
            None => return malformed("case label outside a switch"),
        };
        // Jumping to the label would skip the `storageLive` of a local
        // declared earlier in the `switch` body.
        if self.scopes[depth..].iter().any(|s| !s.is_empty()) {
            return unsupported("`case` or `default` label after a declaration in its `switch`");
        }
        let ctx = self.switches.last_mut().expect("checked above");
        if ctx.next >= ctx.labels.len() || ctx.labels[ctx.next] != value {
            return malformed("switch case labels visited out of order");
        }
        let b = ctx.blocks[ctx.next];
        let jni_entry = ctx.jni_entry.clone();
        ctx.next += 1;
        self.terminate(Terminator::Goto(b))?;
        self.cur = b;
        self.dead_cur = false;
        if self.shared.vtable_config.jni_provenance {
            let prev_escaped = std::mem::take(&mut self.jni_prov.raii_escaped);
            let prev_aliased = std::mem::take(&mut self.jni_prov.aliased_locals);
            let prev_may_out_void = std::mem::take(&mut self.jni_prov.may_out_void_locals);
            self.jni_prov = jni_entry;
            self.jni_prov.raii_escaped.extend(prev_escaped);
            self.jni_prov.aliased_locals.extend(prev_aliased);
            self.jni_prov.may_out_void_locals.extend(prev_may_out_void);
            let esc = &self.jni_prov.raii_escaped;
            let aliased = &self.jni_prov.aliased_locals;
            self.jni_prov.env_locals.retain(|l, _| !aliased.contains(l));
            self.jni_prov.vm_locals.retain(|l| !aliased.contains(l));
            self.jni_prov.out_void_locals.retain(|l, _| !aliased.contains(l));
            self.jni_prov.raii_fields.retain(|(l, _), _| !esc.contains(l));
        }
        self.stmt(sub)
    }

    fn finish(mut self) -> Result<Body> {
        let fall_off =
            if self.ret_ty == Ty::Void { Terminator::Ret } else { Terminator::Unreachable };
        if self.blocks[self.cur].1.is_none() {
            self.blocks[self.cur].1 = Some(fall_off);
        }
        for l in self.labels.keys() {
            if !self.defined_labels.contains(l) {
                return malformed(format!("`goto {l}` without a matching label"));
            }
        }
        for g in std::mem::take(&mut self.pending_gotos) {
            let Some(at) = self.label_scopes.get(&g.label) else {
                return malformed(format!("`goto {}` without a matching label", g.label));
            };
            let common = g.scopes.iter().zip(at).take_while(|(s, l)| s.0 == l.0).count();
            // A jump into a block past one of its declarations, or across a
            // declaration in the innermost block it stays in, would skip a
            // `storageLive` or repeat one on a live local.
            if at[common..].iter().any(|(_, n)| *n > 0) {
                return unsupported(format!("`goto {}` into a block past a declaration", g.label));
            }
            if common == 0 || g.scopes[common - 1].1.len() != at[common - 1].1 {
                return unsupported(format!("`goto {}` across a declaration", g.label));
            }
            // Leaving a block ends the lifetimes of its live locals.
            let mut stmts = Vec::new();
            for (_, locals) in g.scopes[common..].iter().rev() {
                stmts.extend(locals.iter().rev().map(|l| Stmt::StorageDead(*l)));
            }
            self.blocks[g.block] = (stmts, Some(Terminator::Goto(self.labels[&g.label])));
        }
        let blocks: Vec<Block> = self
            .blocks
            .into_iter()
            .map(|(stmts, term)| Block { stmts, term: term.unwrap_or(Terminator::Unreachable) })
            .collect();
        let blocks = prune(blocks);
        let params = self.locals[1..=self.num_params].iter().map(|l| l.ty.clone()).collect();
        Ok(Body {
            identity: self.symbol,
            is_external: false,
            sig: Signature {
                params,
                ret: self.ret_ty,
                abi_cxx: self.abi_cxx,
                param_non_null: self.param_non_null,
            },
            locals: self.locals,
            blocks,
            entry_block: 0,
        })
    }
}

fn successors(t: &Terminator) -> Vec<usize> {
    match t {
        Terminator::Goto(b) => vec![*b],
        Terminator::Branch(_, a, b) => vec![*a, *b],
        Terminator::Call(_, _, _, n) => vec![*n],
        Terminator::Ret | Terminator::Unreachable => vec![],
    }
}

/// Drops blocks unreachable from `bb0`, renumbering the rest in their
/// original relative order.
fn prune(blocks: Vec<Block>) -> Vec<Block> {
    let mut live = vec![false; blocks.len()];
    let mut work = vec![0usize];
    while let Some(b) = work.pop() {
        if live[b] {
            continue;
        }
        live[b] = true;
        work.extend(successors(&blocks[b].term));
    }
    let mut remap = vec![usize::MAX; blocks.len()];
    let mut n = 0;
    for (i, l) in live.iter().enumerate() {
        if *l {
            remap[i] = n;
            n += 1;
        }
    }
    let r = |b: usize| remap[b];
    blocks
        .into_iter()
        .enumerate()
        .filter(|(i, _)| live[*i])
        .map(|(_, b)| Block {
            stmts: b.stmts,
            term: match b.term {
                Terminator::Goto(t) => Terminator::Goto(r(t)),
                Terminator::Branch(c, t, f) => Terminator::Branch(c, r(t), r(f)),
                Terminator::Call(s, a, d, nx) => Terminator::Call(s, a, d, r(nx)),
                other => other,
            },
        })
        .collect()
}

fn lower_function(shared: &mut Shared<'_>, f: &RawFunction, is_entry: bool) -> Result<Body> {
    let sig = shared.sig(&f.symbol)?;
    let (params, ret) = (sig.params.clone(), sig.ret.clone());
    let (abi_cxx, param_non_null) = (sig.abi_cxx, sig.param_non_null.clone());
    if !f.is_definition {
        return Ok(Body {
            identity: f.symbol.clone(),
            is_external: true,
            sig: Signature { params, ret, abi_cxx, param_non_null },
            locals: vec![],
            blocks: vec![],
            entry_block: 0,
        });
    }
    if sig.is_variadic {
        return unsupported(format!("variadic definition `{}`", f.symbol));
    }
    let body = f.body.as_ref().expect("definitions have bodies (checked at parse)");
    for p in &f.params {
        if p.dtor_symbol.is_some() {
            return unsupported(format!(
                "`{}`: by-value parameter `{}` with a non-trivial destructor",
                f.symbol, p.name
            ));
        }
        if p.is_const && raw_type_has_mutable(&p.ty, shared.mutable_records) {
            return unsupported(format!(
                "`{}`: const parameter `{}` has a `mutable` subobject",
                f.symbol, p.name
            ));
        }
    }
    let ret_is_ref = matches!(f.return_ty, RawType::Ref { .. });
    let mut escaped = HashSet::new();
    collect_escaped_stmt(body, ret_is_ref, shared.record_named_ref_fields, &mut escaped);
    let mut written_vars = HashSet::new();
    collect_written_vars_stmt(body, &mut written_vars);
    for ci in &f.ctor_inits {
        match ci {
            RawCtorInit::Field { record_id, field_idx, init } => {
                collect_escaped_with_ref_fields(init, shared.record_named_ref_fields, &mut escaped);
                if shared.is_ref_field(record_id, *field_idx) {
                    collect_glvalue_root_vars(init, &mut escaped);
                }
                collect_written_vars_expr(init, &mut written_vars);
            }
            RawCtorInit::Base { init, .. } => {
                collect_escaped_with_ref_fields(init, shared.record_named_ref_fields, &mut escaped);
                collect_written_vars_expr(init, &mut written_vars);
            }
            RawCtorInit::Unsupported { .. } => {}
        }
    }
    let mut top_level_vars = HashSet::new();
    fn collect_top_level_decls(s: &RawStmt, out: &mut HashSet<u32>) {
        match s {
            RawStmt::Decl { var_id, .. } => {
                out.insert(*var_id);
            }
            RawStmt::DeclGroup(v) => {
                for d in v {
                    collect_top_level_decls(d, out);
                }
            }
            RawStmt::Label { sub, .. } => collect_top_level_decls(sub, out),
            _ => {}
        }
    }
    if let RawStmt::Compound(v) = body {
        for s in v {
            collect_top_level_decls(s, &mut top_level_vars);
        }
    }
    let mut locals = vec![LocalDecl {
        ty: ret.clone(),
        is_param: false,
        is_const: false,
        debug_name: "return".into(),
    }];
    for (p, t) in f.params.iter().zip(&params) {
        locals.push(LocalDecl {
            ty: t.clone(),
            is_param: true,
            is_const: p.is_const,
            debug_name: p.name.clone(),
        });
    }
    let mut jni_prov = JniProvState::default();
    let has_this = f.params.first().is_some_and(|p| p.is_this);
    if shared.vtable_config.jni_provenance {
        for (i, t) in params.iter().enumerate() {
            let l = i + 1;
            if t.is_jni_env_ptr() {
                jni_prov.env_locals.insert(l, JniEnvOrigin::EntryParam);
            } else if t.is_java_vm_ptr() {
                jni_prov.vm_locals.insert(l);
            }
        }
        // Inside non-entry methods/destructors of a verified stack-scoped RAII
        // wrapper (whose call sites verify non-escaped stack locals with
        // initialized `JNIEnv*` fields), seed `this->env_`. Entry methods do
        // not receive unverified `this` trust.
        if !is_entry && has_this && matches!(f.method_kind, MethodKind::Method | MethodKind::Dtor) {
            if let Some(Ty::Record(rid)) = params.first().and_then(Ty::pointee) {
                if let Some(fields) = shared.verified_raii_record_fields.get(rid) {
                    for &fidx in fields {
                        jni_prov.raii_fields.insert((1, fidx), JniEnvOrigin::StackRaiiWrapper);
                    }
                }
            }
        }
    }
    let mut jni_aliased_vars = HashSet::new();
    let mut jni_entry_immutable = jni_prov.clone();
    if shared.vtable_config.jni_provenance {
        collect_jni_aliased_vars_stmt(
            body,
            ret_is_ref,
            shared.record_named_ref_fields,
            shared.record_jni_env_fields,
            shared.vtable_config,
            &mut jni_aliased_vars,
        );
        for ci in &f.ctor_inits {
            match ci {
                RawCtorInit::Field { record_id, field_idx, init } => {
                    collect_jni_aliased_vars_expr(
                        init,
                        shared.record_named_ref_fields,
                        shared.record_jni_env_fields,
                        shared.vtable_config,
                        &mut jni_aliased_vars,
                    );
                    if shared.is_ref_field(record_id, *field_idx) {
                        collect_glvalue_root_vars(init, &mut jni_aliased_vars);
                    }
                }
                RawCtorInit::Base { init, .. } => {
                    collect_jni_aliased_vars_expr(
                        init,
                        shared.record_named_ref_fields,
                        shared.record_jni_env_fields,
                        shared.vtable_config,
                        &mut jni_aliased_vars,
                    );
                }
                RawCtorInit::Unsupported { .. } => {}
            }
        }
        // Only parameters never written or address-taken anywhere in the
        // function survive arbitrary `goto` / `Label` jumps.
        let mut modified_or_esc_params = HashSet::new();
        let mut aliased_params = HashSet::new();
        fn mark_param_vars(
            e: &RawExpr,
            w: &HashSet<u32>,
            esc: &HashSet<u32>,
            aliased: &HashSet<u32>,
            out_mod: &mut HashSet<usize>,
            out_aliased: &mut HashSet<usize>,
        ) {
            if let RawExprKind::VarRef { var_id, is_param: true, param_idx: Some(idx), .. } =
                &e.kind
            {
                let l = (*idx as usize) + 1;
                if w.contains(var_id) || esc.contains(var_id) {
                    out_mod.insert(l);
                }
                if aliased.contains(var_id) {
                    out_aliased.insert(l);
                }
            }
            for c in children(e) {
                mark_param_vars(c, w, esc, aliased, out_mod, out_aliased);
            }
        }
        fn mark_param_vars_stmt(
            s: &RawStmt,
            w: &HashSet<u32>,
            esc: &HashSet<u32>,
            aliased: &HashSet<u32>,
            out_mod: &mut HashSet<usize>,
            out_aliased: &mut HashSet<usize>,
        ) {
            match s {
                RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
                    for st in v {
                        mark_param_vars_stmt(st, w, esc, aliased, out_mod, out_aliased);
                    }
                }
                RawStmt::Decl { init: Some(e), .. }
                | RawStmt::Expr(e)
                | RawStmt::Return(Some(e)) => {
                    mark_param_vars(e, w, esc, aliased, out_mod, out_aliased)
                }
                RawStmt::If { cond, then_branch, else_branch } => {
                    mark_param_vars(cond, w, esc, aliased, out_mod, out_aliased);
                    mark_param_vars_stmt(then_branch, w, esc, aliased, out_mod, out_aliased);
                    if let Some(eb) = else_branch {
                        mark_param_vars_stmt(eb, w, esc, aliased, out_mod, out_aliased);
                    }
                }
                RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
                    mark_param_vars(cond, w, esc, aliased, out_mod, out_aliased);
                    mark_param_vars_stmt(body, w, esc, aliased, out_mod, out_aliased);
                }
                RawStmt::For { init, cond, inc, body } => {
                    if let Some(i) = init {
                        mark_param_vars_stmt(i, w, esc, aliased, out_mod, out_aliased);
                    }
                    if let Some(c) = cond {
                        mark_param_vars(c, w, esc, aliased, out_mod, out_aliased);
                    }
                    if let Some(i) = inc {
                        mark_param_vars(i, w, esc, aliased, out_mod, out_aliased);
                    }
                    mark_param_vars_stmt(body, w, esc, aliased, out_mod, out_aliased);
                }
                RawStmt::Switch { cond, body } => {
                    mark_param_vars(cond, w, esc, aliased, out_mod, out_aliased);
                    mark_param_vars_stmt(body, w, esc, aliased, out_mod, out_aliased);
                }
                RawStmt::Case { sub, .. }
                | RawStmt::Default { sub }
                | RawStmt::Label { sub, .. } => {
                    mark_param_vars_stmt(sub, w, esc, aliased, out_mod, out_aliased)
                }
                _ => {}
            }
        }
        mark_param_vars_stmt(
            body,
            &written_vars,
            &escaped,
            &jni_aliased_vars,
            &mut modified_or_esc_params,
            &mut aliased_params,
        );
        for ci in &f.ctor_inits {
            if let RawCtorInit::Field { init, .. } | RawCtorInit::Base { init, .. } = ci {
                mark_param_vars(
                    init,
                    &written_vars,
                    &escaped,
                    &jni_aliased_vars,
                    &mut modified_or_esc_params,
                    &mut aliased_params,
                );
            }
        }
        if has_this {
            if stmt_writes_cxx_this_field(body) {
                modified_or_esc_params.insert(1);
            }
            let this_escapes = stmt_escapes_cxx_this(
                body,
                ret_is_ref,
                shared.record_named_ref_fields,
                Some(shared.raii_this_escaping_fns),
            ) || f.ctor_inits.iter().any(|ci| match ci {
                RawCtorInit::Field { record_id, field_idx, init } => {
                    expr_escapes_cxx_this(
                        init,
                        shared.record_named_ref_fields,
                        Some(shared.raii_this_escaping_fns),
                    ) || expr_is_cxx_this_ptr(init)
                        || (shared.is_ref_field(record_id, *field_idx)
                            && glvalue_roots_at_cxx_this(init))
                }
                RawCtorInit::Base { init, .. } => {
                    expr_escapes_cxx_this(
                        init,
                        shared.record_named_ref_fields,
                        Some(shared.raii_this_escaping_fns),
                    ) || expr_is_cxx_this_ptr(init)
                }
                RawCtorInit::Unsupported { .. } => false,
            });
            if this_escapes {
                jni_entry_immutable.mark_escaped(1);
            }
        }
        jni_entry_immutable.invalidate_locals(&modified_or_esc_params, &HashSet::new());
        for &l in &aliased_params {
            jni_prov.aliased_locals.insert(l);
            jni_entry_immutable.aliased_locals.insert(l);
        }
    }
    let mut jni_fused_out_vars = HashSet::new();
    if shared.vtable_config.jni_provenance {
        collect_jni_fused_out_vars_stmt(body, shared.vtable_config, &mut jni_fused_out_vars);
        for ci in &f.ctor_inits {
            if let RawCtorInit::Field { init, .. } | RawCtorInit::Base { init, .. } = ci {
                collect_jni_fused_out_vars_expr(
                    init,
                    shared.vtable_config,
                    &mut jni_fused_out_vars,
                );
            }
        }
    }
    let mut fl = FnLower {
        shared,
        symbol: f.symbol.clone(),
        ret_ty: ret,
        num_params: params.len(),
        locals,
        var_map: HashMap::new(),
        blocks: vec![(Vec::new(), None)],
        cur: 0,
        targets: Vec::new(),
        switches: Vec::new(),
        labels: HashMap::new(),
        defined_labels: HashSet::new(),
        label_scopes: HashMap::new(),
        pending_gotos: Vec::new(),
        scope_ids: Vec::new(),
        next_scope_id: 0,
        escaped,
        written_vars,
        top_level_vars,
        temp_counter: 0,
        scopes: Vec::new(),
        fe_temps: Vec::new(),
        fe_entry_bb: None,
        cond_depth: 0,
        in_cond: false,
        has_this,
        method_kind: f.method_kind,
        ret_is_ref,
        dtor_epilogue: Vec::new(),
        abi_cxx,
        param_non_null,
        jni_prov,
        jni_entry_immutable,
        jni_aliased_vars,
        jni_fused_out_vars,
        allow_jni_out_param_addr: false,
        raii_ctor_this_base: None,
        dead_cur: false,
    };
    let mut statics = Vec::new();
    collect_static_consts(body, &mut statics);
    for s in statics {
        fl.hoist_static_const(s)?;
    }
    if fl.shared.cxx {
        // A virtual method's body is ordinary code; virtual dispatch is Rung 2
        // and is rejected at every call site (and every polymorphic record).
        if !f.ctor_inits.is_empty() {
            fl.ctor_inits(&f.ctor_inits)?;
        }
        if f.method_kind == MethodKind::Dtor {
            let this_ty = fl.this_ty()?;
            for d in &f.subobject_dtors {
                if fl.shared.vtable_config.jni_provenance
                    && fl.shared.record_contains_jni_env(&d.record_id)
                {
                    return unsupported(format!(
                        "implicit subobject destructor `{}` on JNIEnv*-holding record `{}` is forbidden",
                        d.dtor_symbol, d.record_id
                    ));
                }
                let dtor = checked_dtor(&d.dtor_symbol)?;
                if fl.shared.vtable_config.jni_provenance
                    && fl.this_is_jni_raii()
                    && (!fl.shared.is_definition_map.get(&dtor).copied().unwrap_or(false)
                        || fl.shared.raii_this_escaping_fns.contains(&dtor))
                {
                    return unsupported(format!(
                        "implicit subobject destructor `{dtor}` on JNI RAII wrapper `{}` escapes `this` or is external",
                        d.record_id
                    ));
                }
                let arg = match (d.field_idx, d.offset_bytes) {
                    (Some(idx), _) => {
                        if fl.record_def(&d.record_id)?.is_union {
                            return malformed(format!(
                                "union `{}` destructor has implicit member destructor",
                                d.record_id
                            ));
                        }
                        let base = Place::local(1).with(Proj::Deref);
                        let (fp, fty) = fl.field_place(base, &d.record_id, idx)?;
                        Expr::AddrOf(fp, ptr_to(&fty))
                    }
                    (None, Some(0)) => {
                        let bty = Ty::Record(d.record_id.clone());
                        Expr::PtrCast(
                            ptr_to(&bty),
                            Box::new(Expr::ReadPlace(Place::local(1), this_ty.clone())),
                        )
                    }
                    _ => {
                        return unsupported(format!(
                            "destructor of base `{}` at a non-zero or virtual offset",
                            d.record_id
                        ))
                    }
                };
                fl.dtor_epilogue.push((arg, dtor));
            }
        }
    } else if f.method_kind != MethodKind::Free || !f.ctor_inits.is_empty() {
        return malformed(format!("C++ member function `{}` in a C bundle", f.symbol));
    }
    fl.stmt(body)?;
    if fl.shared.cxx && fl.ret_ty == Ty::Void && fl.blocks[fl.cur].1.is_none() {
        fl.epilogue()?;
    }
    fl.finish()
}

/// Records whose layout the program depends on: every record type that
/// appears in a lowered body other than as the pointee of a nullable pointer
/// type, closed under by-value fields and base subobjects.
fn records_used_by_value(
    bodies: &[Body],
    records: &HashMap<String, Result<(RecordDef, BTreeSet<String>)>>,
    record_bases: &HashMap<&str, &[String]>,
) -> BTreeSet<String> {
    fn ty(t: &Ty, out: &mut BTreeSet<String>) {
        match t {
            Ty::Record(r) => {
                out.insert(r.clone());
            }
            Ty::Array(e, _) => ty(e, out),
            Ty::Void | Ty::Bool | Ty::Int(..) | Ty::Ptr(..) => {}
        }
    }
    fn place(p: &Place, out: &mut BTreeSet<String>) {
        for proj in &p.projs {
            match proj {
                Proj::Deref => {}
                Proj::Field(r, _, t) => {
                    out.insert(r.clone());
                    ty(t, out);
                }
                Proj::Index(t, _) => ty(t, out),
                Proj::Bitfield(r, ..) => {
                    out.insert(r.clone());
                }
            }
        }
    }
    fn expr(e: &Expr, out: &mut BTreeSet<String>) {
        match e {
            Expr::ConstInt(..) | Expr::ConstBool(_) => {}
            Expr::NullPtr(t) => ty(t, out),
            Expr::ReadPlace(p, t) => {
                place(p, out);
                ty(t, out);
            }
            Expr::AddrOf(p, t) => {
                place(p, out);
                ty(t, out);
                // `Trusted.CppSemantics` checks `cppTyAlign?` on the pointee of
                // `AddrOf`.
                if let Some(ptee) = t.pointee() {
                    ty(ptee, out);
                }
            }
            Expr::Unary(_, t, a) => {
                ty(t, out);
                expr(a, out);
            }
            Expr::PtrCast(t, a) => {
                ty(t, out);
                // `Trusted.CppSemantics` checks `ptrCastTargetInfo?`
                // (`cppTySize?` / `cppTyAlign?`) on every non-void, non-char
                // `PtrCast` target pointee.
                if let Some(ptee) = t.pointee() {
                    ty(ptee, out);
                }
                expr(a, out);
            }
            Expr::Binary(_, t, a, b) => {
                ty(t, out);
                expr(a, out);
                expr(b, out);
            }
            Expr::IntCast(.., a) | Expr::IntToBool(a) | Expr::BoolToInt(_, _, a) => expr(a, out),
            Expr::PtrAdd(el, t, a, b) => {
                ty(el, out);
                ty(t, out);
                expr(a, out);
                expr(b, out);
            }
            Expr::BitCast(f, t, a) => {
                ty(f, out);
                ty(t, out);
                expr(a, out);
            }
        }
    }
    let mut out = BTreeSet::new();
    for b in bodies {
        for (i, t) in b.sig.params.iter().enumerate() {
            ty(t, &mut out);
            // `Trusted.CppSemantics` validates reference and `this` parameter
            // pointee size and alignment on entry (`refArgsOk`).
            if b.sig.param_non_null.get(i).copied().unwrap_or(false) {
                if let Some(ptee) = t.pointee() {
                    ty(ptee, &mut out);
                }
            }
        }
        for t in [&b.sig.ret].into_iter().chain(b.locals.iter().map(|l| &l.ty)) {
            ty(t, &mut out);
        }
        for blk in &b.blocks {
            for st in &blk.stmts {
                match st {
                    Stmt::StorageLive(_) | Stmt::StorageDead(_) => {}
                    Stmt::Assign(p, t, e) => {
                        place(p, &mut out);
                        ty(t, &mut out);
                        expr(e, &mut out);
                    }
                    Stmt::ZeroInit(p, t) => {
                        place(p, &mut out);
                        ty(t, &mut out);
                    }
                }
            }
            match &blk.term {
                Terminator::Branch(c, ..) => expr(c, &mut out),
                Terminator::Call(_, args, dst, _) => {
                    for a in args {
                        expr(a, &mut out);
                    }
                    if let Some((p, t)) = dst {
                        place(p, &mut out);
                        ty(t, &mut out);
                    }
                }
                Terminator::Goto(_) | Terminator::Ret | Terminator::Unreachable => {}
            }
        }
    }
    let mut work: Vec<String> = out.iter().cloned().collect();
    while let Some(id) = work.pop() {
        let mut subs = BTreeSet::new();
        if let Some(Ok((def, _))) = records.get(&id) {
            for f in &def.fields {
                ty(&f.ty, &mut subs);
            }
        }
        if let Some(bases) = record_bases.get(id.as_str()) {
            for base in *bases {
                subs.insert(base.clone());
            }
        }
        for r in subs {
            if out.insert(r.clone()) {
                work.push(r);
            }
        }
    }
    out
}

fn lower_record(
    r: &crate::raw::RawRecord,
    incomplete: &mut BTreeSet<String>,
) -> Result<(RecordDef, BTreeSet<String>)> {
    if r.is_polymorphic {
        return unsupported(format!("polymorphic record `{}` (virtual dispatch is Rung 2)", r.id));
    }
    let mut used = BTreeSet::new();
    let mut fields = Vec::with_capacity(r.fields.len());
    for f in &r.fields {
        let ty = match lower_ty_with_incomplete(&f.ty, &mut used, incomplete) {
            Ok(t) => t,
            Err(e) => return unsupported(format!("record `{}` field `{}`: {e}", r.id, f.name)),
        };
        fields.push(FieldDecl {
            name: f.name.clone(),
            offset_bits: f.offset_bits,
            bit_width: f.bit_width,
            ty,
            is_const: f.is_const,
        });
    }
    Ok((
        RecordDef {
            record_id: r.id.clone(),
            is_union: r.is_union,
            size_bytes: r.size_bytes,
            align_bytes: r.align_bytes,
            fields,
        },
        used,
    ))
}

/// A lowered function with the records it names, incomplete records behind
/// pointers, global-load stubs, and lifted host/variadic stubs it calls.
struct LoweredFn {
    body: Body,
    used_records: BTreeSet<String>,
    incomplete_records: BTreeSet<String>,
    global_stubs: BTreeMap<String, Ty>,
    lifted_stubs: BTreeMap<String, Signature>,
    lazy_get_slots: BTreeMap<String, (LazyGetKind, String, String)>,
}

pub fn lower_bundle(b: &RawBundle, opts: &Options) -> Result<Program> {
    lower_bundle_with_options(b, &LowerOptions::from(opts))
}

pub fn lower_bundle_with_options(b: &RawBundle, opts: &LowerOptions) -> Result<Program> {
    if let Some(reason) = opts.vtables.invalid_rules.first() {
        return unsupported(reason.clone());
    }
    for ((rec, slot), rule) in &opts.vtables.slots {
        if crate::vtable::is_jni_interface_record(rec)
            && (rule.kind == VtableSlotKind::Generic || !opts.vtables.jni_provenance)
        {
            return unsupported(format!(
                "JNI interface vtable slot `{rec}::{slot}` cannot use a generic rule or disable \
                 JNI provenance enforcement"
            ));
        }
        if rule.kind == VtableSlotKind::Generic
            && crate::vtable::is_reserved_non_jni_stub_name(&rule.stub_name)
        {
            return unsupported(format!(
                "generic vtable slot `{rec}::{slot}` cannot use reserved stub name `{}`",
                rule.stub_name
            ));
        }
        if crate::vtable::is_reserved_internal_stub_name(&rule.stub_name) {
            return unsupported(format!(
                "vtable slot `{rec}::{slot}` cannot use reserved internal stub name `{}`",
                rule.stub_name
            ));
        }
    }
    for (sym, rule) in &opts.vtables.direct_variadics {
        if rule.requires_jni_env_arg0 && !opts.vtables.jni_provenance {
            return unsupported(format!(
                "JNI interface direct-variadic rule `{sym}` requires JNI provenance enforcement"
            ));
        }
        if crate::vtable::is_jni_wrapper_member_symbol(sym)
            && (!rule.requires_jni_env_arg0 || !opts.vtables.jni_provenance)
        {
            return unsupported(format!(
                "JNI interface direct-variadic member `{sym}` cannot bypass JNI provenance \
                 enforcement"
            ));
        }
        if !rule.requires_jni_env_arg0
            && crate::vtable::is_reserved_non_jni_stub_name(&rule.stub_name)
        {
            return unsupported(format!(
                "generic direct-variadic rule `{sym}` cannot use reserved stub name `{}`",
                rule.stub_name
            ));
        }
        if crate::vtable::is_reserved_internal_stub_name(&rule.stub_name) {
            return unsupported(format!(
                "direct-variadic rule `{sym}` cannot use reserved internal stub name `{}`",
                rule.stub_name
            ));
        }
    }
    for (sym, stub) in &opts.vtables.tls_env_getters {
        if sym.is_empty() || stub.is_empty() {
            return unsupported(format!(
                "tls_env_getters rule `{sym}` cannot use an empty symbol or stub name"
            ));
        }
        if crate::vtable::is_reserved_internal_stub_name(stub) {
            return unsupported(format!(
                "tls_env_getters rule `{sym}` cannot use reserved internal stub name `{stub}`"
            ));
        }
    }
    if !opts.vtables.jni_provenance
        && (!opts.vtables.lazy_get_helpers.is_empty() || !opts.vtables.tls_env_getters.is_empty())
    {
        return unsupported(
            "JNI interface `lazy_get_helpers` and `tls_env_getters` require JNI provenance \
             enforcement"
                .to_owned(),
        );
    }
    let policy = check_policy(&b.lang_policy, &b.target_triple)?;

    let mut record_incomplete = BTreeSet::new();
    let mut records = HashMap::new();
    for r in &b.records {
        if records.insert(r.id.clone(), lower_record(r, &mut record_incomplete)).is_some() {
            return malformed(format!("duplicate record id `{}`", r.id));
        }
    }
    let mut incomplete_records = record_incomplete.clone();

    let cxx = b.lang_policy.is_cplusplus;
    let record_dtors: HashMap<String, Option<String>> =
        b.records.iter().map(|r| (r.id.clone(), r.dtor_symbol.clone())).collect();
    let record_subobjects: HashMap<&str, Vec<String>> = b
        .records
        .iter()
        .map(|r| {
            let mut subs = r.base_ids.clone();
            for f in &r.fields {
                raw_type_record_ids(&f.ty, &mut subs);
            }
            (r.id.as_str(), subs)
        })
        .collect();
    let close_records = |mut set: HashSet<String>| -> HashSet<String> {
        let mut changed = true;
        while changed {
            changed = false;
            for r in &b.records {
                if !set.contains(&r.id)
                    && record_subobjects
                        .get(r.id.as_str())
                        .is_some_and(|subs| subs.iter().any(|s| set.contains(s)))
                {
                    set.insert(r.id.clone());
                    changed = true;
                }
            }
        }
        set
    };
    let mutable_records =
        close_records(b.records.iter().filter(|r| r.has_mutable).map(|r| r.id.clone()).collect());
    let mut ref_fields: HashMap<String, HashSet<u32>> = HashMap::new();
    let mut record_named_ref_fields: HashMap<String, Vec<bool>> = HashMap::new();
    for r in &b.records {
        let mut named_flags = Vec::new();
        for (idx, f) in r.fields.iter().enumerate() {
            let is_ref = matches!(f.ty, RawType::Ref { .. });
            if is_ref {
                ref_fields.entry(r.id.clone()).or_default().insert(idx as u32);
            }
            if !(f.name.is_empty() && f.bit_width.is_some()) {
                named_flags.push(is_ref);
            }
        }
        if named_flags.iter().any(|&f| f) {
            record_named_ref_fields.insert(r.id.clone(), named_flags);
        }
    }
    // Transitive fixed-point of methods/destructors (plus all non-definitions)
    // that may escape `this` (directly, via callees, or via subobject
    // constructors/destructors) so stack-local JNI RAII wrappers cannot leak
    // pointers into `*this`.
    let defined_fns: HashSet<&str> = b
        .functions
        .iter()
        .filter(|f| f.is_definition && f.body.is_some())
        .map(|f| f.symbol.as_str())
        .collect();
    let mut raii_this_escaping_fns: HashSet<String> = b
        .functions
        .iter()
        .filter(|f| !f.is_definition || f.body.is_none())
        .map(|f| f.symbol.clone())
        .collect();
    loop {
        let mut changed = false;
        for f in &b.functions {
            if raii_this_escaping_fns.contains(&f.symbol) {
                continue;
            }
            let Some(body) = f.body.as_ref() else { continue };
            let ret_is_ref = matches!(f.return_ty, RawType::Ref { .. });
            let sub_dtor_escapes = f.subobject_dtors.iter().any(|d| {
                checked_dtor(&d.dtor_symbol).map_or(true, |sym| {
                    !defined_fns.contains(sym.as_str()) || raii_this_escaping_fns.contains(&sym)
                })
            });
            let escapes = sub_dtor_escapes
                || stmt_escapes_cxx_this(
                    body,
                    ret_is_ref,
                    &record_named_ref_fields,
                    Some(&raii_this_escaping_fns),
                )
                || f.ctor_inits.iter().any(|ci| match ci {
                    RawCtorInit::Field { record_id, field_idx, init } => {
                        expr_escapes_cxx_this(
                            init,
                            &record_named_ref_fields,
                            Some(&raii_this_escaping_fns),
                        ) || expr_is_cxx_this_ptr(init)
                            || expr_invokes_escaping_ctor(
                                init,
                                &defined_fns,
                                &raii_this_escaping_fns,
                            )
                            || (ref_fields.get(record_id).is_some_and(|fs| fs.contains(field_idx))
                                && glvalue_roots_at_cxx_this(init))
                    }
                    RawCtorInit::Base { init, .. } => {
                        expr_escapes_cxx_this(
                            init,
                            &record_named_ref_fields,
                            Some(&raii_this_escaping_fns),
                        ) || expr_is_cxx_this_ptr(init)
                            || expr_invokes_escaping_ctor(
                                init,
                                &defined_fns,
                                &raii_this_escaping_fns,
                            )
                    }
                    RawCtorInit::Unsupported { .. } => true,
                });
            if escapes {
                raii_this_escaping_fns.insert(f.symbol.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut not_copyable_seed: HashSet<String> = b
        .records
        .iter()
        .filter(|r| {
            !r.is_trivially_copyable || r.dtor_symbol.is_some() || r.has_address_dependent_ctor
        })
        .map(|r| r.id.clone())
        .collect();
    if cxx {
        for f in &b.functions {
            let rec_id = f.params.first().and_then(|p0| match &p0.ty {
                RawType::Ptr { pointee, .. } => match &**pointee {
                    RawType::Record { id } => Some(id.as_str()),
                    _ => None,
                },
                _ => None,
            });
            if ctor_observes_this(
                f,
                rec_id,
                &ref_fields,
                &record_named_ref_fields,
                &defined_fns,
                &raii_this_escaping_fns,
            ) {
                if let Some(id) = rec_id {
                    not_copyable_seed.insert(id.to_owned());
                }
            }
        }
    }
    let not_copyable = close_records(not_copyable_seed);
    let mut sigs = HashMap::new();
    let mut sig_errors = HashMap::new();
    // Records named by each function's signature.
    let mut sig_records: HashMap<&str, BTreeSet<String>> = HashMap::new();
    let mut sig_incomplete: HashMap<&str, BTreeSet<String>> = HashMap::new();
    let mut unmangled_names: HashMap<String, String> = HashMap::new();
    let mut qualified_names: HashMap<String, String> = HashMap::new();
    let mut template_args: HashMap<String, String> = HashMap::new();
    let mut is_definition_map: HashMap<String, bool> = HashMap::new();
    for f in &b.functions {
        let mut used = BTreeSet::new();
        let mut inc = BTreeSet::new();
        let sig = (|| {
            let mut params = Vec::with_capacity(f.params.len());
            let mut param_non_null = Vec::with_capacity(f.params.len());
            for p in &f.params {
                params.push(lower_ty_with_incomplete(&p.ty, &mut used, &mut inc)?);
                param_non_null.push(p.is_this || matches!(p.ty, RawType::Ref { .. }));
            }
            let ret = lower_ty_with_incomplete(&f.return_ty, &mut used, &mut inc)?;
            check_abi(f, &params, &ret, cxx, &not_copyable)?;
            Ok(FnSig {
                params,
                ret,
                is_variadic: f.is_variadic,
                abi_cxx: cxx && !f.is_extern_c,
                param_non_null,
            })
        })();
        let fresh = match sig {
            Ok(sig) => sigs.insert(f.symbol.clone(), sig).is_none(),
            Err(e) => sig_errors.insert(f.symbol.clone(), e).is_none(),
        };
        if !fresh || sig_records.insert(&f.symbol, used).is_some() {
            return malformed(format!("duplicate function symbol `{}`", f.symbol));
        }
        sig_incomplete.insert(&f.symbol, inc);
        unmangled_names.insert(f.symbol.clone(), f.unmangled_name.clone());
        if let Some(q) = &f.qualified_name {
            qualified_names.insert(f.symbol.clone(), q.clone());
        }
        if let Some(t) = &f.template_args {
            template_args.insert(f.symbol.clone(), t.clone());
        }
        is_definition_map.insert(f.symbol.clone(), f.is_definition);
    }

    // Identify non-JNI records containing `JNIEnv*` fields and defined
    // non-escaping constructors that initialize them directly from `JNIEnv*`
    // parameters.
    let mut record_jni_env_fields: HashMap<String, BTreeSet<u32>> = HashMap::new();
    for (rid, rec_res) in &records {
        if matches!(
            rid.as_str(),
            "struct._JNIEnv"
                | "struct.JNIEnv_"
                | "struct._JavaVM"
                | "struct.JavaVM_"
                | "struct.JNINativeInterface_"
                | "struct.JNINativeInterface"
                | "struct.JNIInvokeInterface_"
                | "struct.JNIInvokeInterface"
        ) {
            continue;
        }
        if let Ok((rec, _)) = rec_res {
            let fields: BTreeSet<u32> = rec
                .fields
                .iter()
                .enumerate()
                .filter_map(|(idx, f)| f.ty.is_jni_env_ptr().then_some(idx as u32))
                .collect();
            if !fields.is_empty() {
                record_jni_env_fields.insert(rid.clone(), fields);
            }
        }
    }
    let records_containing_jni_env = close_records(record_jni_env_fields.keys().cloned().collect());
    // Compute a separate transitive closure of EVERY record mentioning any JNI
    // handle/vtable/wrapper surface (including `JavaVM*`, JNI arrays, pointers
    // or references to JNI handles/vtables, embedded `_JNIEnv`/`_JavaVM`
    // subobjects, bases, or unlowerable sibling fields) regardless of whether
    // `lower_record` succeeded, for `ty_contains_jni_handle_or_raii` guards.
    fn raw_type_mentions_jni_surface(t: &RawType, surface_records: &HashSet<String>) -> bool {
        match t {
            RawType::Record { id } | RawType::IncompleteRecord { id } => {
                matches!(
                    id.as_str(),
                    "struct._JNIEnv"
                        | "struct.JNIEnv_"
                        | "struct._JavaVM"
                        | "struct.JavaVM_"
                        | "struct.JNINativeInterface_"
                        | "struct.JNINativeInterface"
                        | "struct.JNIInvokeInterface_"
                        | "struct.JNIInvokeInterface"
                ) || surface_records.contains(id)
            }
            RawType::Ptr { pointee, .. }
            | RawType::Ref { pointee, .. }
            | RawType::Array { elem: pointee, .. } => {
                raw_type_mentions_jni_surface(pointee, surface_records)
            }
            RawType::Unsupported { desc } => {
                desc.contains("JNIEnv")
                    || desc.contains("JavaVM")
                    || desc.contains("JNINativeInterface")
                    || desc.contains("JNIInvokeInterface")
            }
            _ => false,
        }
    }
    let mut records_containing_jni_surface: HashSet<String> = [
        "struct._JNIEnv",
        "struct.JNIEnv_",
        "struct._JavaVM",
        "struct.JavaVM_",
        "struct.JNINativeInterface_",
        "struct.JNINativeInterface",
        "struct.JNIInvokeInterface_",
        "struct.JNIInvokeInterface",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    loop {
        let mut changed = false;
        for r in &b.records {
            if records_containing_jni_surface.contains(&r.id) {
                continue;
            }
            let hits_base =
                r.base_ids.iter().any(|bid| records_containing_jni_surface.contains(bid));
            let hits_field = r
                .fields
                .iter()
                .any(|f| raw_type_mentions_jni_surface(&f.ty, &records_containing_jni_surface));
            if hits_base || hits_field {
                records_containing_jni_surface.insert(r.id.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut verified_raii_ctors: HashMap<String, BTreeSet<u32>> = HashMap::new();
    let mut record_ctors: HashMap<String, Vec<Option<BTreeSet<u32>>>> = HashMap::new();
    fn expr_writes_this_field(e: &RawExpr, rid: &str, fidx: u32) -> bool {
        if let RawExprKind::Binary {
            op: BinaryOp::Assign | BinaryOp::CompoundAssign(_), lhs, ..
        } = &e.kind
        {
            if let RawExprKind::Member { base, is_arrow: true, record_id, field_idx, .. } =
                &strip_parens(lhs).kind
            {
                if matches!(strip_parens(base).kind, RawExprKind::CxxThis)
                    && record_id == rid
                    && *field_idx == fidx
                {
                    return true;
                }
            }
        }
        children(e).into_iter().any(|c| expr_writes_this_field(c, rid, fidx))
    }
    fn stmt_writes_this_field(s: &RawStmt, rid: &str, fidx: u32) -> bool {
        match s {
            RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
                v.iter().any(|st| stmt_writes_this_field(st, rid, fidx))
            }
            RawStmt::Decl { init: Some(e), .. } | RawStmt::Expr(e) | RawStmt::Return(Some(e)) => {
                expr_writes_this_field(e, rid, fidx)
            }
            RawStmt::If { cond, then_branch, else_branch } => {
                expr_writes_this_field(cond, rid, fidx)
                    || stmt_writes_this_field(then_branch, rid, fidx)
                    || else_branch
                        .as_deref()
                        .is_some_and(|eb| stmt_writes_this_field(eb, rid, fidx))
            }
            RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
                expr_writes_this_field(cond, rid, fidx) || stmt_writes_this_field(body, rid, fidx)
            }
            RawStmt::For { init, cond, inc, body } => {
                init.as_deref().is_some_and(|i| stmt_writes_this_field(i, rid, fidx))
                    || cond.as_ref().is_some_and(|c| expr_writes_this_field(c, rid, fidx))
                    || inc.as_ref().is_some_and(|i| expr_writes_this_field(i, rid, fidx))
                    || stmt_writes_this_field(body, rid, fidx)
            }
            RawStmt::Switch { cond, body } => {
                expr_writes_this_field(cond, rid, fidx) || stmt_writes_this_field(body, rid, fidx)
            }
            RawStmt::Case { sub, .. } | RawStmt::Default { sub } | RawStmt::Label { sub, .. } => {
                stmt_writes_this_field(sub, rid, fidx)
            }
            _ => false,
        }
    }
    for f in &b.functions {
        if f.method_kind != MethodKind::Ctor {
            continue;
        }
        let Some(sig) = sigs.get(&f.symbol) else { continue };
        let Some(Ty::Record(rid)) = sig.params.first().and_then(Ty::pointee) else { continue };
        let Some(rec_env_fields) = record_jni_env_fields.get(rid) else { continue };
        if !f.is_definition
            || raii_this_escaping_fns.contains(&f.symbol)
            || ctor_observes_this(
                f,
                Some(rid.as_str()),
                &ref_fields,
                &record_named_ref_fields,
                &defined_fns,
                &raii_this_escaping_fns,
            )
        {
            record_ctors.entry(rid.clone()).or_default().push(None);
            continue;
        }
        let Some(ctor_body) = f.body.as_ref() else {
            record_ctors.entry(rid.clone()).or_default().push(None);
            continue;
        };
        let mut ctor_written = HashSet::new();
        let mut ctor_escaped = HashSet::new();
        collect_written_vars_stmt(ctor_body, &mut ctor_written);
        collect_escaped_stmt(ctor_body, false, &record_named_ref_fields, &mut ctor_escaped);
        for ci in &f.ctor_inits {
            if let RawCtorInit::Field { init, .. } | RawCtorInit::Base { init, .. } = ci {
                collect_written_vars_expr(init, &mut ctor_written);
                collect_escaped_with_ref_fields(init, &record_named_ref_fields, &mut ctor_escaped);
            }
        }
        let mut mutated_params = HashSet::new();
        fn find_mutated_params(
            e: &RawExpr,
            w: &HashSet<u32>,
            esc: &HashSet<u32>,
            out: &mut HashSet<u32>,
        ) {
            if let RawExprKind::VarRef { var_id, is_param: true, param_idx: Some(idx), .. } =
                &e.kind
            {
                if w.contains(var_id) || esc.contains(var_id) {
                    out.insert(*idx);
                }
            }
            for c in children(e) {
                find_mutated_params(c, w, esc, out);
            }
        }
        fn find_mutated_params_stmt(
            s: &RawStmt,
            w: &HashSet<u32>,
            esc: &HashSet<u32>,
            out: &mut HashSet<u32>,
        ) {
            match s {
                RawStmt::Compound(v) | RawStmt::DeclGroup(v) => {
                    for st in v {
                        find_mutated_params_stmt(st, w, esc, out);
                    }
                }
                RawStmt::Decl { init: Some(e), .. }
                | RawStmt::Expr(e)
                | RawStmt::Return(Some(e)) => find_mutated_params(e, w, esc, out),
                RawStmt::If { cond, then_branch, else_branch } => {
                    find_mutated_params(cond, w, esc, out);
                    find_mutated_params_stmt(then_branch, w, esc, out);
                    if let Some(eb) = else_branch {
                        find_mutated_params_stmt(eb, w, esc, out);
                    }
                }
                RawStmt::While { cond, body } | RawStmt::DoWhile { body, cond } => {
                    find_mutated_params(cond, w, esc, out);
                    find_mutated_params_stmt(body, w, esc, out);
                }
                RawStmt::For { init, cond, inc, body } => {
                    if let Some(i) = init {
                        find_mutated_params_stmt(i, w, esc, out);
                    }
                    if let Some(c) = cond {
                        find_mutated_params(c, w, esc, out);
                    }
                    if let Some(i) = inc {
                        find_mutated_params(i, w, esc, out);
                    }
                    find_mutated_params_stmt(body, w, esc, out);
                }
                RawStmt::Switch { cond, body } => {
                    find_mutated_params(cond, w, esc, out);
                    find_mutated_params_stmt(body, w, esc, out);
                }
                RawStmt::Case { sub, .. }
                | RawStmt::Default { sub }
                | RawStmt::Label { sub, .. } => find_mutated_params_stmt(sub, w, esc, out),
                _ => {}
            }
        }
        find_mutated_params_stmt(ctor_body, &ctor_written, &ctor_escaped, &mut mutated_params);
        for ci in &f.ctor_inits {
            if let RawCtorInit::Field { init, .. } | RawCtorInit::Base { init, .. } = ci {
                find_mutated_params(init, &ctor_written, &ctor_escaped, &mut mutated_params);
            }
        }
        fn stmt_may_exit_or_jump(s: &RawStmt) -> bool {
            match s {
                RawStmt::Return(_)
                | RawStmt::Goto { .. }
                | RawStmt::Break
                | RawStmt::Continue
                | RawStmt::Unsupported { .. } => true,
                RawStmt::Compound(v) | RawStmt::DeclGroup(v) => v.iter().any(stmt_may_exit_or_jump),
                RawStmt::If { then_branch, else_branch, .. } => {
                    stmt_may_exit_or_jump(then_branch)
                        || else_branch.as_deref().is_some_and(stmt_may_exit_or_jump)
                }
                RawStmt::While { body, .. }
                | RawStmt::DoWhile { body, .. }
                | RawStmt::Switch { body, .. } => stmt_may_exit_or_jump(body),
                RawStmt::For { init, body, .. } => {
                    init.as_deref().is_some_and(stmt_may_exit_or_jump)
                        || stmt_may_exit_or_jump(body)
                }
                RawStmt::Case { sub, .. }
                | RawStmt::Default { sub }
                | RawStmt::Label { sub, .. } => stmt_may_exit_or_jump(sub),
                RawStmt::Decl { .. } | RawStmt::Expr(_) | RawStmt::Null => false,
            }
        }
        let jni_param_idxs: HashSet<u32> = sig
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, t)| {
                (i > 0 && t.is_jni_env_ptr() && !mutated_params.contains(&(i as u32)))
                    .then_some(i as u32)
            })
            .collect();
        let is_jni_param = |mut e: &RawExpr| -> bool {
            loop {
                e = strip_parens(e);
                match &e.kind {
                    RawExprKind::Cast { kind: CastKind::LvalueToRvalue | CastKind::Noop, sub } => {
                        e = sub;
                    }
                    RawExprKind::VarRef {
                        is_param: true,
                        param_idx: Some(idx),
                        is_ref_binding: false,
                        ..
                    } => return jni_param_idxs.contains(idx),
                    _ => return false,
                }
            }
        };
        let mut inited = BTreeSet::new();
        for ci in &f.ctor_inits {
            if let RawCtorInit::Field { record_id, field_idx, init } = ci {
                if record_id == rid
                    && rec_env_fields.contains(field_idx)
                    && is_jni_param(init)
                    && !stmt_writes_this_field(ctor_body, rid, *field_idx)
                {
                    inited.insert(*field_idx);
                }
            }
        }
        if let RawStmt::Compound(stmts) = ctor_body {
            for (si, s) in stmts.iter().enumerate() {
                if stmts[..si].iter().any(stmt_may_exit_or_jump) {
                    break;
                }
                if let RawStmt::Expr(ex) = s {
                    if let RawExprKind::Binary { op: BinaryOp::Assign, lhs, rhs, .. } =
                        &strip_parens(ex).kind
                    {
                        if let RawExprKind::Member {
                            base,
                            is_arrow: true,
                            record_id,
                            field_idx,
                            ..
                        } = &strip_parens(lhs).kind
                        {
                            if matches!(strip_parens(base).kind, RawExprKind::CxxThis)
                                && record_id == rid
                                && rec_env_fields.contains(field_idx)
                                && is_jni_param(rhs)
                                && !stmts[si + 1..]
                                    .iter()
                                    .any(|later| stmt_writes_this_field(later, rid, *field_idx))
                            {
                                inited.insert(*field_idx);
                            }
                        }
                    }
                }
            }
        }
        if !inited.is_empty() {
            verified_raii_ctors.insert(f.symbol.clone(), inited.clone());
        }
        record_ctors.entry(rid.clone()).or_default().push(Some(inited));
    }
    let mut verified_raii_record_fields: HashMap<String, BTreeSet<u32>> = HashMap::new();
    for (rid, rec_fields) in &record_jni_env_fields {
        match record_ctors.get(rid) {
            None if opts.entry.is_some() => {
                // Aggregate RAII struct without custom constructors: call
                // sites reachable from the explicit entry still require
                // verified stack-local field provenance.
                verified_raii_record_fields.insert(rid.clone(), rec_fields.clone());
            }
            None => {}
            Some(ctors) if opts.entry.is_some() && ctors.iter().all(Option::is_some) => {
                let mut iter = ctors.iter().filter_map(|c| c.as_ref());
                if let Some(first) = iter.next() {
                    let mut common = first.clone();
                    for other in iter {
                        common.retain(|f| other.contains(f));
                    }
                    if !common.is_empty() {
                        verified_raii_record_fields.insert(rid.clone(), common);
                    }
                }
            }
            Some(_) => {}
        }
    }

    let mut jni_native_methods: HashMap<String, &RawJniNativeMethodTable> = HashMap::new();
    for t in &b.jni_native_methods {
        if jni_native_methods.insert(t.table_symbol.clone(), t).is_some() {
            return malformed(format!("duplicate JNINativeMethod table `{}`", t.table_symbol));
        }
    }

    let entry_def_id = match &opts.entry {
        None => 0,
        Some(sym) => {
            match b.functions.iter().position(|f| &f.symbol == sym || &f.unmangled_name == sym) {
                Some(i) => i,
                None => return malformed(format!("entry `{sym}` is not in the bundle")),
            }
        }
    };
    match b.functions.get(entry_def_id) {
        Some(f) if f.is_definition => {}
        _ => return malformed("entry function is missing or has no definition"),
    }

    let mut shared = Shared {
        cxx,
        record_dtors: &record_dtors,
        mutable_records: &mutable_records,
        not_copyable: &not_copyable,
        ref_fields: &ref_fields,
        record_named_ref_fields: &record_named_ref_fields,
        records: &records,
        sigs: &sigs,
        sig_errors: &sig_errors,
        used_records: BTreeSet::new(),
        incomplete_records: BTreeSet::new(),
        global_stubs: BTreeMap::new(),
        lifted_stubs: BTreeMap::new(),
        lazy_get_slots: BTreeMap::new(),
        lazy_get_stub_meta: BTreeMap::new(),
        cstr_values: BTreeMap::new(),
        vtable_config: &opts.vtables,
        jni_native_methods: &jni_native_methods,
        unmangled_names: &unmangled_names,
        qualified_names: &qualified_names,
        template_args: &template_args,
        is_definition_map: &is_definition_map,
        verified_raii_ctors: &verified_raii_ctors,
        verified_raii_record_fields: &verified_raii_record_fields,
        record_jni_env_fields: &record_jni_env_fields,
        records_containing_jni_env: &records_containing_jni_env,
        records_containing_jni_surface: &records_containing_jni_surface,
        raii_this_escaping_fns: &raii_this_escaping_fns,
    };
    // Each function is lowered with its own record and stub accumulators so
    // that functions left out below contribute nothing.
    let mut lower_one = |f: &RawFunction, is_entry: bool| -> Result<LoweredFn> {
        shared.used_records = sig_records[f.symbol.as_str()].clone();
        shared.incomplete_records = record_incomplete.clone();
        shared.incomplete_records.extend(sig_incomplete[f.symbol.as_str()].iter().cloned());
        shared.global_stubs = BTreeMap::new();
        shared.lifted_stubs = BTreeMap::new();
        shared.lazy_get_slots = BTreeMap::new();
        let body = lower_function(&mut shared, f, is_entry)?;
        Ok(LoweredFn {
            body,
            used_records: std::mem::take(&mut shared.used_records),
            incomplete_records: std::mem::take(&mut shared.incomplete_records),
            global_stubs: std::mem::take(&mut shared.global_stubs),
            lifted_stubs: std::mem::take(&mut shared.lifted_stubs),
            lazy_get_slots: std::mem::take(&mut shared.lazy_get_slots),
        })
    };
    let mut lowered: Vec<Option<LoweredFn>> = b.functions.iter().map(|_| None).collect();
    if opts.entry.is_none() {
        for (i, f) in b.functions.iter().enumerate() {
            lowered[i] = Some(lower_one(f, i == entry_def_id)?);
        }
    } else {
        // With an explicit entry, lower only the functions its lowered body
        // can call, transitively. Edges are read from the lowered IR, so
        // they include implicit constructor and destructor calls; a
        // function outside this set can never run, and constructs it alone
        // uses cannot block the entry.
        let index: HashMap<&str, usize> =
            b.functions.iter().enumerate().map(|(i, f)| (f.symbol.as_str(), i)).collect();
        let mut work = vec![entry_def_id];
        while let Some(i) = work.pop() {
            if lowered[i].is_some() {
                continue;
            }
            let l = lower_one(&b.functions[i], i == entry_def_id)?;
            for blk in &l.body.blocks {
                if let Terminator::Call(sym, ..) = &blk.term {
                    match index.get(sym.as_str()) {
                        Some(j) => work.push(*j),
                        None if sym.starts_with(GLOBAL_LOAD_STUB_PREFIX)
                            || l.lifted_stubs.contains_key(sym) => {}
                        None => return malformed(format!("call to `{sym}` outside the bundle")),
                    }
                }
            }
            lowered[i] = Some(l);
        }
    }
    let mut bodies = Vec::with_capacity(b.functions.len());
    let mut used_records = BTreeSet::new();
    let mut global_stubs: BTreeMap<String, Ty> = BTreeMap::new();
    let mut lifted_stubs: BTreeMap<String, Signature> = BTreeMap::new();
    let mut lazy_get_slots: BTreeMap<String, (LazyGetKind, String, String)> = BTreeMap::new();
    let mut entry_out = 0;
    for (i, l) in lowered.into_iter().enumerate() {
        let Some(lf) = l else { continue };
        if i == entry_def_id {
            entry_out = bodies.len();
        }
        bodies.push(lf.body);
        used_records.extend(lf.used_records);
        incomplete_records.extend(lf.incomplete_records);
        for (slot_sym, meta) in lf.lazy_get_slots {
            match lazy_get_slots.get(&slot_sym) {
                Some(prev) if *prev != meta => {
                    return unsupported(format!(
                        "LazyGet cache slot `{slot_sym}` used with conflicting lookup metadata"
                    ))
                }
                _ => {
                    lazy_get_slots.insert(slot_sym, meta);
                }
            }
        }
        for (stub, ty) in lf.global_stubs {
            match global_stubs.get(&stub) {
                Some(prev) if *prev != ty => {
                    return malformed(format!("global `{stub}` read at two types"))
                }
                _ => {
                    global_stubs.insert(stub, ty);
                }
            }
        }
        for (stub, sig) in lf.lifted_stubs {
            match lifted_stubs.get(&stub) {
                Some(prev) if *prev != sig => {
                    return malformed(format!(
                        "lifted stub `{stub}` used with two incompatible signatures"
                    ))
                }
                _ => {
                    lifted_stubs.insert(stub, sig);
                }
            }
        }
    }
    for (stub, ty) in &global_stubs {
        if sigs.contains_key(stub) || sig_errors.contains_key(stub) {
            return malformed(format!("synthesized stub `{stub}` collides with a function"));
        }
        bodies.push(Body {
            identity: stub.clone(),
            is_external: true,
            sig: Signature::c(vec![], ty.clone()),
            locals: vec![],
            blocks: vec![],
            entry_block: 0,
        });
    }
    for (stub, sig) in &lifted_stubs {
        if sigs.contains_key(stub)
            || sig_errors.contains_key(stub)
            || global_stubs.contains_key(stub)
        {
            return malformed(format!("synthesized stub `{stub}` collides with a function"));
        }
        bodies.push(Body {
            identity: stub.clone(),
            is_external: true,
            sig: sig.clone(),
            locals: vec![],
            blocks: vec![],
            entry_block: 0,
        });
    }

    // Transitive closure of referenced records, emitted in bundle order. A
    // non-polymorphic record that cannot be lowered (for example, one with a
    // function-pointer field), a `union`, or a record containing an inline
    // by-value union or unlowerable field/base subobject is left out as opaque
    // when the program only ever names it behind a pointer: no lowered
    // operation needs its layout, and `Trusted.CppSemantics` rejects
    // `isUnion = true` and unknown by-value fields (`cppRecordsValid`).
    let record_bases: HashMap<&str, &[String]> =
        b.records.iter().map(|r| (r.id.as_str(), r.base_ids.as_slice())).collect();
    let by_value = records_used_by_value(&bodies, &records, &record_bases);
    let polymorphic = close_records(
        b.records.iter().filter(|r| r.is_polymorphic).map(|r| r.id.clone()).collect(),
    );
    let union_records: HashSet<&str> =
        b.records.iter().filter(|r| r.is_union).map(|r| r.id.as_str()).collect();
    // Map each non-union record to the first `(origin_desc, union_id)` reached
    // through its by-value fields (including arrays of records) or direct base
    // subobjects, transitively.
    let mut inline_union_origin: HashMap<&str, (String, String)> = HashMap::new();
    let mut unlowerable_by_value: HashSet<&str> = b
        .records
        .iter()
        .filter(|r| matches!(records.get(&r.id), Some(Err(_))))
        .map(|r| r.id.as_str())
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for r in &b.records {
            if r.is_union {
                continue;
            }
            for base_id in &r.base_ids {
                if !inline_union_origin.contains_key(r.id.as_str()) {
                    if union_records.contains(base_id.as_str()) {
                        inline_union_origin
                            .insert(r.id.as_str(), (format!("base `{base_id}`"), base_id.clone()));
                        changed = true;
                    } else if let Some((_, uid)) =
                        inline_union_origin.get(base_id.as_str()).cloned()
                    {
                        inline_union_origin
                            .insert(r.id.as_str(), (format!("base `{base_id}`"), uid));
                        changed = true;
                    }
                }
                if !unlowerable_by_value.contains(r.id.as_str())
                    && unlowerable_by_value.contains(base_id.as_str())
                {
                    unlowerable_by_value.insert(r.id.as_str());
                    changed = true;
                }
            }
            for f in &r.fields {
                let mut subs = Vec::new();
                raw_type_record_ids(&f.ty, &mut subs);
                for sub in subs {
                    if !inline_union_origin.contains_key(r.id.as_str()) {
                        if union_records.contains(sub.as_str()) {
                            inline_union_origin.insert(
                                r.id.as_str(),
                                (format!("field `{}`", f.name), sub.clone()),
                            );
                            changed = true;
                        } else if let Some((_, uid)) =
                            inline_union_origin.get(sub.as_str()).cloned()
                        {
                            inline_union_origin
                                .insert(r.id.as_str(), (format!("field `{}`", f.name), uid));
                            changed = true;
                        }
                    }
                    if !unlowerable_by_value.contains(r.id.as_str())
                        && unlowerable_by_value.contains(sub.as_str())
                    {
                        unlowerable_by_value.insert(r.id.as_str());
                        changed = true;
                    }
                }
            }
        }
    }

    let mut needed = BTreeSet::new();
    let mut opaque = BTreeSet::new();
    let mut work: Vec<String> = used_records.into_iter().collect();
    while let Some(id) = work.pop() {
        if !needed.insert(id.clone()) {
            continue;
        }
        match records.get(&id) {
            None if incomplete_records.contains(&id) => {
                if by_value.contains(&id) {
                    return unsupported(format!(
                        "incomplete record `{id}` requires a complete layout"
                    ));
                }
                opaque.insert(id);
            }
            None => return malformed(format!("reference to unknown record `{id}`")),
            Some(Err(e)) if by_value.contains(&id) || polymorphic.contains(&id) => {
                return Err(e.clone())
            }
            Some(Err(_)) => {
                opaque.insert(id);
            }
            Some(Ok((def, deps))) => {
                let is_by_val = by_value.contains(&id);
                let has_poly = polymorphic.contains(&id);
                if def.is_union {
                    if !is_by_val && !has_poly {
                        opaque.insert(id);
                    } else if has_poly {
                        work.extend(deps.iter().cloned());
                    }
                } else if (inline_union_origin.contains_key(id.as_str())
                    || unlowerable_by_value.contains(id.as_str()))
                    && !is_by_val
                    && !has_poly
                {
                    opaque.insert(id);
                } else {
                    work.extend(deps.iter().cloned());
                    if let Some(bases) = record_bases.get(id.as_str()) {
                        work.extend(bases.iter().cloned());
                    }
                }
            }
        }
    }
    // Fail closed deterministically on any by-value inline-union field/base or
    // directly used union before emitting `records_out`.
    for r in &b.records {
        if !needed.contains(&r.id) || opaque.contains(&r.id) {
            continue;
        }
        if let Some((origin, union_id)) = inline_union_origin.get(r.id.as_str()) {
            return unsupported(format!(
                "record `{}` {origin} contains inline by-value union `{union_id}` (Rungs 0 and 1 admit unions only behind opaque pointers)",
                r.id
            ));
        }
    }
    for r in &b.records {
        if !needed.contains(&r.id) || opaque.contains(&r.id) {
            continue;
        }
        if r.is_union {
            return unsupported(format!(
                "union `{}` is used by value or reference (Rungs 0 and 1 admit unions only behind opaque pointers)",
                r.id
            ));
        }
    }
    let records_out = b
        .records
        .iter()
        .filter(|r| needed.contains(&r.id) && !opaque.contains(&r.id))
        .map(|r| match &records[&r.id] {
            Ok((def, _)) => def.clone(),
            Err(_) => unreachable!("checked during closure"),
        })
        .collect();

    Ok(Program {
        policy,
        is_partial: bodies.iter().any(|b| b.is_external),
        records: records_out,
        bodies,
        entry_def_id: entry_out,
    })
}
