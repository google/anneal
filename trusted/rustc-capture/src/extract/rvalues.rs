// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_abi::{BackendRepr, Endian, HasDataLayout, Scalar, Size};
use rustc_ast::Mutability;
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocRange, Allocation, GlobalAlloc, Provenance};
use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::ctfe;
use crate::ir::{self, ConstLit, IntTy, IntWidth};

use super::Result;
use super::calls::{
    CoreRange, check_non_null_rvalue, core_def_path, core_or_alloc_def_path, core_range,
    is_core_option, is_global_allocator, is_nonnull_ptr_ty, is_unique_ptr_ty,
};
use super::places::place;
use super::types::{adt_enum_aggregate, int_ty, ty};

// RUSTC-WORKAROUND(#4369): `Const::eval` ICEs on non-value `Const::Ty`.
/// Evaluate an operand or `required_consts` constant under `typing_env`.
///
/// Upstream `Const::eval` resolves `Const::Unevaluated` via
/// `const_eval_resolve`, lowers `ConstKind::Value(cv)` via
/// `valtree_to_const_val`, triggers `bug!("Normalization of
/// \`ty::ConstKind::Expr\` is unimplemented")` on `ConstKind::Expr`, and calls
/// `delayed_bug("Unevaluated \`ty::Const\` in MIR body")` on any other
/// `Const::Ty`; guard `Const::Ty` before calling `eval`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L268-L341
pub(super) fn eval_mir_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    constant: mir::Const<'tcx>,
    span: rustc_span::Span,
) -> Result<mir::ConstValue> {
    ctfe::eval_mir_const_audited(tcx, typing_env, constant, span)
}

/// Evaluate every `required_consts` entry on a body under `typing_env` so
/// dead-branch or generic post-monomorphization constant errors fail closed.
///
/// Upstream `Body::required_consts` documents: "We hold in this field all the
/// constants we are not able to evaluate yet. `None` indicates that the list
/// has not been computed yet. This is soundness-critical, we make a guarantee
/// that all consts syntactically mentioned in a function have successfully
/// evaluated if the function ever gets executed at runtime."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L266-L271
pub(super) fn eval_required_consts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let Some(required_consts) = body.required_consts.as_deref() else {
        return Err("required constants are unavailable in the scalar model".into());
    };
    for const_op in required_consts {
        eval_mir_const(tcx, typing_env, const_op.const_, const_op.span)?;
    }
    Ok(())
}

/// Decode a concrete scalar `ConstValue` (`Scalar::Int` or `Indirect` static
/// constant allocation without pointer provenance) to raw bits.
///
/// Upstream `Scalar` is "Information about one scalar component of a Rust
/// type", and `Allocation::read_scalar` with `read_provenance = false` states
/// "If we can just ignore provenance or there is none, that's easy" (checking
/// `Prov::OFFSET_IS_ADDR || self.provenance.range_empty(range, cx)`), so we
/// independently assert `alloc.provenance().range_empty(range, &tcx)` before
/// reading raw bits.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1539-L1544
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L712-L737
pub(super) fn decode_scalar_bits<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    width: u32,
) -> Result<u128> {
    if let Some(scalar) = value.try_to_scalar_int() {
        if scalar.size().bits() != u64::from(width) {
            return Err("scalar constant width disagrees with its type".into());
        }
        return Ok(scalar.to_bits_unchecked());
    }
    let mir::ConstValue::Indirect { alloc_id, offset } = value else {
        return Err("only integer and indirect scalar constants are modeled".into());
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for indirect constant {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bits() != u64::from(width) {
        return Err("indirect scalar constant size disagrees with its type".into());
    }
    if !matches!(
        layout.backend_repr,
        BackendRepr::Scalar(Scalar::Initialized { .. })
    ) {
        return Err(format!(
            "indirect constant lacks initialized scalar representation: {:?}",
            layout.backend_repr
        ));
    }
    match tcx.global_alloc(alloc_id) {
        GlobalAlloc::Memory(const_alloc) => {
            read_rodata_scalar_from_alloc(&tcx, const_alloc.inner(), offset, width)
        }
        GlobalAlloc::Static(_) => {
            Err("static global allocations are unsupported in constants".into())
        }
        GlobalAlloc::Function { .. } => {
            Err("function global allocations are unsupported in constants".into())
        }
        GlobalAlloc::VTable(..) => {
            Err("vtable global allocations are unsupported in constants".into())
        }
        GlobalAlloc::TypeId { .. } => {
            Err("type-id global allocations are unsupported in constants".into())
        }
    }
}

/// Copy and move are distinct constructors. The source says a move "may
/// additionally overwrite the place with `uninit` bytes"; the model owns that
/// operational choice rather than having the adapter erase the distinction.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1303-L1330
pub(super) fn operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    op: &mir::Operand<'tcx>,
) -> Result<ir::Operand> {
    match op {
        mir::Operand::Copy(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Copy { local: p.local })
            } else {
                Ok(ir::Operand::CopyPlace { place: p })
            }
        }
        mir::Operand::Move(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Move { local: p.local })
            } else {
                Ok(ir::Operand::MovePlace { place: p })
            }
        }
        mir::Operand::Constant(constant) => {
            let raw_ty = constant.const_.ty();
            let t = ty(tcx, raw_ty)?;
            let const_val = eval_mir_const(tcx, typing_env, constant.const_, constant.span)?;
            let width = match &t {
                ir::Ty::Bool | ir::Ty::Ordering => 8,
                ir::Ty::Char => 32,
                ir::Ty::Unit => {
                    // `ZeroSized` is documented as "Only for ZSTs." The
                    // source type must independently be the empty tuple;
                    // other zero-sized types do not acquire unit semantics.
                    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                    if matches!(const_val, mir::ConstValue::ZeroSized) {
                        return Ok(ir::Operand::Constant {
                            ty: t,
                            lit: ConstLit::ZeroSized,
                        });
                    }
                    return Err("unit constant lacks the compiler ZeroSized representation".into());
                }
                ir::Ty::Never => {
                    return Err("the never type has no scalar constants".into());
                }
                ir::Ty::Array { .. } => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                // As for `()`, a zero-sized struct constant must be the
                // compiler's `ZeroSized` value ("Only for ZSTs."); every other
                // struct constant becomes its provenance-free byte image.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                ir::Ty::Struct(sty) => {
                    let lit = if sty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized struct constant lacks the compiler ZeroSized \
                                 representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::AdtEnum(aty) => {
                    let lit = if aty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized payload enum constant lacks the compiler \
                                 ZeroSized representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::RecAdt { defn, .. } if matches!(&**defn, ir::Ty::AdtEnum(_)) => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::Ref { mutability, .. } | ir::Ty::RawPtr { mutability, .. } => {
                    if *mutability != ir::Mutability::Shared {
                        return Err(format!(
                            "mutable constant references/pointers of type {t:?} are unsupported"
                        ));
                    }
                    let lit = decode_rodata_ref_lit(tcx, const_val, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::OverflowPair(_)
                | ir::Ty::Tuple { .. }
                | ir::Ty::Slice { .. }
                | ir::Ty::Str
                | ir::Ty::Vec { .. }
                | ir::Ty::Box { .. }
                | ir::Ty::RangeTo { .. }
                | ir::Ty::RangeFrom { .. }
                | ir::Ty::Range { .. }
                | ir::Ty::Option { .. }
                | ir::Ty::RecAdt { .. }
                | ir::Ty::RecSelf { .. } => {
                    return Err(format!("constants of compound/pointer type {t:?} are unsupported"));
                }
                ir::Ty::Int(ity) | ir::Ty::NonZero(ity) => ity.width.bits(),
                ir::Ty::Float { width } => width.bits_width().bits(),
                ir::Ty::Enum(ety) => match ety.tag_repr() {
                    ir::EnumTagRepr::ZeroSized => {
                        if matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Ok(ir::Operand::Constant {
                                ty: t,
                                lit: ConstLit::ZeroSized,
                            });
                        }
                        return Err(
                            "zero-sized enum constant lacks the compiler ZeroSized representation"
                                .into(),
                        );
                    }
                    ir::EnumTagRepr::Scalar(tag) => tag.width.bits(),
                },
            };
            let bits = decode_scalar_bits(tcx, typing_env, const_val, raw_ty, width)?;
            let lit = ConstLit::Scalar { bits };
            ir::validate_constant(&t, &lit)?;
            Ok(ir::Operand::Constant { ty: t, lit })
        }
        other => Err(format!("unsupported operand: {other:?}")),
    }
}

/// Extract a slice of [`ir::RodataByte`] out of an immutable, provenance-free
/// `GlobalAlloc::Memory` allocation (`Mutability::Not`), preserving initialized
/// vs. uninitialized bytes via `InitMask`.
pub(super) fn read_rodata_bytes_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    len: usize,
) -> Result<(Vec<ir::RodataByte>, u32)> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let start = usize::try_from(offset.bytes())
        .map_err(|_| "rodata constant offset overflows usize")?;
    let end = start
        .checked_add(len)
        .ok_or("rodata constant range overflows usize")?;
    if end > alloc.len() {
        return Err(format!(
            "rodata constant range [{start}..{end}) exceeds allocation size {}",
            alloc.len()
        ));
    }
    let range = AllocRange {
        start: offset,
        size: Size::from_bytes(len),
    };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let raw = alloc.inspect_with_uninit_and_ptr_outside_interpreter(start..end);
    let init_mask = alloc.init_mask();
    let mut bytes = Vec::with_capacity(len);
    for (idx, &b) in raw.iter().enumerate() {
        let pos = Size::from_bytes(start + idx);
        if init_mask.get(pos) {
            bytes.push(ir::RodataByte::Init { byte: b });
        } else {
            bytes.push(ir::RodataByte::Uninit);
        }
    }
    let align_log2 = alloc.align.bytes().trailing_zeros();
    Ok((bytes, align_log2))
}

/// Decode a by-value array or non-zero-sized struct constant into its byte
/// image, cross-checking the model layout size against `rustc`'s layout and
/// refusing provenance (see [`read_rodata_bytes_from_alloc`]).
pub(super) fn decode_rodata_bytes_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    let Some((expected_size, _)) = ty_ir.v2_layout() else {
        return Err(format!("constant type {ty_ir:?} lacks layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for constant {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
        return Err("constant size disagrees with its layout".into());
    }
    match value {
        mir::ConstValue::ZeroSized if expected_size == 0 => Ok(ConstLit::RodataBytes {
            bytes: Vec::new(),
        }),
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if tcx.data_layout().endian != Endian::Little {
                return Err("non-little-endian array constants are unsupported".into());
            }
            if si.size().bytes() as usize != expected_size {
                return Err("scalar constant width disagrees with its type".into());
            }
            let le = si.to_bits_unchecked().to_le_bytes();
            let bytes = le[..expected_size]
                .iter()
                .map(|&byte| ir::RodataByte::Init { byte })
                .collect();
            Ok(ConstLit::RodataBytes { bytes })
        }
        mir::ConstValue::Indirect { alloc_id, offset } => {
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in by-value constants".into());
            };
            let (bytes, _) =
                read_rodata_bytes_from_alloc(&tcx, const_alloc.inner(), offset, expected_size)?;
            Ok(ConstLit::RodataBytes { bytes })
        }
        other => Err(format!("unsupported by-value constant representation: {other:?}")),
    }
}

pub(crate) fn decode_rodata_ref_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: mir::ConstValue,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    match value {
        mir::ConstValue::Slice { alloc_id, meta } => {
            let slice_len = usize::try_from(meta)
                .map_err(|_| format!("rodata slice length {meta} overflows usize"))?;
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in slice constants".into());
            };
            let inner = const_alloc.inner();
            let (bytes, align_log2) = read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?;
            // `ConstValue::Slice::alloc_id` in
            // `compiler/rustc_middle/src/mir/consts.rs` (`rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
            // > "The allocation storing the slice contents.
            // > This always points to the beginning of the allocation."
            Ok(ConstLit::RodataRef {
                bytes,
                align_log2,
                offset_bytes: 0,
                slice_len: Some(slice_len),
            })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Ptr(ptr, _)) => {
            let (prov, offset) = ptr.prov_and_relative_offset();
            let alloc_id = prov.alloc_id();
            let offset_bytes = usize::try_from(offset.bytes())
                .map_err(|_| "rodata pointer offset overflows usize")?;
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in ref constants".into());
            };
            let inner = const_alloc.inner();
            let (bytes, align_log2) = read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?;
            Ok(ConstLit::RodataRef {
                bytes,
                align_log2,
                offset_bytes,
                slice_len: None,
            })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if si.size().bytes() != 8 {
                return Err(format!(
                    "unexpected scalar width {} for rodata ref constant {ty_ir:?}",
                    si.size().bytes()
                ));
            }
            let (pt_size, pt_align) = match ty_ir {
                ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. } => match &**pointee {
                    ir::Ty::Slice { elem } => elem.v2_layout().map(|(_, a)| (0, a)),
                    ir::Ty::Str => Some((0, 0)),
                    pt => pt.v2_layout(),
                },
                _ => None,
            }
            .ok_or_else(|| format!("rodata ref type {ty_ir:?} lacks layout"))?;
            let addr = si.to_bits_unchecked();
            let align_bytes = 1u128.checked_shl(pt_align).unwrap_or(u128::MAX);
            if pt_size == 0 && addr != 0 && addr % align_bytes == 0 {
                let slice_len = match ty_ir {
                    ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. }
                        if matches!(&**pointee, ir::Ty::Slice { .. } | ir::Ty::Str) =>
                    {
                        Some(0)
                    }
                    _ => None,
                };
                Ok(ConstLit::RodataRef {
                    bytes: Vec::new(),
                    align_log2: pt_align,
                    offset_bytes: 0,
                    slice_len,
                })
            } else {
                Err(format!(
                    "non-ZST or invalid dangling integer pointer in constant {ty_ir:?}"
                ))
            }
        }
        other => Err(format!("unsupported constant reference representation: {other:?}")),
    }
}

/// Read an initialized, provenance-free little-endian scalar out of an
/// immutable (`.rodata`, `Mutability::Not`) `GlobalAlloc::Memory` allocation.
///
/// Fails closed on mutable allocations, non-little-endian targets,
/// out-of-bounds or overflowing ranges, uninitialized bytes (`InitMask`), and
/// overlapping pointer provenance (`ProvenanceMap`), matching
/// `Allocation::read_scalar` (`read_provenance = false`):
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L698-L737
pub(crate) fn read_rodata_scalar_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    width: u32,
) -> Result<u128> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if width == 0 || !width.is_multiple_of(8) || width > 128 {
        return Err(format!(
            "unsupported scalar width {width} for global allocation constant"
        ));
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let byte_len = u64::from(width / 8);
    let end = offset
        .bytes()
        .checked_add(byte_len)
        .ok_or("global allocation constant offset overflows")?;
    if end > alloc.size().bytes() {
        return Err(format!(
            "global allocation constant range [{}..{end}) exceeds allocation size {}",
            offset.bytes(),
            alloc.size().bytes()
        ));
    }
    let range = AllocRange {
        start: offset,
        size: Size::from_bytes(byte_len),
    };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let scalar = alloc
        .read_scalar(cx, range, false)
        .map_err(|err| format!("unreadable global allocation constant: {err:?}"))?;
    let mir::interpret::Scalar::Int(scalar_int) = scalar else {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    };
    if scalar_int.size().bits() != u64::from(width) {
        return Err("global allocation constant width disagrees with its type".into());
    }
    Ok(scalar_int.to_bits_unchecked())
}

/// Extract MIR unary operators (`Not`, `Neg`, and `PtrMetadata`, which "Gets
/// the metadata `M` from a `*const`/`*mut`/`&`/`&mut`"; Profile v2 executes it
/// on single-level references and raw pointers).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1603-L1617
pub(super) fn un_op(op: mir::UnOp) -> Result<ir::UnOp> {
    Ok(match op {
        mir::UnOp::Not => ir::UnOp::Not,
        mir::UnOp::Neg => ir::UnOp::Neg,
        mir::UnOp::PtrMetadata => ir::UnOp::PtrMetadata,
    })
}

/// Extract MIR cast kinds: `IntToInt`, `PtrToPtr` (raw-to-raw pointer casts;
/// `ir::Body::try_new` refuses reference sources),
/// `PointerWithExposedProvenance` ("An address-to-pointer cast that picks up
/// an exposed provenance", rendered as `ir::CastKind::IntToPtr`), and
/// `PointerCoercion::Unsize` (rendered as `ir::CastKind::Unsize`;
/// `ir::Body::try_new` admits only array-to-slice pointer/reference unsizing).
/// `Transmute` is rendered as `ir::CastKind::Transmute`, which
/// `ir::Body::try_new` admits only between an integer and a float of the same
/// size. Pointer-expose, numeric float, and subtype casts stay refused
/// exhaustively.
///
/// Every other `PointerCoercion` is refused outright rather than normalized.
/// Upstream says `ArrayToPointer` and `MutToConstPointer` "are allowed in
/// [`AnalysisPhase::Initial`] as they're needed for borrowck, but after that
/// are forbidden (including in all phases of runtime MIR)", because
/// `CleanupPostBorrowck` rewrites both: "just make them ordinary pointer casts
/// instead" (`*cast_kind = CastKind::PtrToPtr;`). Neither can therefore reach
/// `Runtime(PostCleanup)`, and the remaining coercions (`ReifyFnPointer`,
/// `UnsafeFnPointer`, and `ClosureFnPointer`) are unmodeled. Upstream also
/// notes that "reference-to-raw-ptr casts are translated into
/// `&raw mut/const *r`, i.e., they are not actually casts."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1491-L1532
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L44-L60
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/adjustment.rs#L10-L40
pub(super) fn cast_kind(kind: mir::CastKind) -> Result<ir::CastKind> {
    match kind {
        mir::CastKind::IntToInt => Ok(ir::CastKind::IntToInt),
        mir::CastKind::PtrToPtr => Ok(ir::CastKind::PtrToPtr),
        mir::CastKind::PointerWithExposedProvenance => Ok(ir::CastKind::IntToPtr),
        mir::CastKind::PointerCoercion(
            rustc_middle::ty::adjustment::PointerCoercion::Unsize,
            _,
        ) => Ok(ir::CastKind::Unsize),
        mir::CastKind::Transmute => Ok(ir::CastKind::Transmute),
        mir::CastKind::PointerExposeProvenance
        | mir::CastKind::PointerCoercion(..)
        | mir::CastKind::FloatToInt
        | mir::CastKind::FloatToFloat
        | mir::CastKind::IntToFloat
        | mir::CastKind::FnPtrToPtr
        | mir::CastKind::Subtype => Err(format!("unsupported cast kind: {kind:?}")),
    }
}

/// Preserve the ordinary MIR operators. Ordinary shifts use
/// "RHS.rem_euclid(LHS::BITS)"; `ShlUnchecked`/`ShrUnchecked` ("Like `Shl`,
/// but is UB if the RHS >= LHS::BITS or RHS < 0") and
/// `AddUnchecked`/`SubUnchecked`/`MulUnchecked` match Lean's `BinOp` UB guards
/// directly. The model interprets these operators, including signed
/// comparisons, division/remainder UB, three-way comparison (`Cmp`), unchecked
/// arithmetic and shifts, and wrapping or `(T, bool)` overflowing arithmetic,
/// rather than the adapter. `Offset` ("The `ptr.offset` operator") "has the
/// same semantics as [`offset`](pointer::offset), except that the second
/// parameter may be a `usize` as well"; `ir::Body::try_new` admits a sized
/// raw-pointer left operand with an `isize` or `usize` right operand and
/// matching destination.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1621-L1708
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1410-L1411
pub(super) fn bin_op(op: mir::BinOp) -> Result<ir::BinOp> {
    Ok(match op {
        mir::BinOp::BitAnd => ir::BinOp::BitAnd,
        mir::BinOp::BitOr => ir::BinOp::BitOr,
        mir::BinOp::BitXor => ir::BinOp::BitXor,
        mir::BinOp::Shl => ir::BinOp::Shl,
        mir::BinOp::ShlUnchecked => ir::BinOp::ShlUnchecked,
        mir::BinOp::Shr => ir::BinOp::Shr,
        mir::BinOp::ShrUnchecked => ir::BinOp::ShrUnchecked,
        mir::BinOp::Add => ir::BinOp::Add,
        mir::BinOp::Sub => ir::BinOp::Sub,
        mir::BinOp::Mul => ir::BinOp::Mul,
        mir::BinOp::AddUnchecked => ir::BinOp::AddUnchecked,
        mir::BinOp::SubUnchecked => ir::BinOp::SubUnchecked,
        mir::BinOp::MulUnchecked => ir::BinOp::MulUnchecked,
        mir::BinOp::Div => ir::BinOp::Div,
        mir::BinOp::Rem => ir::BinOp::Rem,
        mir::BinOp::AddWithOverflow => ir::BinOp::AddWithOverflow,
        mir::BinOp::SubWithOverflow => ir::BinOp::SubWithOverflow,
        mir::BinOp::MulWithOverflow => ir::BinOp::MulWithOverflow,
        mir::BinOp::Eq => ir::BinOp::Eq,
        mir::BinOp::Ne => ir::BinOp::Ne,
        mir::BinOp::Lt => ir::BinOp::Lt,
        mir::BinOp::Le => ir::BinOp::Le,
        mir::BinOp::Gt => ir::BinOp::Gt,
        mir::BinOp::Ge => ir::BinOp::Ge,
        mir::BinOp::Cmp => ir::BinOp::Cmp,
        mir::BinOp::Offset => ir::BinOp::Offset,
    })
}

/// `Use` "yields the operand unchanged, except for a potential retag."
/// `rustc` lowers ordinary assignments to `Rvalue::Use(_, WithRetag::Yes)`,
/// which in Miri (`Miri/Interpreter/Rvalue.lean` + `ValidityVisitor.lean`)
/// invokes `retagSafePointer` only on safe-pointer types (`&T`, `&mut T`,
/// `Box<T>`). `ir::Body::try_new` admits `with_retag == true` only when
/// `dst_ty.is_retag_noop()`, so future pointer/reference extensions fail
/// closed until retagging is modeled. Binary operands may have different types
/// for shifts; no casts are inserted.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1403-L1443
pub(super) fn rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Rvalue<'tcx>,
) -> Result<ir::Rvalue> {
    check_non_null_rvalue(tcx, value)?;
    Ok(match value {
        mir::Rvalue::Use(op, with_retag) => {
            let op_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let operand_ir = operand(tcx, typing_env, op)?;
            if with_retag.yes() && !op_ty.is_retag_noop() {
                ir::Rvalue::UseRetag {
                    operand: operand_ir,
                }
            } else {
                ir::Rvalue::Use {
                    operand: operand_ir,
                    with_retag: with_retag.yes(),
                }
            }
        }
        mir::Rvalue::BinaryOp(op, values) => ir::Rvalue::Binary {
            op: bin_op(*op)?,
            left: operand(tcx, typing_env, &values.0)?,
            right: operand(tcx, typing_env, &values.1)?,
        },
        mir::Rvalue::UnaryOp(op, value) => ir::Rvalue::Unary {
            op: un_op(*op)?,
            operand: operand(tcx, typing_env, value)?,
        },
        mir::Rvalue::Cast(mir::CastKind::Transmute, value, target_ty) => {
            if let Some(opnd) = try_peel_box_raw_ptr_transmute(
                tcx,
                typing_env,
                local_decls,
                value,
                *target_ty,
            )? {
                ir::Rvalue::Cast {
                    cast_kind: ir::CastKind::BoxAsRawPtr,
                    operand: opnd,
                    ty: ty(tcx, *target_ty)?,
                }
            } else {
                ir::Rvalue::Cast {
                    cast_kind: cast_kind(mir::CastKind::Transmute)?,
                    operand: operand(tcx, typing_env, value)?,
                    ty: ty(tcx, *target_ty)?,
                }
            }
        }
        mir::Rvalue::Cast(kind, value, target_ty) => ir::Rvalue::Cast {
            cast_kind: cast_kind(*kind)?,
            operand: operand(tcx, typing_env, value)?,
            ty: ty(tcx, *target_ty)?,
        },
        mir::Rvalue::Discriminant(p) => ir::Rvalue::Discriminant {
            place: place(tcx, p)?,
        },
        // `Ref` "Creates a reference of the indicated kind to the place";
        // its semantics "are essentially entirely a part of the aliasing
        // model." Profile v2 has no aliasing model, so `ir::Body::try_new`
        // admits only unprojected or `(*ref)` reborrow places, and
        // `ir::validate_local_tys_with_exemptions` refuses every body that
        // mixes reference and non-fake raw-pointer locals. `BorrowKind::Shared`
        // ("Data must be immutable and is aliasable") and `Mut` ("Data is
        // mutable and not aliasable") map to `ir::Mutability`; `Fake` borrows,
        // which `CleanupPostBorrowck` turns into `Nop`s, stay refused.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1372-L1379
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L149-L176
        mir::Rvalue::Ref(_region, borrow_kind, p) => {
            let mutability = match borrow_kind {
                mir::BorrowKind::Shared => ir::Mutability::Shared,
                mir::BorrowKind::Mut { .. } => ir::Mutability::Mut,
                mir::BorrowKind::Fake(_) => {
                    return Err(format!("unsupported fake borrow: {borrow_kind:?}"));
                }
            };
            ir::Rvalue::Ref {
                mutability,
                place: place(tcx, p)?,
            }
        }
        // `RawPtr` "Creates a raw pointer with the indicated mutability to the
        // place" and "is generated by pointer casts like `&v as *const _` or
        // raw borrow expressions like `&raw const v`." `RawPtrKind::Const` and
        // `RawPtrKind::Mut` map to `ir::Mutability`. `FakeForPtrMetadata`
        // ("Creates a raw pointer to a place that will only be used to access
        // its metadata, not the data behind the pointer. Note that this
        // limitation is *not* enforced by the validator."; "In terms of the
        // operational semantics (i.e., Miri), this is equivalent to
        // `RawPtrKind::Mut`, but will never incur a retag.") lowers to
        // `ir::Rvalue::FakeAddressOf`, and `ir::Body::try_new` enforces the
        // single-purpose `PtrMetadata` discipline (`isFakePtrMetadataLocalV2`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1394-L1401
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L180-L192
        mir::Rvalue::RawPtr(raw_kind, p) => match raw_kind {
            mir::RawPtrKind::Const => ir::Rvalue::AddressOf {
                mutability: ir::Mutability::Shared,
                place: place(tcx, p)?,
            },
            mir::RawPtrKind::Mut => ir::Rvalue::AddressOf {
                mutability: ir::Mutability::Mut,
                place: place(tcx, p)?,
            },
            mir::RawPtrKind::FakeForPtrMetadata => ir::Rvalue::FakeAddressOf {
                place: place(tcx, p)?,
            },
        },
        mir::Rvalue::Repeat(op, count) => {
            let op_ir = operand(tcx, typing_env, op)?;
            let elem_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let count_u64 = count
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated repeat count in {value:?}"))?;
            let count_usize = usize::try_from(count_u64)
                .map_err(|_| format!("repeat count {count_u64} overflows usize in {value:?}"))?;
            ir::Rvalue::Repeat {
                operand: op_ir,
                elem_ty,
                count: count_usize,
            }
        }
        // `Aggregate` "Creates an aggregate value, like a tuple or struct."
        // Arrays lower to `ir::Rvalue::AggregateArray`, and tuples (including
        // the empty unit tuple `()`) lower to `ir::Rvalue::AggregateTuple`,
        // except a tuple [`tuple_ty`] lowers to a struct, which lowers to
        // `ir::Rvalue::AggregateStruct` of that struct. For
        // `AggregateKind::Adt(def, variant, ..)`, "The second field is the
        // variant index. It's equal to 0 for struct and union expressions."
        // Among non-local structs, only sysroot
        // `core::ops::range::{RangeTo, RangeFrom, Range}` lang-item structs are
        // admitted (see [`core_range`]), requiring `VariantIdx::ZERO` and the
        // matching field count (`1` for `RangeTo`/`RangeFrom`, `2` for
        // `Range`): `usize` ranges lower to `ir::Rvalue::AggregateRange*` while
        // non-`usize` owned-data ranges lower to `ir::Rvalue::AggregateStruct`;
        // the active-field slot is for unions and must be `None`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1445-L1453
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1556
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L77-L89
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L192-L201
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L276-L285
        mir::Rvalue::Aggregate(agg_kind, ops) => match &**agg_kind {
            mir::AggregateKind::Array(elem_ty) => {
                let elem_ir = ty(tcx, *elem_ty)?;
                let mut elems = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    elems.push(operand(tcx, typing_env, op)?);
                }
                ir::Rvalue::AggregateArray {
                    elem_ty: elem_ir,
                    elems,
                }
            }
            mir::AggregateKind::Tuple => {
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand(tcx, typing_env, op)?);
                }
                // A tuple lowered to a struct ([`tuple_ty`]) is built as that
                // struct, from the same operands in the same order.
                let tuple_raw =
                    ty::Ty::new_tup_from_iter(tcx, ops.iter().map(|op| op.ty(local_decls, tcx)));
                match ty(tcx, tuple_raw)? {
                    ty_ir @ ir::Ty::Struct(_) => ir::Rvalue::AggregateStruct { ty: ty_ir, fields },
                    _ => ir::Rvalue::AggregateTuple { fields },
                }
            }
            // For `AggregateKind::Adt`, "The second field is the variant
            // index. It's equal to 0 for struct and union expressions. The
            // last field is the active field number and is present only for
            // union expressions". A crate-local struct aggregate therefore has
            // variant `0` and no active field, and its operands are indexed
            // by `FieldIdx`. The user type annotation index is a borrowck-only
            // annotation: `CleanupPostBorrowck` runs
            // `body.user_type_annotations.raw.clear();`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1550-L1556
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L81
            // A variant of a payload enum: a crate-local enum with a variant
            // that has fields, or `core::result::Result`. (`Option` is below.)
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if tcx.adt_def(*adt_did).is_enum()
                    && ((adt_did.is_local()
                        && tcx.adt_def(*adt_did).variants().iter().any(|v| !v.fields.is_empty()))
                        || core_def_path(tcx, *adt_did).as_deref()
                            == Some("core::result::Result")) =>
            {
                let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                adt_enum_aggregate(tcx, typing_env, enum_raw, *variant, &ops.raw)?
            }
            // A variant of a crate-local fieldless enum (`ty` admits it as
            // `ir::Ty::Enum` only when no variant has fields, see above). Its
            // aggregate has no operands, and its value is the variant itself
            // (`Trusted.MirSemantics.evalFieldlessEnumAggregateV2`), whose
            // discriminant becomes the tag only when the value is stored.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_enum() && substs.is_empty() =>
            {
                let enum_ir = ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?;
                if !matches!(enum_ir, ir::Ty::Enum(_)) || !ops.is_empty() {
                    return Err(format!("unsupported fieldless enum aggregate: {value:?}"));
                }
                ir::Rvalue::AggregateAdtEnum {
                    ty: enum_ir,
                    variant_idx: variant.as_usize(),
                    fields: Vec::new(),
                }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _user_ty, active_field)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_struct() =>
            {
                if variant.as_usize() != 0 || active_field.is_some() {
                    return Err(format!("unsupported struct aggregate: {value:?}"));
                }
                let struct_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                let struct_ir = ty(tcx, struct_raw)?;
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand(tcx, typing_env, op)?);
                }
                ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None) if substs.len() == 1 => {
                let Some(arg_ty) = substs[0].as_type() else {
                    return Err(format!("unsupported ADT aggregate: {value:?}"));
                };
                if let Some(range) = core_range(tcx, *adt_did) {
                    if *variant != rustc_abi::VariantIdx::ZERO || !tcx.adt_def(*adt_did).is_struct()
                    {
                        return Err(format!("unsupported ADT aggregate: {value:?}"));
                    }
                    let range_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    match (ty(tcx, range_raw)?, range, ops.len()) {
                        (ir::Ty::RangeTo { elem }, CoreRange::To, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateRangeTo { elem_ty: *elem, end: op }
                        }
                        (ir::Ty::RangeFrom { elem }, CoreRange::From, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateRangeFrom { elem_ty: *elem, start: op }
                        }
                        (ir::Ty::Range { elem }, CoreRange::Range, 2) => {
                            let start =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            let end =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(1)])?;
                            ir::Rvalue::AggregateRange { elem_ty: *elem, start, end }
                        }
                        (struct_ir @ ir::Ty::Struct(_), CoreRange::To | CoreRange::From, 1)
                        | (struct_ir @ ir::Ty::Struct(_), CoreRange::Range, 2) => {
                            let mut fields = Vec::with_capacity(ops.len());
                            for op in ops.iter() {
                                fields.push(operand(tcx, typing_env, op)?);
                            }
                            ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else if is_core_option(tcx, *adt_did)
                    && matches!(
                        ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?,
                        ir::Ty::AdtEnum(_)
                    )
                {
                    // An `Option<T>` without a `MirTy.option` layout is a
                    // payload enum (`ty_in`).
                    let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    adt_enum_aggregate(tcx, typing_env, enum_raw, *variant, &ops.raw)?
                } else if is_core_option(tcx, *adt_did) {
                    let elem_ty = ty(tcx, arg_ty)?;
                    match (variant.as_usize(), ops.len()) {
                        (0, 0) => ir::Rvalue::AggregateOption {
                            variant_idx: 0,
                            inner_ty: elem_ty,
                            payload: None,
                        },
                        (1, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateOption {
                                variant_idx: 1,
                                inner_ty: elem_ty,
                                payload: Some(Box::new(op)),
                            }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else {
                    return Err(format!("unsupported non-core ADT aggregate: {value:?}"));
                }
            }
            // `core::cmp::Ordering` (`#[lang = "Ordering"]`, `#[repr(i8)]` with
            // `Less = -1`, `Equal = 0`, `Greater = 1`;
            // `library/core/src/cmp.rs:400-415`, `rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) lowers its zero-field
            // variant aggregates to `ir::Rvalue::AggregateOrdering` keyed by
            // `adt.discriminant_for_variant` rather than variant index order.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if substs.is_empty()
                    && ops.is_empty()
                    && tcx.is_lang_item(*adt_did, rustc_hir::LangItem::OrderingEnum) =>
            {
                let adt = tcx.adt_def(*adt_did);
                if !adt.is_enum() {
                    return Err(format!("unsupported non-enum Ordering aggregate: {value:?}"));
                }
                let discr = adt.discriminant_for_variant(tcx, *variant);
                let discr_ty = int_ty(discr.ty)?;
                if discr_ty
                    != (IntTy {
                        width: IntWidth::I8,
                        signed: true,
                    })
                {
                    return Err(format!(
                        "Ordering aggregate discriminant type disagrees with i8: {discr_ty:?}"
                    ));
                }
                let tag_bits = u8::try_from(discr.val).map_err(|_| {
                    format!("Ordering aggregate discriminant {:#x} exceeds i8", discr.val)
                })?;
                if !matches!(tag_bits, 0 | 1 | 0xff) {
                    return Err(format!(
                        "invalid Ordering aggregate discriminant {tag_bits:#x}"
                    ));
                }
                ir::Rvalue::AggregateOrdering { tag_bits }
            }
            mir::AggregateKind::Closure(def, args) => {
                super::closures::closure_aggregate(tcx, typing_env, *def, args, &ops.raw)?
            }
            _ => return Err(format!("unsupported rvalue aggregate: {value:?}")),
        },
        other => return Err(format!("unsupported rvalue: {other:?}")),
    })
}

/// Storage markers survive capture (`"Using a local in any way (not only
/// reading/writing from it) while it is unallocated is UB."`).
/// `PlaceMention` survives capture because `-Zmir-preserve-ub` disables
/// `RemovePlaceMention`. Unprojected `Sized` locals are recorded as
/// [`ir::Statement::PlaceMention`], validated as `Sized` in
/// [`ir::Body::try_new`], and lowered to `StatementKind.nop` matching Miri
/// (`eval_place` + `local_to_place` check only local bounds without `.access()`
/// or loading memory; see `Trusted/MirSemantics.lean` and
/// `Trusted/MirAst/Statements.lean`). A mention with projections (`"When
/// executed at runtime, this computes the given place, but then discards it
/// without doing a load."`) can dereference pointers or project fields, so it
/// is recorded as [`ir::Statement::PlaceMentionPlace`] and lowered to
/// `StatementKind.placeMention`, which Profile v2 evaluates as a non-moving
/// read. `Nop` alone has no effect.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L364-L393
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L442-L443
pub(super) fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    stmt: &mir::StatementKind<'tcx>,
) -> Result<ir::Statement> {
    Ok(match stmt {
        mir::StatementKind::Assign(value) => {
            let p = place(tcx, &value.0)?;
            let rv = rvalue(tcx, typing_env, local_decls, &value.1)?;
            if p.projection.is_empty() {
                ir::Statement::Assign {
                    local: p.local,
                    value: rv,
                }
            } else {
                ir::Statement::AssignPlace { place: p, value: rv }
            }
        }
        mir::StatementKind::StorageLive(local) => ir::Statement::StorageLive {
            local: local.as_u32(),
        },
        mir::StatementKind::StorageDead(local) => ir::Statement::StorageDead {
            local: local.as_u32(),
        },
        mir::StatementKind::PlaceMention(mention) => {
            if mention.projection.is_empty() {
                ir::Statement::PlaceMention {
                    local: mention.local.as_u32(),
                }
            } else {
                ir::Statement::PlaceMentionPlace {
                    place: place(tcx, mention)?,
                }
            }
        }
        mir::StatementKind::Nop => ir::Statement::Nop,
        other => return Err(format!("unsupported statement: {other:?}")),
    })
}

/// Recognize the pointer temporary that `rustc`'s `ElaborateBoxDerefs` pass
/// introduces for each `*b` dereference of a `Box<P>` and lower it to
/// `CastKind::BoxAsRawPtr` of the box itself. The pass builds a `*const P`
/// temporary from a transmute of the box's `Unique<P>`/`NonNull<P>` pointer
/// field (`compiler/rustc_mir_transform/src/elaborate_box_derefs.rs`, lines
/// 23, 29-34, and 68-83, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > let ptr_ty = Ty::new_imm_ptr(tcx, pointee);
///
/// > [PlaceElem::Field(FieldIdx::ZERO, unique_ty),
/// > PlaceElem::Field(FieldIdx::ZERO, nonnull_ty)]
///
/// (one line upstream)
///
/// > Rvalue::Cast(
/// >     CastKind::Transmute,
/// >     Operand::Copy(
/// >         Place::from(place.local)
/// >             .project_deeper(&build_projection(unique_ty, nonnull_ty),
/// > tcx),
/// >     ),
/// >     ptr_ty,
/// > ),
///
/// (the `project_deeper` line is wrapped here), so this matches exactly a
/// transmute of `<place>.0.0` (with `Unique` and
/// `NonNull` field types) of a `Box<P, Global>` place to a raw pointer to `P`.
/// `promote_box_as_ref` turns admitted uses into `CastKind::BoxAsRef`, and
/// `ir::check_cast_types` refuses the rest. Any other transmute is left to the
/// caller, which refuses it.
// RUSTC-WORKAROUND(#4367): peel rustc 1.98's `ElaborateBoxDerefs` transmute
// of `<box>.0.0`; rustc 1.99 lowers `*b` with `BoxDerefTransmute` instead.
pub(super) fn try_peel_box_raw_ptr_transmute<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Operand<'tcx>,
    target_ty: ty::Ty<'tcx>,
) -> Result<Option<ir::Operand>> {
    let ty::RawPtr(target_pointee, _) = *target_ty.kind() else {
        return Ok(None);
    };
    let (is_move, src_place) = match value {
        mir::Operand::Copy(p) => (false, p),
        mir::Operand::Move(p) => (true, p),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => return Ok(None),
    };
    let proj = src_place.projection;
    if proj.len() < 2 {
        return Ok(None);
    }
    let prefix = &proj[..proj.len() - 2];
    let mir::ProjectionElem::Field(f0, uniq_ty) = proj[proj.len() - 2] else {
        return Ok(None);
    };
    let mir::ProjectionElem::Field(f1, nn_ty) = proj[proj.len() - 1] else {
        return Ok(None);
    };
    if f0.as_usize() != 0
        || f1.as_usize() != 0
        || !is_unique_ptr_ty(tcx, uniq_ty)
        || !is_nonnull_ptr_ty(tcx, nn_ty)
    {
        return Ok(None);
    }
    let mut place_ty = mir::PlaceTy::from_ty(local_decls[src_place.local].ty);
    for elem in prefix {
        place_ty = place_ty.projection_ty(tcx, *elem);
    }
    let ty::Adt(adt, args) = *place_ty.ty.kind() else {
        return Ok(None);
    };
    if !tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
        || core_or_alloc_def_path(tcx, adt.did()).as_deref() != Some("alloc::boxed::Box")
        || !matches!(args.len(), 1 | 2)
        || !args.get(1).is_none_or(|a| {
            a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
        })
    {
        return Ok(None);
    }
    if args[0].as_type() != Some(target_pointee) {
        return Ok(None);
    }
    let _ = typing_env;
    let mut peeled_proj = Vec::with_capacity(prefix.len());
    for elem in prefix {
        match *elem {
            mir::ProjectionElem::Deref => peeled_proj.push(ir::PlaceElem::Deref),
            mir::ProjectionElem::Field(idx, field_ty) => peeled_proj.push(ir::PlaceElem::Field {
                index: idx.as_usize(),
                ty: ty(tcx, field_ty)?,
            }),
            other => {
                return Err(format!(
                    "unsupported Box projection `{other:?}` in `{src_place:?}`"
                ));
            }
        }
    }
    let peeled_ir = ir::Place {
        local: src_place.local.as_u32(),
        projection: peeled_proj,
    };
    Ok(Some(match (is_move, peeled_ir.projection.is_empty()) {
        (false, true) => ir::Operand::Copy {
            local: peeled_ir.local,
        },
        (false, false) => ir::Operand::CopyPlace { place: peeled_ir },
        (true, true) => ir::Operand::Move {
            local: peeled_ir.local,
        },
        (true, false) => ir::Operand::MovePlace { place: peeled_ir },
    }))
}
