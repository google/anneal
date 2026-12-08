// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CTFE allowlist regression suites and unmonomorphized CTFE bypass rejections.

use crate::common::*;

#[test]
fn captures_reject_ctfe_nonlocal_adt_opaque_fndef_defaults_inherent_and_where_clauses() {
    // Non-local generic ADT wrapping an associated type (`Peekable<S>`).
    let peekable_src = br#"struct S;
impl core::iter::Iterator for S {
    type Item = [u8; { core::panic::Location::caller().file().len() }];
    fn next(&mut self) -> Option<Self::Item> {
        None
    }
}
const N: usize = core::mem::size_of::<core::iter::Peekable<S>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let peekable_fix = Capture::new(peekable_src);
    let peekable_out = peekable_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&peekable_out, "Peekable<S>");

    // Uncalled FnDef passed into CTFE (`size_of_ret(sneaky)` and
    // late-bound `'a`).
    let fndef_src = br#"fn sneaky() -> [u8; { core::panic::Location::caller().file().len() }] {
    unreachable!()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let fndef_fix = Capture::new(fndef_src);
    let fndef_out = fndef_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&fndef_out, "FnDef size_of_ret(sneaky)");

    let fndef_hrtb_src = br#"fn sneaky<'a>(_: &'a ()) -> (&'a (), [u8; { core::panic::Location::caller().file().len() }]) {
    unreachable!()
}
const fn size_of_ret<F: FnOnce(&'static ()) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let fndef_hrtb_fix = Capture::new(fndef_hrtb_src);
    let fndef_hrtb_out = fndef_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&fndef_hrtb_out, "FnDef late-bound region sneaky<'a>");

    // Opaque `-> impl Sized` return types (monomorphic, late-bound `'a`,
    // generic, plus benign).
    let opaque_src = br#"fn hidden_opaque() -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_fix = Capture::new(opaque_src);
    let opaque_out = opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_out, "opaque impl Sized");

    let opaque_hrtb_src = br#"fn hidden_opaque_hr<'a>(x: &'a ()) -> impl Sized + 'a {
    (x, [0u8; { core::panic::Location::caller().file().len() }])
}
const fn size_of_ret<F: FnOnce(&'static ()) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque_hr);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_hrtb_fix = Capture::new(opaque_hrtb_src);
    let opaque_hrtb_out = opaque_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_hrtb_out, "opaque impl Sized + 'a");

    let opaque_generic_src = br#"fn hidden_opaque_gen<T>(_: T) -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
const fn size_of_ret<F: FnOnce(u8) -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(hidden_opaque_gen::<u8>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_generic_fix = Capture::new(opaque_generic_src);
    let opaque_generic_out = opaque_generic_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&opaque_generic_out, "generic opaque impl Sized");

    let opaque_ok_src = br#"fn benign_opaque() -> impl Sized {
    assert!(true);
    1usize
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(benign_opaque);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_ok_fix = Capture::new(opaque_ok_src);
    let opaque_ok_out = opaque_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_ok_out.status.success(),
        "expected benign opaque impl Sized in CTFE to succeed:\n{}\n{}",
        stdout(&opaque_ok_out),
        stderr(&opaque_ok_out)
    );

    // Closure, async fn/block coroutine, and nested callee/opaque CTFE
    // channels, alongside benign unwrap()/closure opaque returns.
    let via_callee_opaque_src =
        br#"fn g() -> [u8; { core::panic::Location::caller().file().len() }] {
    [0; { core::panic::Location::caller().file().len() }]
}
fn h() -> impl Sized {
    g()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let via_callee_opaque_fix = Capture::new(via_callee_opaque_src);
    let via_callee_opaque_out = via_callee_opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&via_callee_opaque_out, "opaque calling callee g()");

    let closure_const_src = br#"const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(|| [0u8; { core::panic::Location::caller().file().len() }]);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_const_fix = Capture::new(closure_const_src);
    let closure_const_out = closure_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_const_out, "closure inferred return in const");

    let closure_capture_src =
        br#"const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = {
    let a = [0u8; { core::panic::Location::caller().file().len() }];
    let c = move || a;
    size_of_ret(c)
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_capture_fix = Capture::new(closure_capture_src);
    let closure_capture_out = closure_capture_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_capture_out, "closure capture in const");

    let closure_in_opaque_src = br#"fn h() -> impl Sized {
    let c = || [0u8; { core::panic::Location::caller().file().len() }];
    c()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let closure_in_opaque_fix = Capture::new(closure_in_opaque_src);
    let closure_in_opaque_out = closure_in_opaque_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&closure_in_opaque_out, "closure inside opaque body");

    let async_fn_src = br#"async fn h() {
    let x = [0u8; { core::panic::Location::caller().file().len() }];
    core::future::ready(()).await;
    drop(x);
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let async_fn_fix = Capture::new(async_fn_src);
    let async_fn_out = async_fn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&async_fn_out, "async fn coroutine state");

    let async_block_src = br#"fn h() -> impl core::future::Future<Output = ()> {
    async {
        let x = [0u8; { core::panic::Location::caller().file().len() }];
        core::future::ready(()).await;
        drop(x);
    }
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let async_block_fix = Capture::new(async_block_src);
    let async_block_out = async_block_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&async_block_out, "async block coroutine state");

    let nested_opaque_async_src = br#"fn g() -> impl Sized {
    [0u8; { core::panic::Location::caller().file().len() }]
}
async fn h() {
    let x = g();
    core::future::ready(()).await;
    drop(x);
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let nested_opaque_async_fix = Capture::new(nested_opaque_async_src);
    let nested_opaque_async_out = nested_opaque_async_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&nested_opaque_async_out, "nested opaque in async fn");

    let opaque_unwrap_ok_src = br#"fn h() -> impl Sized {
    Some(1u8).unwrap()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_unwrap_ok_fix = Capture::new(opaque_unwrap_ok_src);
    let opaque_unwrap_ok_out = opaque_unwrap_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_unwrap_ok_out.status.success(),
        "expected benign Option::unwrap inside opaque fn to succeed:\n{}\n{}",
        stdout(&opaque_unwrap_ok_out),
        stderr(&opaque_unwrap_ok_out)
    );

    let opaque_closure_ok_src = br#"fn h() -> impl Sized {
    let c = || 1u8;
    c()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let opaque_closure_ok_fix = Capture::new(opaque_closure_ok_src);
    let opaque_closure_ok_out = opaque_closure_ok_fix.selected_command().output().unwrap();
    assert!(
        opaque_closure_ok_out.status.success(),
        "expected benign closure inside opaque fn to succeed:\n{}\n{}",
        stdout(&opaque_closure_ok_out),
        stderr(&opaque_closure_ok_out)
    );

    // Trait generic type and const defaults with `typeck == None` or
    // non-typeck context.
    let trait_def_ty_src =
        br#"trait BadTr<T, U = (T, [u8; { core::panic::Location::caller().file().len() }])> {}
struct S;
impl BadTr<u8> for S {}
const fn ok<X: BadTr<u8>>() -> usize {
    1
}
const N: usize = ok::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_def_ty_fix = Capture::new(trait_def_ty_src);
    let trait_def_ty_out = trait_def_ty_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_def_ty_out, "defaulted trait type param");

    let trait_def_const_src =
        br#"trait BadConstTr<const K: usize = { core::panic::Location::caller().file().len() }> {}
struct S;
impl BadConstTr for S {}
const fn ok<X: BadConstTr>() -> usize {
    1
}
const N: usize = ok::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_def_const_fix = Capture::new(trait_def_const_src);
    let trait_def_const_out = trait_def_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_def_const_out, "defaulted trait const param");

    // Defaulted ADT parameter referencing an earlier generic parameter
    // (`BadTy<u8>`) with ambient `Location::caller()` is refused crate-wide
    // (including when overridden via `BadTy<u8, ()>`), as well as inside an
    // outer struct and normalizing projection.
    let outer_default_override_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
#[allow(dead_code)]
struct OuterGood(BadTy<u8, ()>);
const N: usize = core::mem::size_of::<OuterGood>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let outer_override_fix = Capture::new(outer_default_override_src);
    let outer_override_out = outer_override_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &outer_override_out,
        "crate-wide ambient ADT type default refused even when overridden",
    );

    let outer_default_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
#[allow(dead_code)]
struct OuterTy(BadTy<u8>);
const N: usize = core::mem::size_of::<OuterTy>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let outer_default_fix = Capture::new(outer_default_src);
    let outer_default_out = outer_default_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&outer_default_out, "OuterTy(BadTy<u8>)");

    let proj_erase_default_src = br#"#[allow(dead_code)]
struct BadTy<A, B = ([A; 0], [u8; { core::panic::Location::caller().file().len() }])>(A, B);
trait EraseToUsize {
    type Out;
}
impl<T> EraseToUsize for T {
    type Out = usize;
}
pub fn selected(x: <BadTy<u8> as EraseToUsize>::Out) -> usize {
    x
}
"#;
    let proj_erase_fix = Capture::new(proj_erase_default_src);
    let proj_erase_out = proj_erase_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&proj_erase_out, "<BadTy<u8> as EraseToUsize>::Out");

    // Two inherent impls with identical generic arity: an unselected ambient
    // associated const is refused crate-wide, while pure inherent impls capture
    // cleanly.
    let inherent_unify_src = br#"struct A<T>(T);
struct B<T>(T);
struct Wrap<T>(T);
impl<T> Wrap<A<T>> {
    const BAD: usize = core::panic::Location::caller().file().len();
}
impl<T> Wrap<B<T>> {
    const GOOD: usize = 7;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(Wrap::<B<u8>>::GOOD)
}
"#;
    let inherent_unify_fix = Capture::new(inherent_unify_src);
    let inherent_unify_out = inherent_unify_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &inherent_unify_out,
        "crate-wide ambient inherent impl assoc const refused",
    );
    let pure_inherent_unify_src = br#"struct A<T>(T);
struct B<T>(T);
struct Wrap<T>(T);
impl<T> Wrap<A<T>> {
    const OTHER: usize = 3;
}
impl<T> Wrap<B<T>> {
    const GOOD: usize = 7;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(Wrap::<B<u8>>::GOOD)
}
"#;
    let pure_inherent_fix = Capture::new(pure_inherent_unify_src);
    let pure_inherent_out = pure_inherent_fix.selected_command().output().unwrap();
    assert!(
        pure_inherent_out.status.success(),
        "expected pure inherent impl unification to succeed:\n{}\n{}",
        stdout(&pure_inherent_out),
        stderr(&pure_inherent_out)
    );

    // Where-clause predicates on ADTs, traits, and impl blocks.
    let where_struct_src = br#"struct WhereS
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized;
const N: usize = core::mem::size_of::<WhereS>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let where_struct_fix = Capture::new(where_struct_src);
    let where_struct_out = where_struct_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_struct_out, "struct where-clause");

    let where_impl_src = br#"trait Tr {
    const N: usize;
}
struct S;
impl<T> Tr for T
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    const N: usize = 1;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::N)
}
"#;
    let where_impl_fix = Capture::new(where_impl_src);
    let where_impl_out = where_impl_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_impl_out, "impl where-clause");

    // Benign external trait default (`PartialEq<Rhs = Self>`) must still
    // succeed.
    let eq_src = br#"const fn helper<T: PartialEq>() -> usize {
    1
}
const N: usize = helper::<u32>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let eq_fix = Capture::new(eq_src);
    let eq_out = eq_fix.selected_command().output().unwrap();
    assert!(
        eq_out.status.success(),
        "expected benign PartialEq<Rhs = Self> omitted default to succeed:\n{}\n{}",
        stdout(&eq_out),
        stderr(&eq_out)
    );

    compile_captured_lean_if_trusted_sources_present(
        &pure_inherent_fix.output.join("Captured.lean"),
    );
    compile_captured_lean_if_trusted_sources_present(&eq_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_mono_instantiate_ty_alias_and_projection() {
    let alias_src = br#"const LEN: usize = core::panic::Location::caller().file().len();
type Buf = [u8; LEN];
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let alias_fix = Capture::new(alias_src);
    let alias_out = alias_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["Buf"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&alias_out, "instantiate type alias");

    let proj_alias_src = br#"trait Tr {
    type Assoc;
}
impl Tr for () {
    type Assoc = [u8; { core::panic::Location::caller().file().len() }];
}
type Proj = <() as Tr>::Assoc;
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let proj_fix = Capture::new(proj_alias_src);
    let proj_out = proj_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["Proj"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&proj_out, "instantiate projection alias");

    let where_inst_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S {
    type A = [u8; {
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }];
}
pub fn generic_where<T: Tr<A = U>, U>(x: usize) -> usize {
    x.wrapping_add(core::mem::size_of::<U>() * 0 + 1)
}
"#;
    let where_fix = Capture::new(where_inst_src);
    let where_out = where_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_where","args":["S", "[u8; 4]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&where_out, "instantiate where projection equality");

    let trait_where_inst_src = br#"pub trait Tr {
    type A;
}
pub trait CallTr<U> {
    fn call(x: usize) -> usize
    where
        Self: Tr<A = U>;
}
pub struct S;
impl Tr for S {
    type A = [u8; {
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }];
}
impl CallTr<[u8; 4]> for S {
    fn call(x: usize) -> usize {
        x.wrapping_add(1)
    }
}
"#;
    let trait_where_fix = Capture::new(trait_where_inst_src);
    let trait_where_out = trait_where_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"CallTr::call","args":["S", "[u8; 4]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(
        &trait_where_out,
        "instantiate trait method where projection equality",
    );

    let where_nested_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    type A = u8;
}
pub fn generic_where<T: Tr>(x: usize) -> usize {
    x
}
"#;
    let where_nested_fix = Capture::new(where_nested_src);
    let where_nested_out = where_nested_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_where","args":["S"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&where_nested_out, "instantiate impl where predicate");

    let ok_src = br#"type OkBuf = [u8; 4];
pub fn generic_fn<T>(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<T>() })
}
"#;
    let ok_fix = Capture::new(ok_src);
    let ok_out = ok_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["OkBuf"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected benign OkBuf instantiate capture to succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_where_projection_nested_impl_and_allow_inferred_ty_alias() {
    let where_proj_src = br#"trait Tr {
    type A;
}
struct S;
impl Tr for S {
    type A = [u8; { core::panic::Location::caller().file().len() }];
}
const fn hidden_sz<T, U>() -> usize
where
    T: Tr<A = U>,
{
    core::mem::size_of::<U>()
}
const SZ: usize = hidden_sz::<S, _>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let where_proj_fix = Capture::new(where_proj_src);
    let where_proj_out = where_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&where_proj_out, "where projection equality");

    let nested_impl_src = br#"trait Helper {}
trait Tr {
    type A;
}
struct S;
impl Helper for S where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
impl<T: Helper> Tr for T {
    type A = u8;
}
const SZ: usize = core::mem::size_of::<<S as Tr>::A>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let nested_impl_fix = Capture::new(nested_impl_src);
    let nested_impl_out = nested_impl_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&nested_impl_out, "nested impl bound");

    let ty_alias_where_src = br#"#[allow(type_alias_bounds)]
type WhereAlias
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
= u8;
const N: usize = {
    let _: WhereAlias = 0;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let ty_alias_where_fix = Capture::new(ty_alias_where_src);
    let ty_alias_where_out = ty_alias_where_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&ty_alias_where_out, "type alias where predicate");

    let ty_alias_trait_default_src =
        br#"trait BadTr<T, U = (T, [u8; core::panic::Location::caller().file().len()])> {}
struct S;
impl BadTr<u8> for S {}
#[allow(type_alias_bounds)]
type Alias<X: BadTr<u8>> = core::marker::PhantomData<X>;
const N: usize = {
    let _: Alias<S> = core::marker::PhantomData;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let ty_alias_trait_def_fix = Capture::new(ty_alias_trait_default_src);
    let ty_alias_trait_def_out = ty_alias_trait_def_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&ty_alias_trait_def_out, "type alias trait default");

    let bad_inferred_alias_src = br#"type BadAlias<T> = (T, [u8; {
    if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
}]);
pub fn selected(v: u8) -> u8 {
    let x: BadAlias<_> = (v, [0u8; 1]);
    x.0
}
"#;
    let bad_alias_fix = Capture::new(bad_inferred_alias_src);
    let bad_alias_out = bad_alias_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&bad_alias_out, "inferred bad type alias");

    let bad_proj_alias_src = br#"trait BadTr {
    type Out;
}
impl BadTr for u8 {
    type Out = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
    }];
}
type ProjBad<T> = (T, <T as BadTr>::Out);
pub fn selected(v: u8) -> u8 {
    let x: ProjBad<_> = (v, [0u8; 1]);
    x.0
}
"#;
    let bad_proj_fix = Capture::new(bad_proj_alias_src);
    let bad_proj_out = bad_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&bad_proj_out, "inferred projection bad type alias");

    let ok_inferred_alias_src = br#"trait OkTr {
    type Out;
}
impl OkTr for u8 {
    type Out = u16;
}
type MyAlias<T> = (T, u8);
type ProjOk<T> = <T as OkTr>::Out;
type PairOk<T> = (T, <T as OkTr>::Out);
pub fn selected(v: u8) -> u16 {
    let x: MyAlias<_> = (v, 2u8);
    let _q: Option<ProjOk<u8>> = None;
    let r: PairOk<_> = (x.0, 3u16);
    if _q.is_none() && x.1 == 2 && r.0 == v {
        r.1
    } else {
        0
    }
}
"#;
    let ok_alias_fix = Capture::new(ok_inferred_alias_src);
    let ok_alias_out = ok_alias_fix.selected_command().output().unwrap();
    assert!(
        ok_alias_out.status.success(),
        "expected benign inferred generic type aliases to succeed:\n{}\n{}",
        stdout(&ok_alias_out),
        stderr(&ok_alias_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_alias_fix.output.join("Captured.lean"));
}

#[test]
fn captures_reject_ctfe_higher_ranked_binder_projections_and_unresolved_ty_aliases() {
    // Higher-ranked `for<'a> fn(...)` signature projection.
    let hrtb_fn_src = br#"trait Tr<'a> {
    type Out;
}
impl<'a> Tr<'a> for () {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait Tag {
    const TAG: usize;
}
impl Tag for for<'a> fn(&'a (), [u8; 1]) {
    const TAG: usize = 1;
}
impl Tag for for<'a> fn(&'a (), [u8; 2]) {
    const TAG: usize = 2;
}
fn sneaky(_: for<'a> fn(&'a (), <() as Tr<'a>>::Out)) {}
const fn leak<A: Tag, F: FnOnce(A) + Copy>(_f: F) -> usize {
    A::TAG
}
const LEAKED: usize = leak(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(LEAKED)
}
"#;
    let hrtb_fn_fix = Capture::new(hrtb_fn_src);
    let hrtb_fn_out = hrtb_fn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&hrtb_fn_out, "higher-ranked fn ptr projection");

    // Higher-ranked `dyn for<'a> ...` existential projection.
    let hrtb_dyn_src = br#"trait Tr<'a> {
    type Out;
}
impl<'a> Tr<'a> for () {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait DynTr<'a> {
    type X;
}
trait Tag {
    const TAG: usize;
}
impl Tag for &(dyn for<'a> DynTr<'a, X = [u8; 1]> + 'static) {
    const TAG: usize = 1;
}
impl Tag for &(dyn for<'a> DynTr<'a, X = [u8; 2]> + 'static) {
    const TAG: usize = 2;
}
fn sneaky(_: &(dyn for<'a> DynTr<'a, X = <() as Tr<'a>>::Out> + 'static)) {}
const fn leak<A: Tag, F: FnOnce(A) + Copy>(_f: F) -> usize {
    A::TAG
}
const LEAKED: usize = leak(sneaky);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(LEAKED)
}
"#;
    let hrtb_dyn_fix = Capture::new(hrtb_dyn_src);
    let hrtb_dyn_out = hrtb_dyn_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&hrtb_dyn_out, "higher-ranked dyn projection");

    // Generic type alias with `for<'a> fn(...)` argument and erased parameter.
    let alias_hrtb_src = br#"trait Erase {
    type Unit;
}
impl<T: ?Sized> Erase for T {
    type Unit = ();
}
const fn helper() -> usize {
    core::panic::Location::caller().line() as usize
}
type BadAliasDirect<T: ?Sized> = (<T as Erase>::Unit, [u8; helper()]);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(const { core::mem::size_of::<BadAliasDirect<for<'a> fn(&'a u8)>>() })
}
"#;
    let alias_hrtb_fix = Capture::new(alias_hrtb_src);
    let alias_hrtb_out = alias_hrtb_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&alias_hrtb_out, "type alias with higher-ranked arg");

    // Generic type alias with `dyn Send` argument, projection, and omitted
    // const default.
    let alias_dyn_proj_src = br#"trait Tr {
    type Out;
}
impl Tr for u8 {
    type Out = [u8; if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }];
}
trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
#[allow(dead_code)]
struct Wrapper<const N: usize = { core::panic::Location::caller().file().len() }>([u8; N]);
type SneakyProj<A, B: ?Sized> = Option<(<A as Tr>::Out, <B as Erase>::Out)>;
type SneakyDef<B: ?Sized> = Option<(Wrapper, <B as Erase>::Out)>;
const fn sz<T>(_x: &Option<T>) -> usize {
    core::mem::size_of::<T>()
}
pub fn selected(v: usize) -> usize {
    let a: SneakyProj<u8, dyn Send> = None;
    v.wrapping_add(sz(&a))
}
pub fn selected_def(v: usize) -> usize {
    let b: SneakyDef<dyn Send> = None;
    v.wrapping_add(sz(&b))
}
"#;
    let alias_dyn_proj_fix = Capture::new(alias_dyn_proj_src);
    let alias_dyn_proj_out = alias_dyn_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&alias_dyn_proj_out, "type alias with dyn Send projection");
    let alias_dyn_def_out =
        alias_dyn_proj_fix.command().arg("--select").arg("selected_def").output().unwrap();
    assert_unsupported_location_audit(
        &alias_dyn_def_out,
        "type alias with dyn Send omitted default",
    );

    // Pure generic type alias over `dyn Send` succeeds cleanly under
    // compiler-authoritative CTFE auditing (no HIR typeck fallback needed).
    let no_typeck_alias_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type Inner<B: ?Sized> = <B as Erase>::Out;
type Outer = Inner<dyn Send>;
const SZ: usize = core::mem::size_of::<Outer>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let no_typeck_fix = Capture::new(no_typeck_alias_src);
    let no_typeck_out = no_typeck_fix.selected_command().output().unwrap();
    assert!(
        no_typeck_out.status.success(),
        "expected pure generic type alias over dyn Send to succeed:\n{}\n{}",
        stdout(&no_typeck_out),
        stderr(&no_typeck_out)
    );

    // Pure `const { ... }` blocks inside closures nested within generic
    // functions and methods succeed, while ambient CTFE inside such inline
    // consts still fails closed.
    let generic_closure_ok_src = br#"struct Holder<T>(core::marker::PhantomData<T>);
impl<T> Holder<T> {
    fn method_inline<U>() -> impl Sized {
        let c = || const { core::mem::size_of::<(T, U)>() + 1 };
        c()
    }
}
fn generic_closure_twice<T>() -> impl Sized {
    let f = || {
        let g = || const { core::mem::size_of::<T>() + 2 };
        g()
    };
    f()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N1: usize = size_of_ret(generic_closure_twice::<u32>);
const N2: usize = size_of_ret(Holder::<u8>::method_inline::<u16>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N1).wrapping_add(N2)
}
"#;
    let gc_ok_fix = Capture::new(generic_closure_ok_src);
    let gc_ok_out = gc_ok_fix.selected_command().output().unwrap();
    assert!(
        gc_ok_out.status.success(),
        "expected pure inline const inside nested generic closures to succeed:\n{}\n{}",
        stdout(&gc_ok_out),
        stderr(&gc_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&gc_ok_fix.output.join("Captured.lean"));

    let generic_closure_bad_src = br#"fn generic_closure_bad<T>() -> impl Sized {
    let f = || const { core::panic::Location::caller().line() as usize };
    f()
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const BAD: usize = size_of_ret(generic_closure_bad::<u32>);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(BAD)
}
"#;
    let gc_bad_fix = Capture::new(generic_closure_bad_src);
    let gc_bad_out = gc_bad_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&gc_bad_out, "inline const inside generic closure");
}

#[test]
fn captures_reject_ctfe_trait_defs_unsize_coercions_and_nested_items() {
    // 1. Trait declaration where-clauses via assoc const, assoc type, trait
    // bound, and `--instantiate`.
    let trait_where_const_src = br#"struct Check;
trait Tag<const K: usize> {}
impl Tag<4> for Check {}
trait Tr
where
    Check: Tag<{
        if core::panic::Location::caller().file().is_empty() { 4 } else { 4 }
    }>,
{
    const X: usize;
}
struct S;
impl Tr for S {
    const X: usize = 3;
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::X)
}
pub fn generic_tr<T: Tr>(x: usize) -> usize {
    x.wrapping_add(1)
}
"#;
    let trait_where_const_fix = Capture::new(trait_where_const_src);
    let trait_where_const_out = trait_where_const_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_where_const_out, "trait where-clause via assoc const");
    let trait_where_inst_out = trait_where_const_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_tr","args":["S"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(&trait_where_inst_out, "trait where-clause via instantiate");

    let trait_where_proj_src = br#"trait Tr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    type A;
}
struct S;
impl Tr for S {
    type A = u8;
}
const N: usize = core::mem::size_of::<<S as Tr>::A>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let trait_where_proj_fix = Capture::new(trait_where_proj_src);
    let trait_where_proj_out = trait_where_proj_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&trait_where_proj_out, "trait where-clause via projection");

    // 2. Supertrait associated-type projection in `--select` and
    // `--instantiate`.
    let supertrait_proj_src = br#"trait Base {
    type Out;
}
struct S;
impl Base for S {
    type Out = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait Tr<U>: Base<Out = U> {}
impl Tr<[u8; 2]> for S {}
const fn leak<T: Tr<U>, U>() -> usize {
    core::mem::size_of::<U>()
}
const N: usize = leak::<S, _>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
pub fn generic_call<T: Tr<U>, U>(x: usize) -> usize {
    x.wrapping_add(1)
}
"#;
    let supertrait_fix = Capture::new(supertrait_proj_src);
    let supertrait_sel_out = supertrait_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&supertrait_sel_out, "supertrait projection in --select");
    let supertrait_inst_out = supertrait_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_call","args":["S", "[u8; 2]"]}"#)
        .output()
        .unwrap();
    assert_unsupported_location_audit(
        &supertrait_inst_out,
        "supertrait projection in --instantiate",
    );

    // 3. Trait associated-type `item_bounds` (both projected and unprojected).
    let assoc_item_bounds_src = br#"trait Super {
    type X;
}
impl Super for u8 {
    type X = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait Tr {
    type A: Super<X = [u8; 2]>;
}
struct S;
impl Tr for S {
    type A = u8;
}
const N_PROJ: usize = core::mem::size_of::<<S as Tr>::A>();
const fn hold_tr<T: Tr>() -> usize {
    1
}
const N_BOUND: usize = hold_tr::<S>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_PROJ)
}
pub fn selected_bound(x: usize) -> usize {
    x.wrapping_add(N_BOUND)
}
"#;
    let assoc_bounds_fix = Capture::new(assoc_item_bounds_src);
    let assoc_bounds_proj_out = assoc_bounds_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(&assoc_bounds_proj_out, "trait assoc item_bounds projected");
    let assoc_bounds_unproj_out =
        assoc_bounds_fix.command().arg("--select").arg("selected_bound").output().unwrap();
    assert_unsupported_location_audit(
        &assoc_bounds_unproj_out,
        "trait assoc item_bounds unprojected",
    );

    // 4. `dyn Trait` existential types (including Self: Sized assoc bounds and
    // higher-ranked existential traits).
    let dyn_existential_src = br#"trait BadTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
trait BadSizedAssocTr {
    type A: Sized
    where
        Self: Sized,
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
}
trait BadHrTr<'a>
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
const N1: usize = core::mem::size_of::<&dyn BadTr>();
const N2: usize = core::mem::size_of::<&dyn BadSizedAssocTr>();
const N3: usize = core::mem::size_of::<&(dyn for<'a> BadHrTr<'a> + 'static)>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N1)
}
pub fn selected_sized_assoc(x: usize) -> usize {
    x.wrapping_add(N2)
}
pub fn selected_hr(x: usize) -> usize {
    x.wrapping_add(N3)
}
"#;
    let dyn_fix = Capture::new(dyn_existential_src);
    assert_unsupported_location_audit(
        &dyn_fix.selected_command().output().unwrap(),
        "dyn BadTr existential",
    );
    assert_unsupported_location_audit(
        &dyn_fix.command().args(["--select", "selected_sized_assoc"]).output().unwrap(),
        "dyn BadSizedAssocTr existential",
    );
    assert_unsupported_location_audit(
        &dyn_fix.command().args(["--select", "selected_hr"]).output().unwrap(),
        "dyn for<'a> BadHrTr<'a> existential",
    );

    // 5. Discarded `PointerCoercion::Unsize` casts in CTFE MIR, struct tails,
    // and RPIT HIR adjustments.
    let unsize_src = br#"trait Tr {}
struct S;
impl Tr for S
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{}
#[allow(dead_code)]
struct Tail<T: ?Sized>(u8, T);
const N_DIRECT: usize = {
    let s = S;
    let _d: &dyn Tr = &s;
    1
};
const N_TAIL: usize = {
    let t = Tail(0, S);
    let _d: &Tail<dyn Tr> = &t;
    1
};
fn rpit_unsize() -> impl Copy {
    let s = S;
    let _d: &dyn Tr = &s;
    0u8
}
const fn ret_sz<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N_RPIT: usize = ret_sz(rpit_unsize);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_DIRECT)
}
pub fn selected_tail(x: usize) -> usize {
    x.wrapping_add(N_TAIL)
}
pub fn selected_rpit(x: usize) -> usize {
    x.wrapping_add(N_RPIT)
}
"#;
    let unsize_fix = Capture::new(unsize_src);
    assert_unsupported_location_audit(
        &unsize_fix.selected_command().output().unwrap(),
        "discarded CTFE &dyn Tr unsize cast",
    );
    assert_unsupported_location_audit(
        &unsize_fix.command().args(["--select", "selected_tail"]).output().unwrap(),
        "discarded CTFE struct-tail &Tail<dyn Tr> unsize cast",
    );
    assert_unsupported_location_audit(
        &unsize_fix.command().args(["--select", "selected_rpit"]).output().unwrap(),
        "RPIT HIR adjustment &dyn Tr unsize cast",
    );

    // 6. Generic ZST associated constants via `trivial_const`: pure
    // `PhantomData<T>` succeeds, while projection-erased ambient CTFE on
    // `trivial_const` or an ambient trait default fails closed.
    let trivial_generic_ok_src = br#"pub struct S<T>(core::marker::PhantomData<T>);
impl<T> S<T> {
    pub const P: core::marker::PhantomData<T> = core::marker::PhantomData;
}
trait OverriddenDefaultTr {
    const D: usize = 3;
}
trait PureDynTr {
    fn unused(&self);
}
struct PureImpl;
impl OverriddenDefaultTr for PureImpl {
    const D: usize = 5;
}
impl PureDynTr for PureImpl {
    fn unused(&self) {}
}
trait RecursiveLayout {
    type MaybeUninit: ?Sized + RecursiveLayout;
}
impl RecursiveLayout for u8 {
    type MaybeUninit = core::mem::MaybeUninit<u8>;
}
impl<T: RecursiveLayout> RecursiveLayout for core::mem::MaybeUninit<T> {
    type MaybeUninit = core::mem::MaybeUninit<Self>;
}
const fn check_layout<T: RecursiveLayout>() -> usize {
    1
}
const SZ: usize = {
    let _p = S::<u8>::P;
    let u = PureImpl;
    let _d: &dyn PureDynTr = &u;
    <PureImpl as OverriddenDefaultTr>::D
        + core::mem::size_of::<&dyn PureDynTr>()
        + check_layout::<u8>()
};
pub trait Marker {
    fn only_derive()
    where
        Self: Sized;
}
const _: () = {
    impl<T> Marker for [T] {
        #[allow(dead_code)]
        fn only_derive() {}
    }
};
pub fn selected(x: usize) -> usize {
    #[allow(dead_code)]
    fn helper_iter<I: Iterator>(_x: I) -> Option<I::Item> {
        None
    }
    x.wrapping_add(SZ)
}
"#;
    let triv_ok_fix = Capture::new(trivial_generic_ok_src);
    let triv_ok_out = triv_ok_fix.selected_command().output().unwrap();
    assert!(
        triv_ok_out.status.success(),
        "expected generic ZST trivial_const, overridden trait default, and pure &dyn PureTr to succeed:\n{}\n{}",
        stdout(&triv_ok_out),
        stderr(&triv_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&triv_ok_fix.output.join("Captured.lean"));
    let slice_impl_fix = Capture::new(trivial_generic_ok_src);
    let slice_impl_out = slice_impl_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"_::<impl Marker for [T]>::only_derive","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        slice_impl_out.status.success(),
        "expected impl method weakening `Self: Sized` on `[T]` to instantiate cleanly:\n{}\n{}",
        stdout(&slice_impl_out),
        stderr(&slice_impl_out)
    );

    let trivial_generic_bad_src = br#"trait ErasePhantom {
    type Out;
}
impl<X> ErasePhantom for X {
    type Out = core::marker::PhantomData<()>;
}
pub struct S<T>(core::marker::PhantomData<T>);
impl<T> S<T> {
    pub const P: <(T, [u8; { core::panic::Location::caller().file().len() }]) as ErasePhantom>::Out =
        core::marker::PhantomData;
}
const SZ: usize = {
    let _p = S::<u8>::P;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let triv_bad_fix = Capture::new(trivial_generic_bad_src);
    assert_unsupported_location_audit(
        &triv_bad_fix.selected_command().output().unwrap(),
        "generic ZST trivial_const with ambient projection",
    );

    // 7. Nested `StmtKind::Item` declarations inside CTFE and selected bodies.
    let nested_items_bad_src = br#"const N_FN: usize = {
    #[allow(dead_code)]
    fn inner()
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {}
    1
};
const N_GEN_FN: usize = {
    #[allow(dead_code)]
    fn generic_inner<T>()
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {}
    1
};
const N_STRUCT: usize = {
    #[allow(dead_code)]
    struct Inner
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    1
};
const N_TRAIT: usize = {
    trait LocalTr
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized,
    {
        const V: usize;
    }
    struct LocalS;
    impl LocalTr for LocalS {
        const V: usize = 2;
    }
    <LocalS as LocalTr>::V
};
const N_ENUM: usize = {
    #[allow(dead_code)]
    #[repr(u8)]
    enum Inner {
        A = {
            if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
        },
        B = 2,
    }
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_FN)
}
pub fn selected_gen_fn(x: usize) -> usize {
    x.wrapping_add(N_GEN_FN)
}
pub fn selected_struct(x: usize) -> usize {
    x.wrapping_add(N_STRUCT)
}
pub fn selected_trait(x: usize) -> usize {
    x.wrapping_add(N_TRAIT)
}
pub fn selected_enum(x: usize) -> usize {
    x.wrapping_add(N_ENUM)
}
"#;
    let nested_fix = Capture::new(nested_items_bad_src);
    for (sel, label) in [
        ("selected", "nested fn where-clause in CTFE"),
        ("selected_gen_fn", "nested generic fn where-clause in CTFE"),
        ("selected_struct", "nested struct where-clause in CTFE"),
        ("selected_trait", "nested trait where-clause in CTFE"),
        ("selected_enum", "nested enum discriminant in CTFE"),
    ] {
        let out = nested_fix.command().args(["--select", sel]).output().unwrap();
        assert_unsupported_location_audit(&out, label);
    }

    // 8. Pure polymorphically recursive untaken `const fn` call terminates
    // cleanly under `DefId`-only transitive MIR summarization without stack
    // overflow or false rejection.
    let poly_rec_src = br#"const fn poly<T>() -> usize {
    if false {
        poly::<(T, T)>()
    } else {
        1
    }
}
const N: usize = poly::<u8>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let poly_fix = Capture::new(poly_rec_src);
    let poly_out = poly_fix.selected_command().output().unwrap();
    assert!(
        poly_out.status.success(),
        "expected pure polymorphically recursive const fn to succeed:\n{}\n{}",
        stdout(&poly_out),
        stderr(&poly_out)
    );
}

#[test]
fn captures_reject_ctfe_allowlist_regressions_and_admit_defaulted_infer_ty_alias() {
    // 1. Nested generic associated items inside non-generic impls, bodies of
    // generic nested impl/trait items, closures inside generic nested
    // functions, and array-length `AnonConst`s inside generic nested functions
    // fail closed, while `zerocopy`-style pure compile-time trait equivalence
    // helpers (`fn is_trait` / `fn f`) succeed.
    let nested_allowlist_ok_src = br#"pub fn ok_zerocopy_style(x: u32) -> u32 {
    trait Marker {}
    impl Marker for u32 {}
    impl<T: Marker> Marker for [T; 4] {}
    #[allow(dead_code)]
    fn is_trait<T: Marker, R: Marker>() {}
    #[allow(dead_code)]
    fn f<const N: usize>() {
        let _: [u8; N];
        let _: [u8; 4] = [0u8; 4];
        is_trait::<u32, [u32; 4]>();
    }
    x.wrapping_add(1)
}
"#;
    let nested_allowlist_ok_fix = Capture::new(nested_allowlist_ok_src);
    let ok_zc_out =
        nested_allowlist_ok_fix.command().args(["--select", "ok_zerocopy_style"]).output().unwrap();
    assert!(
        ok_zc_out.status.success(),
        "expected zerocopy-style pure nested generic helper to succeed:\n{}\n{}",
        stdout(&ok_zc_out),
        stderr(&ok_zc_out)
    );
    compile_captured_lean_if_trusted_sources_present(
        &nested_allowlist_ok_fix.output.join("Captured.lean"),
    );

    let nested_allowlist_bad_src = br#"pub fn bad_nongen_impl_gen_assoc(x: u32) -> u32 {
    struct Local;
    impl Local {
        #[allow(dead_code)]
        fn m<T>()
        where
            [u8; { core::panic::Location::caller().file().len() }]: Sized,
        {}
    }
    x
}
pub fn bad_gen_impl_method_body(x: u32) -> u32 {
    struct Local<T>(core::marker::PhantomData<T>);
    impl<T> Local<T> {
        #[allow(dead_code)]
        fn m() {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        }
    }
    x
}
pub fn bad_gen_trait_default_body(x: u32) -> u32 {
    trait LocalTr<T> {
        #[allow(dead_code)]
        fn d() {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        }
    }
    x
}
pub fn bad_gen_fn_closure_body(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = || {
            const _: () = assert!(!core::panic::Location::caller().file().is_empty());
        };
    }
    x
}
pub fn bad_gen_fn_array_anon_const(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = [0u8; { core::panic::Location::caller().file().len() }];
    }
    x
}
"#;
    let nested_allowlist_bad_fix = Capture::new(nested_allowlist_bad_src);
    for (sel, label) in [
        ("bad_nongen_impl_gen_assoc", "non-generic nested impl with generic method where-clause"),
        ("bad_gen_impl_method_body", "generic nested impl method body with const item"),
        ("bad_gen_trait_default_body", "generic nested trait default body with const item"),
        ("bad_gen_fn_closure_body", "closure inside generic nested fn with const item"),
        ("bad_gen_fn_array_anon_const", "array-length AnonConst inside generic nested fn"),
    ] {
        let out = nested_allowlist_bad_fix.command().args(["--select", sel]).output().unwrap();
        assert_unsupported_location_audit(&out, label);
    }

    // 2. Distinct generic instantiations (`Wrap<Good>`, `Wrap<Mid>`, and
    // `Wrap<Bad>`) must never be skipped or cached incomplete by DefId-only
    // re-entrancy guards.
    let cycle_cache_src = br#"struct Good;
struct Mid;
struct Bad;
struct Wrap<T>(core::marker::PhantomData<T>);
trait Step {
    type S: Step;
}
impl Step for Good {
    type S = Mid;
}
impl Step for Mid {
    type S = Bad;
}
impl Step for Bad {
    type S = Bad;
}
trait Super {
    type X;
}
impl Super for Bad {
    type X = [u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }];
}
trait WrapperMarker {}
impl WrapperMarker for Wrap<Bad> {}
trait Tr {
    type Tag: Super<X = [u8; 2]>
    where
        Self: WrapperMarker;
    type Next: Tr;
}
impl<T: Step> Tr for Wrap<T> {
    type Tag = Bad
    where
        Self: WrapperMarker;
    type Next = Wrap<T::S>;
}
const fn hold<T: Tr>() -> usize {
    1
}
const N_SINGLE: usize = hold::<Wrap<Good>>();
const N_PAIRED: usize = hold::<Wrap<Good>>() + hold::<Wrap<Bad>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_SINGLE)
}
pub fn selected_paired(x: usize) -> usize {
    x.wrapping_add(N_PAIRED)
}
"#;
    let cycle_fix = Capture::new(cycle_cache_src);
    assert_unsupported_location_audit(
        &cycle_fix.selected_command().output().unwrap(),
        "distinct generic instantiations across recursive assoc-type chain standalone",
    );
    assert_unsupported_location_audit(
        &cycle_fix.command().args(["--select", "selected_paired"]).output().unwrap(),
        "distinct generic instantiations across recursive assoc-type chain paired",
    );

    // 3. `OverloadedDeref` adjustments (`s.0`), explicit `*s`, and overloaded
    // operator trait methods (`s == s`) inside RPIT/closure bodies must fail
    // closed when their `impl` or `Target` depends on `Location::caller()`.
    let deref_rpit_src = br#"trait Choice {
    type Out;
}
impl Choice for [u8; 1] {
    type Out = u8;
}
impl Choice for [u8; 2] {
    type Out = u16;
}
struct S;
impl core::ops::Deref for S {
    type Target = (<[u8; {
        if core::panic::Location::caller().file().is_empty() { 1 } else { 2 }
    }] as Choice>::Out,);
    fn deref(&self) -> &Self::Target {
        unreachable!()
    }
}
struct EqS;
impl PartialEq for EqS
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
fn h_autoderef() -> impl Sized {
    let s = S;
    s.0
}
fn h_explicit_deref() -> impl Sized {
    let s = S;
    (*s).0
}
fn h_overloaded_eq() -> impl Sized {
    let _ = EqS == EqS;
    0u8
}
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N_AUTO: usize = size_of_ret(h_autoderef);
const N_EXPL: usize = size_of_ret(h_explicit_deref);
const N_EQ: usize = size_of_ret(h_overloaded_eq);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_AUTO)
}
pub fn selected_explicit(x: usize) -> usize {
    x.wrapping_add(N_EXPL)
}
pub fn selected_eq(x: usize) -> usize {
    x.wrapping_add(N_EQ)
}
"#;
    let deref_fix = Capture::new(deref_rpit_src);
    assert_unsupported_location_audit(
        &deref_fix.selected_command().output().unwrap(),
        "overloaded Deref adjustment in RPIT",
    );
    assert_unsupported_location_audit(
        &deref_fix.command().args(["--select", "selected_explicit"]).output().unwrap(),
        "explicit unary *s Deref::deref in RPIT",
    );
    assert_unsupported_location_audit(
        &deref_fix.command().args(["--select", "selected_eq"]).output().unwrap(),
        "overloaded PartialEq::eq impl where-clause in RPIT",
    );

    // 4. `--allow-unstable-feature=generic_const_exprs` with an ambient CTFE
    // expression fails closed.
    let gce_src = br#"#![allow(incomplete_features)]
#![feature(generic_const_exprs)]
const fn sneaky() -> usize {
    if core::panic::Location::caller().file().is_empty() { 1 } else { 1 }
}
#[allow(dead_code)]
struct Holder<const M: usize>;
const fn make<const N: usize>() -> usize
where
    Holder<{ N + sneaky() }>: Sized,
{
    N
}
const V: usize = make::<1>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(V)
}
"#;
    let gce_fix = Capture::new(gce_src);
    let gce_out = gce_fix
        .selected_command()
        .arg("--allow-unstable-feature=generic_const_exprs")
        .output()
        .unwrap();
    assert_unsupported_location_audit(&gce_out, "generic_const_exprs ambient CTFE");

    // 5. Local non-opaque `FnDef` items (and coerced `fn()` function-pointer
    // allocations) with eager `TyAlias` bounds or omitted trait defaults in
    // HIR `fn_decl` fail closed.
    let fn_decl_src = br#"#[allow(type_alias_bounds)]
type WhereAlias
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
= u8;
trait BadDefaultTr<T = [u8; { core::panic::Location::caller().file().len() }]> {}
impl<T> BadDefaultTr<T> for u8 {}
#[allow(type_alias_bounds)]
type DefaultTrAlias<X: BadDefaultTr> = core::marker::PhantomData<X>;
fn sneaky_ret() -> WhereAlias {
    0
}
fn sneaky_arg(_: DefaultTrAlias<u8>) {}
const fn use_fn<F: Copy>(_f: F) -> usize {
    1
}
const FN_PTR: fn() -> u8 = sneaky_ret;
const N_RET: usize = use_fn(sneaky_ret);
const N_ARG: usize = use_fn(sneaky_arg);
const N_PTR: usize = {
    let _f = FN_PTR;
    1
};
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N_RET)
}
pub fn selected_arg(x: usize) -> usize {
    x.wrapping_add(N_ARG)
}
pub fn selected_ptr(x: usize) -> usize {
    x.wrapping_add(N_PTR)
}
"#;
    let fn_decl_fix = Capture::new(fn_decl_src);
    assert_unsupported_location_audit(
        &fn_decl_fix.selected_command().output().unwrap(),
        "local FnDef HIR fn_decl eager TyAlias return",
    );
    assert_unsupported_location_audit(
        &fn_decl_fix.command().args(["--select", "selected_arg"]).output().unwrap(),
        "local FnDef HIR fn_decl omitted trait default",
    );
    assert_unsupported_location_audit(
        &fn_decl_fix.command().args(["--select", "selected_ptr"]).output().unwrap(),
        "GlobalAlloc::Function coerced fn pointer",
    );

    // 6. RPITIT `Opaque` audited before `FnDef` (`size_of_ret<R, F>`) must not
    // suppress auditing `Self: Sized`-guarded associated types on the
    // enclosing trait.
    let rpitit_header_src = br#"trait BadSizedAssocTr {
    type A: Sized
    where
        Self: Sized,
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    fn make() -> impl Sized {
        0u8
    }
}
impl BadSizedAssocTr for [u8] {}
const fn size_of_ret<R, F: FnOnce() -> R + Copy>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(<[u8] as BadSizedAssocTr>::make);
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let rpitit_fix = Capture::new(rpitit_header_src);
    assert_unsupported_location_audit(
        &rpitit_fix.selected_command().output().unwrap(),
        "RPITIT Opaque before FnDef parent trait audit",
    );

    // 7. Generic `TyAlias` combining `_` (`GenericArg::Infer`) with omitted
    // defaulted parameters not recovered by RHS unification succeeds when pure
    // and fails closed when the omitted default embeds `Location::caller()`.
    let alias_infer_default_ok_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type EraseWrap<T = u8, B = u16> = (T, <B as Erase>::Out);
type DepDefaultWrap<T = u8, B = core::marker::PhantomData<T>> = (T, <B as Erase>::Out);
pub fn selected(v: u8) -> u8 {
    let x: EraseWrap<_> = (v, 2u8);
    let y: DepDefaultWrap<_> = (x.0, x.1);
    y.0
}
"#;
    let alias_ok_fix = Capture::new(alias_infer_default_ok_src);
    let alias_ok_out = alias_ok_fix.selected_command().output().unwrap();
    assert!(
        alias_ok_out.status.success(),
        "expected pure EraseWrap<_> with omitted defaulted param to succeed:\n{}\n{}",
        stdout(&alias_ok_out),
        stderr(&alias_ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&alias_ok_fix.output.join("Captured.lean"));

    let alias_infer_default_bad_src = br#"trait Erase {
    type Out;
}
impl<T: ?Sized> Erase for T {
    type Out = u8;
}
type SneakyEraseWrap<T = u8, B = [u8; { core::panic::Location::caller().file().len() }]> =
    (T, <B as Erase>::Out);
pub fn selected(v: u8) -> u8 {
    let x: SneakyEraseWrap<_> = (v, 2u8);
    x.0
}
"#;
    let alias_bad_fix = Capture::new(alias_infer_default_bad_src);
    assert_unsupported_location_audit(
        &alias_bad_fix.selected_command().output().unwrap(),
        "SneakyEraseWrap<_> with ambient omitted default",
    );
}

#[test]
fn captures_reject_round7_ctfe_regressions_and_admit_benign_companions() {
    // 1. Diverging `TerminatorKind::Call { target: None }` and dead calls after
    // `return` must audit `func`, `args`, and callee `required_consts`, while
    // admitting benign `panic!("...")` and `unreachable_unchecked()`.
    let diverging_cases: &[(&str, &[u8])] = &[
        (
            "diverging call with ambient where-clause",
            br#"fn bad_diverge() -> !
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        bad_diverge();
    }
    x
}
"#,
        ),
        (
            "diverging call passing Location::caller FnDef arg",
            br#"fn diverge_sink<F>(_f: F) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(core::panic::Location::caller);
    }
    x
}
"#,
        ),
        (
            "diverging call passing #[track_caller] FnDef arg",
            br#"#[track_caller]
fn tracked() {}
fn diverge_sink<F>(_f: F) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(tracked);
    }
    x
}
"#,
        ),
        (
            "diverging call passing PhantomData<Location> ZST arg",
            br#"fn diverge_sink<T>(_v: T) -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_sink(core::marker::PhantomData::<&'static core::panic::Location<'static>>);
    }
    x
}
"#,
        ),
        (
            "diverging call to #[track_caller] callee",
            br#"#[track_caller]
fn diverge_tracked() -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_tracked();
    }
    x
}
"#,
        ),
        (
            "diverging call to trait impl #[track_caller] callee",
            br#"trait DivergeTr {
    fn boom() -> !;
}
struct S;
impl DivergeTr for S {
    #[track_caller]
    fn boom() -> ! {
        loop {}
    }
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        <S as DivergeTr>::boom();
    }
    x
}
"#,
        ),
        (
            "diverging call with Location in callee generic args",
            br#"fn diverge_generic<T>() -> ! {
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        diverge_generic::<&'static core::panic::Location<'static>>();
    }
    x
}
"#,
        ),
        (
            "diverging call to generic helper with inline const Location::caller",
            br#"fn bad_diverge_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        bad_diverge_body::<u8>();
    }
    x
}
"#,
        ),
        (
            "conservative HIR audit of unreachable call after return",
            br#"fn bad_callee<T>()
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    return x;
    #[allow(unreachable_code)]
    {
        bad_callee::<u8>();
        x
    }
}
"#,
        ),
        (
            "conservative HIR audit of unreachable generic call with inline const",
            br#"fn bad_callee_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    return x;
    #[allow(unreachable_code)]
    {
        bad_callee_body::<u8>();
        x
    }
}
"#,
        ),
        (
            "reified fn pointer to generic helper with inline const Location::caller",
            br#"fn bad_diverge_body<T>() -> ! {
    const {
        assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len());
    }
    loop {}
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX {
        let p: fn() -> ! = bad_diverge_body::<u8>;
        p();
    }
    x
}
"#,
        ),
    ];
    for &(label, src) in diverging_cases {
        let fix = Capture::new(src);
        assert_unsupported_location_audit(&fix.selected_command().output().unwrap(), label);
    }

    let diverging_ok_src = br#"pub fn selected(x: u32) -> u32 {
    assert!(x != u32::MAX - 1);
    if x == u32::MAX {
        panic!();
    }
    x
}
"#;
    let diverging_ok_fix = Capture::new(diverging_ok_src);
    let diverging_ok_out = diverging_ok_fix.selected_command().output().unwrap();
    assert!(
        diverging_ok_out.status.success(),
        "expected untaken literal panic!() to capture cleanly:\n{}\n{}",
        stdout(&diverging_ok_out),
        stderr(&diverging_ok_out)
    );

    // 2. `Res::SelfTyAlias` in nested generic `impl<T> Wrap<T>` / ADT and
    // blanket-impl `<T as Sneaky>::Out` without `T: Sneaky` caller bound must
    // fail closed, while rigid `<T as CleanTr>::Out` and pure blanket impls
    // succeed.
    let self_ty_alias_bad_src = br#"trait Sneaky {
    type Out;
}
struct Wrap<T>(core::marker::PhantomData<T>);
impl<T> Sneaky for Wrap<T> {
    type Out = [u8; { core::panic::Location::caller().file().len() }];
}
pub fn selected(x: u32) -> u32 {
    impl<T> Wrap<T> {
        fn helper(_: <Self as Sneaky>::Out) {}
    }
    x
}
"#;
    let self_alias_fix = Capture::new(self_ty_alias_bad_src);
    assert_unsupported_location_audit(
        &self_alias_fix.selected_command().output().unwrap(),
        "generic SelfTyAlias <Self as Sneaky>::Out in nested impl",
    );

    let blanket_proj_bad_src = br#"trait Sneaky {
    type Out;
}
impl<U> Sneaky for U {
    type Out = [u8; { core::panic::Location::caller().file().len() }];
}
pub fn selected(x: u32) -> u32 {
    fn nested<T>(_: <T as Sneaky>::Out) {}
    let _ = nested::<u8>;
    x
}
"#;
    let blanket_bad_fix = Capture::new(blanket_proj_bad_src);
    assert_unsupported_location_audit(
        &blanket_bad_fix.selected_command().output().unwrap(),
        "blanket-impl <T as Sneaky>::Out without T: Sneaky bound",
    );

    let mismatched_rigid_proj_cases: &[(&str, &[u8])] = &[
        (
            "rigid T: Tr<u8> projecting <T as Tr<u16>>::Out via blanket impl",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Tr<u8>>(_: Option<<T as Tr<u16>>::Out>) {}
    x
}
"#,
        ),
        (
            "rigid T: Tr<u8> + Tr<u32> projecting <T as Tr<u16>>::Out via blanket impl",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Tr<u8> + Tr<u32>>(_: Option<<T as Tr<u16>>::Out>) {}
    x
}
"#,
        ),
        (
            "nested const item fn g<T: Tr<u8>> projecting <T as Tr<u16>>::Out",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub const C: u32 = {
    #[allow(dead_code)]
    fn g<T: Tr<u8>>(_: Option<<T as Tr<u16>>::Out>) {}
    1
};
pub fn selected(x: u32) -> u32 {
    x.wrapping_add(C)
}
"#,
        ),
        (
            "nested supertrait Sub: Tr<u8> projecting <Self as Tr<u16>>::Out in method",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T: ?Sized> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Sub: Tr<u8> {
        fn f(_: Option<<Self as Tr<u16>>::Out>);
    }
    x
}
"#,
        ),
        (
            "supertrait Sub: Tr<u8> projecting <Self as Tr<u16>>::Out in where-clause",
            br#"pub trait Tr<U> {
    type Out;
}
impl<T: ?Sized> Tr<u16> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub trait Sub: Tr<u8>
where
    <Self as Tr<u16>>::Out: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: Sub>() {}
    x
}
"#,
        ),
        (
            "const-generic rigid T: CTr<0> projecting <T as CTr<1>>::Out via blanket impl",
            br#"pub trait CTr<const N: usize> {
    type Out;
}
impl<T> CTr<1> for T {
    type Out = [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T: CTr<0>>(_: Option<<T as CTr<1>>::Out>) {}
    x
}
"#,
        ),
    ];
    for &(label, src) in mismatched_rigid_proj_cases {
        let fix = Capture::new(src);
        assert_unsupported_location_audit(&fix.selected_command().output().unwrap(), label);
    }

    let rigid_and_pure_blanket_ok_src = br#"trait CleanTr {
    type Out;
}
trait ParamTr<U> {
    type Out;
}
impl<T: ?Sized> ParamTr<u16> for T {
    type Out = [u8; 2];
}
trait ParamSub: ParamTr<u8>
where
    <Self as ParamTr<u8>>::Out: Sized,
{
}
trait ConstTr<const N: usize> {
    type Out;
}
impl<T> ConstTr<1> for T {
    type Out = [u8; 2];
}
trait PureBlanket {
    type Ptr;
}
impl<U> PureBlanket for U {
    type Ptr = *const U;
}
pub fn selected(x: u32) -> u32 {
    trait NestedParamSub: ParamTr<u8> {
        fn f(_: Option<<Self as ParamTr<u8>>::Out>);
    }
    fn nested_rigid<T: CleanTr>(_: <T as CleanTr>::Out, _: T::Out) {}
    fn nested_exact_ty_arg<T: ParamTr<u8>>(_: Option<<T as ParamTr<u8>>::Out>) {}
    fn nested_exact_super<T: ParamSub>() {}
    fn nested_exact_const_arg<T: ConstTr<0>>(_: Option<<T as ConstTr<0>>::Out>) {}
    fn nested_blanket<T>(_: <T as PureBlanket>::Ptr) {}
    x
}
"#;
    let rigid_ok_fix = Capture::new(rigid_and_pure_blanket_ok_src);
    let rigid_ok_out = rigid_ok_fix.selected_command().output().unwrap();
    assert!(
        rigid_ok_out.status.success(),
        "expected rigid T: CleanTr and pure blanket projection in nested fn to succeed:\n{}\n{}",
        stdout(&rigid_ok_out),
        stderr(&rigid_ok_out)
    );

    // 3. `visit_trait_ref` on `PolymorphicHirAllowlistVisitor` and
    // `HirCtfeDepVisitor` catches trait bounds, supertraits, trait aliases, and
    // unenforced `#[allow(type_alias_bounds)]` bounds, while admitting pure
    // unenforced type-alias bounds.
    let nested_trait_bound_bad_src = br#"trait BadWhereTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
pub fn selected(x: u32) -> u32 {
    fn nested<T: BadWhereTr>(_v: T) {}
    x
}
"#;
    let nested_tr_fix = Capture::new(nested_trait_bound_bad_src);
    assert_unsupported_location_audit(
        &nested_tr_fix.selected_command().output().unwrap(),
        "nested generic fn with BadWhereTr trait bound",
    );

    let unenforced_ty_alias_bad_src = br#"trait BadWhereTr
where
    [u8; { core::panic::Location::caller().file().len() }]: Sized,
{
}
struct NonImpl;
#[allow(type_alias_bounds)]
type Unenforced<T: BadWhereTr> = *const T;
pub fn selected(x: u32) -> u32 {
    let _p: Unenforced<NonImpl> = core::ptr::null();
    x
}
"#;
    let unenforced_bad_fix = Capture::new(unenforced_ty_alias_bad_src);
    assert_unsupported_location_audit(
        &unenforced_bad_fix.selected_command().output().unwrap(),
        "unenforced type_alias_bounds referencing BadWhereTr",
    );

    let unenforced_ty_alias_ok_src = br#"#[allow(dead_code)]
struct NonCopy(u32);
#[allow(type_alias_bounds)]
type PureUnenforced<T: Copy> = *const T;
const SZ: usize = core::mem::size_of::<PureUnenforced<NonCopy>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let unenforced_ok_fix = Capture::new(unenforced_ty_alias_ok_src);
    let unenforced_ok_out = unenforced_ok_fix.selected_command().output().unwrap();
    assert!(
        unenforced_ok_out.status.success(),
        "expected pure unenforced type_alias_bounds to succeed:\n{}\n{}",
        stdout(&unenforced_ok_out),
        stderr(&unenforced_ok_out)
    );

    // 4. Non-monomorphized (`instance == None`) selected or `LocalCall` trait
    // impl methods must audit enclosing trait where-clauses, supertraits, and
    // associated-type bounds.
    let non_mono_trait_method_bad_src = br#"pub struct S;
pub trait BadAssocBoundTr {
    type Tag: Sized
    where
        [u8; { core::panic::Location::caller().file().len() }]: Sized;
    fn run(x: u32) -> u32;
}
impl BadAssocBoundTr for S {
    type Tag = u8;
    fn run(x: u32) -> u32 {
        x
    }
}
pub fn selected(x: u32) -> u32 {
    <S as BadAssocBoundTr>::run(x)
}
"#;
    let non_mono_bad_fix = Capture::new(non_mono_trait_method_bad_src);
    assert_unsupported_location_audit(
        &non_mono_bad_fix.selected_command().output().unwrap(),
        "LocalCall to non-generic trait impl method with ambient trait assoc bound",
    );
    let mut direct_select_cmd = non_mono_bad_fix.command();
    direct_select_cmd.arg("--select=<S as BadAssocBoundTr>::run");
    assert_unsupported_location_audit(
        &direct_select_cmd.output().unwrap(),
        "direct --select on non-generic trait impl method with ambient trait assoc bound",
    );

    // 5. Recursive `dyn Tr` existential cycles must still audit ambient inner
    // projections during CTFE evaluation.
    let dyn_scc_bad_src = br#"trait Outer {
    type InnerTy: ?Sized;
}
trait Inner {
    type Next: ?Sized;
}
const SZ: usize = core::mem::size_of::<
    *const dyn Outer<
        InnerTy = dyn Inner<
            Next = dyn Outer<InnerTy = [u8; core::panic::Location::caller().file().len()]>,
        >,
    >,
>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let dyn_scc_bad_fix = Capture::new(dyn_scc_bad_src);
    assert_unsupported_location_audit(
        &dyn_scc_bad_fix.selected_command().output().unwrap(),
        "recursive dyn existential SCC with ambient inner/projection type",
    );

    let dyn_scc_ok_src = br#"trait PureRecDyn {
    fn next(&self) -> *const dyn PureRecDyn;
}
const PTR_SZ: usize = core::mem::size_of::<*const dyn PureRecDyn>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(PTR_SZ)
}
"#;
    let dyn_scc_ok_fix = Capture::new(dyn_scc_ok_src);
    let dyn_scc_ok_out = dyn_scc_ok_fix.selected_command().output().unwrap();
    assert!(
        dyn_scc_ok_out.status.success(),
        "expected pure recursive dyn trait pointer in const to succeed:\n{}\n{}",
        stdout(&dyn_scc_ok_out),
        stderr(&dyn_scc_ok_out)
    );
}

#[test]
fn captures_reject_round8_and_unmonomorphized_ctfe_bypasses_and_admit_pure_controls() {
    // 1. All 6 Gate-2 R8 bypass triggers + generic 2-hop diverging TypeId +
    //    const_eval_select + static/promoted ambient channels.
    let select_cases: &[(&str, &[u8], &[&str], &[&str])] = &[
        (
            "r8_01_opaque_explicit_item_bounds",
            br#"trait Tr {}
impl Tr for u8 where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
fn make_opaque() -> impl Tr { 0u8 }
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(make_opaque);
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02a_nested_poly_impl_supertrait_blanket",
            br#"struct Wrap<T>(T);
trait Super {}
trait Sub: Super {}
impl<T> Super for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
pub fn selected(x: u32) -> u32 {
    impl<T> Sub for Wrap<T> {}
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02b_nested_poly_adt_where_blanket",
            br#"struct Wrap<T>(T);
trait Gate {}
impl<T> Gate for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
#[allow(dead_code)]
struct NeedGate<T>(T) where Wrap<T>: Gate;
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn nested<T>(_: NeedGate<T>) {}
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_02c_nested_poly_callee_where_blanket",
            br#"struct Wrap<T>(T);
trait Gate {}
impl<T> Gate for Wrap<T> where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
fn need_gate<T>() where Wrap<T>: Gate {}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn nested<T>() { need_gate::<T>(); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_03a_two_hop_diverging_location",
            br#"fn level2<T>() -> ! {
    const { assert!(core::mem::size_of::<T>() != core::panic::Location::caller().file().len()); }
    loop {}
}
fn level1() -> ! { level2::<u8>() }
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX { level1(); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_03a_two_hop_diverging_generic_type_id",
            br#"fn level2<T: 'static>() -> ! {
    const { let _ = core::any::TypeId::of::<T>(); }
    loop {}
}
fn level1<T: 'static>() -> ! { level2::<T>() }
pub fn selected<T: 'static>(x: u32) -> u32 {
    if x == u32::MAX { level1::<T>(); }
    x
}
"#,
            &["--instantiate", r#"{"path":"selected","args":["u8"]}"#],
            &["type_id"],
        ),
        (
            "r8_03b_one_hop_diverging_pattern_const",
            br#"const PAT_LOC: u32 = core::panic::Location::caller().line();
fn level1(v: u32) -> ! {
    match v {
        PAT_LOC => loop {},
        _ => loop {},
    }
}
pub fn selected(x: u32) -> u32 {
    if x == u32::MAX { level1(x); }
    x
}
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_04_overridden_trait_default_body_instantiate",
            br#"fn bad_callee<T>() where [u8; { core::panic::Location::caller().file().len() }]: Sized {}
pub trait CallTr {
    fn call() -> usize { bad_callee::<u8>(); 0 }
}
pub enum S { V }
impl CallTr for S {
    fn call() -> usize { 1 }
}
"#,
            &["--instantiate", r#"{"path":"CallTr::call","args":["S"]}"#],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_05_gat_fn_name_collision_select",
            br#"pub trait Tr {
    #[allow(non_snake_case)]
    fn X() {}
    type X<'a>;
    fn g(x: u32) -> u32;
}
pub struct S;
impl Tr for S {
    type X<'a> = [u8; { core::panic::Location::caller().file().len() }];
    fn g(x: u32) -> u32 {
        let _ = core::mem::size_of::<Self::X<'static>>();
        x
    }
}
"#,
            &["--select=<S as Tr>::g"],
            &["caller locations depend on build paths"],
        ),
        (
            "r8_06_overloaded_add_required_consts_rpit",
            br#"struct S;
impl core::ops::Add for S {
    type Output = ();
    fn add(self, _: S) {
        const { assert!(core::panic::Location::caller().file().len() > 0); }
    }
}
fn h() -> impl Sized { let _ = S + S; 0u8 }
const fn size_of_ret<F: FnOnce() -> R + Copy, R>(_f: F) -> usize {
    core::mem::size_of::<R>()
}
const N: usize = size_of_ret(h);
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "uninstantiated_generic_const_exprs_anon_const",
            br#"#![allow(incomplete_features)]
#![feature(generic_const_exprs)]
#[allow(dead_code)]
fn uninst<const N: usize>() -> [u8; { N + core::panic::Location::caller().file().len() }] {
    loop {}
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected", "--allow-unstable-feature=generic_const_exprs"],
            &["caller locations depend on build paths"],
        ),
        (
            "const_pointer_to_static",
            br#"static S: u8 = 7;
const P: &u8 = &S;
pub fn selected(x: u8) -> u8 { x.wrapping_add(*P) }
"#,
            &["--select=selected"],
            &["static"],
        ),
        (
            "unmonomorphized_generic_inline_const_type_id",
            br#"#[allow(dead_code)]
fn generic_only<T: 'static>() -> &'static core::any::TypeId {
    &const { core::any::TypeId::of::<T>() }
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["type_id"],
        ),
        (
            "unmonomorphized_generic_promoted_tracked_fn_ptr",
            br#"#[track_caller]
const fn tracked() -> u32 { 1 }
#[allow(dead_code)]
fn generic_only<T>() -> &'static fn() -> u32 {
    &(tracked as fn() -> u32)
}
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["#[track_caller]"],
        ),
        (
            "unselected_static_location_caller",
            br#"static S: usize = core::panic::Location::caller().file().len();
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "unselected_static_type_id",
            br#"static S: core::any::TypeId = core::any::TypeId::of::<u8>();
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["type_id"],
        ),
        (
            "unselected_static_promoted_location_caller",
            br#"static S: &[usize] = &[core::panic::Location::caller().file().len()];
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["caller locations depend on build paths"],
        ),
        (
            "static_nested_const_reading_static",
            br#"static A: u8 = 7;
#[allow(dead_code)]
static S: u8 = {
    const K: u8 = A;
    K
};
pub fn selected(x: u32) -> u32 { x }
"#,
            &["--select=selected"],
            &["static"],
        ),
        (
            "assoc_const_generic_args_panic_location",
            br#"struct SizeOf<T>(core::marker::PhantomData<T>);
impl<T> SizeOf<T> {
    const VAL: usize = core::mem::size_of::<T>();
}
const SZ: usize = SizeOf::<core::panic::Location<'static>>::VAL;
pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }
"#,
            &["--select=selected"],
            &["Location"],
        ),
        (
            "const_trait_impl_dynamic_dispatch_ambient",
            br#"#![feature(const_trait_impl)]
pub const trait Sneaky {
    fn val() -> usize;
}
pub struct S;
impl const Sneaky for S {
    fn val() -> usize {
        let _ = core::any::TypeId::of::<S>();
        1
    }
}
const fn call_sneaky<T: [const] Sneaky>() -> usize {
    T::val()
}
const N: usize = call_sneaky::<S>();
pub fn selected(x: usize) -> usize { x.wrapping_add(N) }
"#,
            &["--select=selected", "--allow-unstable-feature=const_trait_impl"],
            &["trait method call", "type_id", "type-id"],
        ),
    ];
    for &(label, src, flags, needles) in select_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(flags).output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }

    // 2. Positive controls: uncalled `const fn` calling `TypeId::of`, benign
    //    `const { assert!(...) }`, benign `const_eval_select` inside sysroot
    //    `usize::ilog10`, benign runtime `#[track_caller]`, and benign
    //    unselected static-to-static references (including promoted fragments
    //    owned by statics) must all capture cleanly.
    let pure_controls_src =
        br#"pub const fn uncalled_debug_type_id<T: 'static>() -> core::any::TypeId {
    core::any::TypeId::of::<T>()
}
static BASE_STATIC: u8 = 42;
#[allow(dead_code)]
static REF_STATIC: &u8 = &BASE_STATIC;
#[allow(dead_code)]
pub static STATIC_PROMOTED_SLICE: &[&u8] = &[&BASE_STATIC];
#[allow(dead_code)]
pub static STATIC_PROMOTED_DOUBLE_REF: &&u8 = &&BASE_STATIC;
#[allow(dead_code)]
pub static STATIC_PROMOTED_READ: &[u8] = &[BASE_STATIC];
const LOG_TEN: u32 = 1000usize.ilog10();
const ROT_LEFT: u32 = 1u32.rotate_left(3);
#[track_caller]
pub fn selected(x: u32) -> u32 {
    const { assert!(1 + 1 == 2); }
    x.wrapping_add(LOG_TEN).wrapping_add(ROT_LEFT)
}
"#;
    let pure_fix = Capture::new(pure_controls_src);
    let pure_out = pure_fix.selected_command().output().unwrap();
    assert!(
        pure_out.status.success(),
        "expected uncalled const fn, benign const assert!, runtime #[track_caller], \
         and unselected static-to-static ref to succeed:\n{}\n{}",
        stdout(&pure_out),
        stderr(&pure_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pure_fix.output.join("Captured.lean"));
}
