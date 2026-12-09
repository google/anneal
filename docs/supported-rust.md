<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Supported Rust and MIR Profiles

Anneal verifies Rust at the Mid-level Intermediate Representation (MIR) level
on `x86_64-unknown-linux-gnu` with `-Zmir-preserve-ub` and `-Zmir-opt-level=0`
enforced during capture. Any construct outside the active profile returns an
explicit fail-closed refusal rather than approximating semantics.

For machine-generated, up-to-date constructor and profile inventories, see:

- **[MIR Coverage Matrix](generated/mir_coverage.md):** Auto-generated matrix
  of Rust MIR constructs captured by `anneal-rustc-capture` and modeled in
  `Trusted.MirAst`.
- **[Semantics Profile Card](semantics/PROFILE_CARD.md):** Pinned profile
  identifiers, memory/provenance assumptions, correspondence status, and
  canonical content digest.

## Profile overview (v1, v2, and v3 roadmap)

| Profile | Status | Scope & Correspondence |
| :--- | :--- | :--- |
| **Profile v1** (`mirProfileVersion = 1`) | Default (Stage 0) | Pointer-free scalar MIR (`UnitTheorem`, `CrateTheorem`). Universal locked `lean-miri` refinement and fault-equivalence proofs in Pass 2 CI, plus MiniRust correspondence theorems. |
| **Profile v2** (`mirProfileVersion = 2`) | Experimental (auto-selected) | Adds references, borrowed slices, raw pointers, arrays, structs (including recursive structs via `Box`/`Vec`), payload enums, `Vec`/`Box`, `Drop`, `--panic abort`, and `--overflow-checks` (`UnitTheoremV2`, `CrateTheoremV2`). Domain-relativized canary correspondence only; **no pointer aliasing model yet** (refuses bodies mixing references and raw pointers). |
| **Profile v3** (Tree Borrows) | In development | Aliasing-aware Tree Borrows memory model (`UnsafeCell`, mixed references and raw pointers). Under active development; not yet enabled by default in `cargo-anneal`. |

## Stage 0 / MIR Profile v1: supported vs. refused

Capture stays on Profile v1 whenever all captured bodies fit inside the
pointer-free scalar fragment below. Any construct outside Profile v1 fails
closed unless it belongs to the experimental
[Profile v2](#experimental-mir-profile-v2-borrowed-slices-and-raw-pointers).

| Category | Supported today (Profile v1) | Refused today (fail-closed) |
| :--- | :--- | :--- |
| **Types** | `bool`, `char`, 8- through 128-bit and pointer-sized integers (`i8`..`i128`, `isize`, `u8`..`u128`, `usize` on 64-bit targets), `()`, `!`, `core::cmp::Ordering`, `(T, bool)` overflowing-arithmetic pairs (via `core::intrinsics::*_with_overflow`), non-generic `Drop`-free crate-local zero-variant enums (and `core::convert::Infallible`, lowered to `!`), and non-generic inhabited crate-local fieldless enums (including pure scalar explicit discriminants). | References and raw pointers (`&T`, `&mut T`, `*const T`, `*mut T`), slices, arrays, structs, unions, enums with payloads, `Drop` zero-variant enums, enums whose size or alignment differs from their tag's (such as `#[repr(u8, align(4))]` or `#[repr(align(8))]`), floats, general tuples, and generic types. |
| **Statements & rvalues** | `Assign` (`Use` on retag-noop scalar types, unary `Not`/`Neg`, binary bitwise/shift/unchecked-shift (`ShlUnchecked`/`ShrUnchecked`)/wrapping-arithmetic/unchecked-arithmetic/`*WithOverflow`/comparison/`Cmp`/unchecked `Div`/`Rem`, `CastKind::IntToInt`, `Discriminant`), `StorageLive`, `StorageDead`, bare unprojected `PlaceMention`, and `Nop`. | Place projections (fields, indexing, dereferencing, projected `PlaceMention`), `Aggregate` rvalues, `PtrMetadata`, pointer/float/`Transmute` casts, and inline assembly. |
| **Terminators & operands** | `Goto`, `SwitchInt`, `Return`, `Unreachable`, returning direct `Call` terminators to non-generic intra-crate functions and concrete monomorphic calls to generic intra-crate functions (within the transitive instantiation bounds of 512 distinct instances and a chain of 32 instantiations; non-`Use` `CallSource`, non-cleanup unwind, and supported scalar/unit signature), diverging calls (`TerminatorKind::Call` with `target: None` and non-`Use` `CallSource`, lowered to fail-closed `unsupported` when reachable), primitive `Assert` terminators (`DivByZero`, `RemByZero`, `Overflow(Div | Rem)`, `BoundsCheck`, `MisalignedPtrDeref`, and `NullPtrDeref`) with Profile v1 conditions (passing assertions jump to `target`; failing assertions fail closed as `.fault .unsupported` while panic lang-item shims remain unmodeled in Profile v1, matching `M_ref`'s `PurePanicHooks` without fabricating UB on defined nounwind panics), and closed `core::num` `sysrootCall` arithmetic (`unchecked_{add,sub,mul}` under `-Cdebug-assertions=no -Coverflow-checks=no` with UB checks off, and `wrapping_{add,sub,mul}`; `usize::unchecked_sub` instead takes the Profile v2 `core` call path below); `Copy`/`Move` on unprojected locals; scalar constants (including `Const::Unevaluated`, `Const::Ty(Value)`, and read-only provenance-free `.rodata` `ConstValue::Indirect` / `GlobalAlloc::Memory` scalars evaluated via CTFE alongside `required_consts`) and `ZeroSized` unit/single-variant-enum constants. | Indirect, closure, trait-object, uninstantiated or beyond-bounds generic, or unsupported external calls (including `overflowing_*` methods under `-Copt-level=0`), intra-crate calls to `#[track_caller]` functions or to `unsafe fn`s (refused at entry because callee safety contracts are not yet checked at call sites), calls with cleanup unwind edges, and `CallSource::Use`, diverging calls whose callee or arguments reference `core::panic::Location`, `core::intrinsics::caller_location`, or non-exempt `#[track_caller]` items, optional arithmetic overflow `Assert` terminators (`Overflow(Add | Sub | Mul | Shl | Shr)` and `OverflowNeg`, which select Profile v2), `Drop`, unwind/abort terminators, built-in source-location/module-path macros (`file!()`, `line!()`, `column!()`, `module_path!()`, refused crate-wide), and constants or CTFE evaluations (intercepted crate-wide across analysis, capture, monomorphization, codegen, and local constant/promoted MIR on normal crates; under `--stdlib-crate core`, global CTFE interception plus strict per-selected-body constant auditing) whose evaluation fails, invokes `core::panic::Location::caller()`, non-exempt `#[track_caller]` functions (all non-`core` functions, including crate-local functions outside `--stdlib-crate core`, plus `Location` items and forbidden intrinsics; other trusted `core` helpers remain subject to transitive CTFE MIR auditing), indirect/closure/tail CTFE calls, or ambient intrinsics (`TypeId`/`type_name`, `size_of_type_id`, `field_offset`, `vtable_*`, `const_allocate`, `const_deallocate`, `const_make_global`, `ptr_guaranteed_cmp`, or reified `const_eval_select`), or refers to `static`, thread-local, mutable, or provenance-bearing memory. |
| **Crate scope & items** | Single `lib` or `bin` crates (a `lib` crate may restate its type as `#![crate_type = "lib"]` or `"rlib"`) with no required normal or build dependencies (except, in library `Scope::SelectedUnit` captures run directly with `anneal-rustc-capture`, SHA-256-pinned `--extern NAME=PATH` `.rlib`/`.rmeta` dependencies whose runtime calls, types, and drop glue stay out of captured MIR; see the trust model), no `cfg(miri)`, and no active unstable `#![feature(...)]` attributes unless named by `--allow-unstable-feature` (which taints; inactive `#![cfg_attr(..., feature(...))]` lines other than `rustc_private` are permitted, and already-stabilized language features are admitted untainted and recorded in `configuration.stabilized_features_present`; dev-dependencies and inactive optional dependencies are ignored; `Scope::Crate` or `Scope::SelectedUnit`, Cargo `[features]` via `--features`/`--all-features`/`--no-default-features`, configurable `--panic unwind|abort`, and crate-local `#[panic_handler]` in `bin` selected-unit scope), plus opt-in `--allow-stdlib-crate` with `--stdlib-crate core` / `"stdlib_crate": "core"` (taints the receipt because sysroot sources are not yet hash-authenticated; requires `Scope::SelectedUnit`, a `lib` crate, `crate_name == "core"`, a compilation that loads no other crate, no `cfg(miri)`, only `core`'s version-pinned `#![feature(...)]` allowlist, and any crate-local `Ordering` language item to have the modeled shape; admits `core`'s own `#[lang]` items and skips object emission); non-generic free and associated functions (including non-variadic, non-unwinding `extern "C"` exports—and Linux `extern "system"` exports—with optional `#[no_mangle]` or `#[export_name]` using unique non-reserved plain ASCII C-identifier symbol names, emitting `capture/ffi_exports.json` and Receipt v3 `ffi_exports_manifest_sha256` / `foreign_entry_contracts` whose clauses are all `residual` caller obligations in Phase 1, including baseline byte-initialization validity for non-flagged parameters; and, in `Scope::Crate`, safe `trait` declarations, safe `impl` blocks, bodyless safe Rust-ABI trait methods (including `#[inline]` hints, which rustc ignores there), non-generic pure-value `const`/`assoc const` items, pure scalar `AnonConst` items, and `struct` owners admitted by Profile v2), plus explicitly requested concrete monomorphizations (`instantiations` / `--instantiate`) in `Scope::SelectedUnit`. | Required normal or build external crate dependencies (other than pinned `--extern` crates in library selected-unit captures, which still refuse proc-macro, dynamic-library, reserved-name, runtime, language-item, and non-opted-in `#[link]` native-library dependencies), multi-target crates, `cfg(miri)` on any crate, any active unstable `#![feature(...)]` attribute on normal crates that `--allow-unstable-feature` does not name (unstable lang and lib features, including library features `rustc` has since stabilized; compiler-internal features, `ergonomic_clones`, and `rustc_private` are refused even when named; `--stdlib-crate core` refuses any feature outside its version-pinned `core` allowlist), uninstantiated polymorphic generics, closures, unwinding or variadic foreign ABIs (`extern "C-unwind"`, `...`), non-C foreign ABIs (other than Linux `extern "system"`), foreign-ABI external stubs or `#[no_mangle]`/`#[export_name]` on generic, Rust-ABI, duplicate, non-C-identifier, or reserved (`__*`, `_[A-Z]*`, `rust_*`, or libc/runtime) symbol names, `MirEnvelope` specs targeting crates with foreign-ABI exports, crate-local `#[lang]` items without `--stdlib-crate` (except `#[panic_handler]` in `bin` selected-unit scope), `union`/`static`/`InlineConst` owners and unadmitted `struct` owners, bodyless free functions, and `unsafe`/unmodeled `trait`/`impl`/`const`/`AnonConst` items in whole-crate scope, exported (`#[macro_export]`, `pub macro`, or publicly re-exported) macros, other `#![crate_type]` attributes, crate-root `#![cfg_attr]` or `#![feature]` attributes whose arguments capture cannot parse (such as non-literal values), `unsafe(..)`-wrapped `feature`/`crate_type` items under `#![cfg_attr]`, global assembly, proc-macro crates, checked callables, admitted impl headers, or instantiation arguments referencing crate-local items or modules under top-level names shadowing any external crate loaded in `rustc`'s crate graph (including sysroot and transitive dependency crates), external-crate-prefixed relative selectors, and checked callables or impls whose canonical, untrimmed visible, or alpha-normalized paths collide across distinct local definitions. |

For a realistic scalar example, `ci/verify_starnix_e2e.py` checks Starnix's
`ebpf_core` endianness conversion using symbolic MIR helpers in `Anneal.MirWp`.

## Experimental MIR Profile v2: borrowed slices and raw pointers

Capture selects Profile v2 (`mirProfileVersion = 2`) for the whole captured
program when any captured body uses one of its additions; a program without
them stays on Profile v1. When capture refuses a Profile v1 call in a Profile
v2 program, its diagnostic names the refused call and the first body and
construct requiring Profile v2. Every body of a Profile v2 program, including
scalar-only ones, is checked against `UnitTheoremV2` or `CrateTheoremV2`. Its
receipt lists an "experimental Profile v2 MIR semantics" assumption and marks
`correspondence_provenance` inapplicable: Pass 2 kernel-replays unlocked
domain-relativized Profile v2 correspondence over curated canary and
conservative-edge domains, but no universal locked claim yet certifies
`initStateV2`/`evalStepV2` across arbitrary captures against
`vendor/lean-miri/`.

| Category | Added by Profile v2 | Refused (fail-closed) |
| :--- | :--- | :--- |
| **Types** | General tuples and `Range<usize>`, `RangeTo<usize>`, and `RangeFrom<usize>` locals; non-`usize` owned-data `core::ops::{Range, RangeTo, RangeFrom}<I>` (whose `I` has a Profile v2 layout) lowered to `rustc`-laid-out synthetic structs usable as struct/variant fields, heap elements, `Option` payloads, borrowed places, and pure-value constants; supported `Option<T>` (`bool`, `()`, `&T`/`&mut T`/`&[T]`, integers, raw pointers, and owned `Vec<T>`/`Box<P>` handles); payload enums (crate-local enums with fields, including concrete instantiations of generic ones, `Result<T, E>`, `ControlFlow<B, C>`, and every other owned-data `Option<T>`, laid out as `rustc` lays them out, including enums with one inhabited variant and an uninhabited `core::convert::Infallible` or `Drop`-free crate-local zero-variant enum variant—such as the `?` residuals `Result<Infallible, E>` and `Option<Infallible>`, `Option<Empty>`, `Result<T, Empty>`, and `Result<Empty, E>`—which `rustc` lays out as `Variants::Single`), including, as locals, arguments, and return values only, payload enums whose fields are shared references or heap-free owned data, such as Starnix eBPF's `Result<&Type, VerifierErrorKind>`, whose references the entry, return, and escape checks see through the active variant; fixed arrays `[T; N]` whose element type is a Profile v1 scalar, `()`, an admitted enum, or a nested fixed array thereof, or is owned data such as `[Vec<u8>; 2]` or Starnix's `[Type; 10]`, whose every element is validated; owned-data crate-local structs (non-generic ones, including self-recursive structs whose self-references pass through `Box` or `Vec`, and concrete instantiations of generic ones) without a `Drop` impl, unsafe or interior-mutable fields, or `packed`/`simd` representations (fields may be plain data or owned heap data; layout taken from `rustc`; usable anywhere an owned-data type is admitted); as locals, arguments, and return values only, non-recursive `Freeze` lifetime-only crate-local structs (and fixed arrays or tuples containing them) whose fields are 1-level `&T`, `&mut T`, `&str`, `&[T]`, `*const T`, or `*mut T` (alongside heap-free plain data, without mixing references with raw pointers or heap handles), whose references the entry, return, and escape checks see through the struct fields; single-level `&T` and `&mut T` whose pointee is a sized owned-data non-tuple/non-`usize`-range type (including admitted fixed arrays, structs, payload enums, `Vec`/`Box` handles, and `Option` of a handle) or a slice `[T]` of sized owned-data elements; single-level `*const T` and `*mut T` whose pointee is a sized ref-free plain-data non-tuple/non-`usize`-range type or slice `[T]` thereof; top-level `core::ptr::NonNull<T>` locals, arguments, and returns (modeled as `*mut T` for the same admitted pointees, layout-verified against `rustc`); shared `&str`; bounded intra-body two-level `&&T`, `& &mut T`, `&&[T]`, `& &mut [T]`, and `&&str` locals whose inner 1-level reference is itself an admitted local (`<&T as PartialEq>` temporaries, slice/byteorder loops, and match-guard bindings, such as `&&Box<T>`, `&&S` for a struct `S`, `&&[u8]`, `&&str`, or `& &mut S` / `& &mut [u8]` in a guard on a `&mut` match), where an inner `&mut` copied out may only be reborrowed shared or read; lifetime-only generic signatures. | Signature-level two-level reference parameters or returns (`BodyStaticAdmittedV2` rejects `&&T`, `& &mut T`, `&&[T]`, `& &mut [T]`, and `&&str` in signatures), all other nested references or pointers (`&&&T`, `&mut &T`, `&mut &mut T`, `&mut &[T]`, `&mut &str`, `& &mut str`, `&&[&T]`, `Option<&&T>`, `*const &T`, `&[&T]`, `[&T; N]`, `&Option<&T>`), nested `core::ptr::NonNull<T>` (inside structs, enums, tuples, arrays, `Option<NonNull<T>>`, references, raw pointers, `Box`, `Vec`, closure upvars, or another `NonNull`), `&StructWithRef`, `&[StructWithRef]`, `Option`/`Vec`/`Box` of reference- or raw-pointer-bearing structs, structs mixing references with heap handles, bodies mixing references with raw pointers, raw pointers to heap-owning types, mutually recursive structs, fixed arrays of non-owned-data tuples, overflow pairs, bare references, or bare raw pointers, non-owned-data tuples/overflow pairs/`usize` ranges behind `&`/`*const`/`[]`/`Option` (whose unspecified `#[repr(Rust)]` layout capture does not check, so they stay non-addressable; all inhabited owned-data tuples and non-`usize` `core::ops::{Range, RangeTo, RangeFrom}<I>` that capture lowers to synthetic structs, under **Local-only types** below, are the exception), non-owned-data or layout-less non-`usize` ranges (such as `Range<&u64>`, `Range<*const u64>`, `Range<(u32, bool)>`, or `Range<Range<usize>>`), payload enums that reach themselves other than through a direct `Box<Self>` or `Vec<Self>` field, payload enums with mutable or nested references or raw pointers, with references alongside heap handles, or with references in a heap element, array element, struct field, `Option` payload, or pointee, payload enums with other uninhabited variants, a `Drop` impl, or a `packed` representation, `&mut str`, `*const str`, `*mut str`, bare unsized `str`, const-generic, trait-bounded, nested, or `Drop` structs, and the remaining Profile v1 refusals. |
| **Bodies** | Bodies whose locals include references or raw pointers, but not both (exempting compiler-synthesized `*const` temporaries written solely by `RawPtrKind::FakeForPtrMetadata` and read solely by `PtrMetadata`). | Bodies whose locals mix references and non-`FakeForPtrMetadata` raw pointers, because Profile v2 does not model Rust's pointer aliasing rules (Stacked or Tree Borrows). For example, `<&mut [u8] as SplitByteSlice>::split_at_unchecked`, which uses `as_mut_ptr` and `from_raw_parts_mut`, is refused. |
| **Statements & rvalues** | `Ref` of locals and of places based on dereferenced references, `RawPtr` (address-of) of locals and of places based on dereferenced raw pointers, `RawPtr(FakeForPtrMetadata)` of dereferenced references or raw pointers into metadata-only `PtrMetadata` temporaries, assignment through projected and dereferenced places (field, `ConstantIndex`, and `usize` index projections, including elements of dereferenced slices), raw-to-raw `PtrToPtr` casts that do not add mutability (including wide-to-wide casts across distinct admitted sized slice element types, which preserve raw `(ptr, len)` metadata verbatim without rescaling `len`, and wide-to-thin slice casts), `IntToPtr` casts, array-to-slice `Unsize` casts (`&[T; N]`, `&mut [T; N]`, `*const [T; N]`, `*mut [T; N]` without adding mutability), `PtrMetadata`, `Offset` (with `isize` or `usize` count), tuple (including empty unit `()`), crate-local fieldless enum and payload enum variant, `Range`/`RangeTo`/`RangeFrom`/`Option`/`core::cmp::Ordering` aggregates, `Option` and payload-enum `Discriminant`/`Downcast`, array and struct aggregates and `Repeat`, `ConstantIndex` projections and `usize` index projections on arrays and dereferenced slices, copy reads of tuple, struct, overflow-pair, array, range, option, and payload-enum fields (including field, `ConstantIndex`, and supported `Option`/payload-enum downcast projections after a dereference or on in-memory locals, plus shared borrows of payload-enum fields, `&mut` borrows of `Direct` payload-enum variant fields lying outside the tag and of untagged-variant fields of `Niche` payload enums through which no valid store can change the variant, and borrows of supported `Option` payloads), non-overlapping copies of memory-represented values (structs, non-empty arrays, `Option`, `Vec`, and padded or three-or-more-field tuples) out of `usize`-indexed, slice-element, and supported downcast places (including as multi-field aggregate operands when no earlier field write overlaps a later operand, its dereferenced pointer local, or any runtime `usize` index local), projected `PlaceMention` (`let _ = (*p).f;`, `match (*p).f { .. }`), which evaluates the place as a non-moving read and discards it, so it faults wherever the read would, moves of tuple and overflow-pair fields out of locals (which deinitialize only the moved field) and moves of `(x as Some).0` out of immediate `Option` locals and `(x as V).0` out of single-field variants of immediate payload-enum locals (including heap-owning and recursive enums), which transition the slot to `LocalSlot.movedEnumDiscr vi` so subsequent drop-elaborated `Discriminant` reads succeed while any payload read faults as `.undefined`, moves out of nested variant places of tuple locals (`move ((t.1 as Some).0)`, which leaves the tuple in place), projected `Discriminant` reads (including `Option` and payload-enum discriminants through references and nested projections), read-only provenance-free rodata array and reference constants (returning them fails closed), struct, payload-enum, and recursive payload-enum constants (including zero-sized ones and heap-free active variants), and `Use` with retags. | General reference-to-raw-pointer and raw-pointer-to-reference conversions (refused with the mixed-locals rule), non-`PtrMetadata` uses of `FakeForPtrMetadata` temporaries, `*const T` to `*mut T` casts and mutability-upgrading `Unsize` casts (Profile v2 cannot tell whether the pointee is an immutable binding, which the cast would let the body mutate), casts targeting `NonNull<T>` (including unsizing coercions such as `NonNull<[T; N]>` to `NonNull<[T]>`), `NonNull` constants and aggregates, other unsupported casts, nested dereferences, in-memory `Option` payload reads or borrows of `Option<bool>`, `Option<()>`, or `Option<Vec<ZST>>`, writes through any downcast (direct-local or post-deref), mutable borrows through single-encoded, tag-overlapping, or tagged-variant niche payload-enum downcasts (and untagged niche fields whose valid stores could forge the niche tag), and raw-mut address-of through any payload-enum downcast, unsupported projections after a dereference, other projected moves (`move (*p)`, non-downcast nested tuple field moves such as `move ((t.0).1)`, in-memory `Option`/payload-enum downcast moves of an unprojected local, multi-field payload-enum downcast moves of a whole local, `ConstantIndex` moves), piecemeal projected initialization of an uninitialized immediate local (fails closed with `.unsupported` at runtime), self-overlapping copies of memory-represented values (faulting `.undefined` at runtime), multi-field aggregates where an earlier field write overlaps a later operand, its dereferenced pointer local, or a runtime `usize` index local, or where a non-constant operand's source span cannot be resolved (failing closed with `.unsupported` at runtime), returning references or pointers to callee rodata allocations, heap-owning struct constants or payload-enum constants whose active variant owns a heap handle, and unsupported aggregates. |
| **Terminators** | `Assert`; returning calls to non-generic crate-local functions (direct, or trait methods that resolve to crate-local impl items) and, from a monomorphic body (shared with Profile v1 for scalar/unit signatures), to generic crate-local functions with concrete arguments, which capture resolves as `rustc`'s monomorphization does and captures as their own monomorphic instance bodies (transitively, up to 512 distinct instances and a chain of 32 instantiations), which run in a new frame with argument and return types checked against the callee, the provided `PartialEq::ne` on inhabited crate-local types (a negated call of the impl's `eq`), `<&A as PartialEq>::{eq, ne}` forwarding to an inhabited crate-local `A`'s `PartialEq` (`TerminatorKind.callVia (.refPartialEq _)`), provided `PartialOrd::{lt, le, gt, ge}` on inhabited crate-local types forwarding to the impl's `partial_cmp` (`TerminatorKind.callVia (.partialOrd _ _)`), and `<Box<T> as Clone>::clone` for non-`TrivialClone` crate-local `T` (`TerminatorKind.callVia (.boxClone T)`); returning `core::num` `sysrootCall`s (`wrapping_{add,sub,mul}` and `unchecked_{add,sub,mul}`); returning calls to the closed-set `CoreCallOp`s (`<[T]>::{len, is_empty, split_at, split_at_mut, Index/IndexMut<Range<usize>>, Index/IndexMut<RangeFrom<usize>>}`, `<[T; N]>::{Index/IndexMut<Range<usize>>, Index/IndexMut<RangeFrom<usize>>}` (for integer, `bool`, `char`, `Ordering`, `()`, `!`, and admitted enum elements, not `Option<T>`, structs, nested arrays, tuples, or ranges), `<[T]>::get_unchecked` (`usize` index for sized ref-free elements; `Range<usize>` / `RangeTo<usize>` / `RangeFrom<usize>` over integer slices), `<*const/*mut T>::{add, cast, is_null, is_aligned, read_unaligned, copy_to_nonoverlapping}`, `<*mut T>::{write_unaligned, copy_from_nonoverlapping}`, `core::ptr::{read_unaligned, write_unaligned, copy_nonoverlapping}`, `core::ptr::NonNull::{new_unchecked, cast, as_ptr}` (`as_ptr` on sized pointees only; `new_unchecked` faults `.undefined` on null), `usize::unchecked_sub`, integer `count_ones`, `trailing_zeros`, `leading_zeros`, `checked_{add,mul,sub,shl}`, `saturating_add`, `wrapping_{shl,shr}`, `overflowing_{add,sub,mul}`, `to_le_bytes`, `from_le_bytes`, unsigned `is_multiple_of` / `next_multiple_of` / `div_ceil` / `next_power_of_two`, `cmp::{min,max}`, `mem::replace`, `mem::size_of` for Profile v2 local types with a modeled layout (not general tuples, `Range<usize>`, or `Option` of references or raw pointers), `Option::{is_some,is_none,take,unwrap}` (`is_some`/`is_none` exclude zero-sized `Option<!>` / `Option<Empty>`), `?` on `Result` and `Option` (`Try::branch` and `FromResidual::from_residual`, whose error conversion must be the identity `From`), primitive integer/`bool` `Default::default`, `<&int as PartialEq>::{eq,ne}`, `<() as PartialEq>::{eq,ne}`, primitive scalar (`bool`, `char`, integers) `Clone::clone`, and `<[T; N] as PartialEq>::eq` for integer, `bool`, `char`, `()`, `Ordering`, and nested-array elements; enums are refused), and structural `PartialEq::ne` on primitives and arrays; and `Drop` of locals whose type has no drop glue, and of heap-owning places: a `Vec<T>`/`Box<T>`/`Box<[T]>` local, a tuple, struct, `Option`, payload enum, or self-recursive struct or payload enum local holding them (including nested handles such as `Vec<Vec<T>>`), `*r`, `(*r).f`, or `(*r).f[i]` with `r: &mut T` (as in `*r = new`, `(*r).f = new`, and `(*r).f[i] = new`), `s.f` or `s.f[i]` of a local (as in `s.f[i] = new`, dropped in the local's stack allocation), a nested variant place of a tuple local (`(t.1 as Some).0`, whose drop glue runs with the tuple left in place), or a field of a partially moved tuple or struct local (a move out of a field chain of a struct local, `move (s.f).g`, deinitializes that field in the local's stack allocation; a move out of a variant field of an enum field, `move ((s.f as V).i)`, and the drop of the variant's remaining fields leave the enum's bytes in place, so its tag, which a niche encoding may store in a payload field, stays readable). Drop glue drops fields in declaration order, then frees the `Vec`/`Box` heap allocation, after which pointers into it dangle; the dropped place is deinitialized, and dropping an uninitialized (moved-out) place faults. Drop flags need no model: drop elaboration has already lowered them to boolean locals and `SwitchInt`; plus—only under `--panic abort` without a crate-local `#[panic_handler]`—diverging `core::panicking::{panic, panic_nounwind}` (evaluating their shared `&str` message operand). Lowering those `core::panicking` calls under `--panic abort` selects Profile v2 for the program; under `--panic unwind` or with a crate-local `#[panic_handler]`, those diverging calls stay `Terminator::Unsupported` (Profile v1-eligible). The captured `UnwindAction` (`Continue`, `Unreachable`, or `Terminate`) is recorded as is. Under opt-in `--panic abort` (when the crate defines no crate-local `#[panic_handler]`), failing non-optional safe `Assert`s, admitted `core::panicking::{panic, panic_nounwind}` calls, and safe panics of the closed-set `core`/`alloc` contracts (out-of-bounds slice and array ranges and `Vec` indices, `slice::{split_at, split_at_mut}` with `mid > len`, `Option::unwrap` on `None`, and `Vec` capacity overflow) terminate as `.aborted` carrying post-mutation `CallerMemory`; this satisfies `BodyVerifiedV2` without a termination claim and leaves panic hooks and handlers (including downstream `#![no_std]` binary `#[panic_handler]`s) unverified (recorded in receipt assumptions), so proving panic-freedom requires an explicit `EffectMaskV2.noAbort` `SafeContractV2` obligation in `SpecsV2.property`. Failing optional overflow checks abort the same way under `--overflow-checks`; under default `-Coverflow-checks=no`, where codegen elides them, they stay `.fault .unsupported`. Crates with a crate-local `#[panic_handler]`, cleanup unwinds, and `--panic unwind` keep failing safe `Assert`s, `core::panicking::{panic, panic_nounwind}` calls, and those contract panics fail-closed as `.fault .unsupported`. Separately, unconditionally diverging panic-formatting tails (`core::panicking::{panic_fmt, panic_nounwind_fmt, panic_display, unreachable_display, const_panic_fmt, assert_failed, assert_matches_failed}` and `core::fmt::{Arguments, rt::Argument}` setup blocks containing only whitelisted pure setup — `Use`, `Repeat`, shared `Ref`, `Unsize`/`PtrToPtr` casts, and `Tuple`/`Array`/`Option`/`AssertKind`/`core::fmt::*` aggregates — as emitted by formatted `panic!`, `assert!`, `assert_eq!`/`assert_ne!`, `debug_assert!`, `todo!`, and `unimplemented!`) erase cleanly to `Terminator::Unsupported` (faulting `.unsupported` if reachable, while permitting provably unreachable branches and `-Cdebug-assertions=no` `debug_assert!` guards to verify). | Calls to `#[track_caller]` callees, calls of generic functions beyond the instantiation bounds, generic functions themselves as roots or in crate scope (only their concrete instances are captured), calls to `unsafe fn`s (which fault, because callee safety contracts are not checked at call sites), calls whose moved arguments or destination are projected or overlap, every other call (including `mem::zeroed::<NonNull<T>>()`, unmodeled `NonNull` methods such as `new`, `dangling`, `slice_from_raw_parts`, and `From<&T>`/`From<&mut T>`, `<[T]>::{as_ptr, as_mut_ptr}` and `core::slice::from_raw_parts{,_mut}`, which stay refused fail-closed end-to-end by capture—as well as the no-mix guard—because they convert between references and raw pointers, non-panic `core::fmt::Arguments` / `format_args!` formatting, and formatted panics whose formatting-setup blocks include non-whitelisted computation such as inline `BinaryOp` or `UnaryOp` rvalues), calls in crates whose checked items shadow any loaded external crate (such as `core`, `alloc`, `std`, or transitive sysroot crates), cleanup unwinds, and `Drop` of any other place or of a type whose drop glue the model does not run: a `Drop` impl other than `Vec`/`Box` (including on an otherwise admitted fieldless enum), `ManuallyDrop`, generic types, and any type on which `rustc`'s `needs_drop` and the model's `tyNeedsDropV2` disagree. |

### Notes on Profile v2 coverage and traps

- **Local-only types:** General tuples, overflow pairs `(T, bool)`, and
  `Range<usize>` / `RangeTo<usize>` / `RangeFrom<usize>` are `#[repr(Rust)]`
  and subject to `rustc` field reordering, so Profile v2 restricts them to
  locals and refuses references, raw pointers, slices, or `Option` wrappers
  over them. Two categories of owned-data aggregates are lowered to
  `rustc`-laid-out synthetic structs instead:
  - Every non-empty inhabited tuple of owned data (other than the `(int, bool)`
    overflow pair), including primitive tuples such as `(usize, usize)` or
    `(u32, u8)` as well as compound tuples such as Starnix's `(MemoryId, u64)`
    or `Option<(usize, u8, VerifierLogEvent)>` and `zerocopy`'s
    `Result<(usize, usize), MetadataCastError>`: capture lowers it to a
    synthetic struct with `rustc`'s verified field offsets, in source order,
    keyed by that layout, so it can be a heap element, an array or slice
    element, a struct or enum/variant field, an `Option`/`Result` payload, or a
    borrowed place like any struct. Uninhabited owned-data tuples fail closed.
    A tuple holding a reference, raw pointer, `usize` range, or nested overflow
    pair stays a local-only `.tuple`.
  - A non-`usize` `core::ops::{Range, RangeTo, RangeFrom}<I>` whose index `I`
    is owned data with a Profile v2 layout (such as `Range<u64>`,
    `RangeTo<u64>`, or `RangeFrom<u64>`): capture lowers it to a synthetic
    struct with `rustc`'s field offsets keyed by its canonical defining path,
    so it can be a struct or variant field, heap element, `Option` payload,
    borrowed place, or pure-value constant (heap-owning range constants stay
    refused). `Range<usize>`, `RangeTo<usize>`, and `RangeFrom<usize>` stay
    local-only `MirTy.{range,rangeTo,rangeFrom}` for `SliceIndex` contracts,
    and non-owned-data or layout-less index types (such as `&u64`,
    `*const u64`, `(u32, bool)`, or `Range<usize>`) fail closed.
  An open recursive back edge inside either kind of synthetic struct is
  refused.
- **Dead locals:** A local other than the return place and the arguments that
  no statement, terminator, or debuginfo entry mentions (not even a storage
  marker) is never read, written, borrowed, or dropped. When the model cannot
  express its type, capture keeps it with type `()` rather than refusing the
  body. `rustc` leaves such locals behind when it removes a match guard's fake
  borrows of the scrutinee, such as the `&&Type` local of Starnix eBPF's
  `Type::written_scalar`. A local mentioned in any way keeps its type.
- **Comparing references to crate-local types:** `a == b` and `a != b` on `&A`
  call `core`'s `impl PartialEq<&B> for &A`, whose methods only forward to
  `PartialEq::{eq, ne}(*self, *other)`. For a crate-local `A`, capture checks
  that forwarding body and keeps the call as
  `TerminatorKind.callVia (.refPartialEq negate)`, naming `A`'s method. The
  provided `ne` is admitted on inhabited crate-local structs, enums, payload
  enums, and self-recursive types such as `Type` and `MemoryId` (zero-variant
  enums lowered to `!` are refused). Comparing `&A` against `&B` for distinct
  `A` and `B` is refused.
- **Ordering crate-local types:** `a < b`, `a <= b`, `a > b`, and `a >= b` on
  an inhabited crate-local `A` whose `PartialOrd` impl defines only
  `partial_cmp` call `PartialOrd`'s provided `lt`, `le`, `gt`, and `ge`,
  lowered as `TerminatorKind.callVia (.partialOrd greater orEqual)` naming
  `A`'s `partial_cmp`. Comparing references (`&A < &A`), comparing zero-variant
  enums lowered to `!`, and comparing `A` against another type are refused.
- **Cloning a box of a crate-local type:** `<Box<T> as Clone>::clone` for a
  crate-local `T` that is not `TrivialClone` lowers as
  `TerminatorKind.callVia (.boxClone T)` naming `T`'s `clone`. A `TrivialClone`
  `T` keeps bitwise `BoxClone`, and `Box<[T]>` still requires `TrivialClone`
  elements.
- **`core` contract ops (`CoreContracts` & `CoreCallOp`):** Beyond slice and
  raw-pointer helpers, Profile v2 adds checked (`checked_{add, mul, sub, shl}`),
  overflowing, saturating, and wrapping scalar arithmetic, `is_multiple_of`,
  `next_multiple_of`, `div_ceil`, `next_power_of_two`, `count_ones`,
  `leading_zeros`, `trailing_zeros`, `{to,from}_{le,be,ne}_bytes`,
  `core::cmp::{min, max}`, `core::mem::{replace, size_of, size_of_val, zeroed}`,
  `core::str::<impl str>::as_bytes`, `core::ptr::{const_ptr,mut_ptr}::cast`,
  `core::ptr::NonNull::{new_unchecked, cast, as_ptr}`,
  `Option::{is_some, is_none, take, unwrap}`, `?` on `Result` and `Option`
  (identity `From` error conversion), primitive integer/`bool`
  `Default::default`, `<&int as PartialEq>::{eq, ne}`,
  `<() as PartialEq>::{eq, ne}`, primitive scalar (`bool`, `char`, integers)
  `Clone::clone`, and slice `is_empty`, `split_at`, `split_at_mut`, plus slice
  and array `Index`/`IndexMut<Range<usize>>` and
  `Index`/`IndexMut<RangeFrom<usize>>`. Out-of-bounds slice and array ranges,
  `split_at` past the end, and `Option::unwrap` on `None` terminate as
  `.aborted` under `--panic abort` without a crate-local `#[panic_handler]`,
  and otherwise fail closed as `.fault .unsupported`. `next_power_of_two`
  overflow, `next_multiple_of` divisor zero or overflow, and `div_ceil` divisor
  zero fail closed via `corePanicTrap`.
- **Entry memory and pointer preconditions:** Each query (`Query`) supplies
  caller memory (`callerMem`) alongside its arguments. `SpecsV2` pairs
  per-function safety preconditions (`safety`, required only of `unsafe`
  functions) with a whole-program `property`. `ValidEntryArgsV2` requires live,
  in-bounds, aligned, initialized reference arguments in caller allocations
  whose bytes decode to valid pointee values, mutable caller allocations for
  non-zero-sized mutable references (zero-byte mutable references such as
  `&mut ()` or promoted `.rodata` `&mut []` may point into shared allocations),
  and disjoint mutable references. This applies to `unsafe` functions too, and
  receipts state this assumption. Raw pointer arguments are unconstrained, so
  an `unsafe` function's `safety` precondition must state their liveness,
  bounds, alignment, initialization, and mutability. Profile v2 encodes memory
  little-endian and assumes natural ABI alignment (1, 2, 4, 8, and 16 bytes for
  `i8`..`i128`, 8 bytes for `isize` and pointers; structs take `rustc`'s
  computed layout).

### Heap types (`Vec` and `Box`), recursive ADTs, and payload enums

Profile v2 models `alloc::vec::Vec<T>` and `alloc::boxed::Box<P>` with the
`Global` allocator for owned-data elements and pointees
(`Trusted.MirSemantics.isOwnedDataTyV2` and
`Trusted.MirSemantics.AllocContracts`): `Vec::{new, with_capacity, len, push}`,
`Vec::{reserve, resize, extend_from_slice}`, `Vec` indexing by `usize` and
dereferencing, `Box::new`, `Box::<[T]>::from(Vec<T>)`, `Box::clone`, and `Box`
dereferences. Allocation is assumed infallible (no `handle_alloc_error` path;
recorded in receipts). References to `Vec` and `Box` handles are admitted, raw
pointers to them are refused, and `Box` counts as a reference for the rule
against mixing references and raw pointers. Owned heap buffers must form a
unique-ownership tree (`Trusted.MirSemantics.ownedTreeOkV2`), including on
`unsafe` functions. `Vec::resize`, `Vec::extend_from_slice`, and `Box::clone`
on slices require `TrivialClone` elements.

Profile v2 also admits:

- **Self-recursive structs and payload enums:** Crate-local, non-generic
  self-recursive structs and payload enums whose recursive occurrences sit
  directly under `Box` or `Vec` (`MirTy.recAdt` / `MirTy.recSelf`), with
  fuel-bounded recursive validity (`recOwnedValidV2`) and drop glue
  (`dropGlueFuelV2`). Mutually recursive ADTs and recursion through
  `Box<[Self]>`, `Vec<Option<Self>>`, references, or raw pointers fail closed.
- **In-memory `Option` and payload enums (`MirTy.adtEnum`):** Crate-local
  payload enums (non-generic and concrete instantiations of generic ones),
  `core::result::Result<T, E>`, and owned-data `Option<T>`, matching `rustc`'s
  `Variants::Multiple` direct-tag and niche encodings. Writing through a
  downcast, `SetDiscriminant`, and payload enums with references, raw pointers,
  or arbitrary uninhabited variants fail closed.
- **Concrete generic structs and enums:** Instantiations such as `zerocopy`'s
  `SizeInfo<usize>` are captured with `rustc`'s layout under an
  instantiation-keyed ID. Const generic arguments, non-`Sized`/non-outlives
  bounds, recursion through a generic definition, and reference or raw-pointer
  fields in a generic struct fail closed.

`tests/cargo-anneal/tests/profile_v2_e2e.rs` verifies unmodified
`zerocopy/src/byte_slice.rs` `<&[u8] as SplitByteSlice>::split_at_unchecked`
under `UnitTheoremV2`, raw-pointer load and store fixtures under
`CrateTheoremV2`, `core` range/slice/`Option`/`mem::replace`/scalar contracts,
struct/index/call/`Drop` fixtures, `Vec<u8>` drop glue, Starnix's recursive
`MemoryId::id`, `?` on `Result`/`Option`, and runtime overflow check fixtures.

### Runtime overflow checks

By default, capture compiles with `-Coverflow-checks=no`, so `+`, `-`, `*`, and
unary `-` wrap and `<<`/`>>` mask their shift amount, matching default release
builds. Passing `--overflow-checks` (`compilation.overflow_checks: true`)
captures with `-Coverflow-checks=yes`, matching builds with overflow checks
enabled (such as default debug builds). Rustc guards each operation with an
`Assert` terminator, selecting Profile v2:

- Under `--panic unwind`, a failed overflow check faults, so a verified theorem
  proves that no overflow check fires on any admitted input.
- Under `--panic abort` (without a crate-local `#[panic_handler]`), a failed
  check aborts like other safe panics, so proving panic-freedom requires a
  `SafeContractV2` with `EffectMaskV2.noAbort`.

Capture records the setting as `configuration.overflow_checks` in
`capture.json` and the receipt, and as `Program.overflowChecks` in
`Captured.lean`. `--overflow-checks` is refused together with `--stdlib-crate`.
Always verify the setting against your deployed build.

### Concrete instantiation paths

Each `instantiations` entry in `request.json` (and each `--instantiate` CLI
argument) names a generic function by its `rustc` path (`path`) and lists its
generic arguments in Rust syntax (`args`): primitive types, `str`, tuples,
arrays, slices, references, raw pointers, paths to structs, enums, unions, and
type aliases, `bool`, `char`, integer constants, and lifetimes (`'static` is
the only named lifetime; `'_` means `'static`).

- A bare primitive name (`u8`, `bool`, `str`) always means the primitive type;
  use `crate::u8` for a crate-root type of the same name.
- `crate::a::B` starts at the verified crate's root, and `::krate::a::B` at the
  root of `krate`.
- Any other multi-segment path is read both as a crate name and as a name at
  the verified crate's root; it resolves only if all readings that resolve name
  one definition (otherwise the request is refused as ambiguous).
- Every segment before the last must name a module, and the last a struct,
  enum, union, or type alias. Local definitions spell as `f::Local` or
  `_::Local` when no external crate path matches.
- A `_` segment never names an underscore import (`use m as _;`), and glob-made
  ambiguities refuse every path through them. Type aliases must be well-formed
  and normalize (lazy type aliases must also satisfy their bounds).

### Bundled proof libraries and specification boundaries

- **Proof modules:** May import any of the bundled 3-axiom `Anneal.*` proof
  libraries listed in
  [`theory/bundle-manifest.json`](../theory/bundle-manifest.json) (such as
  `Anneal.MirWp`, `Anneal.LoopInv`, `Anneal.BitVec`, and `Anneal.ClassicalEm`),
  which are compiled and audited on demand when imported. Other experimental
  modules under `theory/Anneal/` not listed in `theory/bundle-manifest.json`
  are not bundled into `cargo-anneal`.
- **Specification modules:** Stay restricted to `Trusted.*`, `Init.*`/`Std.*`,
  and declared `specification` helpers.

Verify the stated compilation configuration in the receipt when comparing a
result with a deployed binary. See the [threat model](../THREAT_MODEL.md) for
verification assumptions.
