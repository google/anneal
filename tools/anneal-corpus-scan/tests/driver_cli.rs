// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_corpus_scan::{CrateScanReport as Rep, MacroOrigin, SCAN_SCHEMA};

const DRV: &str = env!("CARGO_BIN_EXE_anneal-corpus-scan-driver");
const AMB: &str = "crate_gate_ambient_builtin_macros_and_exported_macros";
const EXT: &str = "crate_gate_external_deps_proc_macro";
const CTFE_B: &str = "ctfe_ambient_location_and_intrinsics";
const LANG: &str = "crate_gate_crate_local_lang_items";
const UNIMPL: &str = "mir_body_walk_unimplemented";
const LIB: &str = "--crate-type=lib";

struct Ctx(PathBuf, String, String);
impl Drop for Ctx {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
impl Ctx {
    fn new(tag: &str) -> Self {
        let p = env::temp_dir().join(format!("anneal-drv-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(p.join("src")).unwrap();
        let rc = env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let sr = Command::new(&rc).args(["--print", "sysroot"]).output().unwrap();
        Self(p, rc, format!("--sysroot={}", String::from_utf8(sr.stdout).unwrap().trim()))
    }
    fn exec(&self, exe: &str, out: &Path, st: bool, ex: &[&str], ev: &[(&str, &str)]) -> i32 {
        let mut c = Command::new(exe);
        c.current_dir(&self.0).env("CARGO_MANIFEST_DIR", &self.0);
        c.env("ANNEAL_CORPUS_SCAN_OUT", out).env("ANNEAL_CORPUS_SCAN_RUSTC", &self.1);
        c.env("ANNEAL_CORPUS_SCAN_STOP", if st { "1" } else { "0" });
        for &(k, v) in ev {
            c.env(k, v);
        }
        c.args(ex).output().unwrap().status.code().unwrap_or(1)
    }
    fn rustc(&self, exe: &str, out: &Path, a: &[&str]) -> i32 {
        let od = self.0.to_str().unwrap();
        self.exec(exe, out, true, &[a, &["--edition=2024", &self.2, "--out-dir", od]].concat(), &[])
    }
    fn run(&self, o: &Path, st: bool, p: &str, n: &str, x: &[&str], e: &[(&str, &str)]) -> i32 {
        let od = self.0.to_str().unwrap();
        let b = [p, "--crate-name", n, "--edition=2024", &self.2, "--out-dir", od];
        self.exec(DRV, o, st, &[&b[..], x].concat(), e)
    }
    fn scan(&self, s: &str, st: bool, x: &[&str], e: &[(&str, &str)]) -> (Option<Rep>, i32) {
        let out = self.0.join("report.json");
        let _ = fs::remove_file(&out);
        fs::write(self.0.join("src/lib.rs"), s).unwrap();
        let rc = self.run(&out, st, "src/lib.rs", "sample", x, e);
        (fs::read_to_string(&out).ok().map(|s| serde_json::from_str(&s).unwrap()), rc)
    }
    fn lib(&self, src: &str, ex: &[&str]) -> Rep {
        self.scan(src, true, &[&[LIB], ex].concat(), &[]).0.unwrap()
    }
}

fn has(v: &[String], s: &str) -> bool {
    v.iter().any(|b| b == s)
}
fn ub(r: &Rep, s: &str) -> bool {
    has(&r.unit_level_blockers, s)
}
fn cb(r: &Rep, s: &str) -> bool {
    has(&r.crate_level_blockers, s)
}
fn read_rep(p: &Path) -> Rep {
    serde_json::from_str(&fs::read_to_string(p).unwrap()).unwrap()
}
fn bad(r: &Rep, rc: i32) {
    assert!(rc != 0 && r.rustc_exit_code != 0 && r.post_write_compiler_error);
    assert_eq!(r.transitive_admitted_loc, 0);
}
fn ok_closed(r: &Rep) {
    assert!(!r.post_write_compiler_error && r.scanned_loc > 0 && !r.functions.is_empty());
    assert_eq!((r.direct_admitted_loc, r.transitive_admitted_loc), (0, 0));
    assert!(r.functions.iter().all(|f| {
        !f.direct_admissible && !f.transitive_admissible && has(&f.direct_blockers, UNIMPL)
    }));
}
fn libcore(rc: &str) -> String {
    let o = Command::new(rc).args(["--print=target-libdir"]).output().unwrap();
    let d = fs::read_dir(String::from_utf8(o.stdout).unwrap().trim()).unwrap();
    let p = d.flatten().map(|e| e.path()).find(|p| {
        p.file_name().is_some_and(|n| {
            n.to_string_lossy().starts_with("libcore-") && n.to_string_lossy().ends_with(".rmeta")
        })
    });
    p.unwrap().display().to_string()
}

#[test]
fn driver_unit_macro_gates_and_post_write_error() {
    let x = Ctx::new("unit");
    let c = x.lib("pub fn add(a: u32, b: u32) -> u32 { a + b }\n", &[]);
    ok_closed(&c);
    assert_eq!(c.schema, SCAN_SCHEMA);
    assert!(c.unit_level_blockers.is_empty() && c.functions[0].direct_blockers == [UNIMPL]);
    let unw = x.lib("pub union U{a:u8,b:u8}pub static S:u32=1;unsafe extern \"C\"{fn ext()->u32;}\npub fn fl(x:f64)->f64{x+1.0}pub unsafe fn op(p:*const u8,u:U)->u32{unsafe{core::arch::asm!(\"\");*p as u32+u.a as u32+S+ext()}}\n", &[]);
    ok_closed(&unw);
    let g = x.lib("pub static S:u32=1;\npub unsafe trait M{}\npub fn f()->u32{line!()+S}", &[]);
    assert!(cb(&g, "item_statics_and_static_mut") && cb(&g, "item_unsafe_trait_or_impl"));
    assert!(ub(&g, AMB) && g.unsafe_trait_or_impl_decls == 1 && g.transitive_admitted_loc == 0);
    let e = x.lib("macro_rules! w{($e:expr)=>{let _x=$e;}}\n#[macro_export] macro_rules! m{()=>{}}\npub fn g(a:u32)->u32{w!(a+1);a}\n", &[]);
    let f = e.functions.iter().find(|f| f.def_path.ends_with("g")).unwrap();
    assert!(cb(&e, AMB) && e.unit_level_blockers.is_empty());
    assert!(f.macro_origin == MacroOrigin::DirectSource && !f.unique_source_lines.is_empty());
    let p = x.lib("macro_rules! pm{($x:expr)=>{$x}}\npub fn g(a:u32)->u32{pm!(a)}", &[]);
    ok_closed(&p);
    assert!(p.crate_level_blockers.is_empty() && p.unit_level_blockers.is_empty());
    let sym = x.lib("pub trait T{unsafe extern \"C\" fn f(&self);}\n#[unsafe(no_mangle)] pub fn nm()->u32{1}\n#[unsafe(export_name=\"e\")] pub fn ex()->u32{2}\n", &[]);
    let ffi = "item_extern_ffi_and_non_rust_abi";
    assert!(cb(&sym, "item_unsafe_trait_or_impl") && cb(&sym, ffi));
    assert!(sym.unsafe_trait_or_impl_decls == 1 && !sym.functions.is_empty());
    assert!(sym.functions.iter().all(|f| has(&f.direct_blockers, ffi)));
    let nbt = x.lib("#![no_builtins]\npub trait T { fn m(&self); }\n", &[]);
    assert!(cb(&nbt, "crate_gate_codegen_attrs"));
    let bin = x.scan("fn main() {}\n", true, &[], &[]).0.unwrap();
    ok_closed(&bin);
    assert!(bin.unit_level_blockers.is_empty());
    let bb = x.scan("fn broken(\n", true, &[], &[]).0.unwrap();
    assert_eq!((&*bin.crate_type, &*bin.edition, &*bb.crate_type), ("bin", "2024", "bin"));
    let nd = "const _: () = assert!(!cfg!(debug_assertions));\npub fn ok() -> u32 { 1 }\n";
    let dbg = &[LIB, "-Cdebug-assertions=yes"];
    assert!(matches!(x.scan(nd, true, dbg, &[]), (Some(_), 0)));
    assert_ne!(x.scan(nd, true, dbg, &[("ANNEAL_CORPUS_SCAN_NO_PINNED_FLAGS", "1")]).1, 0);
    let (resp, rsp_out) = (x.0.join("flags.rsp"), x.0.join("rsp.json"));
    fs::write(&resp, "--cfg=miri=\"1\"\n--extern=x=/no.rlib\n").unwrap();
    fs::write(x.0.join("src/lib.rs"), "pub fn a() -> u32 { 0 }\n").unwrap();
    let ra = format!("@{}", resp.display());
    assert_eq!(x.rustc(DRV, &rsp_out, &[&ra, "src/lib.rs", "--crate-name=sample", LIB]), 0);
    let mf = read_rep(&rsp_out);
    assert!(ub(&mf, "crate_gate_cfg_miri") && ub(&mf, EXT));
    let df = x.lib("pub fn h() -> u32 { 7 }\n", &["--crate-type=dylib"]);
    assert!(df.crate_type == "rlib,dylib" && ub(&df, EXT));
    let st_f = x.lib("#![allow(stable_features)]#![feature(associated_consts)]pub fn f(){}", &[]);
    let un_f = x.lib("#![feature(box_patterns)]\npub fn f() -> u32 { 1 }\n", &[]);
    let fg = "crate_gate_feature_flags";
    ok_closed(&st_f);
    assert!(!ub(&st_f, fg) && ub(&un_f, fg));
    let pw = "fn mf<T>() { const { panic!(\"p\"); } }\npub fn e() { mf::<u8>(); }\n";
    for fl in [&[LIB][..], &[LIB, "-Ztreat-err-as-bug=1"][..]] {
        let (rep, rc) = x.scan(pw, false, fl, &[]);
        bad(&rep.unwrap(), rc);
    }
    let st = x.0.join("stale.json");
    fs::write(x.0.join("src/lib.rs"), "pub fn ok() -> u32 { 1 }\n").unwrap();
    assert_eq!(x.run(&st, true, "src/lib.rs", "sample", &[LIB], &[]), 0);
    ok_closed(&read_rep(&st));
    fs::write(x.0.join("src/lib.rs"), "pub fn broken(\n").unwrap();
    let brc = x.run(&st, true, "src/lib.rs", "sample", &[LIB], &[]);
    bad(&read_rep(&st), brc);
}

#[test]
fn external_crates_and_gate_regressions() {
    let x = Ctx::new("ext");
    let (d_rs, l_rs, m_rs, pm_rs) = ("src/dep.rs", "src/pkg.rs", "src/main.rs", "src/w.rs");
    let w = |f: &str, s: &str| fs::write(x.0.join(f), s).unwrap();
    w(d_rs, "pub fn val() -> u32 { 7 }\n");
    w(l_rs, "#[derive(Clone, Copy)] pub struct S(pub u8);\n#[test] fn t() {}\n");
    w(m_rs, "#[test] fn t() {}\nfn main() {}\n");
    const PM: &str = "extern crate proc_macro;\nuse proc_macro::{Delimiter, Group, Span, TokenStream, TokenTree};\nfn ms(s: &str) -> TokenStream { s.parse::<TokenStream>().unwrap().into_iter().map(|mut t| { t.set_span(Span::mixed_site()); t }).collect() }\n#[proc_macro] pub fn wrap(ts: TokenStream) -> TokenStream { let mut b = ms(\"let _s = 1;\"); b.extend(ts); let mut g = TokenTree::Group(Group::new(Delimiter::Brace, b)); g.set_span(Span::mixed_site()); [ms(\"pub fn m_a() -> u32\"), TokenStream::from(g), ms(\"pub fn m_b() -> u32 { 2 }\")].into_iter().flatten().collect() }\n";
    w(pm_rs, PM);
    let (od, no) = (x.0.to_str().unwrap(), x.0.join("none.json"));
    assert_eq!(x.rustc(&x.1, &no, &[d_rs, "--crate-name=dep", LIB]), 0);
    assert_eq!(x.rustc(&x.1, &no, &[pm_rs, "--crate-name=pm_wrap", "--crate-type=proc-macro"]), 0);
    let wr = x.lib("extern crate pm_wrap;\npm_wrap::wrap!(\n    42\n);\n", &["-L", od]);
    let f_ma = wr.functions.iter().find(|f| f.def_path.ends_with("m_a")).unwrap();
    let ls = &f_ma.unique_source_lines;
    assert!(ls.contains(&("src/lib.rs".into(), 3)) && !ls.iter().any(|l| l.1 == 2));
    let ext = format!("alloc={}", x.0.join("libdep.rlib").display());
    let np = format!("noprelude:core={}", libcore(&x.1));
    assert!(ub(&x.lib("extern crate dep;\npub fn f() -> u32 { dep::val() }\n", &["-L", od]), EXT));
    assert!(ub(&x.lib("pub fn f() -> u32 { 1 }\n", &["--extern", &ext]), EXT));
    assert!(ub(&x.lib("extern crate proc_macro;\npub fn f() -> u32 { 1 }\n", &[]), EXT));
    let np_r =
        x.lib("#![no_std]\npub fn f() -> u32 { 1 }\n", &["-Zunstable-options", "--extern", &np]);
    ok_closed(&np_r);
    assert!(!ub(&np_r, EXT));
    for s in [
        "#[global_allocator] static A: std::alloc::System = std::alloc::System; pub fn ok()->u32{1}",
        "#![feature(alloc_error_handler)]#![no_std]#[alloc_error_handler] fn o(_:core::alloc::Layout)->!{loop{}} pub fn ok()->u32{1}",
    ] {
        let r = x.lib(s, &[]);
        assert!(
            !r.post_write_compiler_error
                && !r.functions[0].transitive_admissible
                && ub(&r, LANG)
                && cb(&r, LANG)
        );
    }
    let drv = x.lib("#[derive(Clone, Copy)] pub struct S(pub u8);\n#[inline(always)] pub fn ok(x: S) -> u8 { x.0 }\n", &[]);
    let ok_f = drv.functions.iter().find(|f| f.def_path == "ok" || f.def_path.ends_with("::ok"));
    assert!(drv.unsafe_trait_or_impl_decls == 0 && drv.crate_level_blockers.is_empty());
    assert_eq!(ok_f.unwrap().direct_blockers, [UNIMPL]);
    let gd = x.0.join("g");
    fs::create_dir_all(&gd).unwrap();
    fs::write(gd.join("g.rs"), "pub fn gen_fn() -> u32 { 42 }\n").unwrap();
    let ev = &[("OUT_DIR", gd.to_str().unwrap())];
    let og = x.scan("include!(concat!(env!(\"OUT_DIR\"),\"/g.rs\"));", true, &[LIB], ev).0.unwrap();
    let eod = x.scan("pub fn ok() -> u32 { 1 }\n", true, &[LIB], &[("OUT_DIR", "")]).0.unwrap();
    assert!(og.out_dir_generated_loc > 0 && eod.scanned_loc > 0 && eod.out_dir_generated_loc == 0);
    let wr_p = x.0.join("wrap.json");
    assert_eq!(x.rustc(DRV, &wr_p, &[&x.1, l_rs, "--crate-name=wrap", LIB]), 0);
    ok_closed(&read_rep(&wr_p));
    let nb = x.lib("#![no_builtins]\npub fn f() -> u32 { 1 }\n", &[]);
    assert!(has(&nb.functions[0].direct_blockers, "crate_gate_codegen_attrs"));
    let ph = "#![no_std]\n#![no_main]\n#[panic_handler]\nfn p(_: &core::panic::PanicInfo) -> ! { loop {} }\npub fn ok() -> u32 { 1 }\n";
    let bph = x.scan(ph, true, &["--crate-type=bin", "-Cpanic=abort"], &[]).0.unwrap();
    let lph = x.lib(ph, &["-Cpanic=abort"]);
    ok_closed(&bph);
    assert!(cb(&bph, LANG) && !ub(&bph, LANG) && ub(&lph, LANG));
    let oj = x.0.join("out_json");
    for (p, fl) in [(l_rs, LIB), (m_rs, "--crate-type=bin"), (l_rs, "--test"), (m_rs, "--test")] {
        assert_eq!(x.run(&oj, true, p, "pkg", &[fl], &[]), 0);
    }
    assert_eq!(fs::read_dir(&oj).unwrap().count(), 4);
    let em: &[&str] = &[LIB, "--emit=metadata"];
    assert_eq!(x.exec(DRV, &no, true, &[&x.1, "--crate-name=sample", "--version"], &[]), 0);
    let bs = &[&x.1, d_rs, "--crate-name=build_script_build", LIB, "--emit=metadata"];
    assert_eq!(x.rustc(DRV, &no, bs), 0);
    let (sk, rc) =
        x.scan("pub fn ok() -> u32 { 1 }\n", true, em, &[("ANNEAL_CORPUS_SCAN_CRATES", "other")]);
    assert!(rc == 0 && sk.is_none() && !no.exists());
}

#[test]
fn ctfe_audit_gates_ambient_location_fn_ptrs_and_static_reads() {
    let x = Ctx::new("ctfe");
    let pos = [
        "const fn f()->u32{core::panic::Location::caller().line()} pub const C:u32=f();",
        "fn h() -> u32 { 1 }\npub const F: fn() -> u32 = h;\n",
        "static S: u8 = 1;\npub const P: *const u8 = &S;\n",
        "pub fn f() -> u32 { const { core::panic::Location::caller().line() } }\n",
        "#[track_caller]\nconst fn f() -> u32 { 1 }\npub const X: u32 = f();\n",
        "pub const N:usize=core::mem::size_of_val(&1u8 as &dyn core::fmt::Debug);",
        "fn h()->u32{1} pub const N:usize={let f:fn()->u32=h;core::mem::size_of_val(&f)};",
        "fn h()->u32{1} struct W<T>(T);impl<T> W<T>{const K:fn()->u32=h;} pub fn g<T>()->usize{core::mem::size_of_val(&W::<T>::K)}",
        "pub trait U:core::fmt::Debug+Unpin{}impl U for u8{}trait W{type P;}impl W for (){type P=&'static dyn U;}trait O{type X;}impl O for (){type X=core::pin::Pin<<() as W>::P>;}pub const M:usize={let p0=core::pin::Pin::new(&1u8);let p:<() as O>::X=p0;core::mem::size_of_val(&p)};",
        "#![feature(coerce_unsized,unsize)] trait H{type P:?Sized;}impl<T:?Sized> H for T{type P=*const T;}struct S<T:?Sized>(u8,u16,<T as H>::P);impl<T:?Sized+core::marker::Unsize<U>,U:?Sized> core::ops::CoerceUnsized<S<U>> for S<T>{}pub const N:usize={let p=S::<u8>(0,0,&1u8) as S<dyn core::fmt::Debug>;core::mem::size_of_val(&p)};",
        "trait F{type T;}impl F for (){type T=fn();}pub const fn k(p:*const ())->*const <() as F>::T{p as _}pub const C:*const <() as F>::T=k(core::ptr::null());",
        "const fn c(p:*const u8)->bool{p.is_null()} pub const B:bool=c(core::ptr::null());",
    ];
    let neg = [
        "pub trait T{const K:u32;} pub const fn u_null(p:*const u8)->bool{p.is_null()}",
        "struct A;impl A{const fn m()->u32{1}}pub const X:u32=A::m();",
        "pub fn g()->impl Copy{if false{let _s:&[_]=&[g()];}0u8}pub const fn r()->impl Copy{0u8}pub const V:()={if false{let _s:&[_]=&[r()];}};",
        "pub const S: usize = core::mem::size_of::<fn()>();",
        "use core::fmt::Debug as D; pub const X: Option<&dyn D> = None;",
        "use core::marker::PhantomData as P; pub const SL: &[P<fn()>] = &[P];",
        "use core::fmt::Debug as D; pub const DL: &[Option<&dyn D>] = &[None];",
        "use core::marker::PhantomData as P; struct M<T>(P<fn()->T>); impl<T> M<T>{const fn new()->Self{M(P)}} pub const C:M<u8>=M::new();",
        "#[track_caller] pub const fn u_tc()->u32{core::panic::Location::caller().line()}",
        "const C:u32={assert!(1+1==2);Some(3u32).unwrap()};const S:usize=match core::str::from_utf8(b\"ab\"){Ok(s)=>s.len(),Err(_)=>panic!()};pub fn ok()->usize{C as usize+S}",
        "trait Tr{type Arr;}const fn sz()->usize{4}impl Tr for (){type Arr=[u8;sz()];}pub const A:usize={if false{let _=core::ptr::null::<()>() as *const <() as Tr>::Arr;}4};",
    ];
    for (exp, list) in [(true, &pos[..]), (false, &neg[..])] {
        for src in list {
            let (rep, rc) = x.scan(src, true, &["--crate-type=lib"], &[]);
            let rep = rep.unwrap();
            assert_eq!((rc, has(&rep.unit_level_blockers, CTFE_B)), (0, exp), "{src}");
            assert!(!exp || rep.transitive_admitted_loc == 0, "{src}");
        }
    }
    let lib = &["--crate-type=lib"];
    let ms = x.scan("fn mf<T>(){const{panic!(\"m\");}} pub fn e(){mf::<u8>();}\n", true, lib, &[]);
    let mr = ms.0.unwrap();
    assert!(ms.1 != 0 && mr.post_write_compiler_error && mr.transitive_admitted_loc == 0);
    assert!(!has(&mr.unit_level_blockers, CTFE_B));
    let late = "fn a(){} trait K{const X:usize=7;} impl<F> K for F{} fn ck<F>(_:F)->usize{<F as K>::X}\npub fn late()->usize{ck(a)}\npub fn p(b:bool){if b{panic!(\"ok\");}}\n";
    let rp = x.scan(late, false, lib, &[]);
    assert!(rp.1 == 0 && !has(&rp.0.unwrap().unit_level_blockers, CTFE_B));

    let inc = "const fn f()->u32{core::panic::Location::caller().line()} pub const C:u32=f();";
    let t_blk = "crate_tainted_errors_and_mir_phase";
    let (fa, fb) = (
        format!("incremental={}", x.0.join("ia").display()),
        format!("-Cincremental={}", x.0.join("ib").display()),
    );
    let npf = &[("ANNEAL_CORPUS_SCAN_NO_PINNED_FLAGS", "1")];
    for fl in [&[lib[0], &fb][..], &[lib[0], "-Zthreads=2"][..]] {
        let r = x.scan(inc, false, fl, npf).0.unwrap();
        assert!(has(&r.unit_level_blockers, t_blk) && r.transitive_admitted_loc == 0);
    }
    for _ in 0..2 {
        let r = x.scan(inc, false, &[lib[0], "-C", &fa], &[]).0.unwrap();
        assert!(has(&r.unit_level_blockers, CTFE_B) && r.transitive_admitted_loc == 0);
    }
}

#[test]
fn ty_classifier_gates_types_generics_promoted_box_and_closures() {
    let src = r#"
use core::cell::Cell;
use core::cmp::Ordering;
use core::fmt::Debug;
use core::mem::MaybeUninit;
use core::ops::{Range, RangeFull, RangeInclusive};

pub struct Node { v: usize, next: Option<Box<Node>> }
#[repr(C, packed)] pub struct Packed(u8, u32);
pub struct WithDrop(u8);
impl Drop for WithDrop { fn drop(&mut self) {} }
pub struct WithCell(Cell<u8>);
pub struct WithRef<'a>(&'a u8);
pub struct MutA(Box<MutB>);
pub struct MutB(Box<MutA>);
#[repr(u8)] #[derive(Copy, Clone)] pub enum Tag { A = 0, B = 1 }
#[repr(u8, align(16))] pub enum Over { A = 0, B = 1 }
pub enum Zero {}

pub fn ok_lt<'a>(x: &'a u8) -> (&'a u8, Option<bool>, Range<usize>, Ordering, Tag) {
    let r = *x; let y = &r; let yy = &y; let _ = **yy;
    (x, Some(true), 0..1, Ordering::Equal, Tag::A)
}
pub fn ok_box_deref(b: Box<u32>) -> u32 { let r = &*b; *r }
pub fn ok_slice_str_len(s: &[u8], t: &str, u: &mut [u32]) -> usize { usize::from(matches!(u, [])) + s.len() + t.len() }
pub fn ok_rec_node(n: Option<Box<Node>>) -> usize {
    if let Some(b) = n { let r = &*b; r.v + usize::from(r.next.is_some()) } else { 0 }
}
pub fn ok_vec_opt_ref(v: Vec<u8>, o: Option<&u8>) -> usize {
    if let Some(r) = o { v.len() + usize::from(*r) } else { v.len() }
}
pub fn bad_vec_ptr(v: Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }
pub struct D14(f64);
macro_rules! nest { ($a:ident, $b:ident) => { pub struct $a($b); }; }
nest!(D13, D14); nest!(D12, D13); nest!(D11, D12); nest!(D10, D11); nest!(D9, D10); nest!(D8, D9);
nest!(D7, D8); nest!(D6, D7); nest!(D5, D6); nest!(D4, D5); nest!(D3, D4); nest!(D2, D3); nest!(D1, D2);
pub fn bad_deep_float(x: &D1) -> &D1 { x }
type B2<T> = Box<Box<T>>; type B4<T> = B2<B2<T>>;
pub fn bad_deep_box_ptr(x: B4<B4<Box<*const u8>>>) -> usize { core::mem::size_of_val(&x) }

pub fn bad_float(x: f64) -> f64 { x }
pub fn bad_union(x: MaybeUninit<u8>) -> MaybeUninit<u8> { x }
pub fn bad_over_enum(e: Over) -> Over { e }
pub fn bad_zero_enum(e: Zero) -> ! { match e {} }
pub fn bad_opt_opt(x: Option<Option<u8>>) -> Option<Option<u8>> { x }
pub fn bad_opt_ref_ref<'a>(x: Option<&'a &'a u8>) -> Option<&'a &'a u8> { x }
pub fn bad_mut_str(s: &mut str) -> usize { s.len() }
pub fn bad_raw_str(p: *const str) -> *const str { p }
pub fn bad_u32_range(r: Range<u32>) -> Range<u32> { r }
pub fn bad_full_range(r: RangeFull) -> RangeFull { r }
pub fn bad_inc_range(r: RangeInclusive<usize>) -> RangeInclusive<usize> { r }
pub fn bad_packed(p: Packed) -> Packed { p } pub fn bad_drop(d: WithDrop) -> WithDrop { d }
pub fn bad_cell(c: WithCell) -> WithCell { c } pub fn bad_ref_field<'a>(r: WithRef<'a>) -> WithRef<'a> { r }
pub fn bad_mut_rec(a: MutA) -> MutA { a } pub fn bad_mixed(r: &u8, p: *const u8) -> (*const u8, u8) { (p, *r) }
pub fn bad_nested_ref<'a>(x: &'a mut &'a u8) -> u8 { **x } pub fn bad_sig_nested_ref<'a>(y: &'a &'a u8) -> u8 { **y }
pub fn bad_ret_nested_ref() -> &'static &'static u8 { const R: &u8 = &1; &R }
pub fn bad_sig_tuple_nested_ref<'a>(t: (u8, &'a &'a u8)) -> u8 { **t.1 }
pub fn bad_arr_ref<'a>(x: [&'a u8; 1]) -> &'a u8 { x[0] } pub fn bad_raw_box(p: *const Box<u8>) -> *const Box<u8> { p }
pub fn bad_box_box_deref(b: Box<Box<u8>>) -> u8 { **b } pub fn bad_box_vec_deref(b: Box<Vec<u8>>) -> usize { b.len() }
pub struct Pair(u8, u8);
pub fn bad_slice_pair_pat(s: &mut [Pair]) -> bool { matches!(s, []) }
pub fn bad_slice_arr_pat(s: &mut [[u8; 4]]) -> bool { matches!(s, []) }
pub fn bad_slice_box_pat(s: &mut [Box<u8>]) -> bool { matches!(s, []) }
pub struct Huge([u8; 1 << 60], [u8; 1 << 60]); pub fn bad_huge_struct(x: &Huge) -> &Huge { x }
pub fn bad_ref_raw_float(x: &*const f64) -> &*const f64 { x }
pub fn bad_ref_raw_dyn(x: &*const dyn Debug) -> &*const dyn Debug { x }
pub fn bad_generic<T>(x: T) -> T { x } pub fn bad_lt_bound<'a: 'b, 'b>(x: &'a u8) -> &'b u8 { x }
pub fn bad_closure(x: u8) -> u8 { let f = |y: u8| y + 1; f(x) }
pub fn bad_dyn(d: &dyn Debug) -> &dyn Debug { d }
pub async fn bad_async() -> u32 { 1 }
#[repr(u8)] pub enum DropEnum { A = 0, B = 1 }
impl Drop for DropEnum { fn drop(&mut self) {} }
pub struct WrapDropEnum(DropEnum);
pub fn bad_drop_enum(e: DropEnum) -> DropEnum { e }
pub fn bad_wrap_drop_enum(w: WrapDropEnum) -> WrapDropEnum { w }
pub fn bad_eq_str(s: &str, t: &str) -> bool { s == t }
pub fn bad_ref_ref_str<'a>(s: &'a &'a str) -> usize { s.len() }
pub fn bad_ref_ref_mut_str<'a>(s: &'a &'a mut str) -> usize { s.len() }
pub fn bad_ref_ref_slice<'a>(s: &'a &'a [u8]) -> usize { s.len() }
pub fn bad_ref_ref_float_slice<'a>(s: &'a &'a [f64]) -> usize { s.len() }
pub fn bad_ref_ref_raw_dyn_slice<'a>(s: &'a &'a [*const dyn Debug]) -> usize { s.len() }
"#;
    let x = Ctx::new("ty");
    let (rep, rc) = x.scan(src, true, &["--crate-type=lib"], &[]);
    assert_eq!(rc, 0);
    let rep = rep.unwrap();
    let blk_of = |name: &str| {
        &rep.functions
            .iter()
            .find(|f| f.def_path == name || f.def_path.ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing fn {name}"))
            .direct_blockers
    };
    for ok in ["ok_lt", "ok_box_deref", "ok_slice_str_len", "ok_rec_node", "ok_vec_opt_ref"] {
        assert_eq!(blk_of(ok), &[UNIMPL.to_string()], "{ok}: {:?}", blk_of(ok));
    }
    for (b, ns) in [
        (
            "ty_floats",
            &["bad_float", "bad_deep_float", "bad_ref_raw_float", "bad_ref_ref_float_slice"][..],
        ),
        ("ty_union", &["bad_union"]),
        (
            "ty_enum_with_payload_or_uninhabited_or_overaligned",
            &[
                "bad_over_enum",
                "bad_zero_enum",
                "bad_opt_opt",
                "bad_drop_enum",
                "bad_wrap_drop_enum",
            ],
        ),
        (
            "ty_mut_str_bare_str_nonusize_range",
            &[
                "bad_mut_str",
                "bad_raw_str",
                "bad_u32_range",
                "bad_full_range",
                "bad_inc_range",
                "bad_ref_ref_mut_str",
            ],
        ),
        (
            "ty_struct_packed_simd_unsafecell_ref_fields_drop",
            &[
                "bad_packed",
                "bad_drop",
                "bad_cell",
                "bad_ref_field",
                "bad_mut_rec",
                "bad_slice_pair_pat",
                "bad_huge_struct",
            ],
        ),
        (
            "ty_nested_refs_ptrs_mixed_body",
            &[
                "bad_vec_ptr",
                "bad_deep_box_ptr",
                "bad_opt_ref_ref",
                "bad_mixed",
                "bad_nested_ref",
                "bad_sig_nested_ref",
                "bad_ret_nested_ref",
                "bad_sig_tuple_nested_ref",
                "bad_arr_ref",
                "bad_raw_box",
                "bad_box_box_deref",
                "bad_box_vec_deref",
                "bad_slice_arr_pat",
                "bad_slice_box_pat",
                "bad_ref_raw_float",
                "bad_ref_raw_dyn",
                "bad_eq_str",
                "bad_ref_ref_str",
                "bad_ref_ref_mut_str",
                "bad_ref_ref_slice",
                "bad_ref_ref_float_slice",
                "bad_ref_ref_raw_dyn_slice",
            ],
        ),
        ("ty_param_const_generic", &["bad_generic", "bad_lt_bound"]),
        ("ty_closure_or_fnptr", &["bad_closure"]),
        ("ty_dyn_trait_object", &["bad_dyn", "bad_ref_raw_dyn", "bad_ref_ref_raw_dyn_slice"]),
        ("trait_objects_and_vtables", &["bad_dyn", "bad_ref_raw_dyn", "bad_ref_ref_raw_dyn_slice"]),
    ] {
        for n in ns {
            assert!(has(blk_of(n), b), "{n} missing {b}: {:?}", blk_of(n));
        }
    }
    for n in [
        "bad_eq_str",
        "bad_ref_ref_str",
        "bad_ref_ref_slice",
        "bad_ref_ref_float_slice",
        "bad_ref_ref_raw_dyn_slice",
    ] {
        assert!(
            !has(blk_of(n), "ty_mut_str_bare_str_nonusize_range"),
            "{n} unexpectedly had B_STR: {:?}",
            blk_of(n)
        );
    }
    let fm = "pub fn f(u: &mut [u32], i: usize, v: Vec<u8>) -> usize { u[i] = 1; v.len() }\n\
              pub fn g(b: Box<u32>, s: &u8) -> u32 { let r = &*b; let _ = *s; *r } pub fn h(b: Box<u32>) { let _ = *b; }\n";
    for fn_r in &x.lib(fm, &[]).functions {
        assert!(!has(&fn_r.direct_blockers, "ty_nested_refs_ptrs_mixed_body"), "{fn_r:?}");
    }
    for (p, b, no) in [
        ("bad_closure::{closure#0}", "ty_closure_or_fnptr", "ty_param_const_generic"),
        ("bad_async::{closure#0}", "std_async_futures_pin_waker", "ty_closure_or_fnptr"),
    ] {
        let f = rep.functions.iter().find(|f| f.def_path.contains(p)).unwrap();
        assert!(
            has(&f.direct_blockers, b)
                && !has(&f.direct_blockers, no)
                && !has(&f.direct_blockers, "ty_param_const_generic")
        );
    }
}
