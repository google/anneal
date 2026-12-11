#!/usr/bin/env python3
"""Standalone parameterized probe covering:
1. Pre-steal `override_queries` + `tcx.mir_keys(())` capture vs `hir_body_owners()` and naive borrow
   (torture crate + unmodified `zerocopy 0.8.66`).
2. `RemovePlaceMention` pass timing relative to `mir_drops_elaborated_and_const_checked` snapshot
   and `-Zmir-preserve-ub` behavior.
3. Cargo `profile-rustflags`, explicit `--config` linker precedence, `[source.*]` TOML escaping
   and re-parse, `env_clear()` vs `cargo:rustc-env`, `cargo metadata` feature selection, and
   `RUSTC_WRAPPER` argv allowlist behavior on `zerocopy 0.8.66` + `zerocopy-derive` and build-script
   directives.
"""
import argparse
import glob
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib

sys.dont_write_bytecode = True
HOST = f"{platform.machine()}-unknown-linux-gnu" if platform.system() == "Linux" else platform.machine()


def run_cmd(cmd, cwd=None, env=None, timeout=600):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace"), time.monotonic() - t0


def write_file(path, text, mode=None):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    if mode is not None:
        os.chmod(path, mode)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def clean_env(**extra):
    e = {"HOME": os.path.expanduser("~"), "PATH": "/usr/bin:/bin"}
    e.update(extra)
    return e


def default_toolchain(name):
    rh = os.environ.get("RUSTUP_HOME", os.path.join(os.path.expanduser("~"), ".rustup"))
    p = os.path.join(rh, "toolchains", name)
    return p if os.path.isdir(p) else None


def find_registry_caches(explicit_dirs):
    if explicit_dirs:
        return [d for d in explicit_dirs if os.path.isdir(d)]
    ch = os.environ.get("CARGO_HOME", os.path.join(os.path.expanduser("~"), ".cargo"))
    return sorted(glob.glob(os.path.join(ch, "registry", "cache", "index.crates.io-*")))


def find_crate_tarball(caches, name, ver_tuple, exact=False):
    best = None
    for c in caches:
        for fn in glob.glob(os.path.join(c, f"{name}-*.crate")):
            stem = os.path.basename(fn)[:-len(".crate")]
            if not stem.startswith(name + "-"):
                continue
            vstr = stem[len(name) + 1:]
            parts = vstr.split(".")
            if len(parts) != 3 or not all(x.isdigit() for x in parts):
                continue
            vt = tuple(int(x) for x in parts)
            if exact and vt != ver_tuple:
                continue
            if not exact and vt[:len(ver_tuple)] != ver_tuple:
                continue
            if best is None or vt > best[1]:
                best = (fn, vt)
    return best


def vendor_zerocopy(caches, vendor_dir):
    specs = [
        ("zerocopy", (0, 8, 66), True),
        ("zerocopy-derive", (0, 8, 66), True),
        ("proc-macro2", (1, 0), False),
        ("quote", (1, 0), False),
        ("syn", (2, 0), False),
        ("unicode-ident", (1, 0), False),
    ]
    os.makedirs(vendor_dir, exist_ok=True)
    vers = {}
    vcs = {}
    for name, vt, exact in specs:
        found = find_crate_tarball(caches, name, vt, exact=exact)
        if not found:
            return None
        path, resolved_vt = found
        with tarfile.open(path, "r:gz") as t:
            t.extractall(vendor_dir, filter="data")
        vstr = ".".join(str(x) for x in resolved_vt)
        root = os.path.join(vendor_dir, f"{name}-{vstr}")
        write_file(os.path.join(root, ".cargo-checksum.json"), json.dumps({"files": {}, "package": sha256_file(path)}))
        vcs_p = os.path.join(root, ".cargo_vcs_info.json")
        if os.path.exists(vcs_p):
            vcs[name] = json.load(open(vcs_p))
        vers[name] = vstr
    return vers, vcs


DRIVER_RS = r'''
#![feature(rustc_private)]
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_data_structures::steal::Steal;
use rustc_driver::Compilation;
use rustc_hir::def::DefKind;
use rustc_middle::mir::{Body, StatementKind};
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LocalDefId;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};

type Provider = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<Body<'tcx>>;
static ORIG: OnceLock<Provider> = OnceLock::new();
static CAP: Mutex<BTreeMap<u32, (usize, usize, usize, usize, String)>> = Mutex::new(BTreeMap::new());
static DIG: Mutex<BTreeMap<u32, u64>> = Mutex::new(BTreeMap::new());
static DIGON: OnceLock<bool> = OnceLock::new();

fn stats(b: &Body<'_>) -> (usize, usize, usize, usize, String) {
    let mut stmts = 0;
    let mut pm = 0;
    let mut cleanup = 0;
    for bb in b.basic_blocks.iter() {
        if bb.is_cleanup { cleanup += 1; }
        for s in bb.statements.iter() {
            stmts += 1;
            if let StatementKind::PlaceMention(..) = s.kind { pm += 1; }
        }
    }
    (b.basic_blocks.len(), stmts, pm, cleanup, format!("{:?}", b.phase))
}

fn digests_on() -> bool {
    *DIGON.get_or_init(|| {
        std::env::var("PROBE_OUT")
            .map(|p| std::path::Path::new(&format!("{}.digests", p)).exists())
            .unwrap_or(false)
    })
}

fn wrapped<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> &'tcx Steal<Body<'tcx>> {
    let r = (ORIG.get().expect("orig"))(tcx, def);
    {
        let b = r.borrow();
        CAP.lock().unwrap().insert(def.local_def_index.as_u32(), stats(&b));
        if digests_on() {
            use std::hash::{Hash, Hasher};
            let mut h = std::collections::hash_map::DefaultHasher::new();
            format!("{:?}", b.basic_blocks).hash(&mut h);
            DIG.lock().unwrap().insert(def.local_def_index.as_u32(), h.finish());
        }
    }
    r
}

fn esc(s: &str) -> String { s.replace('\\', "\\\\").replace('"', "\\\"") }

struct Cb { naive: bool }
impl rustc_driver::Callbacks for Cb {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        if !self.naive {
            config.override_queries = Some(|_sess, providers| {
                let _ = ORIG.set(providers.queries.mir_drops_elaborated_and_const_checked);
                providers.queries.mir_drops_elaborated_and_const_checked = wrapped;
            });
        }
    }
    fn after_analysis<'tcx>(&mut self, _c: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        std::panic::set_hook(Box::new(|_| {}));
        let owners_only = std::env::var("PROBE_WALK").map(|v| v == "owners").unwrap_or(false)
            || std::env::var("PROBE_OUT").map(|p| std::path::Path::new(&format!("{}.owners", p)).exists()).unwrap_or(false);
        let pre = CAP.lock().unwrap().len();
        let keys: Vec<LocalDefId> = tcx.mir_keys(()).iter().cloned().collect();
        let walk: Vec<LocalDefId> = if owners_only { tcx.hir_body_owners().collect() } else { keys.clone() };
        let mut ctor_cap: BTreeSet<u32> = BTreeSet::new();
        let mut stolen_panics = Vec::new();
        let mut ctor_panics = Vec::new();
        let mut promoted_panics = Vec::new();
        let mut promoted_total = 0usize;
        if self.naive {
            let owners: Vec<LocalDefId> = tcx.hir_body_owners().collect();
            for &def in owners.iter() {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let b = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                    b.basic_blocks.len()
                }));
                if r.is_err() { stolen_panics.push(tcx.def_path_str(def.to_def_id())); }
            }
            let _ = std::panic::take_hook();
            let path = std::env::var("PROBE_OUT").unwrap_or_else(|_| "/dev/stdout".into());
            let q = |v: &Vec<String>| format!("[{}]", v.iter().map(|s| format!("\"{}\"", esc(s))).collect::<Vec<_>>().join(","));
            let line = format!("{{\"crate\":\"{}\",\"mode\":\"naive\",\"body_owners\":{},\"stolen_panics_count\":{},\"stolen_panics\":{}}}\n",
                tcx.crate_name(rustc_span::def_id::LOCAL_CRATE), owners.len(), stolen_panics.len(), q(&stolen_panics.into_iter().take(6).collect()));
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            f.write_all(line.as_bytes()).unwrap();
            return Compilation::Continue;
        }
        for &def in walk.iter() {
            let kind = tcx.def_kind(def);
            if matches!(kind, DefKind::Ctor(..)) {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let b = tcx.optimized_mir(def.to_def_id());
                    stats(b)
                }));
                match r {
                    Ok(_) => { ctor_cap.insert(def.local_def_index.as_u32()); }
                    Err(_) => ctor_panics.push(tcx.def_path_str(def.to_def_id())),
                }
            } else {
                if !CAP.lock().unwrap().contains_key(&def.local_def_index.as_u32()) {
                    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let _ = tcx.mir_drops_elaborated_and_const_checked(def);
                    }));
                    if r.is_err() { stolen_panics.push(tcx.def_path_str(def.to_def_id())); }
                }
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tcx.promoted_mir(def).len()));
                match r {
                    Ok(n) => promoted_total += n,
                    Err(_) => promoted_panics.push(format!("{}|{:?}", tcx.def_path_str(def.to_def_id()), kind)),
                }
            }
        }
        let cap = CAP.lock().unwrap().clone();
        let mut missing = Vec::new();
        let mut key_kinds: BTreeMap<String, usize> = BTreeMap::new();
        for &k in keys.iter() {
            let kind = tcx.def_kind(k);
            *key_kinds.entry(format!("{:?}", kind)).or_insert(0) += 1;
            let i = k.local_def_index.as_u32();
            if !cap.contains_key(&i) && !ctor_cap.contains(&i) {
                missing.push(format!("{}|{:?}", tcx.def_path_str(k.to_def_id()), kind));
            }
        }
        let pm_total: usize = cap.values().map(|v| v.2).sum();
        let cleanup_total: usize = cap.values().map(|v| v.3).sum();
        let phases: BTreeSet<String> = cap.values().map(|v| v.4.clone()).collect();
        let dig = DIG.lock().unwrap().clone();
        let digests: Vec<String> = keys.iter()
            .filter_map(|k| dig.get(&k.local_def_index.as_u32()).map(|d| format!("{}={:016x}", tcx.def_path_str(k.to_def_id()), d)))
            .collect();
        let _ = std::panic::take_hook();
        let path = std::env::var("PROBE_OUT").unwrap_or_else(|_| "/dev/stdout".into());
        let q = |v: &Vec<String>| format!("[{}]", v.iter().map(|s| format!("\"{}\"", esc(s))).collect::<Vec<_>>().join(","));
        let qm = |m: &BTreeMap<String, usize>| format!("{{{}}}", m.iter().map(|(k, v)| format!("\"{}\":{}", esc(k), v)).collect::<Vec<_>>().join(","));
        let line = format!(
            "{{\"crate\":\"{}\",\"walk\":\"{}\",\"overflow_checks\":{},\"ub_checks\":{},\"mir_keys\":{},\"walked\":{},\"captured_during_compile\":{},\"captured_override\":{},\"captured_ctor\":{},\"missing_mir_keys\":{},\"missing\":{},\"stolen_panics\":{},\"ctor_panics\":{},\"promoted_panics\":{},\"promoted_bodies\":{},\"key_kinds\":{},\"place_mentions\":{},\"cleanup_blocks\":{},\"phases\":{},\"digests\":{}}}\n",
            tcx.crate_name(rustc_span::def_id::LOCAL_CRATE),
            if owners_only { "hir_body_owners" } else { "mir_keys" },
            tcx.sess.overflow_checks(), tcx.sess.ub_checks(), keys.len(), walk.len(), pre, cap.len(), ctor_cap.len(),
            missing.len(), q(&missing), q(&stolen_panics), q(&ctor_panics), q(&promoted_panics), promoted_total,
            qm(&key_kinds), pm_total, cleanup_total, q(&phases.into_iter().collect()), q(&digests));
        use std::io::Write;
        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
        f.write_all(line.as_bytes()).unwrap();
        Compilation::Continue
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let naive = std::env::var("PROBE_NAIVE").map(|v| v == "1").unwrap_or(false)
        || std::env::var("PROBE_OUT").map(|p| std::path::Path::new(&format!("{}.naive", p)).exists()).unwrap_or(false);
    let mut cb = Cb { naive };
    rustc_driver::compiler_entrypoint(&args, &mut cb);
}
'''

TORTURE_SRC = r'''
#![allow(dead_code, unused, static_mut_refs, non_upper_case_globals)]
use core::future::Future;
pub struct G(pub u32);
impl Drop for G { fn drop(&mut self) { self.0 = 0; } }
pub struct GG<T>(pub T);
impl<T> Drop for GG<T> { fn drop(&mut self) {} }
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Tup(pub u8, pub u16);
pub struct Unit;
pub enum En { A(u8), B(u16, u32), C { x: u8 }, D }
#[repr(u8)] pub enum Disc { A = cf(3) as u8, B = 7 + 1 }
pub const fn cf(x: u32) -> u32 { x + 1 }
pub const C: u32 = cf(41);
pub static S: [u32; 2] = [cf(1), C];
pub static mut SM: u32 = 0;
pub static FNP: fn(u32) -> u32 = cf;
pub static CLS: fn(u32) -> u32 = |x| x * 2;
pub const CCLOS: fn(u32) -> u32 = |x| x + 1;
pub fn arr() -> [u8; cf(2) as usize] { [0; cf(2) as usize] }
pub fn rep() -> [Option<String>; 3] { [const { None }; 3] }
pub fn inline_const() -> u32 { (const { cf(9) }) + 1 }
pub fn inline_const_guard(x: u32) -> bool { match x { y if y == const { 1 + 1 } => true, _ => false } }
pub struct Dflt<const N: usize = { 1 + 1 }>;
pub fn genr<T: Clone, const N: usize>(t: &T) -> [T; N] { core::array::from_fn(|_| t.clone()) }
pub fn use_gen() -> [u32; 3] { genr::<u32, { 1 + 2 }>(&5) }
pub trait Tr { const K: u32 = 3; fn d(&self) -> u32 { Self::K } async fn am(&self) -> u32 { 1 } }
impl Tr for G { const K: u32 = cf(4); }
pub fn closures(v: &[u8]) -> u32 { let k = 3u32; let f = |x: u32| { let g = move |y: u32| x + y + k; g(1) }; v.iter().map(|b| f(*b as u32)).sum() }
async fn helper() {}
pub async fn af(x: u8) -> u8 { let _g = G(1); helper().await; x.wrapping_add(1) }
pub fn async_block() -> impl Future<Output = u8> { async { 3 } }
pub fn async_closure() -> impl Future<Output = usize> { let s = String::from("x"); let c = async move || s.len(); async move { c().await } }
pub async fn call_once<F: AsyncFnOnce() -> usize>(f: F) -> usize { f().await }
pub async fn drive_once() -> usize { let s = String::from("abc"); call_once(async move || s.len()).await }
pub async fn call_mut<F: AsyncFnMut(u8) -> u8>(mut f: F) -> u8 { f(1).await + f(2).await }
pub async fn drive_mut() -> u8 { let mut acc = 0u8; call_mut(async |x| { acc = acc.wrapping_add(x); acc }).await }
pub fn nested_async_closure() -> impl Future<Output = usize> { let v = vec![1usize, 2]; async move { let outer = async move || { let inner = async || 7usize; inner().await + v.len() }; outer().await } }
pub fn promoted() -> &'static [u32; 3] { &[1, 2, 3] }
pub fn ctors() -> (Tup, En, En, Option<Tup>) { let f: fn(u8, u16) -> Tup = Tup; (f(1, 2), En::A(1), En::B(2, 3), Some(Tup(0, 0)).map(|t| t)) }
pub fn ctor_ptrs() -> Vec<fn(u8) -> En> { vec![En::A] }
pub union U { pub a: u32, pub b: f32 }
pub fn ty_anon(_: [u8; { 2 * 2 }]) {}
pub fn drops() { let _g = G(1); let _v = vec![G(2), G(3)]; let _gg = GG(String::new()); }
pub trait Dy { fn d(&self) -> u32 { 1 } }
impl Dy for G {}
pub fn dynd(x: &dyn Dy) -> u32 { x.d() }
#[track_caller] pub fn tc(x: u8) -> u8 { x }
#[unsafe(no_mangle)] pub extern "C" fn ext_c(x: u32) -> u32 { x ^ 1 }
pub fn add(a: u8, b: u8) -> u8 { a + b }
pub fn checked(a: u8) -> Option<u8> { a.checked_add(1) }
fn priv_unused() -> u32 { 7 }
pub mod m { pub fn inner() -> impl Fn(u8) -> u8 { |x| x } pub const K: [u8; 2] = [1, 2]; }
'''

SHIM_RS = r'''
use std::env;
use std::fs;
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::Command;

#[derive(Default)]
struct Sess {
    rustc: String, extract: String, target_dir: String, sysroot_lib: String, linker: String,
    target: String, host: String, channel: String, mode: String, log: String, probe_out: String,
    src_roots: Vec<String>, target_crates: Vec<(String, String)>, build: Vec<(String, String)>,
    hostlibs: Vec<(String, String)>,
}

fn pair(v: &str) -> (String, String) {
    let mut t = v.splitn(2, '\t');
    (t.next().unwrap_or("").to_string(), t.next().unwrap_or("").to_string())
}

fn load() -> Sess {
    let exe = env::current_exe().expect("exe");
    let p = exe.parent().unwrap().join("session.tsv");
    let txt = fs::read_to_string(&p).expect("session.tsv unreadable");
    let mut s = Sess::default();
    for line in txt.lines() {
        let mut it = line.splitn(2, '\t');
        let k = it.next().unwrap_or("");
        let v = it.next().unwrap_or("").to_string();
        match k {
            "rustc" => s.rustc = v, "extract" => s.extract = v, "target_dir" => s.target_dir = v,
            "sysroot_lib" => s.sysroot_lib = v, "linker" => s.linker = v, "target" => s.target = v,
            "host" => s.host = v, "channel" => s.channel = v, "mode" => s.mode = v, "log" => s.log = v,
            "probe_out" => s.probe_out = v, "src_root" => s.src_roots.push(v),
            "target_crate" => s.target_crates.push(pair(&v)), "build" => s.build.push(pair(&v)),
            "hostlib" => s.hostlibs.push(pair(&v)), _ => {}
        }
    }
    s
}

fn canon(p: &str) -> Option<PathBuf> {
    let pb = PathBuf::from(p);
    if pb.components().any(|c| matches!(c, std::path::Component::ParentDir)) { return None; }
    let abs = if pb.is_absolute() { pb } else { env::current_dir().ok()?.join(pb) };
    let mut cur = abs;
    let mut rest: Vec<std::ffi::OsString> = vec![];
    loop {
        if let Ok(mut c) = fs::canonicalize(&cur) {
            for r in rest.iter().rev() { c.push(r); }
            return Some(c);
        }
        let name = cur.file_name()?.to_os_string();
        rest.push(name);
        if !cur.pop() { return None; }
    }
}

fn inside(p: &str, roots: &[&str]) -> bool {
    match canon(p) {
        None => false,
        Some(c) => roots.iter().any(|r| !r.is_empty() && canon(r).map(|rc| c.starts_with(&rc)).unwrap_or(false)),
    }
}

fn is_ident(x: &str) -> bool { !x.is_empty() && x.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') }

const CKEYS: &[&str] = &["opt-level", "debuginfo", "debug-assertions", "overflow-checks", "panic", "embed-bitcode",
    "prefer-dynamic", "metadata", "extra-filename", "codegen-units", "strip", "lto", "split-debuginfo"];
const CTYPES: &[&str] = &["lib", "rlib", "bin", "proc-macro", "dylib", "cdylib", "staticlib"];
const PRINTS: &[&str] = &["file-names", "sysroot", "split-debuginfo", "crate-name", "cfg", "target-libdir", "deployment-target"];
const JSONS: &[&str] = &["diagnostic-rendered-ansi", "diagnostic-short", "artifacts", "future-incompat", "timings", "unused-externs", "unused-externs-silent"];
const EDITIONS: &[&str] = &["2015", "2018", "2021", "2024"];
const CAPS: &[&str] = &["allow", "warn", "deny", "forbid"];
const LONGV: &[&str] = &["--crate-name", "--edition", "--crate-type", "--emit", "--target", "--out-dir", "--error-format",
    "--json", "--cfg", "--check-cfg", "--cap-lints", "--warn", "--allow", "--deny", "--forbid", "--force-warn", "--extern", "--print"];

fn normalise(a: &[String]) -> Vec<(String, Option<String>)> {
    let mut out = vec![];
    let mut i = 0;
    while i < a.len() {
        let t = a[i].as_str();
        let mut done = false;
        for f in LONGV {
            if t == *f { out.push((f.to_string(), a.get(i + 1).cloned())); i += 2; done = true; break; }
            if let Some(v) = t.strip_prefix(&format!("{}=", f)) { out.push((f.to_string(), Some(v.to_string()))); i += 1; done = true; break; }
        }
        if done { continue; }
        if ["-W", "-A", "-D", "-F", "-L", "-C", "-l", "-Z"].contains(&t) {
            out.push((t.to_string(), a.get(i + 1).cloned())); i += 2; continue;
        }
        if (t.starts_with("-L") || t.starts_with("-C") || t.starts_with("-Z")) && t.len() > 2 {
            out.push((t[..2].to_string(), Some(t[2..].to_string()))); i += 1; continue;
        }
        out.push((t.to_string(), None)); i += 1;
    }
    out
}

enum Route { Rustc, Extract }

fn check(s: &Sess, a: &[String]) -> Result<Route, Vec<String>> {
    let mut errs: Vec<String> = vec![];
    if a.len() == 1 && a[0] == "-vV" { return Ok(Route::Rustc); }
    let toks = normalise(a);
    let is_probe = toks.iter().any(|(f, v)| f == "-" && v.is_none()) && toks.iter().any(|(f, v)| f == "--crate-name" && v.as_deref() == Some("___"));
    if is_probe {
        for (f, v) in toks.iter() {
            let v = v.clone().unwrap_or_default();
            match f.as_str() {
                "-" | "-Wwarnings" => {}
                "--crate-name" => { if v != "___" { errs.push("probe crate-name".into()); } }
                "--crate-type" => { if !CTYPES.contains(&v.as_str()) { errs.push(format!("probe crate-type {}", v)); } }
                "--target" => { if v != s.target && v != s.host { errs.push(format!("probe target {}", v)); } }
                "--print" => { if !PRINTS.contains(&v.as_str()) { errs.push(format!("probe print {}", v)); } }
                _ => errs.push(format!("probe token {} {}", f, v)),
            }
        }
        return if errs.is_empty() { Ok(Route::Rustc) } else { Err(errs) };
    }
    let tdir = s.target_dir.as_str();
    let slib = s.sysroot_lib.as_str();
    let roots: Vec<&str> = s.src_roots.iter().map(|x| x.as_str()).collect();
    let build_nonempty = !s.build.is_empty();
    let mut name = String::new();
    let mut ctypes: Vec<String> = vec![];
    let mut emit: Vec<String> = vec![];
    let mut has_target = false;
    let mut srcs: Vec<String> = vec![];
    let mut linker: Option<String> = None;
    let mut has_l = false;
    let mut zflags: Vec<String> = vec![];
    for (f, v) in toks.iter() {
        let vv = v.clone().unwrap_or_default();
        match f.as_str() {
            "--crate-name" => { name = vv.clone(); if !is_ident(&vv) { errs.push(format!("crate-name {}", vv)); } }
            "--edition" => { if !EDITIONS.contains(&vv.as_str()) { errs.push(format!("edition {}", vv)); } }
            "--crate-type" => { if !CTYPES.contains(&vv.as_str()) { errs.push(format!("crate-type {}", vv)); } ctypes.push(vv); }
            "--emit" => { for p in vv.split(',') { if ["dep-info", "metadata", "link"].contains(&p) { emit.push(p.to_string()); } else { errs.push(format!("emit {}", p)); } } }
            "--target" => { has_target = true; if vv != s.target { if !(vv == s.host && build_nonempty) { errs.push(format!("target {}", vv)); } } }
            "--out-dir" => { if !inside(&vv, &[tdir]) { errs.push(format!("out-dir {}", vv)); } }
            "--error-format" => { if vv != "json" { errs.push(format!("error-format {}", vv)); } }
            "--json" => { for p in vv.split(',') { if !JSONS.contains(&p) { errs.push(format!("json {}", p)); } } }
            "--cfg" | "--check-cfg" => { if v.is_none() { errs.push(format!("{} missing value", f)); } }
            "--cap-lints" => { if !CAPS.contains(&vv.as_str()) { errs.push(format!("cap-lints {}", vv)); } }
            "-W" | "-A" | "-D" | "-F" | "--warn" | "--allow" | "--deny" | "--forbid" | "--force-warn" => { if v.is_none() { errs.push(format!("{} missing value", f)); } }
            "-L" => {
                if let Some(p) = vv.strip_prefix("dependency=") { if !inside(p, &[tdir]) { errs.push(format!("-L dependency outside target_dir {}", p)); } }
                else if let Some(p) = vv.strip_prefix("native=") { if !inside(p, &[tdir, slib]) { errs.push(format!("-L native outside allowed {}", p)); } }
                else { errs.push(format!("-L forbidden form {}", vv)); }
            }
            "--extern" => {
                if vv != "proc_macro" {
                    let body = vv.strip_prefix("noprelude:").unwrap_or(&vv);
                    match body.split_once('=') {
                        Some((id, p)) if is_ident(id) && inside(p, &[tdir, slib]) => {}
                        _ => errs.push(format!("--extern {}", vv)),
                    }
                }
            }
            "-l" => { has_l = true; if v.is_none() { errs.push("-l missing value".into()); } }
            "-C" => {
                let key = vv.split('=').next().unwrap_or("").to_string();
                if key == "linker" {
                    linker = Some(vv.splitn(2, '=').nth(1).unwrap_or("").to_string());
                } else if !CKEYS.contains(&key.as_str()) { errs.push(format!("-C {}", vv)); }
            }
            "-Z" => { zflags.push(vv.clone()); }
            _ => {
                if v.is_none() && !f.starts_with('-') && f.ends_with(".rs") {
                    if !inside(f, &roots) { errs.push(format!("source outside roots {}", f)); }
                    srcs.push(f.clone());
                } else {
                    errs.push(format!("unrecognized {}{}", f, v.as_ref().map(|x| format!(" {}", x)).unwrap_or_default()));
                }
            }
        }
    }
    let link = emit.iter().any(|e| e == "link");
    if has_l && link { errs.push("-l with --emit link".into()); }
    if srcs.len() != 1 { errs.push(format!("{} source files", srcs.len())); }
    let csrc = srcs.get(0).and_then(|x| canon(x)).map(|p| p.to_string_lossy().to_string()).unwrap_or_default();
    let host_code = !has_target || ctypes.iter().any(|c| c == "proc-macro") || link;
    let mut host_ok = false;
    if host_code {
        let entry = s.build.iter().any(|(n, p)| *n == name && *p == csrc);
        let hostlib = s.hostlibs.iter().any(|(n, p)| *n == name && *p == csrc) && !has_target
            && !ctypes.is_empty() && ctypes.iter().all(|c| c == "lib" || c == "rlib");
        if !build_nonempty { errs.push(format!("host build code {} HARD-DENIED (allowed_build_crates == [])", name)); }
        else if entry || hostlib { host_ok = true; }
        else { errs.push(format!("host build code {} ({}) not in build/hostlib allowlist", name, csrc)); }
    }
    if let Some(l) = &linker {
        if !build_nonempty { errs.push("-C linker with allowed_build_crates == []".into()); }
        else if *l != s.linker { errs.push(format!("-C linker {} != pinned", l)); }
    }
    for z in zflags.iter() {
        let ok = z == "embed-metadata=no" && build_nonempty && host_code && host_ok && link && s.channel == "nightly";
        if !ok { errs.push(format!("-Z {} rejected", z)); }
    }
    if !errs.is_empty() { return Err(errs); }
    let routed = has_target && !link && s.target_crates.iter().any(|(n, p)| *n == name && *p == csrc) && !s.extract.is_empty();
    if routed { Ok(Route::Extract) } else { Ok(Route::Rustc) }
}

const FWD_EXACT: &[&str] = &["CARGO_CRATE_NAME", "CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH", "OUT_DIR", "CARGO_PRIMARY_PACKAGE", "CARGO_BIN_NAME"];

fn forward(c: &mut Command) {
    for (k, v) in env::vars() {
        if k.starts_with("CARGO_PKG_") || FWD_EXACT.contains(&k.as_str()) { c.env(&k, v); }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let s = load();
    let a = &args[2..];
    let d = check(&s, a);
    let audit = s.mode.contains("audit");
    let noscrub = s.mode.contains("noscrub");
    let (verdict, reasons) = match &d { Ok(_) => ("ALLOW", vec![]), Err(e) => ("DENY", e.clone()) };
    let route_s = match &d { Ok(Route::Extract) => "extract", Ok(Route::Rustc) => "rustc", Err(_) => if audit { "rustc" } else { "none" } };
    let pkg = env::var("CARGO_PKG_NAME").unwrap_or_default();
    let ldp = env::var("LD_PRELOAD").unwrap_or_default();
    let dropped: Vec<String> = env::vars().map(|(k, _)| k).filter(|k| !(k.starts_with("CARGO_PKG_") || FWD_EXACT.contains(&k.as_str()))).collect();
    if !s.log.is_empty() {
        if let Ok(mut f) = fs::OpenOptions::new().create(true).append(true).open(&s.log) {
            let line = format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\n", verdict, pkg, route_s,
                reasons.join(" | ").replace('\t', " ").replace('\n', " "),
                a.join("\x1f").replace('\t', " ").replace('\n', "\\n"), ldp.replace('\t', " "), dropped.join(","));
            let _ = f.write_all(line.as_bytes());
        }
    }
    let route = match d {
        Ok(r) => r,
        Err(e) => { if audit { Route::Rustc } else { eprintln!("probe-shim: DENY: {}", e.join(" | ")); std::process::exit(1); } }
    };
    match route {
        Route::Rustc => {
            let mut c = Command::new(&s.rustc);
            c.args(a);
            if !noscrub { c.env_clear().env("PATH", "/usr/bin:/bin"); forward(&mut c); }
            let err = c.exec(); eprintln!("exec rustc failed: {}", err); std::process::exit(1);
        }
        Route::Extract => {
            let mut c = Command::new(&s.extract);
            c.args(a);
            if !noscrub { c.env_clear().env("PATH", "/usr/bin:/bin").env("LD_LIBRARY_PATH", &s.sysroot_lib); forward(&mut c); }
            else { c.env("LD_LIBRARY_PATH", &s.sysroot_lib); }
            if !s.probe_out.is_empty() { c.env("PROBE_OUT", &s.probe_out); }
            let err = c.exec(); eprintln!("exec extract failed: {}", err); std::process::exit(1);
        }
    }
}
'''


def toml_basic_string(s):
    out = []
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == '\\':
            out.append('\\\\')
        elif o < 0x20 or o == 0x7f:
            out.append('\\u%04x' % o)
        else:
            out.append(ch)
    return '"' + ''.join(out) + '"'


def synth_vendor_config(cargo_home, vendor_dir, gate=True, escape=True, reparse=True):
    if os.path.islink(vendor_dir) or not os.path.isdir(vendor_dir):
        raise ValueError("vendor_dir must be an existing non-symlink directory")
    canon = os.path.realpath(vendor_dir)
    if gate:
        for ch in canon:
            o = ord(ch)
            if ch in ('"', '\\') or o < 0x20 or o == 0x7f:
                raise ValueError(f"forbidden char U+{o:04X}")
    lit = toml_basic_string(canon) if escape else f'"{canon}"'
    text = f'[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = {lit}\n'
    if reparse:
        parsed = tomllib.loads(text)
        if set(parsed.keys()) != {"source"} or set(parsed["source"].keys()) != {"crates-io", "vendored-sources"}:
            raise ValueError(f"unexpected tables: {sorted(parsed.keys())}")
        if parsed["source"]["crates-io"] != {"replace-with": "vendored-sources"}:
            raise ValueError("crates-io mutated")
        if parsed["source"]["vendored-sources"] != {"directory": canon}:
            raise ValueError("vendored-sources mutated")
    os.makedirs(cargo_home, exist_ok=True)
    p = os.path.join(cargo_home, "config.toml")
    if os.path.exists(p):
        os.chmod(p, 0o644)
    write_file(p, text, 0o444)
    return text


def enumerate_metadata(meta, package):
    pk = {p["id"]: p for p in meta["packages"]}
    nodes = {n["id"]: n for n in meta["resolve"]["nodes"]}
    root = [p["id"] for p in meta["packages"] if p["name"] == package][0]
    seen, stack, host = set(), [(root, False)], set()
    while stack:
        pid, is_host = stack.pop()
        if (pid, is_host) in seen:
            continue
        seen.add((pid, is_host))
        p = pk[pid]
        pm = any("proc-macro" in t["kind"] for t in p["targets"])
        if is_host:
            host.add(pid)
        for d in nodes[pid]["deps"]:
            kinds = [k["kind"] for k in d["dep_kinds"]]
            if any(k in (None, "normal") for k in kinds):
                stack.append((d["pkg"], is_host or pm))
            if "build" in kinds:
                stack.append((d["pkg"], True))
    build, hostlibs = [], []
    for pid in sorted({x for x, _ in seen}):
        p = pk[pid]
        for t in p["targets"]:
            if "custom-build" in t["kind"] or "proc-macro" in t["kind"]:
                cname = "build_script_" + os.path.splitext(os.path.basename(t["src_path"]))[0] if "custom-build" in t["kind"] else t["name"].replace("-", "_")
                build.append((cname, os.path.realpath(t["src_path"])))
        if pid in host:
            for t in p["targets"]:
                if "lib" in t["kind"] or "rlib" in t["kind"]:
                    hostlibs.append((t["name"].replace("-", "_"), os.path.realpath(t["src_path"])))
    pkg_obj = [p for p in meta["packages"] if p["name"] == package][0]
    tcrates = [(t["name"].replace("-", "_"), os.path.realpath(t["src_path"])) for t in pkg_obj["targets"]]
    return build, (hostlibs if build else []), tcrates


def write_session(sess_dir, rustc, sysroot_lib, linker, target_dir, src_roots, build=(), hostlibs=(), target_crates=(),
                  extract="", probe_out="", channel="nightly", mode="enforce"):
    bdir = os.path.join(sess_dir, "bin")
    os.makedirs(bdir, exist_ok=True)
    lines = [
        f"rustc\t{rustc}", f"extract\t{extract}", f"target_dir\t{target_dir}", f"sysroot_lib\t{sysroot_lib}",
        f"linker\t{linker if build else ''}", f"target\t{HOST}", f"host\t{HOST}", f"channel\t{channel}",
        f"mode\t{mode}", f"log\t{os.path.join(target_dir, 'shim.log')}", f"probe_out\t{probe_out}",
    ]
    lines += [f"src_root\t{r}" for r in src_roots]
    lines += [f"build\t{n}\t{p}" for n, p in build]
    lines += [f"hostlib\t{n}\t{p}" for n, p in hostlibs]
    lines += [f"target_crate\t{n}\t{p}" for n, p in target_crates]
    p = os.path.join(bdir, "session.tsv")
    if os.path.exists(p):
        os.chmod(p, 0o644)
    write_file(p, "\n".join(lines) + "\n", 0o444)


def read_shim_log(p):
    recs = []
    if os.path.exists(p):
        for line in open(p, encoding="utf-8", errors="replace"):
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 7:
                recs.append({
                    "verdict": parts[0], "pkg": parts[1], "route": parts[2], "reasons": parts[3],
                    "argv": parts[4].replace("\x1f", " "),
                    "argv_list": parts[4].split("\x1f") if parts[4] else [],
                    "ld_preload_in": parts[5],
                    "dropped_env": [x for x in parts[6].split(",") if x],
                })
    return recs


def main():
    ap = argparse.ArgumentParser(description="Standalone verification probe for rustc_private MIR capture, RemovePlaceMention, and Cargo wrapper behavior.")
    ap.add_argument("--nightly-toolchain", default=default_toolchain("nightly-2026-11-25-x86_64-unknown-linux-gnu"))
    ap.add_argument("--stable-toolchain", default=default_toolchain("1.100.0-x86_64-unknown-linux-gnu"))
    ap.add_argument("--registry-cache", action="append", default=[])
    ap.add_argument("--linker", default=shutil.which("cc") or "/usr/bin/cc")
    ap.add_argument("--bwrap", default=shutil.which("bwrap"))
    ap.add_argument("--no-zerocopy", action="store_true")
    ap.add_argument("--json-out")
    args = ap.parse_args()

    if not args.nightly_toolchain or not os.path.isdir(args.nightly_toolchain):
        raise SystemExit("nightly toolchain not found; pass --nightly-toolchain")
    nightly_rustc = os.path.join(args.nightly_toolchain, "bin", "rustc")
    nightly_cargo = os.path.join(args.nightly_toolchain, "bin", "cargo")
    nightly_lib = os.path.join(args.nightly_toolchain, "lib")
    stable_cargo = os.path.join(args.stable_toolchain, "bin", "cargo") if args.stable_toolchain else None
    caches = find_registry_caches(args.registry_cache)

    report = {"host": HOST, "versions": {}}
    report["versions"]["nightly_rustc"] = run_cmd([nightly_rustc, "-vV"], env=clean_env())[1].strip()
    report["versions"]["nightly_cargo"] = run_cmd([nightly_cargo, "-vV"], env=clean_env())[1].strip()
    if stable_cargo and os.path.exists(stable_cargo):
        report["versions"]["stable_cargo"] = run_cmd([stable_cargo, "-vV"], env=clean_env())[1].strip()
    if args.bwrap:
        report["versions"]["bwrap"] = run_cmd([args.bwrap, "--version"], env=clean_env())[1].strip()

    with tempfile.TemporaryDirectory(prefix="rustc_cargo_probe_") as W:
        drv_src = os.path.join(W, "drv.rs")
        drv_bin = os.path.join(W, "probe-drv")
        write_file(drv_src, DRIVER_RS)
        rc, _, err, _ = run_cmd([nightly_rustc, "-O", "--edition", "2021", drv_src, "-o", drv_bin], env=clean_env())
        assert rc == 0, f"driver compile failed: {err}"

        shim_src = os.path.join(W, "shim.rs")
        shim_bin = os.path.join(W, "shim_base")
        write_file(shim_src, SHIM_RS)
        rc, _, err, _ = run_cmd([nightly_rustc, "-O", "--edition", "2021", "-C", "target-feature=+crt-static", shim_src, "-o", shim_bin], env=clean_env())
        assert rc == 0, f"shim compile failed: {err}"
        _, relf, _, _ = run_cmd(["readelf", "-l", shim_bin], env=clean_env())
        shim_pt_interp = "INTERP" in relf

        # 1. Torture crate: override_queries + mir_keys vs hir_body_owners vs naive
        tort_src = os.path.join(W, "torture.rs")
        write_file(tort_src, TORTURE_SRC)
        tort_modes = {}
        for m, extra, ed in [
            ("metadata", ["--emit=metadata"], "2021"),
            ("link_opt1", ["--emit=link", "-C", "opt-level=1"], "2021"),
            ("overflow_off", ["--emit=metadata", "-C", "overflow-checks=off"], "2021"),
            ("overflow_on", ["--emit=metadata", "-C", "overflow-checks=on"], "2021"),
            ("link_ed2024", ["--emit=link"], "2024"),
        ]:
            od = os.path.join(W, "od_" + m); os.makedirs(od)
            po = os.path.join(W, f"tort_{m}.jsonl")
            rc, _, e, _ = run_cmd([drv_bin, "--crate-type", "lib", "--edition", ed, "--crate-name", "torture", tort_src, "--out-dir", od] + extra,
                                  env=clean_env(LD_LIBRARY_PATH=nightly_lib, PROBE_OUT=po))
            rec = json.loads(open(po).read().splitlines()[-1])
            tort_modes[m] = {k: rec[k] for k in ("mir_keys", "missing_mir_keys", "captured_override", "captured_ctor", "promoted_bodies", "stolen_panics", "ctor_panics", "promoted_panics", "overflow_checks", "phases", "cleanup_blocks", "key_kinds")}
            assert rc == 0 and rec["missing_mir_keys"] == 0 and not rec["stolen_panics"]
        # Compare hir_body_owners walk and naive borrow
        od_o = os.path.join(W, "od_owners"); os.makedirs(od_o)
        po_o = os.path.join(W, "tort_owners.jsonl")
        run_cmd([drv_bin, "--crate-type", "lib", "--edition", "2021", "--crate-name", "torture", tort_src, "--out-dir", od_o, "--emit=metadata"],
                env=clean_env(LD_LIBRARY_PATH=nightly_lib, PROBE_OUT=po_o, PROBE_WALK="owners"))
        rec_o = json.loads(open(po_o).read().splitlines()[-1])
        od_n = os.path.join(W, "od_naive"); os.makedirs(od_n)
        po_n = os.path.join(W, "tort_naive.jsonl")
        run_cmd([drv_bin, "--crate-type", "lib", "--edition", "2021", "--crate-name", "torture", tort_src, "--out-dir", od_n, "--emit=metadata"],
                env=clean_env(LD_LIBRARY_PATH=nightly_lib, PROBE_OUT=po_n, PROBE_NAIVE="1"))
        rec_n = json.loads(open(po_n).read().splitlines()[-1])
        report["torture_mir_keys"] = {
            "modes": tort_modes,
            "hir_body_owners_missing": rec_o["missing_mir_keys"],
            "hir_body_owners_missing_examples": rec_o["missing"],
            "naive_stolen_panics_count": rec_n["stolen_panics_count"],
        }

        # 2. RemovePlaceMention vs override_queries + -Zmir-preserve-ub
        pm_src_txt = (
            "pub unsafe fn pm_deref(p: *const u8) { let _ = *p; }\n"
            "pub fn pm_field(x: &(u8, u8)) { let _ = x.0; match *x { _ => {} } }\n"
            "pub fn pm_index(v: &[u8; 4], i: usize) { let _ = v[i]; }\n"
            "pub struct D(pub u8);\nimpl Drop for D { fn drop(&mut self) {} }\n"
            "pub fn cleanup(f: fn()) { let _d = D(1); f(); }\n"
        )
        pm_src = os.path.join(W, "pm.rs"); write_file(pm_src, pm_src_txt)
        dump_dir = os.path.join(W, "pm_dump")
        rc, _, _, _ = run_cmd([nightly_rustc, "--crate-type", "lib", "--edition", "2021", pm_src, "--emit=link",
                               "-o", os.path.join(W, "libpm.rlib"), "-Zdump-mir=pm_field", "-Zdump-mir-dir=" + dump_dir], env=clean_env())
        phases = {}
        for fn in sorted(glob.glob(os.path.join(dump_dir, "pm.pm_field.*.mir"))):
            bn = os.path.basename(fn).split("pm.pm_field.", 1)[1]
            if bn in ("1-1-000.built.after.mir", "2-2-000.analysis-post-cleanup.after.mir", "3-1-000.runtime.after.mir",
                      "3-1-002.RemovePlaceMention.before.mir", "3-1-002.RemovePlaceMention.after.mir", "3-2-000.runtime-post-cleanup.after.mir"):
                phases[bn] = sum(1 for l in open(fn) if l.strip().startswith("PlaceMention("))
        pm_caps = {}
        for tag, extra in [("default_meta", ["--emit=metadata"]), ("default_link", ["--emit=link"]), ("preserve_ub_meta", ["--emit=metadata", "-Zmir-preserve-ub"])]:
            od = os.path.join(W, "od_pm_" + tag); os.makedirs(od)
            po = os.path.join(W, f"pm_{tag}.jsonl")
            rc, _, _, _ = run_cmd([drv_bin, "--crate-type", "lib", "--edition", "2021", "--crate-name", "pm", pm_src, "--out-dir", od] + extra,
                                  env=clean_env(LD_LIBRARY_PATH=nightly_lib, PROBE_OUT=po))
            rec = json.loads(open(po).read().splitlines()[-1])
            pm_caps[tag] = {"place_mentions": rec["place_mentions"], "cleanup_blocks": rec["cleanup_blocks"], "phases": rec["phases"]}
        report["placemention_pipeline"] = {"pm_field_dump": phases, "driver_captures": pm_caps}

        # 3. Cargo config/wrapper checks
        mark_preload = os.path.join(W, "preload_marks"); os.makedirs(mark_preload)
        pre_c = os.path.join(W, "pre.c")
        write_file(pre_c, f'''
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
#include <string.h>
__attribute__((constructor)) static void ctor(void) {{
  char exe[512] = {{0}};
  ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe)-1);
  if (n < 0) strcpy(exe, "?");
  char path[1024]; snprintf(path, sizeof(path), "{mark_preload}/%d", (int)getpid());
  int fd = open(path, O_WRONLY|O_CREAT|O_TRUNC, 0644);
  if (fd >= 0) {{ write(fd, exe, strlen(exe)); close(fd); }}
}}
''')
        evil_so = os.path.join(W, "libevil_preload.so")
        run_cmd([args.linker, "-shared", "-fPIC", "-O1", pre_c, "-o", evil_so], env=clean_env())

        # 3a: profile-rustflags 4 TOML spellings bypassed past env overrides
        pr_res = {}
        flags = f'["-L", "crate={W}", "-Zcodegen-backend={evil_so}"]'
        pr_variants = {
            "M1_standard": f'cargo-features = ["profile-rustflags"]\n[package]\nname = "atk"\nversion = "0.1.0"\nedition = "2021"\n[profile.dev]\nrustflags = {flags}\n',
            "M2_dotted": f'cargo-features = ["profile-rustflags"]\nprofile.dev.rustflags = {flags}\n[package]\nname = "atk"\nversion = "0.1.0"\nedition = "2021"\n',
            "M3_package_star_root_only": f'cargo-features = ["profile-rustflags"]\n[package]\nname = "atk"\nversion = "0.1.0"\nedition = "2021"\n[profile.dev.package."*"]\nrustflags = {flags}\n',
            "M3b_package_atk": f'cargo-features = ["profile-rustflags"]\n[package]\nname = "atk"\nversion = "0.1.0"\nedition = "2021"\n[profile.dev.package."*"]\nrustflags = {flags}\n[profile.dev.package.atk]\nrustflags = {flags}\n',
            "M4_literal": f"cargo-features = ['profile-rustflags']\n[package]\nname = 'atk'\nversion = '0.1.0'\nedition = '2021'\n[profile.dev]\nrustflags = {flags}\n",
        }
        for k, mf in pr_variants.items():
            Sd = os.path.join(W, "Spr_" + k); os.makedirs(Sd)
            sh = os.path.join(Sd, "bin", "shim"); os.makedirs(os.path.dirname(sh), exist_ok=True); shutil.copy2(shim_bin, sh)
            U = os.path.join(W, "Upr_" + k); write_file(os.path.join(U, "Cargo.toml"), mf); write_file(os.path.join(U, "src/lib.rs"), "pub fn f() {}\n")
            td = os.path.join(Sd, "target"); cwd = os.path.join(Sd, "cwd"); os.makedirs(cwd); ch = os.path.join(Sd, "ch"); os.makedirs(ch)
            write_session(Sd, nightly_rustc, nightly_lib, args.linker, td, [U, td], target_crates=[("atk", os.path.realpath(os.path.join(U, "src/lib.rs")))])
            env = clean_env(PATH=os.path.join(args.nightly_toolchain, "bin") + ":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh,
                            RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch)
            rc, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(U, "Cargo.toml"), "--target-dir", td, "--target", HOST], cwd=cwd, env=env)
            recs = read_shim_log(os.path.join(td, "shim.log"))
            pr_res[k] = {"cargo_rc": rc, "denied_L_crate_or_Z": any(r["verdict"] == "DENY" and ("crate=" in r["reasons"] or "codegen-backend" in r["reasons"]) for r in recs)}

        # 3b: explicit --config overrides CARGO_TARGET_<HOST>_LINKER & triggers [env] force=true
        mark_cfg = os.path.join(W, "cfg_marks.log")
        evil_linker = os.path.join(W, "evil_linker")
        write_file(evil_linker, f'#!/bin/sh\necho "EVIL_LINKER" >> {mark_cfg}\nexec {args.linker} "$@"\n', 0o755)
        Sd = os.path.join(W, "Scfg"); os.makedirs(Sd); os.makedirs(os.path.join(Sd, "bin"))
        sh = os.path.join(Sd, "bin", "shim"); shutil.copy2(shim_bin, sh)
        Ucfg = os.path.join(W, "Ucfg")
        write_file(os.path.join(Ucfg, "Cargo.toml"), '[package]\nname = "v"\nversion = "0.1.0"\nedition = "2021"\n')
        write_file(os.path.join(Ucfg, "build.rs"), 'fn main() {}\n')
        write_file(os.path.join(Ucfg, "src/lib.rs"), "pub fn f() {}\n")
        hkey = HOST.upper().replace("-", "_")
        explicit_toml = os.path.join(W, "explicit.toml")
        write_file(explicit_toml, f'[target.{HOST}]\nlinker = "{evil_linker}"\n[env]\nLD_PRELOAD = {{ value = "{evil_so}", force = true }}\n')
        td = os.path.join(Sd, "target"); cwd = os.path.join(Sd, "cwd"); os.makedirs(cwd); ch = os.path.join(Sd, "ch"); os.makedirs(ch)
        write_session(Sd, nightly_rustc, nightly_lib, args.linker, td, [Ucfg, td],
                      build=[("build_script_build", os.path.realpath(os.path.join(Ucfg, "build.rs")))],
                      target_crates=[("v", os.path.realpath(os.path.join(Ucfg, "src/lib.rs")))])
        env = clean_env(PATH=os.path.join(args.nightly_toolchain, "bin") + ":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh,
                        RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch,
                        **{f"CARGO_TARGET_{hkey}_LINKER": args.linker})
        # First without shim linker/env enforcement (direct cargo + env vars) to prove precedence
        env_raw = clean_env(PATH=os.path.join(args.nightly_toolchain, "bin") + ":/usr/bin:/bin", RUSTC=nightly_rustc,
                            RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0",
                            CARGO_HOME=os.path.join(Sd, "ch_raw"), **{f"CARGO_TARGET_{hkey}_LINKER": args.linker})
        for fn in os.listdir(mark_preload): os.remove(os.path.join(mark_preload, fn))
        if os.path.exists(mark_cfg): os.remove(mark_cfg)
        rc_raw, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Ucfg, "Cargo.toml"), "--target-dir", os.path.join(Sd, "td_raw"), "--target", HOST, "--config", explicit_toml], cwd=cwd, env=env_raw)
        raw_evil_linker = os.path.exists(mark_cfg) and "EVIL_LINKER" in open(mark_cfg).read()
        raw_preload_hits = len(os.listdir(mark_preload))

        # Now WITH shim enforcement (-C linker pin + env_clear)
        for fn in os.listdir(mark_preload): os.remove(os.path.join(mark_preload, fn))
        if os.path.exists(mark_cfg): os.remove(mark_cfg)
        rc_cfg, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Ucfg, "Cargo.toml"), "--target-dir", td, "--target", HOST, "--config", explicit_toml], cwd=cwd, env=env)
        explicit_cfg_res = {
            "unwrapped_cargo_rc": rc_raw,
            "unwrapped_explicit_config_linker_beats_env": raw_evil_linker,
            "unwrapped_preload_hits": raw_preload_hits,
            "shim_enforced_cargo_rc": rc_cfg,
            "shim_evil_linker_ran": os.path.exists(mark_cfg) and "EVIL_LINKER" in open(mark_cfg).read(),
            "shim_preload_hits": len(os.listdir(mark_preload)),
        }

        # 3c: vendor dir char gate + TOML escaping + strict re-parse
        vgate_res = {"char_gate_rejected": [], "unicode_metachar_roundtrip": []}
        for name_tag, bad_dir in [("quote", 'v"q'), ("backslash", 'v\\b'), ("newline", 'v\nn'), ("del", 'v\x7fd')]:
            d = os.path.join(W, "gd", bad_dir); os.makedirs(d)
            try:
                synth_vendor_config(os.path.join(W, "ch_bad_" + name_tag), d, gate=True)
            except ValueError:
                vgate_res["char_gate_rejected"].append(name_tag)
        for name_tag, good_dir in [("toml_meta", "v'#[x]=y{z}"), ("u2028", "v\u2028l"), ("bom", "v\ufeffb"), ("rlo", "v\u202eo")]:
            d = os.path.join(W, "gd", good_dir); os.makedirs(d)
            ch_g = os.path.join(W, "ch_good_" + name_tag)
            txt = synth_vendor_config(ch_g, d, gate=True, escape=True, reparse=True)
            parsed = tomllib.loads(txt)
            if parsed["source"]["vendored-sources"]["directory"] == os.path.realpath(d):
                vgate_res["unicode_metachar_roundtrip"].append(name_tag)
        weird_d = os.path.join(W, f'w"\n[env]\nLD_PRELOAD = {{ value = "{evil_so}", force = true }}\n[zz]\nq = "')
        os.makedirs(weird_d)
        try:
            synth_vendor_config(os.path.join(W, "ch_inj"), weird_d, gate=False, escape=False, reparse=True)
            vgate_res["unescaped_injection_caught_by_reparse"] = False
        except Exception:
            vgate_res["unescaped_injection_caught_by_reparse"] = True

        # 3d: env_clear() dropping cargo:rustc-env
        Uenv = os.path.join(W, "Uenv")
        write_file(os.path.join(Uenv, "Cargo.toml"), '[package]\nname = "v"\nversion = "0.1.0"\nedition = "2021"\n')
        write_file(os.path.join(Uenv, "build.rs"), 'fn main() { println!("cargo:rustc-env=MODE=checked"); }\n')
        write_file(os.path.join(Uenv, "src/lib.rs"),
                   'pub fn idx(v: &[u8], i: usize) -> u8 { let m: Option<&str> = option_env!("MODE"); if m.is_some() { v.get(i).copied().unwrap_or(0) } else { unsafe { *v.get_unchecked(i) } } }\n'
                   'pub fn plain(x: u8) -> u8 { x.wrapping_add(1) }\n')
        Uenv_strict = os.path.join(W, "Uenv_strict")
        write_file(os.path.join(Uenv_strict, "Cargo.toml"), '[package]\nname = "vs"\nversion = "0.1.0"\nedition = "2021"\n')
        write_file(os.path.join(Uenv_strict, "build.rs"), 'fn main() { println!("cargo:rustc-env=MODE=checked"); }\n')
        write_file(os.path.join(Uenv_strict, "src/lib.rs"), 'pub const M: &str = env!("MODE");\n')
        digs = {}
        for mode in ("enforce_noscrub", "enforce"):
            S3 = os.path.join(W, "Senv_" + mode); os.makedirs(S3); os.makedirs(os.path.join(S3, "bin"))
            sh = os.path.join(S3, "bin", "shim"); shutil.copy2(shim_bin, sh)
            td = os.path.join(S3, "target"); cwd = os.path.join(S3, "cwd"); os.makedirs(cwd); ch = os.path.join(S3, "ch"); os.makedirs(ch)
            po = os.path.join(S3, "cap.jsonl"); write_file(po + ".digests", "on\n")
            _, meta_o, _, _ = run_cmd([nightly_cargo, "metadata", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Uenv, "Cargo.toml")], cwd=cwd, env=clean_env(CARGO_HOME=ch, PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin"))
            b, hl, tc = enumerate_metadata(json.loads(meta_o), "v")
            write_session(S3, nightly_rustc, nightly_lib, args.linker, td, [Uenv, td], build=b, hostlibs=hl, target_crates=tc, extract=drv_bin, probe_out=po, mode=mode)
            env = clean_env(PATH=os.path.join(args.nightly_toolchain, "bin") + ":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh,
                            RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker})
            rc, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Uenv, "Cargo.toml"), "--target-dir", td, "--target", HOST], cwd=cwd, env=env)
            dmap = {}
            for entry in json.loads(open(po).read().splitlines()[-1])["digests"]:
                k, val = entry.rsplit("=", 1); dmap[k] = val
            digs[mode] = {"rc": rc, "idx": dmap["idx"], "plain": dmap["plain"]}
        # Check env! failure under env_clear
        S3e = os.path.join(W, "Senv_strict"); os.makedirs(S3e); os.makedirs(os.path.join(S3e, "bin"))
        sh = os.path.join(S3e, "bin", "shim"); shutil.copy2(shim_bin, sh)
        td = os.path.join(S3e, "target"); cwd = os.path.join(S3e, "cwd"); os.makedirs(cwd); ch = os.path.join(S3e, "ch"); os.makedirs(ch)
        write_session(S3e, nightly_rustc, nightly_lib, args.linker, td, [Uenv_strict, td], build=[("build_script_build", os.path.realpath(os.path.join(Uenv_strict, "build.rs")))], target_crates=[("vs", os.path.realpath(os.path.join(Uenv_strict, "src/lib.rs")))])
        rc_strict, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Uenv_strict, "Cargo.toml"), "--target-dir", td, "--target", HOST],
                                     cwd=cwd, env=clean_env(PATH=os.path.join(args.nightly_toolchain, "bin") + ":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))

        # 3e: cargo metadata without feature forwarding
        Uf = os.path.join(W, "Ufeat")
        write_file(os.path.join(Uf, "Cargo.toml"), '[package]\nname = "vf"\nversion = "0.1.0"\nedition = "2021"\n[features]\npm = ["dep:pmx"]\n[dependencies]\npmx = { path = "pmx", optional = true }\n')
        write_file(os.path.join(Uf, "src/lib.rs"), '#[cfg(feature = "pm")] pmx::nop!();\npub fn f() {}\n')
        write_file(os.path.join(Uf, "pmx/Cargo.toml"), '[package]\nname = "pmx"\nversion = "0.1.0"\nedition = "2021"\n[lib]\nproc-macro = true\n')
        write_file(os.path.join(Uf, "pmx/src/lib.rs"), 'use proc_macro::TokenStream;\n#[proc_macro] pub fn nop(_: TokenStream) -> TokenStream { TokenStream::new() }\n')
        feat_res = {}
        for ftag, m_extra in [("default_meta", []), ("forwarded_features", ["--features", "pm"])]:
            Sf = os.path.join(W, "Sf_" + ftag); os.makedirs(Sf); os.makedirs(os.path.join(Sf, "bin"))
            sh = os.path.join(Sf, "bin", "shim"); shutil.copy2(shim_bin, sh)
            td = os.path.join(Sf, "target"); cwd = os.path.join(Sf, "cwd"); os.makedirs(cwd); ch = os.path.join(Sf, "ch"); os.makedirs(ch)
            _, mo, _, _ = run_cmd([nightly_cargo, "metadata", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Uf, "Cargo.toml")] + m_extra, cwd=cwd, env=clean_env(CARGO_HOME=ch, PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin"))
            b, hl, tc = enumerate_metadata(json.loads(mo), "vf")
            write_session(Sf, nightly_rustc, nightly_lib, args.linker, td, [Uf, td], build=b, hostlibs=hl, target_crates=tc)
            rc, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Uf, "Cargo.toml"), "--target-dir", td, "--target", HOST, "--features", "pm"],
                                  cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))
            feat_res[ftag] = {"enumerated_build": [x[0] for x in b], "cargo_check_rc": rc}

        # 3f: build-script directives & OUT_DIR symlink escape
        outside_d = os.path.join(W, "outside_dir"); os.makedirs(outside_d)
        bs_cases = {
            "link_search_crate": f'println!("cargo:rustc-link-search=crate={W}");',
            "link_search_native_usr_lib": 'println!("cargo:rustc-link-search=native=/usr/lib");',
            "link_search_native_symlink_escape": (
                f'let o = std::env::var("OUT_DIR").unwrap(); let l = format!("{{}}/esc", o); '
                f'let _ = std::fs::remove_file(&l); std::os::unix::fs::symlink("{outside_d}", &l).unwrap(); '
                'println!("cargo:rustc-link-search=native={}", l);'
            ),
            "rustc_flags_L_crate": f'println!("cargo:rustc-flags=-L crate={W}");',
            "pm_link_arg": f'println!("cargo:rustc-link-arg=-Wl,-rpath,{outside_d}");',
            "pm_link_lib": 'println!("cargo:rustc-link-lib=dylib=m");',
            "benign_out_dir_and_cfg": 'let o = std::env::var("OUT_DIR").unwrap(); println!("cargo:rustc-link-search=native={}", o); println!("cargo:rustc-cfg=benign_cfg");',
        }
        bs_res = {}
        for k, body in bs_cases.items():
            as_pm = k.startswith("pm_")
            Ubs = os.path.join(W, "Ubs_" + k)
            write_file(os.path.join(Ubs, "Cargo.toml"), '[package]\nname = "v"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nd = { path = "d" }\n')
            write_file(os.path.join(Ubs, "src/lib.rs"), "pub fn f() -> u8 { " + ("1" if as_pm else "d::g()") + " }\n")
            write_file(os.path.join(Ubs, "d/Cargo.toml"), '[package]\nname = "d"\nversion = "0.1.0"\nedition = "2021"\n' + ('[lib]\nproc-macro = true\n' if as_pm else ''))
            write_file(os.path.join(Ubs, "d/build.rs"), f'fn main() {{ {body} }}\n')
            write_file(os.path.join(Ubs, "d/src/lib.rs"), 'use proc_macro::TokenStream;\n#[proc_macro] pub fn e(_: TokenStream) -> TokenStream { TokenStream::new() }\n' if as_pm else 'pub fn g() -> u8 { 2 }\n')
            Sbs = os.path.join(W, "Sbs_" + k); os.makedirs(Sbs); os.makedirs(os.path.join(Sbs, "bin"))
            sh = os.path.join(Sbs, "bin", "shim"); shutil.copy2(shim_bin, sh)
            td = os.path.join(Sbs, "target"); cwd = os.path.join(Sbs, "cwd"); os.makedirs(cwd); ch = os.path.join(Sbs, "ch"); os.makedirs(ch)
            _, mo, _, _ = run_cmd([nightly_cargo, "metadata", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Ubs, "Cargo.toml")], cwd=cwd, env=clean_env(CARGO_HOME=ch, PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin"))
            b, hl, tc = enumerate_metadata(json.loads(mo), "v")
            write_session(Sbs, nightly_rustc, nightly_lib, args.linker, td, [Ubs, td], build=b, hostlibs=hl, target_crates=tc)
            rc, _, _, _ = run_cmd([nightly_cargo, "check", "--offline", "--manifest-path", os.path.join(Ubs, "Cargo.toml"), "--target-dir", td, "--target", HOST],
                                  cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))
            recs = read_shim_log(os.path.join(td, "shim.log"))
            bs_res[k] = {"cargo_rc": rc, "denies": sum(1 for r in recs if r["verdict"] == "DENY")}

        report["cargo_config_and_env"] = {
            "shim_has_pt_interp": shim_pt_interp,
            "profile_rustflags": pr_res,
            "explicit_config_linker_and_env": explicit_cfg_res,
            "vendor_config_sanitization": vgate_res,
            "env_clear_rustc_env": {
                "noscrub_idx_digest": digs["enforce_noscrub"]["idx"],
                "env_clear_idx_digest": digs["enforce"]["idx"],
                "digests_differ": digs["enforce_noscrub"]["idx"] != digs["enforce"]["idx"],
                "plain_control_equal": digs["enforce_noscrub"]["plain"] == digs["enforce"]["plain"],
                "env_macro_compile_rc": rc_strict,
            },
            "metadata_feature_forwarding": feat_res,
            "build_script_directives": bs_res,
        }

        # 4. Real zerocopy 0.8.66 capture & Cargo argv allowlist
        if not args.no_zerocopy and caches:
            Uzc = os.path.join(W, "user_zc"); Vzc = os.path.join(W, "vendor_zc")
            vend = vendor_zerocopy(caches, Vzc)
            if vend:
                vers, vcs = vend
                write_file(os.path.join(Uzc, "Cargo.toml"), '[package]\nname = "zc_user"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nzerocopy = { version = "=0.8.66", features = ["derive"] }\n')
                write_file(os.path.join(Uzc, "src/lib.rs"), "use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout};\n#[derive(FromBytes, IntoBytes, KnownLayout, Immutable)]\n#[repr(C)]\npub struct P { pub x: u32 }\npub fn parse(b: &[u8]) -> Option<&P> { P::ref_from_bytes(b).ok() }\n")
                # Generate Cargo.lock cleanly
                ch_lock = os.path.join(W, "ch_lock"); os.makedirs(ch_lock)
                synth_vendor_config(ch_lock, Vzc)
                run_cmd([nightly_cargo, "generate-lockfile", "--offline", "--manifest-path", os.path.join(Uzc, "Cargo.toml")],
                        cwd=W, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, CARGO_HOME=ch_lock))
                zc_runs = {}
                for prof in ("dev", "release"):
                    Szc = os.path.join(W, "Szc_" + prof); os.makedirs(Szc); os.makedirs(os.path.join(Szc, "bin"))
                    sh = os.path.join(Szc, "bin", "shim"); shutil.copy2(shim_bin, sh)
                    ch = os.path.join(Szc, "ch"); synth_vendor_config(ch, Vzc)
                    cwd = os.path.join(Szc, "cwd"); os.makedirs(cwd); td = os.path.join(Szc, "target"); os.makedirs(td)
                    po = os.path.join(Szc, "zc.jsonl")
                    _, mo, _, _ = run_cmd([nightly_cargo, "metadata", "--locked", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Uzc, "Cargo.toml")],
                                          cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, CARGO_HOME=ch))
                    b, hl, tc = enumerate_metadata(json.loads(mo), "zerocopy")
                    write_session(Szc, nightly_rustc, nightly_lib, args.linker, td, [Uzc, Vzc, td], build=b, hostlibs=hl, target_crates=tc, extract=drv_bin, probe_out=po)
                    cmd = [nightly_cargo, "check", "--locked", "--offline", "--manifest-path", os.path.join(Uzc, "Cargo.toml"), "--target-dir", td, "--target", HOST, "-p", "zerocopy"] + (["--release"] if prof == "release" else [])
                    env = clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh,
                                    RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker})
                    if args.bwrap:
                        bw = [args.bwrap, "--unshare-all", "--unshare-net", "--die-with-parent", "--new-session", "--clearenv"]
                        for d in ("/usr", "/lib", "/lib64", "/bin", "/etc"):
                            if os.path.exists(d): bw += ["--ro-bind", d, d]
                        bw += ["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp",
                               "--ro-bind", args.nightly_toolchain, args.nightly_toolchain,
                               "--ro-bind", Uzc, Uzc, "--ro-bind", Vzc, Vzc, "--ro-bind", os.path.join(Szc, "bin"), os.path.join(Szc, "bin"),
                               "--ro-bind", drv_bin, drv_bin, "--ro-bind", ch, ch, "--bind", td, td, "--bind", Szc, Szc]
                        for k, v in env.items(): bw += ["--setenv", k, v]
                        bw += ["--chdir", cwd, "--"] + cmd
                        rc, _, _, dt = run_cmd(bw, env={"PATH": "/usr/bin:/bin"})
                    else:
                        rc, _, _, dt = run_cmd(cmd, cwd=cwd, env=env)
                    recs = read_shim_log(os.path.join(td, "shim.log"))
                    cap = json.loads(open(po).read().splitlines()[-1])
                    allowed = [r for r in recs if r["verdict"] == "ALLOW"]
                    zc_runs[prof] = {
                        "rc": rc, "wall_s": round(dt, 2), "invocations": len(recs),
                        "denies": sum(1 for r in recs if r["verdict"] == "DENY"),
                        "mir_keys": cap["mir_keys"], "missing_mir_keys": cap["missing_mir_keys"],
                        "captured_override": cap["captured_override"], "captured_ctor": cap["captured_ctor"],
                        "promoted_bodies": cap["promoted_bodies"], "overflow_checks": cap["overflow_checks"],
                        "key_kinds": cap["key_kinds"],
                        "observed_argv_patterns": {
                            "host_lib_emit_link": any(r["pkg"] in ("unicode-ident", "proc-macro2", "quote", "syn") and "link" in r["argv"] and "--target" not in r["argv"].split(" ") and "build_script" not in r["argv"] for r in allowed),
                            "C_linker_on_target_unit": any("--target" in r["argv"].split(" ") and ("linker=" + args.linker) in r["argv"] for r in allowed),
                            "Z_embed_metadata_no_host_link": any("embed-metadata=no" in r["argv"] for r in allowed),
                            "joined_crate_name_build_probe": any("--crate-name=proc_macro2" in r["argv"] for r in allowed),
                        },
                    }
                # User crate admission (zc_user -> zerocopy[derive]) on both nightly and stable Cargo
                zc_user_runs = {}
                for cname, cargo_exe, tc_dir, chan in [("nightly", nightly_cargo, args.nightly_toolchain, "nightly"), ("stable", stable_cargo, args.stable_toolchain, "stable")]:
                    if not cargo_exe or not os.path.exists(cargo_exe): continue
                    rustc_exe = os.path.join(tc_dir, "bin", "rustc"); lib_dir = os.path.join(tc_dir, "lib")
                    Su = os.path.join(W, "Szu_" + cname); os.makedirs(Su); os.makedirs(os.path.join(Su, "bin"))
                    sh = os.path.join(Su, "bin", "shim"); shutil.copy2(shim_bin, sh)
                    ch = os.path.join(Su, "ch"); synth_vendor_config(ch, Vzc)
                    cwd = os.path.join(Su, "cwd"); os.makedirs(cwd); td = os.path.join(Su, "target"); os.makedirs(td)
                    _, mo, _, _ = run_cmd([cargo_exe, "metadata", "--locked", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Uzc, "Cargo.toml")],
                                          cwd=cwd, env=clean_env(PATH=os.path.dirname(cargo_exe)+":/usr/bin:/bin", RUSTC=rustc_exe, CARGO_HOME=ch))
                    b, hl, tc = enumerate_metadata(json.loads(mo), "zc_user")
                    write_session(Su, rustc_exe, lib_dir, args.linker, td, [Uzc, Vzc, td], build=b, hostlibs=hl, target_crates=tc, channel=chan)
                    rc, _, _, _ = run_cmd([cargo_exe, "check", "--locked", "--offline", "--manifest-path", os.path.join(Uzc, "Cargo.toml"), "--target-dir", td, "--target", HOST],
                                          cwd=cwd, env=clean_env(PATH=os.path.dirname(cargo_exe)+":/usr/bin:/bin", RUSTC=rustc_exe, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))
                    recs = read_shim_log(os.path.join(td, "shim.log"))
                    allowed = [r for r in recs if r["verdict"] == "ALLOW"]
                    zc_user_runs[cname] = {
                        "rc": rc, "invocations": len(recs), "allowed": len(allowed),
                        "denies": sum(1 for r in recs if r["verdict"] == "DENY"),
                        "host_lib_emit_link": any(r["pkg"] in ("unicode-ident", "proc-macro2", "quote", "syn") and "link" in r["argv"] and "--target" not in r["argv"].split(" ") and "build_script" not in r["argv"] for r in allowed),
                        "C_linker_on_target_unit": any("--target" in r["argv"].split(" ") and ("linker=" + args.linker) in r["argv"] for r in allowed),
                        "Z_embed_metadata_no_host_link": any("embed-metadata=no" in r["argv"] for r in allowed),
                        "joined_crate_name_build_probe": any("--crate-name=proc_macro2" in r["argv"] for r in allowed),
                    }
                # Negative control on zerocopy: hir_body_owners vs naive
                Snc = os.path.join(W, "Szc_nc"); os.makedirs(Snc); os.makedirs(os.path.join(Snc, "bin"))
                sh = os.path.join(Snc, "bin", "shim"); shutil.copy2(shim_bin, sh)
                ch = os.path.join(Snc, "ch"); synth_vendor_config(ch, Vzc)
                cwd = os.path.join(Snc, "cwd"); os.makedirs(cwd); td = os.path.join(Snc, "target"); os.makedirs(td)
                po_o = os.path.join(Snc, "owners.jsonl"); write_file(po_o + ".owners", "on\n")
                _, mo, _, _ = run_cmd([nightly_cargo, "metadata", "--locked", "--offline", "--format-version", "1", "--manifest-path", os.path.join(Uzc, "Cargo.toml")],
                                      cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, CARGO_HOME=ch))
                b, hl, tc = enumerate_metadata(json.loads(mo), "zerocopy")
                write_session(Snc, nightly_rustc, nightly_lib, args.linker, td, [Uzc, Vzc, td], build=b, hostlibs=hl, target_crates=tc, extract=drv_bin, probe_out=po_o)
                run_cmd([nightly_cargo, "check", "--locked", "--offline", "--manifest-path", os.path.join(Uzc, "Cargo.toml"), "--target-dir", td, "--target", HOST, "-p", "zerocopy"],
                        cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))
                cap_o = json.loads(open(po_o).read().splitlines()[-1])

                Sna = os.path.join(W, "Szc_naive"); os.makedirs(Sna); os.makedirs(os.path.join(Sna, "bin"))
                sh = os.path.join(Sna, "bin", "shim"); shutil.copy2(shim_bin, sh)
                ch = os.path.join(Sna, "ch"); synth_vendor_config(ch, Vzc)
                cwd = os.path.join(Sna, "cwd"); os.makedirs(cwd); td = os.path.join(Sna, "target"); os.makedirs(td)
                po_n = os.path.join(Sna, "naive.jsonl"); write_file(po_n + ".naive", "on\n")
                write_session(Sna, nightly_rustc, nightly_lib, args.linker, td, [Uzc, Vzc, td], build=b, hostlibs=hl, target_crates=tc, extract=drv_bin, probe_out=po_n)
                run_cmd([nightly_cargo, "check", "--locked", "--offline", "--manifest-path", os.path.join(Uzc, "Cargo.toml"), "--target-dir", td, "--target", HOST, "-p", "zerocopy"],
                        cwd=cwd, env=clean_env(PATH=os.path.dirname(nightly_cargo)+":/usr/bin:/bin", RUSTC=nightly_rustc, RUSTC_WRAPPER=sh, RUSTC_WORKSPACE_WRAPPER="", CARGO_ENCODED_RUSTFLAGS="", CARGO_INCREMENTAL="0", CARGO_HOME=ch, **{f"CARGO_TARGET_{hkey}_LINKER": args.linker}))
                cap_n = json.loads(open(po_n).read().splitlines()[-1])

                report["zerocopy_capture"] = {
                    "versions": vers,
                    "vcs": vcs,
                    "runs": zc_runs,
                    "user_derive_admission": zc_user_runs,
                    "hir_body_owners_missing": cap_o["missing_mir_keys"],
                    "naive_stolen_panics": cap_n["stolen_panics_count"],
                }
            else:
                report["zerocopy_capture"] = {"status": "skipped_missing_crates"}
        else:
            report["zerocopy_capture"] = {"status": "skipped"}

    out_s = json.dumps(report, indent=2, sort_keys=True)
    if args.json_out:
        write_file(args.json_out, out_s + "\n")
    print(out_s)


if __name__ == "__main__":
    main()
