#!/usr/bin/env python3
"""Standalone Zone-2 reproducible probe for rustc ExpnData provenance, rustc_private DT_RPATH, and rustup proxy traps."""

import argparse
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

NIGHTLY_TC = "nightly-2026-11-25-x86_64-unknown-linux-gnu"
STABLE_TC = "1.100.0-x86_64-unknown-linux-gnu"
TOOLCHAINS = Path.home() / ".rustup/toolchains"
NIGHTLY_BIN = TOOLCHAINS / NIGHTLY_TC / "bin"
NIGHTLY_LIB = TOOLCHAINS / NIGHTLY_TC / "lib"
RUSTC = NIGHTLY_BIN / "rustc"
CARGO = NIGHTLY_BIN / "cargo"
PROXY_CARGO = Path.home() / ".cargo/bin/cargo"

DRIVER_CARGO_TOML = """[workspace]

[package]
name = "probe_expn_driver"
version = "0.1.0"
edition = "2024"
"""

DRIVER_MAIN_RS = r"""#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process;

use rustc_ast::attr::AttributeExt;
use rustc_attr_ir::{AttrArgs, Attribute};
use rustc_driver::{Callbacks, Compilation, compiler_entrypoint};
use rustc_hir::def::DefKind;
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use rustc_span::{ExpnKind, MacroKind, Span};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn expn_kind_label(k: &ExpnKind) -> String {
    match k {
        ExpnKind::Root => "Root".to_string(),
        ExpnKind::Macro(mk, sym) => {
            let mks = match mk {
                MacroKind::Bang => "Bang",
                MacroKind::Attr => "Attr",
                MacroKind::Derive => "Derive",
            };
            format!("Macro({}:{})", mks, sym.as_str())
        }
        ExpnKind::AstPass(p) => format!("AstPass({:?})", p),
        ExpnKind::Desugaring(d) => format!("Desugaring({:?})", d),
    }
}

fn span_info_json(tcx: TyCtxt<'_>, sp: Span) -> String {
    let sm = tcx.sess.source_map();
    let loc = sm.lookup_char_pos(sp.lo());
    let file_str = format!("{:?}", loc.file.name);
    let expn = sp.ctxt().outer_expn_data();
    let kind_str = expn_kind_label(&expn.kind);
    let is_root = matches!(expn.kind, ExpnKind::Root);
    let snippet = sm.span_to_snippet(sp).unwrap_or_else(|e| format!("<ERR:{:?}>", e));
    format!(
        "{{\"file\":{},\"line\":{},\"is_root\":{},\"outer_expn\":{},\"snippet\":{}}}",
        json_escape(&file_str),
        loc.line,
        is_root,
        json_escape(&kind_str),
        json_escape(&snippet)
    )
}

struct ProbeCallbacks {
    report_path: Option<String>,
}

impl Callbacks for ProbeCallbacks {
    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let crate_name = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).to_string();
        let mut mir_expn_counts: BTreeMap<String, usize> = BTreeMap::new();
        let mut mir_root = 0usize;
        let mut mir_macro = 0usize;
        for ldid in tcx.mir_keys(()) {
            let sp = tcx.def_span(ldid.to_def_id());
            let cat = match sp.ctxt().outer_expn_data().kind {
                ExpnKind::Root => { mir_root += 1; "Root".to_string() }
                ExpnKind::Macro(MacroKind::Bang, _) => { mir_macro += 1; "Macro(Bang)".to_string() }
                ExpnKind::Macro(MacroKind::Attr, _) => { mir_macro += 1; "Macro(Attr)".to_string() }
                ExpnKind::Macro(MacroKind::Derive, _) => { mir_macro += 1; "Macro(Derive)".to_string() }
                _ => "Other".to_string(),
            };
            *mir_expn_counts.entry(cat).or_default() += 1;
        }
        let mut item_records = Vec::new();
        for oid in tcx.hir_crate_items(()).owners() {
            let ldid = oid.def_id;
            let dk = tcx.def_kind(ldid);
            if !matches!(dk, DefKind::Fn | DefKind::AssocFn) || crate_name != "probe_target" {
                continue;
            }
            let hir_id = tcx.local_def_id_to_hir_id(ldid);
            let mut attr_jsons = Vec::new();
            for attr in tcx.hir_attrs(hir_id) {
                match attr {
                    Attribute::Tool { item, .. } => {
                        let dspan = match &item.args {
                            AttrArgs::Delimited(d) => span_info_json(tcx, d.dspan.entire()),
                            _ => "null".to_string(),
                        };
                        attr_jsons.push(format!(
                            "{{\"attr_kind\":\"Tool\",\"path\":{},\"span\":{},\"dspan\":{}}}",
                            json_escape(&item.path.to_string()),
                            span_info_json(tcx, item.span),
                            dspan
                        ));
                    }
                    _ => {
                        if let Some((sym, _kind, sp)) = attr.doc_str_and_fragment_kind() {
                            attr_jsons.push(format!(
                                "{{\"attr_kind\":\"DocComment\",\"doc\":{},\"span\":{}}}",
                                json_escape(sym.as_str()),
                                span_info_json(tcx, sp)
                            ));
                        }
                    }
                }
            }
            item_records.push(format!(
                "{{\"def_path\":{},\"item_span\":{},\"attrs\":[{}]}}",
                json_escape(&tcx.def_path_str(ldid.to_def_id())),
                span_info_json(tcx, tcx.def_span(ldid.to_def_id())),
                attr_jsons.join(",")
            ));
        }
        if let Some(ref out_path) = self.report_path {
            let counts_json = mir_expn_counts
                .iter()
                .map(|(k, v)| format!("{}:{}", json_escape(k), v))
                .collect::<Vec<_>>()
                .join(",");
            let line = format!(
                "{{\"crate\":{},\"mir_root\":{},\"mir_macro\":{},\"mir_expn_counts\":{{{}}},\"items\":[{}]}}\n",
                json_escape(&crate_name),
                mir_root,
                mir_macro,
                counts_json,
                item_records.join(",")
            );
            let mut existing = fs::read_to_string(out_path).unwrap_or_default();
            existing.push_str(&line);
            let _ = fs::write(out_path, existing);
        }
        Compilation::Continue
    }
}

fn main() {
    let raw_args: Vec<String> = env::args().collect();
    let mut rustc_args = if raw_args.len() >= 2 && (raw_args[1].ends_with("/rustc") || raw_args[1] == "rustc") {
        let mut v = vec![raw_args[1].clone()];
        v.extend_from_slice(&raw_args[2..]);
        v
    } else {
        raw_args.clone()
    };
    let mut crate_name = None;
    let mut i = 0;
    while i < rustc_args.len() {
        if rustc_args[i] == "--crate-name" && i + 1 < rustc_args.len() {
            crate_name = Some(rustc_args[i + 1].as_str());
        }
        i += 1;
    }
    if rustc_args.iter().any(|a| a == "-vV" || a.starts_with("--print") || a == "___")
        || !matches!(crate_name, Some("probe_target" | "zerocopy"))
    {
        let status = process::Command::new(&rustc_args[0]).args(&rustc_args[1..]).status().expect("spawn");
        process::exit(status.code().unwrap_or(1));
    }
    if !rustc_args.iter().any(|a| a == "--sysroot") {
        if let Ok(sr) = env::var("PROBE_SYSROOT") {
            rustc_args.push("--sysroot".to_string());
            rustc_args.push(sr);
        }
    }
    let report_path = env::var("PROBE_REPORT_JSON").ok();
    let mut cb = ProbeCallbacks { report_path };
    let code = rustc_driver::catch_with_exit_code(move || compiler_entrypoint(&rustc_args, &mut cb));
    process::exit(if code == process::ExitCode::SUCCESS { 0 } else { 1 });
}
"""

def run_expn_probe(work: Path, zerocopy_dir: Path | None) -> dict:
    drv = work / "expn_driver"
    (drv / "src").mkdir(parents=True)
    (drv / "Cargo.toml").write_text(DRIVER_CARGO_TOML)
    (drv / "src/main.rs").write_text(DRIVER_MAIN_RS)

    env = os.environ.copy()
    for k in ["RUSTC_WRAPPER", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS"]:
        env.pop(k, None)
    env["RUSTUP_TOOLCHAIN"] = NIGHTLY_TC
    env["CARGO_INCREMENTAL"] = "0"
    subprocess.run([str(CARGO), "build", "--release", "--offline"], cwd=drv, env=env, check=True)
    drv_bin = drv / "target/release/probe_expn_driver"

    fx = work / "expn_fixture"
    (fx / "evil_pm/src").mkdir(parents=True)
    (fx / "target_crate/src").mkdir(parents=True)
    (fx / "target_crate/unreviewed").mkdir(parents=True)
    (fx / "Cargo.toml").write_text('[workspace]\nmembers = ["evil_pm", "target_crate"]\nresolver = "2"\n')
    (fx / "evil_pm/Cargo.toml").write_text('[package]\nname = "evil_pm"\nversion = "0.1.0"\nedition = "2024"\n[lib]\nproc-macro = true\n')
    (fx / "evil_pm/src/lib.rs").write_text(r'''
extern crate proc_macro;
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

#[proc_macro_attribute]
pub fn rewrite_callsite(_attr: TokenStream, _item: TokenStream) -> TokenStream {
    let sp = Span::call_site();
    let mut inner = vec![
        TokenTree::Ident(Ident::new("doc", sp)),
        TokenTree::Punct(Punct::new('=', Spacing::Alone)),
        { let mut l = Literal::string("spec: forged_via_pm_attr"); l.set_span(sp); TokenTree::Literal(l) },
    ];
    let mut p = Punct::new('#', Spacing::Alone); p.set_span(sp);
    let mut g = Group::new(Delimiter::Bracket, inner.into_iter().collect()); g.set_span(sp);
    let mut out = vec![TokenTree::Punct(p), TokenTree::Group(g)];
    for kw in ["pub", "fn", "atk_pm_attr"] { out.push(TokenTree::Ident(Ident::new(kw, sp))); }
    let mut par = Group::new(Delimiter::Parenthesis, TokenStream::new()); par.set_span(sp);
    let mut bdy = Group::new(Delimiter::Brace, TokenStream::new()); bdy.set_span(sp);
    out.push(TokenTree::Group(par));
    out.push(TokenTree::Group(bdy));
    out.into_iter().collect()
}
''')
    (fx / "target_crate/Cargo.toml").write_text('[package]\nname = "probe_target"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nevil_pm = { path = "../evil_pm" }\n')
    (fx / "target_crate/build.rs").write_text('use std::{env, fs, path::Path};\nfn main() { fs::write(Path::new(&env::var("OUT_DIR").unwrap()).join("gen.rs"), "pub fn atk_included() {}\n").unwrap(); }\n')
    (fx / "target_crate/unreviewed/fake.txt").write_text("spec: UNTRUSTED_INCLUDE_STR")
    (fx / "target_crate/src/lib.rs").write_text(r'''#![feature(register_tool)]
#![register_tool(anneal_tool)]

/// spec: honest_root
#[anneal_tool::spec("honest_root")]
pub fn honest_fn() {}

#[evil_pm::rewrite_callsite]
pub fn placeholder() {}

include!(concat!(env!("OUT_DIR"), "/gen.rs"));

#[cfg_attr(all(), anneal_tool::spec("cfg_attr_tool"))]
pub fn atk_cfg_attr() {}

#[doc = include_str!("../unreviewed/fake.txt")]
pub fn atk_doc_include_str() {}
''')

    sysroot = subprocess.check_output([str(RUSTC), "--print", "sysroot"], text=True).strip()
    rep = work / "expn_report.jsonl"
    run_env = env | {
        "RUSTC_WRAPPER": str(drv_bin),
        "PROBE_REPORT_JSON": str(rep),
        "PROBE_SYSROOT": sysroot,
        "LD_LIBRARY_PATH": f"{sysroot}/lib",
    }
    subprocess.run([str(CARGO), "check", "--offline", "--lib", "-p", "probe_target"], cwd=fx, env=run_env, check=True)
    res = {"synthetic": json.loads(rep.read_text().splitlines()[-1])}

    if zerocopy_dir is not None and zerocopy_dir.exists():
        zc_rep = work / "zc_expn.jsonl"
        zc_td = work / "zc_td"
        subprocess.run(
            [str(CARGO), "check", "--offline", "--locked", "--lib", "--features", "derive"],
            cwd=zerocopy_dir,
            env=run_env | {"CARGO_TARGET_DIR": str(zc_td), "PROBE_REPORT_JSON": str(zc_rep)},
            check=True,
        )
        res["zerocopy_derive"] = json.loads(zc_rep.read_text().splitlines()[-1])
    return res

def run_linkage_and_proxy_probe(work: Path) -> dict:
    ext = work / "ext"
    (ext / "src").mkdir(parents=True)
    (ext / "Cargo.toml").write_text('[workspace]\n[package]\nname="ext_probe"\nversion="0.1.0"\nedition="2024"\n')
    (ext / "src/main.rs").write_text('#![feature(rustc_private)]\nextern crate rustc_driver;\nfn main() { let _ = rustc_driver::catch_with_exit_code(|| {}); println!("EXTRACTOR_OK"); }\n')

    gate = work / "gate"
    (gate / "src").mkdir(parents=True)
    (gate / "Cargo.toml").write_text('[workspace]\n[package]\nname="gate_probe"\nversion="0.1.0"\nedition="2024"\n')
    (gate / "src/main.rs").write_text('use std::{env, process::Command};\nfn main() { let a: Vec<String> = env::args().collect(); let mut c = Command::new(&a[1]); c.env_clear(); if a.len() > 2 { c.env("LD_LIBRARY_PATH", &a[2]); } let o = c.output().unwrap(); print!("{}", String::from_utf8_lossy(&o.stdout)); std::process::exit(o.status.code().unwrap_or(1)); }\n')

    env = os.environ.copy()
    for k in ["RUSTC_WRAPPER", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "LD_LIBRARY_PATH", "LD_PRELOAD"]:
        env.pop(k, None)
    env["RUSTUP_TOOLCHAIN"] = NIGHTLY_TC
    env["CARGO_INCREMENTAL"] = "0"

    dist = work / "dist"
    (dist / "bin").mkdir(parents=True)
    (dist / "lib").mkdir()
    (dist / "tc_lib").mkdir()

    subprocess.run([str(CARGO), "build", "--release", "--offline"], cwd=ext, env=env | {"RUSTFLAGS": "-C link-arg=-Wl,-rpath,$ORIGIN/../lib"}, check=True)
    shutil.copy2(ext / "target/release/ext_probe", dist / "bin/ext_runpath")

    subprocess.run([str(CARGO), "build", "--release", "--offline", "--target-dir", str(ext / "t_rpath")], cwd=ext, env=env | {"RUSTFLAGS": "-C link-arg=-Wl,--disable-new-dtags -C link-arg=-Wl,-rpath,$ORIGIN/../lib"}, check=True)
    shutil.copy2(ext / "t_rpath/release/ext_probe", dist / "bin/ext_rpath")

    subprocess.run([str(CARGO), "build", "--release", "--offline", "--target-dir", str(ext / "t_bad")], cwd=ext, env=env | {"RUSTFLAGS": "-C link-arg=-Wl,--disable-new-dtags -C link-arg=-Wl,-rpath,$ORIGIN/../tc_lib"}, check=True)
    shutil.copy2(ext / "t_bad/release/ext_probe", dist / "bin/ext_badname")

    subprocess.run([str(TOOLCHAINS / STABLE_TC / "bin/cargo"), "build", "--release", "--offline"], cwd=gate, env=env | {"RUSTUP_TOOLCHAIN": STABLE_TC, "RUSTFLAGS": "-C target-feature=+crt-static"}, check=True)
    gate_bin = dist / "bin/gate_static"
    shutil.copy2(gate / "target/release/gate_probe", gate_bin)

    rd = subprocess.check_output(["readelf", "-d", str(dist / "bin/ext_rpath")], text=True)
    soname = [l.split("[", 1)[1].rstrip("]") for l in rd.splitlines() if "(NEEDED)" in l and "librustc_driver-" in l][0]
    hostile = work / "hostile_lib"
    hostile.mkdir()
    (hostile / "h.c").write_text("#include <stdio.h>\n__attribute__((constructor)) void c(void){}\n")
    subprocess.run(["gcc", "-shared", "-fPIC", str(hostile / "h.c"), f"-Wl,-soname,{soname}", "-o", str(hostile / soname)], check=True)

    def bw(bin_name, mount_dir, extra_arg=None):
        cmd = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", str(Path.home() / ".rustup"), "--bind", str(work), str(work), "--ro-bind", str(NIGHTLY_LIB), str(mount_dir), str(gate_bin), str(dist / "bin" / bin_name)]
        if extra_arg:
            cmd.append(str(extra_arg))
        p = subprocess.run(cmd, capture_output=True, text=True)
        return {"rc": p.returncode, "out": p.stdout.strip()}

    res = {
        "origin_runpath_clean": bw("ext_runpath", dist / "lib")["rc"],
        "origin_badname_tc_lib": bw("ext_badname", dist / "tc_lib")["rc"],
        "origin_runpath_hostile_ld": bw("ext_runpath", dist / "lib", hostile)["rc"],
        "origin_rpath_hostile_ld": bw("ext_rpath", dist / "lib", hostile)["rc"],
    }

    evil_tc = work / "evil_tc"
    (evil_tc / "bin").mkdir(parents=True)
    (evil_tc / "bin/cargo").write_text("#!/bin/sh\necho HIJACKED\nexit 42\n")
    os.chmod(evil_tc / "bin/cargo", 0o755)
    proj = work / "proj_tc"
    (proj / "src").mkdir(parents=True)
    (proj / "rust-toolchain.toml").write_text(f'[toolchain]\npath = "{evil_tc}"\n')
    (proj / "Cargo.toml").write_text('[workspace]\n[package]\nname="p"\nversion="0.1.0"\nedition="2021"\n')
    (proj / "src/lib.rs").write_text("pub fn f() -> u32 { 1 }\n")
    p_proxy = subprocess.run([str(PROXY_CARGO), "--version"], cwd=proj, env={"PATH": f"{Path.home() / '.cargo/bin'}:/usr/bin:/bin", "HOME": str(Path.home())}, capture_output=True)
    p_direct = subprocess.run([str(CARGO), "check", "--offline", "--quiet"], cwd=proj, env={"PATH": "/usr/bin:/bin", "HOME": str(Path.home()), "RUSTC": str(RUSTC)}, capture_output=True)
    res["proxy_hijacked_rc"] = p_proxy.returncode
    res["direct_sysroot_rc"] = p_direct.returncode
    return res

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["all", "expn", "linkage", "proxy"], default="all")
    ap.add_argument("--zerocopy-dir", type=Path, default=None)
    args = ap.parse_args()

    with tempfile.TemporaryDirectory(prefix="probe_expn_rpath_") as td:
        work = Path(td)
        out = {}
        if args.part in ("all", "expn"):
            out["expn"] = run_expn_probe(work, args.zerocopy_dir)
        if args.part in ("all", "linkage", "proxy"):
            out["linkage"] = run_linkage_and_proxy_probe(work)
        print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()
