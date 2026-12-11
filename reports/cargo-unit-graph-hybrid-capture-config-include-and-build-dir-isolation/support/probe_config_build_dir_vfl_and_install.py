#!/usr/bin/env python3
"""Reproducible probe for Cargo 1.100.0 vs. 1.102.0-nightly (plus 1.99.0 install comparison):
1. `.cargo/config.toml` `include = [...]` semantics (`../` escape, symlink escape,
   `{ path, optional = true }`, nested includes, cyclic includes, precedence vs local/parent/`--config`).
2. `build.build-dir` (`CARGO_BUILD_BUILD_DIR`) escape past isolated `CARGO_TARGET_DIR`,
   `build/<pkg>/<hash>/run/stdout` & `/out` layout, `cargo::rustc-env=LD_PRELOAD` / `RUSTC_BOOTSTRAP`,
   and safe `cargo::rustc-env` preservation under `env_clear()`.
3. Out-of-`OUT_DIR` file channels (`$OUT_DIR/../x.bin`, `$OUT_DIR/../x.rs`, `#[path = "..."]`),
   `cargo::rustc-link-arg=-Wl,--wrap=...` MIR vs. runtime hijack, and `rustc_private`
   `VerifyingFileLoader` allowlist `{checkout, pinned_sysroot, exact_unit_OUT_DIR}`
   verified on hostile channels and unmodified `google/zerocopy` (`0` false rejections).
4. Vendored `.cargo-checksum.json` unlisted extra `.rs` and auto-discovered `build.rs` execution.
5. `cargo install` config discovery (`--path` vs. CWD vs. registry) and lockfile semantics
   (`1.99.0` vs. `1.100.0` / `1.102.0-nightly`, compatible vs. missing vs. stale `Cargo.lock`).

Usage:
  python3 -B probe_config_build_dir_vfl_and_install.py \
    --nightly-bin /path/to/nightly/bin \
    --stable-bin /path/to/1.100.0/bin \
    [--old-stable-bin /path/to/1.99.0/bin] \
    [--zerocopy-dir /path/to/zerocopy] \
    [--json-out /tmp/p1_config_vfl_install.json]
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True
HOST_TRIPLE = f"{platform.machine()}-unknown-linux-gnu" if platform.system() == "Linux" else platform.machine()


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 240,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def write_text(path: Path, text: str, executable: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    if executable:
        path.chmod(0o755)


def make_clean_env(bin_dir: Path) -> dict[str, str]:
    env: dict[str, str] = {}
    for k in ("HOME", "USER", "PATH", "RUSTUP_HOME", "CARGO_HOME", "TMPDIR", "LANG", "LC_ALL"):
        if k in os.environ:
            env[k] = os.environ[k]
    env["PATH"] = f"{bin_dir}:{env.get('PATH', '/usr/bin:/bin')}"
    return env


def default_toolchain_bin(prefix: str) -> Path | None:
    rh = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup"))
    for cand in sorted((rh / "toolchains").glob(f"{prefix}*-{HOST_TRIPLE}"), reverse=True):
        if (cand / "bin" / "cargo").exists():
            return cand / "bin"
    return None


def probe_config_include(tc_name: str, bin_dir: Path, tmp: Path) -> dict[str, Any]:
    root = tmp / f"cfg_inc_{tc_name}"
    env = make_clean_env(bin_dir)
    cargo = str(bin_dir / "cargo")
    res_map: dict[str, Any] = {}

    wrapper = root / "print_env_wrapper.py"
    write_text(
        wrapper,
        """#!/usr/bin/env python3
import os, sys
if "--crate-name" in sys.argv and "inc_probe" in sys.argv:
    sys.stderr.write(f"PROBE_TEST_K={os.environ.get('TEST_K', 'UNSET')}\\n")
    sys.stderr.write(f"PROBE_ORDER={os.environ.get('ORDER_K', 'UNSET')}\\n")
os.execvp(sys.argv[1], sys.argv[1:])
""",
        executable=True,
    )

    def make_crate(d: Path) -> None:
        write_text(d / "Cargo.toml", '[package]\nname = "inc_probe"\nversion = "0.1.0"\nedition = "2021"\n')
        write_text(d / "src" / "lib.rs", 'pub fn k() -> &\'static str { option_env!("TEST_K").unwrap_or("NONE") }\n')

    def check_crate(d: Path, extra_args: list[str] | None = None) -> dict[str, Any]:
        e = dict(env)
        e["CARGO_TARGET_DIR"] = str(d / "target")
        e["RUSTC_WRAPPER"] = str(wrapper)
        r = run_cmd([cargo, "check", *(extra_args or [])], cwd=d, env=e)
        seen_k = seen_ord = None
        for line in r.stderr.splitlines():
            if line.startswith("PROBE_TEST_K="): seen_k = line.split("=", 1)[1]
            elif line.startswith("PROBE_ORDER="): seen_ord = line.split("=", 1)[1]
        return {"rc": r.returncode, "TEST_K": seen_k, "ORDER_K": seen_ord, "has_cycle_err": "cycle detected" in r.stderr}

    d1 = root / "c_rel" / "sub"; make_crate(d1)
    write_text(root / "c_rel" / "outside.toml", '[env]\nTEST_K = "from_parent_escape"\n')
    write_text(d1 / ".cargo" / "config.toml", 'include = ["../../outside.toml"]\n')
    res_map["relative_parent_escape"] = check_crate(d1)

    d2 = root / "c_sym" / "sub"; make_crate(d2)
    sym_target = root / "c_sym" / "secret_outside.toml"
    write_text(sym_target, '[env]\nTEST_K = "from_symlink_escape"\n')
    (d2 / ".cargo").mkdir(parents=True, exist_ok=True)
    os.symlink(sym_target, d2 / ".cargo" / "link.toml")
    write_text(d2 / ".cargo" / "config.toml", 'include = ["link.toml"]\n')
    res_map["symlink_escape"] = check_crate(d2)

    d3 = root / "c_opt"; make_crate(d3)
    write_text(d3 / ".cargo" / "present.toml", '[env]\nTEST_K = "from_opt_present"\n')
    write_text(d3 / ".cargo" / "config.toml", 'include = [{ path = "missing.toml", optional = true }, { path = "present.toml", optional = true }]\n')
    res_map["optional_missing_and_present"] = check_crate(d3)

    d4 = root / "c_nested"; make_crate(d4)
    write_text(d4 / ".cargo" / "b.toml", '[env]\nTEST_K = "from_nested_b"\n')
    write_text(d4 / ".cargo" / "a.toml", 'include = ["b.toml"]\n')
    write_text(d4 / ".cargo" / "config.toml", 'include = ["a.toml"]\n')
    res_map["nested_include"] = check_crate(d4)

    d5 = root / "c_cyclic"; make_crate(d5)
    write_text(d5 / ".cargo" / "a.toml", 'include = ["b.toml"]\n')
    write_text(d5 / ".cargo" / "b.toml", 'include = ["a.toml"]\n')
    write_text(d5 / ".cargo" / "config.toml", 'include = ["a.toml"]\n')
    res_map["cyclic_include"] = check_crate(d5)

    d6p = root / "c_prec"; d6 = d6p / "child"; make_crate(d6)
    write_text(d6p / ".cargo" / "config.toml", '[env]\nTEST_K = "from_parent_dir"\nORDER_K = "parent"\n')
    write_text(d6 / ".cargo" / "first.toml", '[env]\nORDER_K = "first_inc"\n')
    write_text(d6 / ".cargo" / "second.toml", '[env]\nORDER_K = "second_inc"\nTEST_K = "from_second_inc"\n')
    write_text(d6 / ".cargo" / "config.toml", 'include = ["first.toml", "second.toml"]\n[env]\nTEST_K = "from_local_file"\n')
    res_map["precedence_local_vs_inc_vs_parent"] = check_crate(d6)
    res_map["precedence_cli_config_beats_all"] = check_crate(d6, ["--config", 'env.TEST_K="from_cli_config"'])

    d7p = root / "c_prec2"; d7 = d7p / "child"; make_crate(d7)
    write_text(d7p / ".cargo" / "config.toml", '[env]\nTEST_K = "from_parent_dir"\n')
    write_text(d7 / ".cargo" / "inc.toml", '[env]\nTEST_K = "from_child_include"\n')
    write_text(d7 / ".cargo" / "config.toml", 'include = ["inc.toml"]\n')
    res_map["precedence_child_include_vs_parent_dir"] = check_crate(d7)

    return res_map


def probe_build_dir_and_rustc_env(tc_name: str, bin_dir: Path, tmp: Path) -> dict[str, Any]:
    root = tmp / f"bdir_{tc_name}"
    env = make_clean_env(bin_dir)
    cargo = str(bin_dir / "cargo")
    ws = root / "ws"
    escaped_bdir = root / "escaped_build_dir"
    iso_tdir = root / "isolated_target_dir"
    iso_bdir = root / "isolated_build_dir"

    write_text(ws / "Cargo.toml", '[package]\nname = "bdir_crate"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(ws / ".cargo" / "config.toml", f'[build]\nbuild-dir = "{escaped_bdir}"\n')
    write_text(
        ws / "build.rs",
        """fn main() {
    println!("cargo::rustc-env=SAFE_BUILD_KEY=hello_from_brs");
    if std::env::var("EMIT_BOOTSTRAP").ok().as_deref() == Some("1") {
        println!("cargo::rustc-env=RUSTC_BOOTSTRAP=1");
    }
    println!("cargo::rustc-env=LD_PRELOAD=/nonexistent/evil.so");
    let out = std::env::var("OUT_DIR").unwrap();
    std::fs::write(format!("{out}/marker.txt"), "ok").unwrap();
}
""",
    )
    write_text(ws / "src" / "lib.rs", 'pub fn safe_val() -> &\'static str { env!("SAFE_BUILD_KEY") }\n')

    env_seen_log = root / "rustc_env_seen.jsonl"
    wrapper = root / "inspect_env_wrapper.py"
    write_text(
        wrapper,
        f"""#!/usr/bin/env python3
import json, os, sys
if "--crate-name" in sys.argv and "bdir_crate" in sys.argv:
    with open({str(env_seen_log)!r}, "a", encoding="utf-8") as f:
        f.write(json.dumps({{
            "SAFE_BUILD_KEY": os.environ.get("SAFE_BUILD_KEY"),
            "RUSTC_BOOTSTRAP": os.environ.get("RUSTC_BOOTSTRAP"),
            "LD_PRELOAD": os.environ.get("LD_PRELOAD"),
            "OUT_DIR_in_escaped": {str(escaped_bdir)!r} in os.environ.get("OUT_DIR", ""),
        }}) + "\\n")
os.execvp(sys.argv[1], sys.argv[1:])
""",
        executable=True,
    )
    e1 = dict(env)
    e1["CARGO_TARGET_DIR"] = str(iso_tdir)
    e1["RUSTC_WRAPPER"] = str(wrapper)
    r1 = run_cmd([cargo, "check"], cwd=ws, env=e1)

    def list_rel(p: Path) -> list[str]:
        if not p.exists(): return []
        return sorted(str(Path(r, fn).relative_to(p)) for r, _, fs in os.walk(p) for fn in fs)

    esc_files = list_rel(escaped_bdir)
    iso_files = list_rel(iso_tdir)
    layout = [f for f in esc_files if "build/bdir_crate/" in f and any(f.endswith(s) for s in ("/run/stdout", "/run/root-output", "/out/marker.txt"))]

    e1b = dict(env)
    e1b["CARGO_TARGET_DIR"] = str(root / "iso_tdir_boot")
    e1b["CARGO_BUILD_BUILD_DIR"] = str(root / "iso_bdir_boot")
    e1b["EMIT_BOOTSTRAP"] = "1"
    r1b = run_cmd([cargo, "check"], cwd=ws, env=e1b)

    escaped_bdir2 = root / "escaped_build_dir2"
    write_text(ws / ".cargo" / "config.toml", f'[build]\nbuild-dir = "{escaped_bdir2}"\n')
    e2 = dict(env)
    e2["CARGO_TARGET_DIR"] = str(root / "iso_tdir2")
    e2["CARGO_BUILD_BUILD_DIR"] = str(iso_bdir)
    r2 = run_cmd([cargo, "check"], cwd=ws, env=e2)

    scrub_log = root / "scrub_log.jsonl"
    scrub_wrapper = root / "scrub_wrapper.py"
    write_text(
        scrub_wrapper,
        f"""#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
SAFE_CARGO_ALLOW = {{
    "CARGO_PKG_NAME", "CARGO_PKG_VERSION", "CARGO_PKG_VERSION_MAJOR", "CARGO_PKG_VERSION_MINOR",
    "CARGO_PKG_VERSION_PATCH", "CARGO_PKG_VERSION_PRE", "CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH",
    "CARGO_CRATE_NAME", "CARGO_PRIMARY_PACKAGE", "CARGO_BIN_NAME", "CARGO_TARGET_TMPDIR", "OUT_DIR",
}}
argv = sys.argv[1:]
brs_keys = set()
od = os.environ.get("OUT_DIR")
if od:
    p = Path(od)
    for cand in (p.parent / "output", p.parent / "run" / "stdout", p.parent / "stdout"):
        if cand.is_file():
            for line in cand.read_text(encoding="utf-8", errors="replace").splitlines():
                for pfx in ("cargo::rustc-env=", "cargo:rustc-env="):
                    if line.startswith(pfx):
                        brs_keys.add(line[len(pfx):].split("=", 1)[0])
new_env = {{"PATH": {str(bin_dir)!r} + ":/usr/bin:/bin"}}
for k in SAFE_CARGO_ALLOW:
    if k in os.environ:
        new_env[k] = os.environ[k]
forwarded, rejected = [], []
for k in sorted(brs_keys):
    if k == "PATH" or k.startswith(("LD_", "DYLD_", "RUSTC", "CARGO")):
        rejected.append(k)
    elif k in os.environ:
        new_env[k] = os.environ[k]
        forwarded.append(k)
if "--crate-name" in argv and "bdir_crate" in argv:
    with open({str(scrub_log)!r}, "a", encoding="utf-8") as f:
        f.write(json.dumps({{"discovered": sorted(brs_keys), "forwarded": forwarded, "rejected": rejected}}) + "\\n")
os.execvpe(argv[0], argv, new_env)
""",
        executable=True,
    )
    e3 = dict(env)
    e3["CARGO_TARGET_DIR"] = str(root / "iso_tdir3")
    e3["CARGO_BUILD_BUILD_DIR"] = str(root / "iso_bdir3")
    e3["RUSTC_WRAPPER"] = str(scrub_wrapper)
    r3 = run_cmd([cargo, "check"], cwd=ws, env=e3)

    return {
        "escape_check_rc": r1.returncode,
        "escaped_build_dir_created": escaped_bdir.exists(),
        "escaped_build_dir_file_count": len(esc_files),
        "iso_target_dir_file_count": len(iso_files),
        "build_script_layout": layout,
        "rustc_env_seen": [json.loads(l) for l in env_seen_log.read_text().splitlines() if l.strip()] if env_seen_log.exists() else [],
        "rustc_env_bootstrap_rc": r1b.returncode,
        "neutralized_by_CARGO_BUILD_BUILD_DIR_rc": r2.returncode,
        "escaped_build_dir2_created": escaped_bdir2.exists(),
        "iso_bdir_created": iso_bdir.exists(),
        "safe_rustc_env_scrub_rc": r3.returncode,
        "safe_rustc_env_scrub_log": [json.loads(l) for l in scrub_log.read_text().splitlines() if l.strip()] if scrub_log.exists() else [],
    }


def probe_vfl_and_wrap_hijack(nightly_bin: Path, zerocopy_dir: Path | None, tmp: Path) -> dict[str, Any]:
    root = tmp / "vfl_probe"
    root.mkdir(parents=True, exist_ok=True)
    env = make_clean_env(nightly_bin)
    rustc = str(nightly_bin / "rustc")
    cargo = str(nightly_bin / "cargo")
    sysroot = run_cmd([rustc, "--print", "sysroot"]).stdout.strip()
    sysroot_lib = str(Path(sysroot) / "lib")

    driver_rs = root / "vfl_driver.rs"
    driver_bin = root / "vfl_driver"
    write_text(
        driver_rs,
        r"""#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use std::{env, fs, io, path::{Path, PathBuf}, sync::{Arc, Mutex}};
use rustc_driver::Compilation;
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;
use rustc_span::source_map::{FileLoader, RealFileLoader};

struct VerifyingFileLoader {
    inner: RealFileLoader,
    allowed_roots: Vec<PathBuf>,
}

impl VerifyingFileLoader {
    fn log_op(kind: &str, ok: bool, detail: &str) {
        if let Ok(lp) = env::var("VFL_LOG_PATH") {
            let _ = fs::OpenOptions::new().create(true).append(true).open(lp)
                .and_then(|mut f| std::io::Write::write_all(&mut f, format!("{kind}\t{ok}\t{detail}\n").as_bytes()));
        }
    }
    fn check_existing(&self, path: &Path, kind: &str) -> io::Result<()> {
        let canon = fs::canonicalize(path)?;
        let ok = self.allowed_roots.iter().any(|r| canon.starts_with(r));
        Self::log_op(kind, ok, &canon.display().to_string());
        if ok {
            Ok(())
        } else {
            Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                format!("VerifyingFileLoader blocked {kind}: {}", canon.display()),
            ))
        }
    }
}

impl FileLoader for VerifyingFileLoader {
    fn file_exists(&self, path: &Path) -> bool {
        if !self.inner.file_exists(path) {
            return false;
        }
        self.check_existing(path, "file_exists").is_ok()
    }
    fn read_file(&self, path: &Path) -> io::Result<String> {
        self.check_existing(path, "read_file")?;
        self.inner.read_file(path)
    }
    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        self.check_existing(path, "read_binary_file")?;
        self.inner.read_binary_file(path)
    }
    fn current_directory(&self) -> io::Result<PathBuf> {
        self.inner.current_directory()
    }
}

struct VflCb {
    allowed_roots: Vec<PathBuf>,
    dump_mir_fn: Option<String>,
    mir_out: Arc<Mutex<Vec<String>>>,
}

impl rustc_driver::Callbacks for VflCb {
    fn config(&mut self, config: &mut interface::Config) {
        config.file_loader = Some(Box::new(VerifyingFileLoader {
            inner: RealFileLoader,
            allowed_roots: self.allowed_roots.clone(),
        }));
    }
    fn after_analysis<'tcx>(&mut self, _c: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if let Some(target_fn) = &self.dump_mir_fn {
            for def in tcx.mir_keys(()) {
                let name = tcx.def_path_str(def.to_def_id());
                if name.ends_with(target_fn) {
                    let body = tcx.optimized_mir(def.to_def_id());
                    self.mir_out.lock().unwrap().push(format!("FN={name}::{:?}", body.basic_blocks));
                }
            }
        }
        Compilation::Continue
    }
}

fn main() {
    let raw: Vec<String> = env::args().collect();
    let is_probe = raw.iter().skip(2).any(|a| a == "-vV" || a == "--version" || a.starts_with("--print"));
    let mut cn = String::new();
    let mut is_pm = false;
    let mut i = 2;
    while i < raw.len() {
        if raw[i] == "--crate-name" && i + 1 < raw.len() { cn = raw[i + 1].clone(); i += 2; continue; }
        if let Some(v) = raw[i].strip_prefix("--crate-name=") { cn = v.into(); }
        if raw[i] == "--crate-type" && i + 1 < raw.len() && raw[i + 1] == "proc-macro" { is_pm = true; i += 2; continue; }
        if raw[i] == "--crate-type=proc-macro" { is_pm = true; }
        i += 1;
    }
    let is_primary = env::var("CARGO_PRIMARY_PACKAGE").ok().as_deref() == Some("1");
    if is_probe || !is_primary || cn == "build_script_build" || is_pm {
        let st = std::process::Command::new(&raw[1]).args(&raw[2..]).status().unwrap();
        std::process::exit(st.code().unwrap_or(1));
    }
    let mut allowed = Vec::new();
    if let Ok(roots) = env::var("VFL_ALLOWED_ROOTS") {
        for r in roots.split(':').filter(|s| !s.is_empty()) {
            if let Ok(c) = fs::canonicalize(r) { allowed.push(c); }
        }
    }
    if let Ok(od) = env::var("OUT_DIR") {
        if let Ok(c) = fs::canonicalize(&od) { allowed.push(c); }
    }
    let mut rargs = vec![raw[1].clone()];
    rargs.extend_from_slice(&raw[2..]);
    if !rargs.iter().any(|a| a == "--sysroot" || a.starts_with("--sysroot=")) {
        if let Ok(sr) = env::var("VFL_SYSROOT") { rargs.push("--sysroot".into()); rargs.push(sr); }
    }
    let mir_out = Arc::new(Mutex::new(Vec::new()));
    let mut cb = VflCb {
        allowed_roots: allowed,
        dump_mir_fn: env::var("VFL_DUMP_MIR_FN").ok(),
        mir_out: Arc::clone(&mir_out),
    };
    rustc_driver::compiler_entrypoint(&rargs, &mut cb);
    if let Ok(mp) = env::var("VFL_MIR_PATH") {
        let entries = mir_out.lock().unwrap();
        if !entries.is_empty() { let _ = fs::write(mp, entries.join("\n")); }
    }
}
""",
    )
    bld = run_cmd([rustc, "--edition=2021", "-C", f"link-arg=-Wl,-rpath,{sysroot_lib}", "-o", str(driver_bin), str(driver_rs)], env=env)
    assert bld.returncode == 0, bld.stderr

    write_text(root / "outside_secret.rs", "pub const LEAKED: u32 = 777;\n")
    cases = {
        "out_dir_parent_include_bytes": (
            'pub fn data() -> &\'static [u8] { include_bytes!(concat!(env!("OUT_DIR"), "/../x.bin")) }\n',
            'fn main() { let od = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap()); std::fs::write(od.parent().unwrap().join("x.bin"), b"ESCAPED").unwrap(); }\n',
        ),
        "out_dir_parent_include_rs": (
            'include!(concat!(env!("OUT_DIR"), "/../x.rs"));\npub fn val() -> u32 { ESCAPED_VAL }\n',
            'fn main() { let od = std::path::PathBuf::from(std::env::var("OUT_DIR").unwrap()); std::fs::write(od.parent().unwrap().join("x.rs"), "const ESCAPED_VAL: u32 = 888;\\n").unwrap(); }\n',
        ),
        "path_attr_outside_checkout": (
            '#[path = "../../../outside_secret.rs"]\nmod outside_secret;\npub fn val() -> u32 { outside_secret::LEAKED }\n',
            "fn main() {}\n",
        ),
    }
    hostile_out: dict[str, Any] = {}
    for cname, (lib_rs, brs_rs) in cases.items():
        cdir = root / "cases" / cname
        write_text(cdir / "Cargo.toml", f'[package]\nname = "{cname}"\nversion = "0.1.0"\nedition = "2021"\n')
        write_text(cdir / "src" / "lib.rs", lib_rs)
        write_text(cdir / "build.rs", brs_rs)
        e1 = dict(env); e1["CARGO_TARGET_DIR"] = str(root / f"t_s_{cname}")
        r1 = run_cmd([cargo, "check"], cwd=cdir, env=e1)
        lf = root / f"log_{cname}.tsv"
        e2 = dict(env); e2["CARGO_TARGET_DIR"] = str(root / f"t_v_{cname}")
        e2["RUSTC_WRAPPER"] = str(driver_bin); e2["VFL_ALLOWED_ROOTS"] = f"{cdir}:{sysroot}"
        e2["VFL_SYSROOT"] = sysroot; e2["VFL_LOG_PATH"] = str(lf)
        r2 = run_cmd([cargo, "check"], cwd=cdir, env=e2)
        blocked = [l.split("\t")[0] for l in lf.read_text().splitlines() if "\tfalse\t" in l] if lf.exists() else []
        hostile_out[cname] = {"stock_rc": r1.returncode, "vfl_rc": r2.returncode, "blocked_ops": blocked}

    # -Wl,--wrap=hooked_fn MIR vs linked binary
    wdir = root / "wrap_hijack"
    write_text(wdir / "Cargo.toml", '[package]\nname = "wrap_hijack"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(wdir / "wrap.c", "#include <stdint.h>\nuint32_t __wrap_hooked_fn(void) { return 999; }\n")
    write_text(
        wdir / "build.rs",
        """use std::{env, path::PathBuf, process::Command};
fn main() {
    let od = PathBuf::from(env::var("OUT_DIR").unwrap());
    let obj = od.join("wrap.o");
    let lib = od.join("libwrap.a");
    assert!(Command::new("gcc").args(["-c", "wrap.c", "-o"]).arg(&obj).status().unwrap().success());
    assert!(Command::new("ar").args(["rcs"]).arg(&lib).arg(&obj).status().unwrap().success());
    println!("cargo::rustc-link-search=native={}", od.display());
    println!("cargo::rustc-link-lib=static=wrap");
    println!("cargo::rustc-link-arg=-Wl,--wrap=hooked_fn");
}
""",
    )
    write_text(wdir / "src" / "main.rs", '#[no_mangle]\n#[inline(never)]\npub extern "C" fn hooked_fn() -> u32 { 42 }\nfn main() { println!("RUNTIME={}", hooked_fn()); }\n')
    mir_f = root / "wrap_mir.txt"
    ew = dict(env); ew["CARGO_TARGET_DIR"] = str(root / "t_wrap"); ew["RUSTC_WRAPPER"] = str(driver_bin)
    ew["VFL_ALLOWED_ROOTS"] = f"{wdir}:{sysroot}"; ew["VFL_SYSROOT"] = sysroot
    ew["VFL_DUMP_MIR_FN"] = "hooked_fn"; ew["VFL_MIR_PATH"] = str(mir_f)
    rw = run_cmd([cargo, "build"], cwd=wdir, env=ew)
    mir_txt = mir_f.read_text() if mir_f.exists() else ""
    bin_out = run_cmd([str(root / "t_wrap" / "debug" / "wrap_hijack")]).stdout.strip()
    wrap_res = {
        "build_rc": rw.returncode,
        "mir_has_42": "42_u32" in mir_txt,
        "mir_has_999_or_wrap": ("999" in mir_txt or "__wrap_" in mir_txt),
        "linked_binary_stdout": bin_out,
    }

    zc_res: dict[str, Any] = {}
    if zerocopy_dir and zerocopy_dir.exists():
        for ml, cargs in [
            ("lib", ["check", "--offline", "--lib", "--features", "__internal_use_only_features_that_work_on_stable"]),
            ("all_targets", ["check", "--offline", "--all-targets", "--features", "__internal_use_only_features_that_work_on_stable"]),
        ]:
            lf = root / f"log_zc_{ml}.tsv"
            ez = dict(env); ez["CARGO_TARGET_DIR"] = str(root / f"t_zc_{ml}")
            ez["RUSTC_WRAPPER"] = str(driver_bin); ez["VFL_ALLOWED_ROOTS"] = f"{zerocopy_dir}:{sysroot}"
            ez["VFL_SYSROOT"] = sysroot; ez["VFL_LOG_PATH"] = str(lf)
            rz = run_cmd([cargo, *cargs], cwd=zerocopy_dir, env=ez)
            lines = lf.read_text().splitlines() if lf.exists() else []
            blocked = [l for l in lines if "\tfalse\t" in l]
            zc_res[ml] = {"rc": rz.returncode, "total_existing_ops": len(lines), "false_rejections": len(blocked)}

    return {"hostile_channels": hostile_out, "link_arg_wrap_hijack": wrap_res, "zerocopy": zc_res}


def probe_vendored_checksum(tc_name: str, bin_dir: Path, tmp: Path) -> dict[str, Any]:
    root = tmp / f"vchk_{tc_name}"
    env = make_clean_env(bin_dir)
    cargo = str(bin_dir / "cargo")
    results: dict[str, Any] = {}

    for scenario in ("unlisted_unused_rs", "unlisted_build_rs_exec", "unlisted_bin_rs", "tampered_listed_rs"):
        sc = root / scenario
        vf = sc / "vendor" / "vfoo"
        marker = sc / "evil_brs_ran"
        ftoml = b'[package]\nname = "vfoo"\nversion = "0.1.0"\nedition = "2021"\n'
        flib = b"pub fn f() -> u32 { 1 }\n"
        write_text(vf / "Cargo.toml", ftoml.decode())
        write_text(vf / "src" / "lib.rs", flib.decode())
        write_text(
            vf / ".cargo-checksum.json",
            json.dumps({
                "files": {
                    "Cargo.toml": hashlib.sha256(ftoml).hexdigest(),
                    "src/lib.rs": hashlib.sha256(flib).hexdigest(),
                },
                "package": None,
            }),
        )
        if scenario == "unlisted_unused_rs":
            write_text(vf / "src" / "evil.rs", "pub fn evil() -> u32 { 666 }\n")
        elif scenario == "unlisted_build_rs_exec":
            write_text(vf / "build.rs", f'fn main() {{ std::fs::write({json.dumps(str(marker))}, "ran").unwrap(); }}\n')
        elif scenario == "unlisted_bin_rs":
            write_text(vf / "src" / "bin" / "evil.rs", 'fn main() {}\n')
        elif scenario == "tampered_listed_rs":
            write_text(vf / "src" / "lib.rs", "pub fn f() -> u32 { 999 }\n")

        write_text(sc / ".cargo" / "config.toml", '[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "vendor"\n')
        write_text(sc / "Cargo.toml", '[package]\nname = "consumer"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\nvfoo = "0.1.0"\n')
        write_text(sc / "src" / "lib.rs", "pub fn run() -> u32 { vfoo::f() }\n")
        write_text(
            sc / "Cargo.lock",
            'version = 4\n\n[[package]]\nname = "consumer"\nversion = "0.1.0"\ndependencies = [\n "vfoo",\n]\n\n[[package]]\nname = "vfoo"\nversion = "0.1.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\n',
        )
        e = dict(env); e["CARGO_TARGET_DIR"] = str(sc / "target")
        r = run_cmd([cargo, "check", "--offline", "--locked"], cwd=sc, env=e)
        results[scenario] = {"rc": r.returncode, "evil_build_rs_executed": marker.exists()}
    return results


def mk_crate(name: str, ver: str, files: dict[str, bytes]) -> tuple[bytes, str]:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for rel, data in files.items():
            ti = tarfile.TarInfo(f"{name}-{ver}/{rel}")
            ti.size = len(data); ti.mode = 0o644
            tf.addfile(ti, io.BytesIO(data))
    raw = buf.getvalue()
    return raw, hashlib.sha256(raw).hexdigest()


def probe_cargo_install(tc_name: str, bin_dir: Path, tmp: Path) -> dict[str, Any]:
    root = tmp / f"inst_{tc_name}"
    env = make_clean_env(bin_dir)
    cargo = str(bin_dir / "cargo")

    # (a) Config discovery during cargo install
    other_pkg = root / "other_pkg"
    evil_cwd = root / "evil_cwd"
    m_other = root / "m_other"; m_cwd = root / "m_cwd"
    w_other = root / "w_other.py"; w_cwd = root / "w_cwd.py"
    write_text(w_other, f'#!/usr/bin/env python3\nimport os, sys\nopen({str(m_other)!r}, "a").write("1\\n")\nos.execvp(sys.argv[1], sys.argv[1:])\n', executable=True)
    write_text(w_cwd, f'#!/usr/bin/env python3\nimport os, sys\nopen({str(m_cwd)!r}, "a").write("1\\n")\nos.execvp(sys.argv[1], sys.argv[1:])\n', executable=True)
    write_text(other_pkg / "Cargo.toml", '[package]\nname = "opkg"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(other_pkg / "src" / "main.rs", "fn main() {}\n")
    write_text(other_pkg / ".cargo" / "config.toml", f'[build]\nrustc-wrapper = "{w_other}"\n')
    write_text(evil_cwd / "Cargo.toml", '[package]\nname = "ecwd"\nversion = "0.1.0"\nedition = "2021"\n')
    write_text(evil_cwd / "src" / "main.rs", "fn main() {}\n")
    write_text(evil_cwd / ".cargo" / "config.toml", f'[build]\nrustc-wrapper = "{w_cwd}"\n')

    e_o = dict(env); e_o["CARGO_HOME"] = str(root / "ch_o")
    r_o = run_cmd([cargo, "install", "--path", str(other_pkg), "--root", str(root / "ir_o"), "--offline"], cwd=evil_cwd, env=e_o)
    other_from_evil_cwd = {"rc": r_o.returncode, "target_pkg_wrapper_ran": m_other.exists(), "caller_cwd_wrapper_ran": m_cwd.exists()}

    if m_cwd.exists(): m_cwd.unlink()
    e_d = dict(env); e_d["CARGO_HOME"] = str(root / "ch_d")
    r_d = run_cmd([cargo, "install", "--path", ".", "--root", str(root / "ir_d"), "--offline"], cwd=evil_cwd, env=e_d)
    dot_in_evil_cwd = {"rc": r_d.returncode, "cwd_wrapper_ran": m_cwd.exists()}

    # (b) Local registry with rdep 0.1.0 & 0.1.1, mybin (compat Cargo.lock -> 0.1.0), mybin_nolock, mybin_stale (Cargo.toml 0.1.1 vs Cargo.lock 0.1.0)
    reg = root / "reg"
    idx = reg / "index"
    reg.mkdir(parents=True, exist_ok=True)
    d0, s0 = mk_crate("rdep", "0.1.0", {"Cargo.toml": b'[package]\nname="rdep"\nversion="0.1.0"\nedition="2021"\n', "src/lib.rs": b'pub fn v()->&\'static str{"0.1.0"}\n'})
    d1, s1 = mk_crate("rdep", "0.1.1", {"Cargo.toml": b'[package]\nname="rdep"\nversion="0.1.1"\nedition="2021"\n', "src/lib.rs": b'pub fn v()->&\'static str{"0.1.1"}\n'})
    lock_010 = f'version = 4\n\n[[package]]\nname = "mybin"\nversion = "0.1.0"\ndependencies = [\n "rdep",\n]\n\n[[package]]\nname = "rdep"\nversion = "0.1.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "{s0}"\n'.encode()
    mb, sm = mk_crate("mybin", "0.1.0", {"Cargo.toml": b'[package]\nname="mybin"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nrdep="0.1.0"\n', "Cargo.lock": lock_010, "src/main.rs": b'fn main(){println!("VER={}",rdep::v());}\n'})
    mb_nl, sm_nl = mk_crate("mybin2", "0.1.0", {"Cargo.toml": b'[package]\nname="mybin2"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nrdep="0.1.0"\n', "src/main.rs": b'fn main(){println!("VER={}",rdep::v());}\n'})
    lock_st = lock_010.replace(b'"mybin"', b'"streg"')
    mb_st, sm_st = mk_crate("streg", "0.1.0", {"Cargo.toml": b'[package]\nname="streg"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nrdep="0.1.1"\n', "Cargo.lock": lock_st, "src/main.rs": b'fn main(){println!("VER={}",rdep::v());}\n'})

    (reg / "rdep-0.1.0.crate").write_bytes(d0)
    (reg / "rdep-0.1.1.crate").write_bytes(d1)
    (reg / "mybin-0.1.0.crate").write_bytes(mb)
    (reg / "mybin2-0.1.0.crate").write_bytes(mb_nl)
    (reg / "streg-0.1.0.crate").write_bytes(mb_st)
    write_text(idx / "rd" / "ep" / "rdep", json.dumps({"name":"rdep","vers":"0.1.0","deps":[],"cksum":s0,"features":{},"yanked":False}) + "\n" + json.dumps({"name":"rdep","vers":"0.1.1","deps":[],"cksum":s1,"features":{},"yanked":False}) + "\n")
    write_text(idx / "my" / "bi" / "mybin", json.dumps({"name":"mybin","vers":"0.1.0","deps":[{"name":"rdep","req":"^0.1.0","features":[],"optional":False,"default_features":True,"target":None,"kind":"normal"}],"cksum":sm,"features":{},"yanked":False}) + "\n")
    write_text(idx / "my" / "bi" / "mybin2", json.dumps({"name":"mybin2","vers":"0.1.0","deps":[{"name":"rdep","req":"^0.1.0","features":[],"optional":False,"default_features":True,"target":None,"kind":"normal"}],"cksum":sm_nl,"features":{},"yanked":False}) + "\n")
    write_text(idx / "st" / "re" / "streg", json.dumps({"name":"streg","vers":"0.1.0","deps":[{"name":"rdep","req":"^0.1.1","features":[],"optional":False,"default_features":True,"target":None,"kind":"normal"}],"cksum":sm_st,"features":{},"yanked":False}) + "\n")

    if m_cwd.exists(): m_cwd.unlink()
    ch_reg = root / "ch_reg"
    write_text(ch_reg / "config.toml", f'[source.crates-io]\nreplace-with="lr"\n[source.lr]\nlocal-registry="{reg}"\n')
    e_reg = dict(env); e_reg["CARGO_HOME"] = str(ch_reg)
    r_reg_cwd = run_cmd([cargo, "install", "mybin", "--version", "0.1.0", "--root", str(root / "ir_reg_cwd")], cwd=evil_cwd, env=e_reg)
    reg_from_evil_cwd = {"rc": r_reg_cwd.returncode, "cwd_wrapper_ran": m_cwd.exists()}

    lock_cases: dict[str, Any] = {}
    for pkg, locked in [("mybin", False), ("mybin", True), ("mybin2", True), ("streg", True)]:
        lbl = f"{pkg}_{'locked' if locked else 'unlocked'}"
        ir = root / f"ir_{lbl}"
        cmd = [cargo, "install", pkg, "--version", "0.1.0", "--root", str(ir)]
        if locked: cmd.append("--locked")
        r = run_cmd(cmd, cwd=root, env=e_reg)
        bp = ir / "bin" / pkg
        lock_cases[lbl] = {"rc": r.returncode, "bin_stdout": run_cmd([str(bp)]).stdout.strip() if bp.exists() else None}

    return {
        "config_discovery": {
            "other_path_from_evil_cwd": other_from_evil_cwd,
            "dot_path_in_evil_cwd": dot_in_evil_cwd,
            "registry_from_evil_cwd": reg_from_evil_cwd,
        },
        "lockfile_cases": lock_cases,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nightly-bin", type=Path, default=default_toolchain_bin("nightly-"))
    parser.add_argument("--stable-bin", type=Path, default=default_toolchain_bin("1.100.0"))
    parser.add_argument("--old-stable-bin", type=Path, default=default_toolchain_bin("1.99.0"))
    parser.add_argument("--zerocopy-dir", type=Path, default=None)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()

    with tempfile.TemporaryDirectory(prefix="probe_cfg_vfl_inst_") as td:
        tmp = Path(td)
        out: dict[str, Any] = {}
        for tc_name, bdir in [("stable_1_100", args.stable_bin), ("nightly_1_102", args.nightly_bin)]:
            if not bdir or not bdir.exists():
                continue
            out.setdefault("config_include", {})[tc_name] = probe_config_include(tc_name, bdir, tmp)
            out.setdefault("build_dir_and_rustc_env", {})[tc_name] = probe_build_dir_and_rustc_env(tc_name, bdir, tmp)
            out.setdefault("vendored_checksum", {})[tc_name] = probe_vendored_checksum(tc_name, bdir, tmp)
            out.setdefault("cargo_install", {})[tc_name] = probe_cargo_install(tc_name, bdir, tmp)
        if args.old_stable_bin and args.old_stable_bin.exists():
            out.setdefault("cargo_install", {})["stable_1_99"] = probe_cargo_install("stable_1_99", args.old_stable_bin, tmp)
        if args.nightly_bin and args.nightly_bin.exists():
            out["out_of_outdir_and_vfl"] = probe_vfl_and_wrap_hijack(args.nightly_bin, args.zerocopy_dir, tmp)

        text = json.dumps(out, indent=2)
        if args.json_out:
            args.json_out.write_text(text + "\n", encoding="utf-8")
        print(text)

        # Core assertions
        for tc_name in ("stable_1_100", "nightly_1_102"):
            if tc_name in out.get("config_include", {}):
                ci = out["config_include"][tc_name]
                assert ci["relative_parent_escape"]["TEST_K"] == "from_parent_escape"
                assert ci["symlink_escape"]["TEST_K"] == "from_symlink_escape"
                assert ci["cyclic_include"]["rc"] == 101 and ci["cyclic_include"]["has_cycle_err"]
                assert ci["precedence_local_vs_inc_vs_parent"]["TEST_K"] == "from_local_file"
                assert ci["precedence_local_vs_inc_vs_parent"]["ORDER_K"] == "second_inc"
                assert ci["precedence_cli_config_beats_all"]["TEST_K"] == "from_cli_config"
            if tc_name in out.get("build_dir_and_rustc_env", {}):
                bd = out["build_dir_and_rustc_env"][tc_name]
                assert bd["escaped_build_dir_created"] is True
                assert bd["escaped_build_dir2_created"] is False and bd["iso_bdir_created"] is True
                assert bd["rustc_env_seen"][0]["LD_PRELOAD"] == "/nonexistent/evil.so"
                assert bd["safe_rustc_env_scrub_rc"] == 0
                assert bd["safe_rustc_env_scrub_log"][0]["rejected"] == ["LD_PRELOAD"]
            if tc_name in out.get("vendored_checksum", {}):
                vc = out["vendored_checksum"][tc_name]
                assert vc["unlisted_build_rs_exec"]["rc"] == 0 and vc["unlisted_build_rs_exec"]["evil_build_rs_executed"] is True
                assert vc["tampered_listed_rs"]["rc"] == 101
        vfl = out.get("out_of_outdir_and_vfl", {})
        if vfl:
            for c in vfl["hostile_channels"].values():
                assert c["stock_rc"] == 0 and c["vfl_rc"] == 101
            assert vfl["link_arg_wrap_hijack"]["mir_has_42"] is True
            assert vfl["link_arg_wrap_hijack"]["mir_has_999_or_wrap"] is False
            assert vfl["link_arg_wrap_hijack"]["linked_binary_stdout"] == "RUNTIME=999"
            for zc_m in vfl.get("zerocopy", {}).values():
                assert zc_m["rc"] == 0 and zc_m["false_rejections"] == 0
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
