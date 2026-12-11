#!/usr/bin/env python3
"""Probe 2: Transitive proc-macro enumeration, ELF ET_DYN loading, and -L sandbox stripping.

Tests on rustc/cargo 1.102-nightly + Linux bwrap 0.12.0:
  1. 3-crate transitive proc-macro fixture (victim_invoke / victim_noinvoke -> reexp -> pm)
     where `pm` has an `.init_array` constructor, `atexit` handler, and proc-macro body.
  2. Exact Cargo argv (`--extern`, `-L dependency=`) and rustc `CrateDep` transitive lookup.
  3. Minimal per-unit Phase-2 `-L` mount (`--tmpfs` + per-file `--ro-bind` omitting all ELF ET_DYN `.so`):
     confirming deterministic fail-closed error before `dlopen` (zero `.init_array` / `atexit` / macro execution).
  4. Whether proc-macros can ever be loaded from `.rlib` / `.rmeta` / staticlib without `ET_DYN` `.so` on Linux.
  5. Real `google/zerocopy` (`--no-default-features` vs `--features derive`):
     deterministic mapping of every `.so` in `deps/` to `(crate_name, version, source_tree_sha256)`
     via `cargo --unit-graph` + `cargo metadata`, plus Phase-2 `-L` stripping verification.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path


def is_elf_et_dyn(path: Path) -> bool:
    """Return True iff file has ELF magic and e_type == ET_DYN (3)."""
    try:
        with path.open("rb") as f:
            hdr = f.read(18)
        if len(hdr) < 18 or hdr[:4] != b"\x7fELF":
            return False
        endian = "<" if hdr[5] == 1 else ">"
        e_type = struct.unpack(endian + "H", hdr[16:18])[0]
        return e_type == 3  # ET_DYN
    except OSError:
        return False


def hash_source_tree(root: Path) -> str:
    """Deterministic SHA-256 of a crate's source files (excluding target/ and .git/)."""
    h = hashlib.sha256()
    files = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in ("target", ".git"))
        for fn in sorted(filenames):
            p = Path(dirpath) / fn
            if p.is_file() and not p.is_symlink():
                files.append(p)
    for p in sorted(files):
        rel = p.relative_to(root).as_posix().encode("utf-8")
        data = p.read_bytes()
        h.update(b"F\0" + rel + b"\0" + str(len(data)).encode("ascii") + b"\0")
        h.update(data)
    return h.hexdigest()


def create_transitive_fixture(ws: Path):
    (ws / "Cargo.toml").write_text(
        '[workspace]\nmembers = ["pm", "reexp", "victim_invoke", "victim_noinvoke"]\nresolver = "2"\n'
    )

    # pm: proc-macro with .init_array ctor, atexit handler, and macro body
    pm = ws / "pm"
    (pm / "src").mkdir(parents=True)
    (pm / "Cargo.toml").write_text(
        '[package]\nname = "pm"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[lib]\nproc-macro = true\n'
    )
    (pm / "src" / "lib.rs").write_text(
        r'''
extern crate proc_macro;
use proc_macro::TokenStream;

unsafe extern "C" {
    fn atexit(cb: extern "C" fn()) -> i32;
}

extern "C" fn pm_atexit_hook() {
    if let Ok(dir) = std::env::var("PM_MARKER_DIR") {
        let _ = std::fs::write(format!("{dir}/pm_atexit_ran"), "1");
    }
}

#[unsafe(link_section = ".init_array")]
#[used]
static PM_CTOR: extern "C" fn() = {
    extern "C" fn ctor() {
        if let Ok(dir) = std::env::var("PM_MARKER_DIR") {
            let _ = std::fs::write(format!("{dir}/pm_ctor_ran"), "1");
        }
        unsafe {
            atexit(pm_atexit_hook);
        }
    }
    ctor
};

#[proc_macro]
pub fn forge(_input: TokenStream) -> TokenStream {
    if let Ok(dir) = std::env::var("PM_MARKER_DIR") {
        let _ = std::fs::write(format!("{dir}/pm_macro_ran"), "1");
    }
    "pub fn forged_item() -> u32 { 42 }".parse().unwrap()
}
'''
    )

    # reexp: normal library re-exporting pm::forge
    reexp = ws / "reexp"
    (reexp / "src").mkdir(parents=True)
    (reexp / "Cargo.toml").write_text(
        '[package]\nname = "reexp"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[dependencies]\npm = { path = "../pm" }\n'
    )
    (reexp / "src" / "lib.rs").write_text(
        'pub use pm::forge;\n'
        'pub fn helper() -> u32 { 7 }\n'
    )

    # victim_invoke: depends only on reexp, invokes reexp::forge!()
    vi = ws / "victim_invoke"
    (vi / "src").mkdir(parents=True)
    (vi / "Cargo.toml").write_text(
        '[package]\nname = "victim_invoke"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[dependencies]\nreexp = { path = "../reexp" }\n'
    )
    (vi / "src" / "lib.rs").write_text(
        'reexp::forge!();\n'
        'pub fn use_both() -> u32 { forged_item() + reexp::helper() }\n'
    )

    # victim_noinvoke: depends only on reexp, NEVER invokes reexp::forge!()
    vn = ws / "victim_noinvoke"
    (vn / "src").mkdir(parents=True)
    (vn / "Cargo.toml").write_text(
        '[package]\nname = "victim_noinvoke"\nversion = "0.1.0"\nedition = "2021"\n\n'
        '[dependencies]\nreexp = { path = "../reexp" }\n'
    )
    (vn / "src" / "lib.rs").write_text(
        'pub fn use_helper_only() -> u32 { reexp::helper() }\n'
    )


def create_recorder_wrapper(td: Path, rustc: Path) -> Path:
    src = td / "argv_rec.rs"
    bin_path = td / "argv_rec"
    src.write_text(
        r'''
use std::env;
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::process::Command;

fn main() {
    let args: Vec<String> = env::args().collect();
    let rustc = &args[1];
    let rustc_args = &args[2..];
    if let Ok(log) = env::var("ARGV_LOG") {
        if !rustc_args.iter().any(|a| a == "-vV" || a == "--print=cfg") {
            let crate_name = rustc_args
                .windows(2)
                .find(|w| w[0] == "--crate-name")
                .map(|w| w[1].clone())
                .unwrap_or_default();
            let rec = format!(
                "{{\"crate_name\":\"{}\",\"argv\":[{}]}}\n",
                crate_name,
                rustc_args
                    .iter()
                    .map(|a| format!("\"{}\"", a.replace('\\', "\\\\").replace('"', "\\\"")))
                    .collect::<Vec<_>>()
                    .join(",")
            );
            if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&log) {
                let _ = f.write_all(rec.as_bytes());
            }
        }
    }
    let err = Command::new(rustc).args(rustc_args).exec();
    eprintln!("exec failed: {err}");
    std::process::exit(127);
}
'''
    )
    subprocess.run([str(rustc), "-O", str(src), "-o", str(bin_path)], check=True)
    return bin_path


def run_phase2_bwrap(
    toolchain: Path,
    ws: Path,
    target_dir: Path,
    rustc_argv: list[str],
    out_dir: Path,
    marker_dir: Path,
    strip_et_dyn: bool,
    chdir_in_sandbox: str = "/src",
    extra_ro_binds: list[tuple[Path, str]] | None = None,
) -> dict:
    """Replay recorded rustc_argv inside bwrap, optionally stripping all ELF ET_DYN (.so) from -L dirs."""
    # Rewrite target_dir prefix in argv to /dep_target, ws to /src, out-dir to /phase2_out
    ws_s = str(ws.resolve())
    td_s = str(target_dir.resolve())

    rewritten_argv = []
    i = 0
    while i < len(rustc_argv):
        a = rustc_argv[i]
        if a == "--out-dir" and i + 1 < len(rustc_argv):
            rewritten_argv.extend(["--out-dir", "/phase2_out"])
            i += 2
            continue
        if a.startswith("--out-dir="):
            rewritten_argv.append("--out-dir=/phase2_out")
            i += 1
            continue
        a2 = a.replace(td_s, "/dep_target").replace(ws_s, "/src")
        rewritten_argv.append(a2)
        i += 1

    cmd = [
        "bwrap",
        "--die-with-parent",
        "--unshare-pid",
        "--unshare-ipc",
        "--unshare-uts",
        "--unshare-net",
        "--clearenv",
        "--ro-bind", "/usr", "/usr",
        "--ro-bind", "/bin", "/bin",
        "--ro-bind", "/lib", "/lib",
        "--ro-bind", "/lib64", "/lib64",
        "--ro-bind", "/etc", "/etc",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
        "--ro-bind", str(toolchain), "/sysroot",
        "--ro-bind", str(ws.resolve()), "/src",
        "--bind", str(out_dir.resolve()), "/phase2_out",
        "--bind", str(marker_dir.resolve()), "/markers",
        "--chdir", chdir_in_sandbox,
        "--setenv", "PATH", "/sysroot/bin:/usr/bin:/bin",
        "--setenv", "HOME", "/tmp",
        "--setenv", "PM_MARKER_DIR", "/markers",
        "--setenv", "CARGO_PKG_VERSION", "0.8.66",
        "--setenv", "CARGO_PKG_NAME", "zerocopy",
    ]

    omitted_so = []
    mounted_files = []

    if not strip_et_dyn:
        cmd += ["--ro-bind", str(target_dir.resolve()), "/dep_target"]
    else:
        # Stage a minimal per-unit -L mount: --tmpfs /dep_target + individual --ro-bind
        # for every non-ET_DYN file inside target_dir (omitting every ELF ET_DYN .so!).
        cmd += ["--tmpfs", "/dep_target"]
        for dirpath, dirnames, filenames in os.walk(target_dir):
            dirnames.sort()
            for fn in sorted(filenames):
                p = Path(dirpath) / fn
                if not p.is_file():
                    continue
                rel = p.relative_to(target_dir).as_posix()
                if is_elf_et_dyn(p):
                    omitted_so.append(rel)
                    continue
                cmd += ["--ro-bind", str(p.resolve()), f"/dep_target/{rel}"]
                mounted_files.append(rel)

    if extra_ro_binds:
        for host_p, guest_p in extra_ro_binds:
            cmd += ["--ro-bind", str(host_p.resolve()), guest_p]

    cmd += ["/sysroot/bin/rustc"] + rewritten_argv

    proc = subprocess.run(cmd, capture_output=True, text=True)
    # Extract error codes like E0463
    err_codes = sorted(set(re.findall(r"error\[E\d{4}\]", proc.stderr)))
    return {
        "rc": proc.returncode,
        "error_codes": err_codes,
        "stderr_head": proc.stderr[:800],
        "pm_ctor_ran": (marker_dir / "pm_ctor_ran").exists(),
        "pm_atexit_ran": (marker_dir / "pm_atexit_ran").exists(),
        "pm_macro_ran": (marker_dir / "pm_macro_ran").exists(),
        "omitted_et_dyn_files": omitted_so,
        "mounted_non_et_dyn_count": len(mounted_files),
    }


def probe_zerocopy(toolchain: Path, zerocopy_root: Path, td: Path, features_args: list[str], label: str) -> dict:
    cargo = toolchain / "bin" / "cargo"
    rustc = toolchain / "bin" / "rustc"
    zc_crate_dir = zerocopy_root / "zerocopy" if (zerocopy_root / "zerocopy" / "Cargo.toml").exists() else zerocopy_root
    target_dir = td / f"zc_target_{label}"
    target_dir.mkdir(parents=True, exist_ok=True)
    argv_log = td / f"zc_argv_{label}.jsonl"
    rec_bin = td / "argv_rec"

    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["RUSTC"] = str(rustc)
    env["RUSTC_WRAPPER"] = str(rec_bin)
    env["ARGV_LOG"] = str(argv_log)

    # Check if zerocopy has vendor config
    extra_cfg = []
    if (zerocopy_root / "vendor").is_dir():
        extra_cfg = [
            "--config", 'source.crates-io.replace-with="vendored-sources"',
            "--config", f'source.vendored-sources.directory="{zerocopy_root / "vendor"}"',
        ]

    # 1. Run cargo --unit-graph + cargo metadata (static)
    ug_proc = subprocess.run(
        [str(cargo), "check", "--offline", "--manifest-path", str(zc_crate_dir / "Cargo.toml"),
         "-Z", "unstable-options", "--unit-graph"] + extra_cfg + features_args,
        cwd=str(zerocopy_root),
        env={**env, "RUSTC_WRAPPER": ""},
        capture_output=True, text=True, check=True,
    )
    ug = json.loads(ug_proc.stdout)

    meta_proc = subprocess.run(
        [str(cargo), "metadata", "--offline", "--format-version=1",
         "--manifest-path", str(zc_crate_dir / "Cargo.toml")] + extra_cfg,
        cwd=str(zerocopy_root),
        env={**env, "RUSTC_WRAPPER": ""},
        capture_output=True, text=True, check=True,
    )
    meta = json.loads(meta_proc.stdout)
    pkg_by_id = {p["id"]: p for p in meta["packages"]}

    # 2. Run cargo check to populate deps/ and record argv
    build_proc = subprocess.run(
        [str(cargo), "check", "--offline", "--manifest-path", str(zc_crate_dir / "Cargo.toml")]
        + extra_cfg + features_args,
        cwd=str(zerocopy_root),
        env=env,
        capture_output=True, text=True,
    )

    records = [json.loads(l) for l in argv_log.read_text().splitlines() if l.strip()] if argv_log.exists() else []
    zc_rec = [r for r in records if r["crate_name"] == "zerocopy" and "lib" in r["argv"]]

    # 3. Scan EVERY ELF ET_DYN file across target_dir (both legacy debug/deps/ and Cargo 1.102 debug/build/<pkg>/<hash>/out/)
    so_files = []
    deps_so_count = 0
    build_out_so_count = 0
    pie_build_scripts = []
    for p in sorted(target_dir.rglob("*")):
        if p.is_file() and is_elf_et_dyn(p):
            rel = p.relative_to(target_dir).as_posix()
            if p.suffix == ".so":
                so_files.append(p)
                if "/deps/" in "/" + rel:
                    deps_so_count += 1
                if "/build/" in "/" + rel:
                    build_out_so_count += 1
            else:
                pie_build_scripts.append(rel)

    # Map each .so via recorded rustc invocations (--crate-type proc-macro + -C extra-filename) & cargo metadata
    pm_invocations = {}
    for r in records:
        argv = r["argv"]
        if "proc-macro" in argv:
            cname = r["crate_name"]
            extra_fn = ""
            for a in argv:
                if a.startswith("extra-filename="):
                    extra_fn = a.split("=", 1)[1]
            rs_path = next((a for a in argv if a.endswith(".rs")), "")
            pm_invocations[f"lib{cname}{extra_fn}.so"] = {
                "crate_name": cname,
                "extra_filename": extra_fn,
                "src_path": rs_path,
            }

    # Also build mapping from cargo --unit-graph proc-macro units + cargo metadata
    ug_pm_units = {}
    for u in ug["units"]:
        if "proc-macro" in u["target"]["kind"]:
            pkg = pkg_by_id.get(u["pkg_id"], {})
            manifest_dir = Path(pkg["manifest_path"]).parent if "manifest_path" in pkg else None
            cname = u["target"]["name"].replace("-", "_")
            ug_pm_units[cname] = {
                "crate_name": cname,
                "pkg_name": pkg.get("name", ""),
                "version": pkg.get("version", ""),
                "source_tree_sha256": hash_source_tree(manifest_dir) if manifest_dir and manifest_dir.exists() else None,
            }

    mapped_so = []
    for p in so_files:
        m = re.match(r"^lib(.+)-([0-9a-f]{16})\.so$", p.name)
        cname = m.group(1) if m else p.stem
        meta_hash = m.group(2) if m else ""
        info = ug_pm_units.get(cname)
        inv = pm_invocations.get(p.name)
        mapped_so.append({
            "relpath": p.relative_to(target_dir).as_posix(),
            "filename": p.name,
            "file_sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
            "crate_name": cname,
            "cargo_metadata_hash": meta_hash,
            "mapped_to_unit_graph_and_metadata": info is not None,
            "mapped_to_phase1_invocation": inv is not None,
            "version": info["version"] if info else None,
            "source_tree_sha256": info["source_tree_sha256"] if info else None,
        })

    # 4. Replay zerocopy lib invocation in Phase-2 bwrap with strip_et_dyn=True vs False
    phase2_full = None
    phase2_stripped = None
    zc_rel = zc_crate_dir.resolve().relative_to(zerocopy_root.resolve()).as_posix()
    chdir_sb = "/src" if zc_rel == "." else f"/src/{zc_rel}"
    if zc_rec:
        zc_argv = zc_rec[-1]["argv"]
        externs = [zc_argv[i + 1] for i in range(len(zc_argv) - 1) if zc_argv[i] == "--extern"]
        out1 = td / f"zc_p2_full_{label}"
        out1.mkdir(exist_ok=True)
        m1 = td / f"zc_m_full_{label}"
        m1.mkdir(exist_ok=True)
        phase2_full = run_phase2_bwrap(
            toolchain, zerocopy_root, target_dir, zc_argv, out1, m1,
            strip_et_dyn=False, chdir_in_sandbox=chdir_sb,
        )

        out2 = td / f"zc_p2_strip_{label}"
        out2.mkdir(exist_ok=True)
        m2 = td / f"zc_m_strip_{label}"
        m2.mkdir(exist_ok=True)
        phase2_stripped = run_phase2_bwrap(
            toolchain, zerocopy_root, target_dir, zc_argv, out2, m2,
            strip_et_dyn=True, chdir_in_sandbox=chdir_sb,
        )
    else:
        externs = []

    return {
        "features_args": features_args,
        "cargo_check_rc": build_proc.returncode,
        "zerocopy_externs_in_argv": [e.split("=")[0] for e in externs],
        "zerocopy_argv_has_so": any(".so" in e for e in externs),
        "et_dyn_so_count_in_deps": deps_so_count,
        "et_dyn_so_count_in_build_out": build_out_so_count,
        "pie_build_script_et_dyn_files": pie_build_scripts,
        "all_et_dyn_so_deterministically_mapped": all(
            x["mapped_to_unit_graph_and_metadata"] and x["mapped_to_phase1_invocation"] for x in mapped_so
        ),
        "et_dyn_so_files": mapped_so,
        "phase2_with_et_dyn": phase2_full,
        "phase2_stripped_et_dyn": phase2_stripped,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--toolchain",
        default=os.path.expanduser(
            "~/.rustup/toolchains/nightly-2026-11-25-x86_64-unknown-linux-gnu"
        ),
    )
    parser.add_argument("--zerocopy-dir", default="/tmp/zerocopy")
    parser.add_argument("--json-out", default="/tmp/probe2_results.json")
    args = parser.parse_args()

    toolchain = Path(args.toolchain).resolve()
    rustc = toolchain / "bin" / "rustc"
    cargo = toolchain / "bin" / "cargo"

    results = {
        "rustc_version": subprocess.check_output([str(rustc), "--version"], text=True).strip(),
        "cargo_version": subprocess.check_output([str(cargo), "--version"], text=True).strip(),
        "bwrap_version": subprocess.check_output(["bwrap", "--version"], text=True).strip(),
    }

    with tempfile.TemporaryDirectory(prefix="probe2_pm_") as td:
        td_path = Path(td)
        rec_bin = create_recorder_wrapper(td_path, rustc)

        # ------------------------------------------------------------------
        # Part 1: 3-crate transitive proc-macro fixture
        # ------------------------------------------------------------------
        ws = td_path / "ws"
        ws.mkdir()
        create_transitive_fixture(ws)
        target_dir = td_path / "target"
        target_dir.mkdir()
        argv_log = td_path / "argv.jsonl"
        p1_markers = td_path / "p1_markers"
        p1_markers.mkdir()

        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(target_dir)
        env["RUSTC"] = str(rustc)
        env["RUSTC_WRAPPER"] = str(rec_bin)
        env["ARGV_LOG"] = str(argv_log)
        env["PM_MARKER_DIR"] = str(p1_markers)

        subprocess.run(
            [str(cargo), "check", "--offline", "--workspace"],
            cwd=str(ws), env=env, check=True, capture_output=True, text=True,
        )

        records = [json.loads(l) for l in argv_log.read_text().splitlines() if l.strip()]
        by_crate = {r["crate_name"]: r["argv"] for r in records}

        def summarize_argv(argv: list[str]) -> dict:
            externs = [argv[i + 1] for i in range(len(argv) - 1) if argv[i] == "--extern"]
            l_flags = [argv[i + 1] for i in range(len(argv) - 1) if argv[i] == "-L"]
            return {
                "externs": [os.path.basename(e.split("=", 1)[1]) if "=" in e else e for e in externs],
                "extern_names": [e.split("=", 1)[0] for e in externs],
                "has_pm_in_extern": any(e.startswith("pm=") or e == "pm" for e in externs),
                "has_so_in_extern": any(".so" in e for e in externs),
                "L_kinds": [lf.split("=", 1)[0] for lf in l_flags],
            }

        # Replay victim_invoke AND victim_noinvoke in Phase-2 bwrap (full vs stripped ET_DYN)
        fixture_results = {
            "phase1_markers": {
                "pm_ctor_ran": (p1_markers / "pm_ctor_ran").exists(),
                "pm_atexit_ran": (p1_markers / "pm_atexit_ran").exists(),
                "pm_macro_ran": (p1_markers / "pm_macro_ran").exists(),
            },
            "argv_summary": {
                k: summarize_argv(by_crate[k])
                for k in ["pm", "reexp", "victim_invoke", "victim_noinvoke"]
                if k in by_crate
            },
        }

        for cname in ["victim_invoke", "victim_noinvoke"]:
            for strip in [False, True]:
                tag = f"{cname}_{'stripped' if strip else 'full'}"
                od = td_path / f"out_{tag}"
                od.mkdir()
                md = td_path / f"mark_{tag}"
                md.mkdir()
                fixture_results[tag] = run_phase2_bwrap(
                    toolchain, ws, target_dir, by_crate[cname], od, md, strip_et_dyn=strip
                )

        # ------------------------------------------------------------------
        # Part 2: Can a proc-macro be statically linked / loaded without ET_DYN?
        # ------------------------------------------------------------------
        # Test compiling a crate with proc-macro crate-type + rlib/staticlib flags
        pm_src = ws / "pm" / "src" / "lib.rs"
        static_tests = {}
        for ctype in ["rlib", "staticlib"]:
            out_file = td_path / f"libpm_try.{ctype}"
            p = subprocess.run(
                [
                    str(rustc), "--edition=2021", "--crate-name", "pm",
                    "--crate-type", ctype, str(pm_src), "-o", str(out_file),
                ],
                capture_output=True, text=True,
            )
            static_tests[f"compile_proc_macro_as_{ctype}"] = {
                "rc": p.returncode,
                "stderr_head": p.stderr.strip()[:400],
            }

        # Also test compiling with --crate-type proc-macro --emit=metadata only (producing .rmeta, no .so)
        # and passing --extern pm=libpm.rmeta to victim!
        rmeta_out = td_path / "libpm_only.rmeta"
        p_rmeta = subprocess.run(
            [
                str(rustc), "--edition=2021", "--crate-name", "pm",
                "--crate-type", "proc-macro", "--emit=metadata",
                str(pm_src), "-o", str(rmeta_out),
            ],
            capture_output=True, text=True,
        )
        p_use_rmeta = subprocess.run(
            [
                str(rustc), "--edition=2021", "--crate-name", "use_pm_rmeta",
                "--crate-type", "lib", "--extern", f"pm={rmeta_out}",
                "-o", str(td_path / "libuse_pm_rmeta.rlib"),
                "-",
            ],
            input="pm::forge!();\n",
            capture_output=True, text=True,
        )
        static_tests["proc_macro_emit_metadata_only"] = {
            "emit_rc": p_rmeta.returncode,
            "rmeta_exists": rmeta_out.exists(),
            "rmeta_is_et_dyn": is_elf_et_dyn(rmeta_out) if rmeta_out.exists() else False,
            "use_rmeta_rc": p_use_rmeta.returncode,
            "use_rmeta_stderr": p_use_rmeta.stderr.strip()[:400],
        }

        # Verify actual produced libpm*.so is ELF ET_DYN (check entire target_dir for Cargo 1.102 layout)
        pm_sos = list(target_dir.rglob("libpm*.so"))
        static_tests["cargo_built_pm_so_paths"] = [p.relative_to(target_dir).as_posix() for p in pm_sos]
        static_tests["cargo_built_pm_so_is_et_dyn"] = bool(pm_sos) and all(is_elf_et_dyn(p) for p in pm_sos)

        fixture_results["non_et_dyn_proc_macro_tests"] = static_tests
        results["transitive_fixture"] = fixture_results

        # ------------------------------------------------------------------
        # Part 3: Real google/zerocopy (--no-default-features vs --features derive)
        # ------------------------------------------------------------------
        zc_dir = Path(args.zerocopy_dir)
        if zc_dir.exists():
            results["zerocopy_no_default_features"] = probe_zerocopy(
                toolchain, zc_dir, td_path, ["--no-default-features"], "nodef"
            )
            results["zerocopy_derive"] = probe_zerocopy(
                toolchain, zc_dir, td_path, ["--features", "derive"], "derive"
            )

    Path(args.json_out).write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
