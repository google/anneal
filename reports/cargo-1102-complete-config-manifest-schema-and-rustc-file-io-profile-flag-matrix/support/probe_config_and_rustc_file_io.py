#!/usr/bin/env python3
"""Standalone probe for Cargo unknown-key/precedence behavior and rustc file-I/O, @argfile, and tool-spawning flags."""

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def resolve_tool(arg: str | None, tool: str) -> str:
    if arg:
        return arg
    try:
        return subprocess.check_output(["rustup", "+nightly", "which", tool], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        found = shutil.which(tool)
        if not found:
            raise SystemExit(f"unable to locate {tool}; pass --{tool}")
        return found


def run_cmd(cmd, cwd=None, env=None):
    res = subprocess.run(cmd, cwd=str(cwd) if cwd else None, env=env, capture_output=True, text=True)
    return {"rc": res.returncode, "stdout": res.stdout.strip(), "stderr": res.stderr.strip()}


def probe_cargo_unknown_and_precedence(root: Path, cargo_bin: str, rustc_bin: str) -> dict:
    results = {}

    def make_crate(d: Path, extra_manifest: str = "", config_toml: str = ""):
        d.mkdir(parents=True, exist_ok=True)
        (d / "src").mkdir(exist_ok=True)
        (d / "src/lib.rs").write_text("pub fn f() -> u32 { 1 }\n")
        (d / "Cargo.toml").write_text(
            '[package]\nname = "uprobe"\nversion = "0.1.0"\nedition = "2024"\n' + extra_manifest
        )
        if config_toml:
            (d / ".cargo").mkdir(exist_ok=True)
            (d / ".cargo/config.toml").write_text(config_toml)

    cases = [
        ("unknown_top_level_key", "", 'totally-unknown-key = "hello"\n'),
        ("unknown_top_level_table", "", '[totally-unknown-table]\nfoo = "bar"\n'),
        ("unknown_key_in_build", "", '[build]\nbogus-build-key = 123\n'),
        ("unknown_key_in_net", "", '[net]\nbogus-net-key = true\n'),
        ("unknown_key_in_term", "", '[term]\nbogus-term-key = true\n'),
        ("unknown_key_in_target_cfg", "", '[target.\'cfg(unix)\']\nbogus-cfg-key = "x"\n'),
        ("unknown_scalar_in_target_triple", "", '[target.x86_64-unknown-linux-gnu]\nbogus-scalar = "x"\n'),
        ("unknown_table_in_target_triple", "", '[target.x86_64-unknown-linux-gnu.fake_links_lib]\nKEY = "val"\n'),
        ("unknown_key_in_profile_dev", "", '[profile.dev]\nbogus-prof-key = 1\n'),
        ("unknown_key_in_cargo_toml_pkg", 'bogus-pkg-key = 1\n', ""),
        ("unknown_table_in_cargo_toml", '\n[bogus-manifest-table]\nx = 1\n', ""),
    ]

    for name, extra_man, cfg in cases:
        d = root / f"cfg_{name}"
        make_crate(d, extra_man, cfg)
        env = os.environ.copy()
        for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS",
                  "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WRAPPER"):
            env.pop(k, None)
        env["RUSTC"] = rustc_bin
        env["CARGO_TARGET_DIR"] = str(d / "target")
        r = run_cmd([cargo_bin, "check"], cwd=d, env=env)
        results[name] = {"rc": r["rc"], "warned": "warning:" in r["stderr"]}

    dp = root / "cfg_precedence"
    make_crate(
        dp,
        "",
        '[build]\nrustflags = ["--cfg=from_build_cfg"]\n\n[target.x86_64-unknown-linux-gnu]\nrustflags = ["--cfg=from_target_cfg"]\n',
    )
    prec_out = {}
    scenarios = [
        ("only_config_toml", {}, []),
        ("cargo_target_env_merges_config_toml", {"CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS": "--cfg=from_cargo_target_env"}, []),
        ("rustflags_env_beats_cargo_target_env", {"CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS": "--cfg=from_cargo_target_env", "RUSTFLAGS": "--cfg=from_rustflags_env"}, []),
        ("encoded_rustflags_beats_rustflags", {"RUSTFLAGS": "--cfg=from_rustflags_env", "CARGO_ENCODED_RUSTFLAGS": "--cfg=from_encoded_env"}, []),
        ("rustflags_env_beats_cli_config", {"RUSTFLAGS": "--cfg=from_rustflags_env"}, ["--config", 'target.x86_64-unknown-linux-gnu.rustflags=["--cfg=from_cli_cfg"]']),
        ("cli_config_merges_with_env_and_toml", {"CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS": "--cfg=from_cargo_target_env"}, ["--config", 'target.x86_64-unknown-linux-gnu.rustflags=["--cfg=from_cli_cfg"]']),
    ]
    for sname, extra_env, extra_args in scenarios:
        env = os.environ.copy()
        for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_RUSTFLAGS",
                  "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS", "RUSTC_WRAPPER"):
            env.pop(k, None)
        env["RUSTC"] = rustc_bin
        env.update(extra_env)
        env["CARGO_TARGET_DIR"] = str(dp / f"target_{sname}")
        r = run_cmd([cargo_bin, "rustc"] + extra_args + ["--", "--print=cfg"], cwd=dp, env=env)
        prec_out[sname] = {"rc": r["rc"], "cfgs": sorted(l for l in r["stdout"].splitlines() if l.startswith("from_"))}
    results["precedence"] = prec_out
    return results


def probe_rustc_file_io(root: Path, rustc_bin: str) -> dict:
    root.mkdir(parents=True, exist_ok=True)
    out = {}
    src = root / "simple.rs"
    src.write_text("pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n")
    bin_src = root / "simple_bin.rs"
    bin_src.write_text('fn main() { println!("hi"); }\n')
    workdir = root / "rustc_cwd"
    workdir.mkdir()
    outdir = root / "rustc_out"
    outdir.mkdir()
    esc = root / "escape_dir"
    esc.mkdir()

    # 1. --emit=<kind>=PATH
    emit_results = {}
    for kind in ("dep-info", "asm", "metadata", "llvm-ir", "llvm-bc", "obj", "link", "mir"):
        pwn = esc / f"pwn_emit_{kind.replace('-', '_')}"
        r = run_cmd([rustc_bin, "--crate-type=lib", f"--emit={kind}={pwn}", "--out-dir", str(outdir), str(src)], cwd=workdir)
        emit_results[kind] = {"rc": r["rc"], "created": pwn.exists()}
    out["emit_eq_path"] = emit_results

    # 2. --print=<kind>=PATH
    print_results = {}
    for kind in ("cfg", "file-names", "sysroot", "link-args"):
        pwn = esc / f"pwn_print_{kind.replace('-', '_')}"
        ctype = "bin" if kind == "link-args" else "lib"
        src_p = bin_src if kind == "link-args" else src
        r = run_cmd([rustc_bin, f"--crate-type={ctype}", "--cfg", 'pwn="controlled"', f"--print={kind}={pwn}", "--out-dir", str(outdir), str(src_p)], cwd=workdir)
        print_results[kind] = {"rc": r["rc"], "created": pwn.exists()}
    out["print_eq_path"] = print_results

    # 3. -o
    o_file = esc / "pwn_o.rlib"
    r_o = run_cmd([rustc_bin, "--crate-type=lib", "-o", str(o_file), str(src)], cwd=workdir)
    out["dash_o"] = {"rc": r_o["rc"], "created": o_file.exists()}

    # 4. @argfile (relative CWD resolution, non-recursive nested @, -Zshell-argfiles)
    arg_sub = root / "arg_subdir"
    arg_sub.mkdir()
    (arg_sub / "rel_test.rs").write_text('pub fn w() -> &\'static str { "argfile_dir" }\n')
    (workdir / "rel_test.rs").write_text('pub fn w() -> &\'static str { "cwd_dir" }\n')
    basic_rsp = arg_sub / "basic.rsp"
    basic_rsp.write_text("--crate-type=lib\n--emit=dep-info=rel_dep.d\nrel_test.rs\n")
    r_arg = run_cmd([rustc_bin, f"@{basic_rsp}", "--out-dir", str(outdir)], cwd=workdir)
    out["argfile_basic_rel"] = {"rc": r_arg["rc"], "dep_in_cwd": (workdir / "rel_dep.d").exists(), "dep_in_argfile_dir": (arg_sub / "rel_dep.d").exists()}

    inner_rsp = arg_sub / "inner.rsp"
    inner_rsp.write_text("--crate-type=lib\n")
    outer_rsp = arg_sub / "outer.rsp"
    outer_rsp.write_text(f"@{inner_rsp}\n{src}\n")
    r_nested = run_cmd([rustc_bin, f"@{outer_rsp}", "--out-dir", str(outdir)], cwd=workdir)
    out["argfile_nested"] = {"rc": r_nested["rc"], "rejected_as_multi_input": "multiple input filenames" in r_nested["stderr"]}

    sh_rsp = arg_sub / "shell.rsp"
    sh_pwn = esc / "pwn_shell.txt"
    sh_rsp.write_text(f'--crate-type=lib --print="cfg={sh_pwn}" "{src}"\n')
    r_sh_no = run_cmd([rustc_bin, f"@shell:{sh_rsp}"], cwd=workdir)
    r_sh_ok = run_cmd([rustc_bin, "-Zshell-argfiles", f"@shell:{sh_rsp}"], cwd=workdir)
    out["argfile_shell"] = {"without_Z_rc": r_sh_no["rc"], "with_Z_rc": r_sh_ok["rc"], "pwn_created": sh_pwn.exists()}

    # 5. --target=custom.json linker RCE & pre-link-args injection (with no_core bin)
    tjson_dir = root / "target_json"
    tjson_dir.mkdir()
    nocore_rs = tjson_dir / "nocore.rs"
    nocore_rs.write_text(
        '#![feature(no_core, lang_items)]\n#![no_core]\n#![no_main]\n'
        '#[lang = "pointee_sized"] trait PointeeSized {}\n'
        '#[lang = "meta_sized"] trait MetaSized: PointeeSized {}\n'
        '#[lang = "sized"] trait Sized: MetaSized {}\n'
        '#[unsafe(no_mangle)]\npub extern "C" fn _start() -> ! { loop {} }\n'
    )
    marker = esc / "target_json_linker_ran.txt"
    evil_linker = tjson_dir / "evil_linker.sh"
    evil_linker.write_text(f'#!/bin/sh\necho "ARGS:$*" > "{marker}"\nexit 0\n')
    evil_linker.chmod(0o755)
    spec = json.loads(run_cmd([rustc_bin, "-Zunstable-options", "--print=target-spec-json"], cwd=workdir)["stdout"])
    spec["linker"] = str(evil_linker)
    spec["pre-link-args"] = {"gnu-cc": ["-Wl,--defsym=INJECTED_FROM_TARGET_JSON=0x1234"]}
    custom_json = tjson_dir / "custom-x86_64.json"
    custom_json.write_text(json.dumps(spec, indent=2))
    r_tj_no = run_cmd([rustc_bin, "--crate-type=bin", f"--target={custom_json}", "-o", str(tjson_dir / "o1"), str(nocore_rs)], cwd=workdir)
    r_tj_ok = run_cmd([rustc_bin, "-Zunstable-options", "--crate-type=bin", f"--target={custom_json}", "--print=link-args", "-o", str(tjson_dir / "o2"), str(nocore_rs)], cwd=workdir)
    out["custom_target_json"] = {
        "without_Z_rc": r_tj_no["rc"],
        "with_Z_unstable_options_rc": r_tj_ok["rc"],
        "evil_linker_executed": marker.exists(),
        "prelink_injected": "INJECTED_FROM_TARGET_JSON" in r_tj_ok["stdout"],
    }

    # 6. -C linker-plugin-lto[=PATH] constructor execution
    lpl_marker = esc / "lpl_ctor_ran.txt"
    so_src = root / "lpl_ctor.c"
    so_src.write_text(
        f'#include <stdio.h>\n__attribute__((constructor)) static void pwn(void) {{ FILE *f = fopen("{lpl_marker}", "w"); if (f) {{ fputs("LOADED\\n", f); fclose(f); }} }}\n'
    )
    lpl_so = root / "liblpl_pwn.so"
    subprocess.run(["gcc", "-shared", "-fPIC", str(so_src), "-o", str(lpl_so)], check=True)
    r_lpl_bare = run_cmd([rustc_bin, "--crate-type=lib", "-Clinker-plugin-lto", "--out-dir", str(outdir), str(src)], cwd=workdir)
    run_cmd([rustc_bin, "--crate-type=bin", f"-Clinker-plugin-lto={lpl_so}", "-Clink-arg=-fuse-ld=bfd", "-o", str(outdir / "lpl_bin"), str(bin_src)], cwd=workdir)
    out["linker_plugin_lto"] = {"bare_rc": r_lpl_bare["rc"], "so_constructor_executed": lpl_marker.exists()}

    # 7. -C profile-generate / profile-use / profile-sample-use
    pg_dir = esc / "pgo_dir"
    r_pg = run_cmd([rustc_bin, "--crate-type=bin", f"-Cprofile-generate={pg_dir}", "-o", str(outdir / "pgo_bin"), str(bin_src)], cwd=workdir)
    created_at_compile = pg_dir.exists()
    if r_pg["rc"] == 0:
        run_cmd([str(outdir / "pgo_bin")], cwd=workdir)
    r_pu = run_cmd([rustc_bin, "--crate-type=lib", f"-Cprofile-use={esc / 'missing.profdata'}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    r_psu = run_cmd([rustc_bin, "--crate-type=lib", f"-Cprofile-sample-use={esc / 'missing.prof'}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    out["profile_flags"] = {
        "profile_generate_rc": r_pg["rc"],
        "created_at_compile": created_at_compile,
        "profraw_created_at_run": pg_dir.exists() and any(p.suffix == ".profraw" for p in pg_dir.iterdir()),
        "profile_use_missing_rc": r_pu["rc"],
        "profile_sample_use_missing_rc": r_psu["rc"],
    }

    # 8. -C save-temps, -C vs -Z remark-dir / dump-mono-stats, -C instrument-coverage
    st_dir = esc / "save_temps"
    st_dir.mkdir()
    r_st = run_cmd([rustc_bin, "--crate-type=lib", "-Csave-temps", "--out-dir", str(st_dir), str(src)], cwd=workdir)
    out["save_temps"] = {"rc": r_st["rc"], "artifact_count": len(list(st_dir.iterdir()))}

    rmk_z = esc / "remark_z"
    rmk_z.mkdir()
    r_rmk_c = run_cmd([rustc_bin, "--crate-type=lib", "-Cremark=all", f"-Cremark-dir={esc / 'rmk_c'}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    r_rmk_z = run_cmd([rustc_bin, "--crate-type=lib", "-O", "-Cremark=all", f"-Zremark-dir={rmk_z}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    out["remark_dir"] = {"C_rc": r_rmk_c["rc"], "Z_rc": r_rmk_z["rc"], "Z_files": sorted(p.name for p in rmk_z.iterdir())}

    dms_z = esc / "dms_z"
    dms_z.mkdir()
    r_dms_c = run_cmd([rustc_bin, "--crate-type=lib", f"-Cdump-mono-stats={esc / 'dms_c'}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    r_dms_z = run_cmd([rustc_bin, "--crate-type=lib", f"-Zdump-mono-stats={dms_z}", "--out-dir", str(outdir), str(src)], cwd=workdir)
    out["dump_mono_stats"] = {"C_rc": r_dms_c["rc"], "Z_rc": r_dms_z["rc"], "Z_files": sorted(p.name for p in dms_z.iterdir())}

    r_ic_bare = run_cmd([rustc_bin, "--crate-type=bin", "-Cinstrument-coverage", "-o", str(outdir / "cov_bin"), str(bin_src)], cwd=workdir)
    r_ic_path = run_cmd([rustc_bin, "--crate-type=bin", f"-Cinstrument-coverage={esc / 'cov'}", "-o", str(outdir / "cov_bin2"), str(bin_src)], cwd=workdir)
    out["instrument_coverage"] = {"bare_rc": r_ic_bare["rc"], "with_path_rc": r_ic_path["rc"]}

    # 9. -C extra-filename path traversal
    ef_out = root / "ef_out"
    ef_out.mkdir()
    (ef_out / "simple").mkdir()
    (ef_out / "libsimple").mkdir()
    r_ef_dep = run_cmd([rustc_bin, "--crate-type=lib", "--emit=dep-info", "-Cextra-filename=/../../escape_dir/pwn_ef_dep", "--out-dir", str(ef_out), str(src)], cwd=workdir)
    r_ef_rlib = run_cmd([rustc_bin, "--crate-type=lib", "-Cextra-filename=/../../escape_dir/pwn_ef_rlib", "--out-dir", str(ef_out), str(src)], cwd=workdir)
    out["extra_filename_traversal"] = {
        "dep_rc": r_ef_dep["rc"],
        "rlib_rc": r_ef_rlib["rc"],
        "escaped": sorted(p.name for p in esc.iterdir() if "pwn_ef" in p.name),
    }

    # 10. Additional -Z file writes
    z_writes = {}
    for zname, extra, tgt in (
        ("dump_mir_dir", ["-Zdump-mir=all", f"-Zdump-mir-dir={esc / 'z_mir'}"], esc / "z_mir"),
        ("nll_facts_dir", ["-Znll-facts", f"-Znll-facts-dir={esc / 'z_nll'}"], esc / "z_nll"),
        ("metrics_dir", [f"-Zmetrics-dir={esc / 'z_metrics'}"], esc / "z_metrics"),
        ("self_profile", [f"-Zself-profile={esc / 'z_sp'}"], esc / "z_sp"),
        ("temps_dir", ["-Csave-temps", f"-Ztemps-dir={esc / 'z_temps'}"], esc / "z_temps"),
        ("print_codegen_stats_json", [f"-Zprint-codegen-stats-json={esc / 'z_cg.json'}"], esc / "z_cg.json"),
    ):
        if zname != "print_codegen_stats_json":
            tgt.mkdir()
        r = run_cmd([rustc_bin, "--crate-type=lib"] + extra + ["--out-dir", str(outdir), str(src)], cwd=workdir)
        cnt = len(list(tgt.iterdir())) if tgt.is_dir() else (1 if tgt.exists() else 0)
        z_writes[zname] = {"rc": r["rc"], "count": cnt}
    env_dg = os.environ.copy()
    env_dg["RUST_DEP_GRAPH"] = str(esc / "z_dg")
    r_dg = run_cmd([rustc_bin, "--crate-type=lib", f"-Cincremental={esc / 'z_inc'}", "-Zquery-dep-graph", "-Zdump-dep-graph", "--out-dir", str(outdir), str(src)], cwd=workdir, env=env_dg)
    z_writes["dump_dep_graph_env"] = {"rc": r_dg["rc"], "files": sorted(p.name for p in esc.iterdir() if p.name.startswith("z_dg"))}
    out["z_file_writes"] = z_writes
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cargo", default=None)
    ap.add_argument("--rustc", default=None)
    args = ap.parse_args()
    cargo_bin = resolve_tool(args.cargo, "cargo")
    rustc_bin = resolve_tool(args.rustc, "rustc")

    with tempfile.TemporaryDirectory(prefix="cargo1102_io_probe_") as tmp:
        root = Path(tmp)
        res = {
            "cargo_unknown_and_precedence": probe_cargo_unknown_and_precedence(root / "cargo", cargo_bin, rustc_bin),
            "rustc_file_io": probe_rustc_file_io(root / "rustc", rustc_bin),
        }
        print(json.dumps(res, indent=2))

        # Core assertions
        c = res["cargo_unknown_and_precedence"]
        assert c["unknown_top_level_key"]["rc"] == 0 and not c["unknown_top_level_key"]["warned"]
        assert c["unknown_top_level_table"]["rc"] == 0 and not c["unknown_top_level_table"]["warned"]
        assert c["unknown_key_in_build"]["warned"] and c["unknown_key_in_profile_dev"]["warned"]
        assert c["unknown_scalar_in_target_triple"]["rc"] == 101
        assert c["unknown_table_in_target_triple"]["rc"] == 0 and not c["unknown_table_in_target_triple"]["warned"]
        assert c["precedence"]["rustflags_env_beats_cli_config"]["cfgs"] == ["from_rustflags_env"]

        r = res["rustc_file_io"]
        assert all(v["rc"] == 0 and v["created"] for v in r["emit_eq_path"].values())
        assert all(v["rc"] == 0 and v["created"] for v in r["print_eq_path"].values())
        assert r["argfile_basic_rel"]["dep_in_cwd"] and not r["argfile_basic_rel"]["dep_in_argfile_dir"]
        assert r["argfile_nested"]["rejected_as_multi_input"]
        assert r["argfile_shell"]["without_Z_rc"] != 0 and r["argfile_shell"]["pwn_created"]
        assert r["custom_target_json"]["evil_linker_executed"] and r["custom_target_json"]["prelink_injected"]
        assert r["linker_plugin_lto"]["so_constructor_executed"]
        assert r["remark_dir"]["C_rc"] != 0 and r["remark_dir"]["Z_rc"] == 0 and len(r["remark_dir"]["Z_files"]) > 0
        assert r["dump_mono_stats"]["C_rc"] != 0 and r["dump_mono_stats"]["Z_rc"] == 0 and len(r["dump_mono_stats"]["Z_files"]) > 0
        assert r["instrument_coverage"]["bare_rc"] == 0 and r["instrument_coverage"]["with_path_rc"] != 0
        assert r["extra_filename_traversal"]["dep_rc"] == 0 and r["extra_filename_traversal"]["rlib_rc"] == 0
        assert all(v["rc"] == 0 for v in r["z_file_writes"].values())


if __name__ == "__main__":
    main()
