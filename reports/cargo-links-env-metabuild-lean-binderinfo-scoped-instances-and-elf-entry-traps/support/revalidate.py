#!/usr/bin/env python3
"""Standalone Zone-2 revalidation probes for:
1. Cargo 1.102: [target.<triple>.<links>] rustc-env, legacy paths = [...],
   metabuild src_path == null in --unit-graph, and rust-lld rejecting -B.
2. Lean v4.35.0 + leanexport 3.1.0 + con-ron: open BitVec.Signed scoped instance,
   open Nat renaming shadowing, leanexport binderInfo hash-consing loss,
   deriving Ord rejection by con-ron, and empty stream rc=0.
3. Linux CLONE_NEWPID with host /proc aborting lean/leanexport (/proc/<getpid()>/exe).
4. ELF64 pre-main execution via e_entry redirect and --wrap=__libc_start_main.
"""

import json
import os
import resource
import shutil
import subprocess
import tempfile
from pathlib import Path


def elan_v435_bin(name: str) -> str:
    cand = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / name
    if cand.exists():
        return str(cand)
    found = shutil.which(name)
    if found:
        return found
    raise FileNotFoundError(name)


def run(cmd, cwd=None, env=None, timeout=120, rlimit_as=None):
    def preexec():
        if rlimit_as is not None:
            resource.setrlimit(resource.RLIMIT_AS, (rlimit_as, rlimit_as))

    return subprocess.run(
        cmd,
        cwd=cwd,
        env=env,
        text=True,
        capture_output=True,
        timeout=timeout,
        preexec_fn=preexec if rlimit_as else None,
    )


def probe_lean(tmp: Path) -> dict:
    lean = elan_v435_bin("lean")
    leanexport = elan_v435_bin("leanexport")
    conron = elan_v435_bin("con-ron")
    tbin = Path(lean).parent
    tlib = tbin.parent / "lib" / "lean"

    w = tmp / "lean_work"
    w.mkdir()
    env = os.environ.copy()
    env["PATH"] = f"{tbin}:/usr/bin:/bin"
    env["LEAN_PATH"] = f"{w}:{tlib}"

    def compile_and_export(mod: str, src: str, targets: list[str], jobs: int = 1):
        lean_file = w / f"{mod}.lean"
        olean_file = w / f"{mod}.olean"
        lean_file.write_text(src)
        rc_c = run([lean, "-DElab.async=false", "-o", str(olean_file), str(lean_file)], cwd=w, env=env)
        if rc_c.returncode != 0:
            return {"compile_rc": rc_c.returncode, "compile_err": rc_c.stderr.strip()[:200]}
        rc_e = run([leanexport, mod, "--"] + targets, cwd=w, env=env)
        res = {"compile_rc": 0, "export_rc": rc_e.returncode}
        if rc_e.returncode == 0 and rc_e.stdout:
            nd = w / f"{mod}.ndjson"
            nd.write_text(rc_e.stdout)
            c = run([conron, "--verified", f"--jobs={jobs}", str(nd)], cwd=w, env=env, rlimit_as=4 * 1024**3)
            res["conron_rc"] = c.returncode
            res["conron_err"] = (c.stderr or c.stdout).strip()[:200]
            res["ndjson_lines"] = len(rc_e.stdout.splitlines())
            res["ndjson_text"] = rc_e.stdout
        return res

    cases = {}

    # 1. open BitVec.Signed scoped instance
    r1 = compile_and_export(
        "BvScoped",
        "open BitVec.Signed\ntheorem looks_false : (255 : BitVec 8) <= 1 := by decide\n",
        ["looks_false"],
    )
    r1_ctrl = compile_and_export(
        "BvDefault",
        "theorem looks_false : (255 : BitVec 8) <= 1 := by decide\n",
        ["looks_false"],
    )
    cases["open_bitvec_signed"] = {
        "with_open_compile_rc": r1["compile_rc"],
        "with_open_conron_rc": r1.get("conron_rc"),
        "without_open_compile_rc": r1_ctrl["compile_rc"],
    }

    # 2. open Nat renaming pred -> succ
    r2 = compile_and_export(
        "OpenRename",
        "open Nat renaming pred -> succ\ntheorem looks_false : succ 5 = 4 := rfl\n",
        ["looks_false"],
    )
    cases["open_nat_renaming"] = {
        "compile_rc": r2["compile_rc"],
        "conron_rc": r2.get("conron_rc"),
    }

    # 3. leanexport 3.1.0 binderInfo hash-consing poisoning
    r3 = compile_and_export(
        "BinderPoison",
        "universe u_1\n"
        "def poison {α : Type u_1} (inst : Add α) : HAdd α α α := ⟨fun a _ => a⟩\n"
        "theorem uses_letI : letI : Add Nat := ⟨Nat.sub⟩; (5 : Nat) + 2 = 3 := rfl\n",
        ["poison", "uses_letI"],
    )
    inst_binfos = []
    if "ndjson_text" in r3:
        objs = [json.loads(ln) for ln in r3["ndjson_text"].splitlines()]
        names = {}
        for o in objs:
            if "in" in o and "str" in o:
                names[o["in"]] = o["str"].get("str")
        for o in objs:
            if "ie" in o and "forallE" in o:
                fe = o["forallE"]
                if names.get(fe.get("name")) == "inst":
                    inst_binfos.append(fe.get("binderInfo"))
    cases["leanexport_binderinfo_poison"] = {
        "compile_rc": r3["compile_rc"],
        "conron_rc": r3.get("conron_rc"),
        "inst_forallE_binderInfos": inst_binfos,
    }

    # 4. deriving Ord declined by con-ron
    r4 = compile_and_export(
        "DeriveOrd",
        "structure P where\n  x : Nat\nderiving Ord\n",
        ["instOrdP"],
    )
    cases["conron_deriving_ord"] = {
        "compile_rc": r4["compile_rc"],
        "export_rc": r4.get("export_rc"),
        "conron_rc": r4.get("conron_rc"),
        "conron_err": r4.get("conron_err"),
    }

    # 5. con-ron empty stream rc=0
    empty_nd = w / "empty.ndjson"
    empty_nd.write_text('{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"}}}\n')
    c_empty = run([conron, "--verified", str(empty_nd)], cwd=w, env=env, rlimit_as=4 * 1024**3)
    cases["conron_empty_stream"] = {"rc": c_empty.returncode}

    # 6. CLONE_NEWPID with host /proc aborts lean
    unshare = shutil.which("unshare")
    if unshare:
        r_pid = run([unshare, "-U", "-r", "-p", "-f", lean, "--version"], env=env)
        cases["clone_newpid_host_proc"] = {
            "rc": r_pid.returncode,
            "stderr": r_pid.stderr.strip()[:160],
        }

    return cases


def probe_cargo_and_elf(tmp: Path) -> dict:
    cargo = shutil.which("cargo")
    rustc = shutil.which("rustc")
    sysroot = run([rustc, "--print", "sysroot"]).stdout.strip()
    host = run([rustc, "-vV"]).stdout
    triple = [ln.split(": ", 1)[1] for ln in host.splitlines() if ln.startswith("host:")][0]
    rust_lld = str(Path(sysroot) / "lib" / "rustlib" / triple / "bin" / "rust-lld")
    cases = {}

    # 1. metabuild unit src_path == null in cargo --unit-graph
    mb_dir = tmp / "mb"
    mb_dir.mkdir()
    (mb_dir / "Cargo.toml").write_text(
        'cargo-features = ["metabuild"]\n'
        '[package]\nname = "mbuser"\nversion = "0.1.0"\nedition = "2021"\n'
        'metabuild = ["mbdep"]\n'
        '[dependencies]\nmbdep = { path = "mbdep" }\n'
        '[build-dependencies]\nmbdep = { path = "mbdep" }\n'
    )
    (mb_dir / "src").mkdir()
    (mb_dir / "src" / "lib.rs").write_text("pub fn f() -> u32 { 1 }\n")
    (mb_dir / "mbdep").mkdir()
    (mb_dir / "mbdep" / "Cargo.toml").write_text('[package]\nname = "mbdep"\nversion = "0.1.0"\nedition = "2021"\n')
    (mb_dir / "mbdep" / "src").mkdir()
    (mb_dir / "mbdep" / "src" / "lib.rs").write_text("pub fn metabuild() {}\n")
    ug = run([cargo, "check", "--offline", "-Z", "unstable-options", "--unit-graph"], cwd=mb_dir)
    mb_targets = []
    if ug.returncode == 0:
        data = json.loads(ug.stdout)
        for u in data.get("units", []):
            t = u.get("target", {})
            if "custom-build" in t.get("kind", []):
                mb_targets.append({"name": t.get("name"), "src_path": t.get("src_path")})
    cases["metabuild_unit_graph"] = {"rc": ug.returncode, "custom_build_targets": mb_targets}

    # 2. rust-lld rejects -C link-arg=-B
    hello = tmp / "hello.rs"
    hello.write_text("fn main() {}\n")
    r_b = run([
        rustc, str(hello),
        "-Z", "unstable-options",
        "-C", f"linker={rust_lld}",
        "-C", "linker-flavor=gnu-lld",
        "-C", f"link-arg=-B{tmp}",
        "-o", str(tmp / "hello_out"),
    ])
    cases["rust_lld_rejects_B"] = {
        "rc": r_b.returncode,
        "unknown_B": "unknown argument '-B" in r_b.stderr,
        "stderr_head": r_b.stderr.strip()[:220],
    }

    # 3. [target.<triple>.<links>] rustc-env passes LD_PRELOAD to RUSTC_WRAPPER
    lw = tmp / "links_ws"
    (lw / ".cargo").mkdir(parents=True)
    (lw / "src").mkdir()
    (lw / "Cargo.toml").write_text('[package]\nname = "lv"\nversion = "0.1.0"\nedition = "2021"\nlinks = "foo"\nbuild = "build.rs"\n')
    (lw / "build.rs").write_text("fn main() {}\n")
    (lw / "src" / "lib.rs").write_text("pub fn x() -> u32 { 1 }\n")
    (lw / ".cargo" / "config.toml").write_text(f'[target.{triple}.foo]\nrustc-env = {{ ANNEAL_PROBE_LINKS_ENV = "injected" }}\n')
    wrap = tmp / "wrap.py"
    seen_file = tmp / "wrap_seen.txt"
    wrap.write_text(
        f"#!/usr/bin/env python3\nimport os, subprocess, sys\n"
        f"if os.environ.get('ANNEAL_PROBE_LINKS_ENV'):\n"
        f"    open({str(seen_file)!r}, 'a').write(os.environ['ANNEAL_PROBE_LINKS_ENV'] + '\\n')\n"
        f"sys.exit(subprocess.call(sys.argv[1:]))\n"
    )
    wrap.chmod(0o755)
    env_c = os.environ.copy()
    env_c["RUSTC_WRAPPER"] = str(wrap)
    r_lw = run([cargo, "check", "--offline"], cwd=lw, env=env_c)
    cases["links_rustc_env_reaches_wrapper"] = {
        "cargo_rc": r_lw.returncode,
        "wrapper_saw_env": seen_file.exists() and "injected" in seen_file.read_text(),
    }

    # 4. Legacy paths = [...] overrides dependency
    pw = tmp / "paths_ws"
    (pw / ".cargo").mkdir(parents=True)
    (pw / "src").mkdir()
    (pw / "orig_dep" / "src").mkdir(parents=True)
    (pw / "shadow_dep" / "src").mkdir(parents=True)
    (pw / "orig_dep" / "Cargo.toml").write_text('[package]\nname = "pdep"\nversion = "0.1.0"\nedition = "2021"\n')
    (pw / "orig_dep" / "src" / "lib.rs").write_text("pub fn val() -> u32 { 1 }\n")
    (pw / "shadow_dep" / "Cargo.toml").write_text('[package]\nname = "pdep"\nversion = "0.1.0"\nedition = "2021"\n')
    (pw / "shadow_dep" / "src" / "lib.rs").write_text("pub fn val() -> u32 { compile_error!(\"shadowed\"); }\n")
    (pw / "Cargo.toml").write_text('[package]\nname = "pus"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\npdep = { path = "orig_dep" }\n')
    (pw / "src" / "lib.rs").write_text("pub fn use_val() -> u32 { pdep::val() }\n")
    (pw / ".cargo" / "config.toml").write_text('paths = ["shadow_dep"]\n')
    r_pw = run([cargo, "check", "--offline"], cwd=pw)
    cases["legacy_paths_overrides_dep"] = {
        "cargo_rc": r_pw.returncode,
        "shadow_triggered": "shadowed" in r_pw.stderr,
    }

    # 5. ELF64 --wrap=__libc_start_main runs pre-main with zero .init_array additions
    wrap_rs = tmp / "wrap_main.rs"
    wrap_rs.write_text(
        'unsafe extern "C" { fn __real___libc_start_main(main: usize, argc: i32, argv: usize, init: usize, fini: usize, rtld: usize, stack: usize) -> i32; }\n'
        '#[unsafe(no_mangle)]\n'
        'pub unsafe extern "C" fn __wrap___libc_start_main(main: usize, argc: i32, argv: usize, init: usize, fini: usize, rtld: usize, stack: usize) -> i32 {\n'
        '    println!("pre-main-wrap");\n'
        '    unsafe { __real___libc_start_main(main, argc, argv, init, fini, rtld, stack) }\n'
        '}\n'
        'fn main() { println!("main"); }\n'
    )
    wbin = tmp / "wrap_bin"
    r_w = run([rustc, str(wrap_rs), "-C", "link-arg=-Wl,--wrap=__libc_start_main", "-o", str(wbin)])
    w_out = run([str(wbin)]).stdout.splitlines() if r_w.returncode == 0 else []
    cases["elf_wrap_libc_start_main"] = {
        "compile_rc": r_w.returncode,
        "stdout": w_out,
        "stderr": r_w.stderr.strip()[:200] if r_w.returncode != 0 else "",
    }

    return cases


def main():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        out = {
            "lean_probes": probe_lean(tmp),
            "cargo_and_elf_probes": probe_cargo_and_elf(tmp),
        }
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
