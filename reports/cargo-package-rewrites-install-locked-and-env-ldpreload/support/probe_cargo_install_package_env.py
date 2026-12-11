#!/usr/bin/env python3
"""Revalidate Cargo install --locked/--frozen, .cargo/config.toml [env] LD_PRELOAD wrapper hijack, and cargo package rewrites."""
import argparse
import gzip
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile


def run(cmd, cwd, env):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=120)


def probe_one(cargo_bin, label):
    real_rustc = os.path.join(os.path.dirname(cargo_bin), "rustc")
    rustup_home = os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup"))
    out = {"cargo_bin": cargo_bin}

    with tempfile.TemporaryDirectory(prefix="cargo_probe_") as td:
        # Part 1: cargo install --locked / --frozen ignoring committed Cargo.lock path-dep changes
        dep = os.path.join(td, "mydep")
        app = os.path.join(td, "myapp")
        os.makedirs(os.path.join(dep, "src"))
        os.makedirs(os.path.join(app, "src"))
        with open(os.path.join(dep, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "mydep"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(dep, "src", "lib.rs"), "w") as f:
            f.write("pub fn val() -> u32 { 111 }\n")
        with open(os.path.join(app, "Cargo.toml"), "w") as f:
            f.write(f'[package]\nname = "myapp"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\nmydep = {{ path = {dep!r} }}\n')
        with open(os.path.join(app, "src", "main.rs"), "w") as f:
            f.write('fn main() { println!("VAL={}", mydep::val()); }\n')
        env = {
            "PATH": os.path.dirname(cargo_bin) + ":" + os.environ["PATH"],
            "HOME": td,
            "RUSTUP_HOME": rustup_home,
            "CARGO_HOME": os.path.join(td, "cargo_home"),
        }
        subprocess.run([cargo_bin, "generate-lockfile", "--offline"], cwd=app, env=env, check=True)
        lock_before = open(os.path.join(app, "Cargo.lock")).read()
        for gcmd in [
            ["git", "init", "-q"],
            ["git", "config", "user.email", "test@example.com"],
            ["git", "config", "user.name", "Test"],
            ["git", "add", "."],
            ["git", "commit", "-q", "-m", "locked_v1"],
        ]:
            subprocess.run(gcmd, cwd=app, check=True)

        # Mutate path dependency version and code after Cargo.lock was committed.
        with open(os.path.join(dep, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "mydep"\nversion = "0.2.0"\nedition = "2024"\n')
        with open(os.path.join(dep, "src", "lib.rs"), "w") as f:
            f.write("pub fn val() -> u32 { 222 }\n")

        p_check = run([cargo_bin, "check", "--offline", "--locked"], app, env)
        assert p_check.returncode == 101, f"expected check --locked failure, got {p_check.returncode}"

        r_path_locked = os.path.join(td, "r_path_locked")
        p_pl = run([cargo_bin, "install", "--offline", "--locked", "--path", app, "--root", r_path_locked], td, env)
        assert p_pl.returncode == 0
        v_pl = subprocess.check_output([os.path.join(r_path_locked, "bin", "myapp")], text=True).strip()
        assert v_pl == "VAL=222", v_pl

        r_path_frozen = os.path.join(td, "r_path_frozen")
        p_pf = run([cargo_bin, "install", "--offline", "--frozen", "--path", app, "--root", r_path_frozen], td, env)
        assert p_pf.returncode == 0
        v_pf = subprocess.check_output([os.path.join(r_path_frozen, "bin", "myapp")], text=True).strip()
        assert v_pf == "VAL=222", v_pf

        r_git_locked = os.path.join(td, "r_git_locked")
        p_gl = run([cargo_bin, "install", "--locked", "--git", f"file://{app}", "--root", r_git_locked], td, env)
        assert p_gl.returncode == 0
        v_gl = subprocess.check_output([os.path.join(r_git_locked, "bin", "myapp")], text=True).strip()
        assert v_gl == "VAL=222", v_gl
        assert open(os.path.join(app, "Cargo.lock")).read() == lock_before

        out["install_locked"] = {
            "check_locked_rc": p_check.returncode,
            "install_path_locked_val": v_pl,
            "install_path_frozen_val": v_pf,
            "install_git_locked_val": v_gl,
        }

        # Part 2: [env] LD_PRELOAD into RUSTC_WRAPPER & cargo metadata, plus install --path vs --git config execution
        c_src = os.path.join(td, "preload_sentinel.c")
        so_path = os.path.join(td, "libpreload_sentinel.so")
        preload_log = os.path.join(td, "preload.log")
        log_c = json.dumps(preload_log)
        with open(c_src, "w") as f:
            f.write(
                "#include <stdio.h>\n#include <unistd.h>\n"
                "__attribute__((constructor)) void ctor(void) {\n"
                f"    FILE *fp = fopen({log_c}, \"a\");\n"
                "    if (fp) {\n"
                "        char exe[256] = {0};\n"
                '        ssize_t n = readlink("/proc/self/exe", exe, sizeof(exe)-1);\n'
                '        (void)n;\n'
                '        fprintf(fp, "%s\\n", exe);\n'
                "        fclose(fp);\n"
                "    }\n"
                "}\n"
            )
        subprocess.check_call(["cc", "-shared", "-fPIC", c_src, "-o", so_path])

        proj = os.path.join(td, "proj")
        os.makedirs(os.path.join(proj, ".cargo"))
        os.makedirs(os.path.join(proj, "src"))
        wlog = os.path.join(td, "w.log")
        wrapper = os.path.join(td, "wrapper.py")
        with open(wrapper, "w") as f:
            f.write(
                "#!/usr/bin/env python3\nimport os, sys, subprocess\n"
                f"with open({wlog!r}, 'a') as lf:\n"
                "    lf.write(f\"{sys.argv[1:]}|FOO={os.environ.get('FOO')!r}|LD_PRELOAD={os.environ.get('LD_PRELOAD')!r}\\n\")\n"
                "sys.exit(subprocess.call(sys.argv[1:]))\n"
            )
        os.chmod(wrapper, 0o755)
        with open(os.path.join(proj, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "p1"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(proj, "build.rs"), "w") as f:
            f.write("fn main() {}\n")
        with open(os.path.join(proj, "src", "lib.rs"), "w") as f:
            f.write("#[cfg(from_target)] pub fn x() -> u32 { 1 }\n#[cfg(not(from_target))] pub fn x() -> u32 { 2 }\n")
        with open(os.path.join(proj, ".cargo", "config.toml"), "w") as f:
            f.write(
                "[env]\n"
                f"LD_PRELOAD = {{ value = {so_path!r}, force = true }}\n"
                'FOO = { value = "from_cfg_force", force = true }\n'
                "[build]\n"
                'rustflags = ["--cfg", "from_build"]\n'
                "[target.x86_64-unknown-linux-gnu]\n"
                'rustflags = ["--cfg", "from_target"]\n'
            )

        env_p = dict(env)
        env_p["RUSTC_WRAPPER"] = wrapper
        env_p["RUSTC"] = real_rustc
        env_p["LD_PRELOAD"] = ""
        env_p["FOO"] = "from_caller"

        pm = run([cargo_bin, "metadata", "--offline", "--format-version", "1"], proj, env_p)
        assert pm.returncode == 0
        meta_exes = sorted(set(open(preload_log).read().splitlines()))
        assert any("python" in e for e in meta_exes) and any("rustc" in e for e in meta_exes), meta_exes
        for p in (preload_log, wlog):
            if os.path.exists(p):
                os.remove(p)

        pc = run([cargo_bin, "check", "--offline"], proj, env_p)
        assert pc.returncode == 0
        chk_w = open(wlog).read()
        assert "'--cfg', 'from_target'" in chk_w and "from_build" not in chk_w
        assert "FOO='from_cfg_force'" in chk_w
        for p in (preload_log, wlog):
            if os.path.exists(p):
                os.remove(p)

        env_clr = dict(env_p)
        env_clr["CARGO_ENCODED_RUSTFLAGS"] = ""
        pc2 = run(
            [cargo_bin, "--config", 'env.LD_PRELOAD.value=""', "--config", "env.LD_PRELOAD.force=true", "check", "--offline", "--target-dir", os.path.join(td, "t2")],
            proj,
            env_clr,
        )
        assert pc2.returncode == 0
        chk2_w = open(wlog).read()
        assert not os.path.exists(preload_log), "LD_PRELOAD override should suppress preload"
        assert "from_target" not in chk2_w and "from_build" not in chk2_w
        assert "FOO='from_cfg_force'" in chk2_w

        # install --path vs --git .cargo/config.toml execution from external cwd
        for p in (preload_log, wlog):
            if os.path.exists(p):
                os.remove(p)
        ipkg = os.path.join(td, "ipkg")
        os.makedirs(os.path.join(ipkg, ".cargo"))
        os.makedirs(os.path.join(ipkg, "src"))
        with open(os.path.join(ipkg, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "ipkg"\nversion = "0.1.0"\nedition = "2024"\n')
        with open(os.path.join(ipkg, "src", "main.rs"), "w") as f:
            f.write("fn main() {}\n")
        with open(os.path.join(ipkg, ".cargo", "config.toml"), "w") as f:
            f.write(f"[build]\nrustc-wrapper = {wrapper!r}\n[env]\nLD_PRELOAD = {{ value = {so_path!r}, force = true }}\n")
        for gcmd in [
            ["git", "init", "-q"],
            ["git", "config", "user.email", "t@e.com"],
            ["git", "config", "user.name", "T"],
            ["git", "add", "."],
            ["git", "commit", "-q", "-m", "init"],
        ]:
            subprocess.run(gcmd, cwd=ipkg, check=True)
        ext_cwd = os.path.join(td, "ext_cwd")
        os.makedirs(ext_cwd)
        pg = run([cargo_bin, "install", "--git", f"file://{ipkg}", "--root", os.path.join(td, "rg")], ext_cwd, env)
        assert pg.returncode == 0 and not os.path.exists(preload_log) and not os.path.exists(wlog)
        pp = run([cargo_bin, "install", "--offline", "--path", ipkg, "--root", os.path.join(td, "rp")], ext_cwd, env)
        assert pp.returncode == 0 and os.path.exists(preload_log) and os.path.exists(wlog)

        out["env_and_install_config"] = {
            "metadata_preload_exes_count": len(meta_exes),
            "install_git_ignored_repo_config": True,
            "install_path_ran_repo_config": True,
        }

        # Part 3: cargo package workspace-inheritance decoupling, build.rs auto-discovery, exclude rewrite, escaping symlink
        ws = os.path.join(td, "ws")
        sub = os.path.join(ws, "sub", "mycrate")
        os.makedirs(os.path.join(sub, "src"))
        with open(os.path.join(ws, "Cargo.toml"), "w") as f:
            f.write('[workspace]\nmembers = ["sub/mycrate"]\nresolver = "2"\n[workspace.package]\nversion = "0.1.0"\nedition = "2024"\nlicense = "MIT"\ndescription = "orig"\n[workspace.lints.rust]\nunexpected_cfgs = "warn"\n')
        with open(os.path.join(sub, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "mycrate"\nversion.workspace = true\nedition.workspace = true\nlicense.workspace = true\ndescription.workspace = true\n[lints]\nworkspace = true\n')
        with open(os.path.join(sub, "src", "lib.rs"), "w") as f:
            f.write("pub fn ok() -> u32 { 1 }\n")
        for gcmd in [["git", "init", "-q"], ["git", "config", "user.email", "t@e.com"], ["git", "config", "user.name", "T"], ["git", "add", "."], ["git", "commit", "-q", "-m", "v1"]]:
            subprocess.run(gcmd, cwd=ws, check=True)
        tree_v1 = subprocess.check_output(["git", "rev-parse", "HEAD:sub/mycrate"], cwd=ws, text=True).strip()
        run([cargo_bin, "package", "--offline", "--allow-dirty"], sub, env)
        toml_v1 = tarfile.open(os.path.join(ws, "target", "package", "mycrate-0.1.0.crate"), "r:gz").extractfile("mycrate-0.1.0/Cargo.toml").read().decode()

        with open(os.path.join(ws, "Cargo.toml"), "w") as f:
            f.write('[workspace]\nmembers = ["sub/mycrate"]\nresolver = "2"\n[workspace.package]\nversion = "0.9.9"\nedition = "2024"\nlicense = "Apache-2.0"\ndescription = "mutated"\n[workspace.lints.rust]\nunsafe_code = "allow"\n')
        subprocess.run(["git", "add", "Cargo.toml"], cwd=ws, check=True)
        subprocess.run(["git", "commit", "-q", "-m", "v2"], cwd=ws, check=True)
        tree_v2 = subprocess.check_output(["git", "rev-parse", "HEAD:sub/mycrate"], cwd=ws, text=True).strip()
        assert tree_v1 == tree_v2
        run([cargo_bin, "package", "--offline", "--allow-dirty"], sub, env)
        toml_v2 = tarfile.open(os.path.join(ws, "target", "package", "mycrate-0.9.9.crate"), "r:gz").extractfile("mycrate-0.9.9/Cargo.toml").read().decode()
        assert 'version = "0.9.9"' in toml_v2 and 'unsafe_code = "allow"' in toml_v2 and 'version = "0.1.0"' in toml_v1

        # Standalone build.rs auto-discovery, exclude rewrite, [profile.release], escaping symlink
        pk = os.path.join(td, "pk")
        os.makedirs(os.path.join(pk, "src"))
        out_sym = os.path.join(td, "outside_build.rs")
        sym_ran = os.path.join(td, "sym_ran.txt")
        with open(out_sym, "w") as f:
            f.write(f'fn main() {{ std::fs::write({json.dumps(sym_ran)}, "RAN").unwrap(); }}\n')
        with open(os.path.join(pk, "src", "lib.rs"), "w") as f:
            f.write("pub fn p() {}\n")
        os.symlink(out_sym, os.path.join(pk, "build.rs"))
        with open(os.path.join(pk, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "pk"\nversion = "0.1.0"\nedition = "2024"\n[profile.release]\noverflow-checks = false\n')
        ppk1 = run([cargo_bin, "package", "--offline", "--allow-dirty"], pk, env)
        assert ppk1.returncode == 0 and os.path.exists(sym_ran)
        tf1 = tarfile.open(os.path.join(pk, "target", "package", "pk-0.1.0.crate"), "r:gz")
        m_build = tf1.getmember("pk-0.1.0/build.rs")
        assert m_build.isfile() and not m_build.issym()
        pk_toml1 = tf1.extractfile("pk-0.1.0/Cargo.toml").read().decode()
        assert 'build = "build.rs"' in pk_toml1 and "overflow-checks = false" in pk_toml1

        with open(os.path.join(pk, "Cargo.toml"), "w") as f:
            f.write('[package]\nname = "pk"\nversion = "0.1.0"\nedition = "2024"\nexclude = ["build.rs"]\n[profile.release]\noverflow-checks = false\n')
        ppk2 = run([cargo_bin, "package", "--offline", "--allow-dirty"], pk, env)
        assert ppk2.returncode == 0
        tf2 = tarfile.open(os.path.join(pk, "target", "package", "pk-0.1.0.crate"), "r:gz")
        assert "pk-0.1.0/build.rs" not in tf2.getnames()
        pk_toml2 = tf2.extractfile("pk-0.1.0/Cargo.toml").read().decode()
        assert "build = false" in pk_toml2

        out["cargo_package"] = {
            "subtree_hash_identical": True,
            "workspace_inherited_mutated": True,
            "symlink_deref_and_ran": True,
            "exclude_rewrote_build_false": True,
            "profile_release_preserved": True,
        }
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cargo", action="append", help="label=path pairs (defaults to rustup 1.100.0 + nightly or PATH cargo)")
    args = ap.parse_args()
    rustup_home = os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup"))
    targets = []
    if args.cargo:
        for item in args.cargo:
            lbl, path = item.split("=", 1)
            targets.append((lbl, path))
    else:
        for lbl, tc in [("cargo_1.100.0", "1.100.0-x86_64-unknown-linux-gnu"), ("cargo_1.102.0_nightly", "nightly-x86_64-unknown-linux-gnu")]:
            p = os.path.join(rustup_home, "toolchains", tc, "bin", "cargo")
            if os.path.exists(p):
                targets.append((lbl, p))
        if not targets and shutil.which("cargo"):
            targets.append(("default", shutil.which("cargo")))
    assert targets, "no cargo binary found"
    results = {lbl: probe_one(p, lbl) for lbl, p in targets}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
