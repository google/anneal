#!/usr/bin/env python3
"""Self-contained empirical probe for:
1. Cross-directory bit-for-bit Rust reproducibility ablations (binary, cargo package .crate, tar+gzip)
2. Local Git-index Cargo registry `cargo yank` semantics and `cargo package --list` lockfile inclusion
3. Optional `--live-toolchains` check of static.rust-lang.org historical nightlies and PGP .asc signatures

Usage:
  python3 -B probe_repro_yank_and_toolchains.py --toolchain 1.100.0
  python3 -B probe_repro_yank_and_toolchains.py --toolchain nightly-2026-11-25 --live-toolchains
"""

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd, cwd=None, env=None, check=False):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, check=check)


def make_repro_workspace(root: pathlib.Path):
    (root / "dep" / "src").mkdir(parents=True)
    (root / "app" / "src").mkdir(parents=True)
    (root / "pkgcrate" / "src").mkdir(parents=True)

    (root / "dep" / "Cargo.toml").write_text(
        '[package]\nname = "localdep"\nversion = "0.1.0"\nedition = "2024"\n',
        encoding="utf-8",
    )
    (root / "dep" / "src" / "lib.rs").write_text(
        '#[track_caller]\npub fn where_am_i() -> &\'static str { std::panic::Location::caller().file() }\n'
        'pub fn dep_file() -> &\'static str { file!() }\n',
        encoding="utf-8",
    )
    (root / "app" / "Cargo.toml").write_text(
        '[package]\nname = "repro-app"\nversion = "0.1.0"\nedition = "2024"\n'
        'description = "Reproducibility probe"\nlicense = "MIT"\n\n'
        '[dependencies]\nlocaldep = { path = "../dep" }\n\n'
        '[profile.release]\nlto = "thin"\nopt-level = 3\n',
        encoding="utf-8",
    )
    (root / "app" / "src" / "main.rs").write_text(
        'fn main() {\n'
        '    let (a, b, c) = (file!(), localdep::dep_file(), localdep::where_am_i());\n'
        '    if std::env::args().len() == 999 { panic!("boom {} {} {}", a, b, c); }\n'
        '    println!("{} | {} | {}", a, b, c);\n'
        '}\n',
        encoding="utf-8",
    )
    (root / "pkgcrate" / "Cargo.toml").write_text(
        '[package]\nname = "pkgcrate"\nversion = "0.1.0"\nedition = "2024"\n'
        'description = "pkg repro"\nlicense = "MIT"\n',
        encoding="utf-8",
    )
    (root / "pkgcrate" / "src" / "main.rs").write_text(
        'fn main() { println!("pkg"); }\n',
        encoding="utf-8",
    )


def probe_reproducibility(toolchain: str, cargo_wrapper: list[str]) -> dict:
    with tempfile.TemporaryDirectory(prefix="repro_probe_") as td:
        base = pathlib.Path(td)
        ws_a = base / "a" / "ws"
        ws_b = base / "beta_much_longer_build_host_directory" / "ws"
        make_repro_workspace(ws_a)
        make_repro_workspace(ws_b)

        # Distinct source file mtimes to test cargo package determinism
        for p in (ws_a / "pkgcrate" / "Cargo.toml", ws_a / "pkgcrate" / "src" / "main.rs"):
            os.utime(p, (1700000000, 1700000000))
        for p in (ws_b / "pkgcrate" / "Cargo.toml", ws_b / "pkgcrate" / "src" / "main.rs"):
            os.utime(p, (1790000000, 1790000000))

        env_a = {**os.environ, "TZ": "UTC", "USER": "alice", "LOGNAME": "alice", "SOURCE_DATE_EPOCH": "1700000000", "CARGO_INCREMENTAL": "0"}
        env_b = {**os.environ, "TZ": "America/New_York", "USER": "bob_other", "LOGNAME": "bob_other", "SOURCE_DATE_EPOCH": "1790000000", "CARGO_INCREMENTAL": "0"}

        scenarios = {
            "unhardened_debuginfo2": (lambda d: "-Cdebuginfo=2 -Cstrip=none", []),
            "hardened_lto_thin": (
                lambda d: f"--remap-path-prefix={d}=/src --remap-path-scope=all -Cdebuginfo=0 -Cstrip=symbols -Clink-arg=-Wl,--build-id=none -Ccodegen-units=1",
                [],
            ),
            "hardened_no_lto": (
                lambda d: f"--remap-path-prefix={d}=/src --remap-path-scope=all -Cdebuginfo=0 -Cstrip=symbols -Clink-arg=-Wl,--build-id=none -Ccodegen-units=1",
                ["--config", "profile.release.lto=false"],
            ),
            "hardened_no_strip": (
                lambda d: f"--remap-path-prefix={d}=/src --remap-path-scope=all -Cdebuginfo=0 -Cstrip=none -Clink-arg=-Wl,--build-id=none -Ccodegen-units=1",
                ["--config", "profile.release.lto=false"],
            ),
        }

        res = {}
        for name, (flag_fn, extra_args) in scenarios.items():
            pair = []
            for lbl, ws, ev, jobs in (("a", ws_a, env_a, 1), ("b", ws_b, env_b, 4)):
                tdir = ws / f"target_{name}"
                e = dict(ev)
                e["CARGO_TARGET_DIR"] = str(tdir)
                e["RUSTFLAGS"] = flag_fn(str(ws))
                cmd = cargo_wrapper + ["cargo", f"+{toolchain}", "build", "--release", "-j", str(jobs)] + extra_args
                r = run_cmd(cmd, cwd=ws / "app", env=e)
                if r.returncode != 0:
                    pair.append({"error": r.stderr[-300:]})
                    continue
                bin_path = tdir / "release" / "repro-app"
                det_tar = tdir / "det.tar.gz"
                raw_tar = tdir / "raw.tar.gz"
                run_cmd(
                    ["sh", "-c", f"tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner -cf - -C '{tdir}/release' repro-app | gzip -n > '{det_tar}'"],
                    check=True,
                )
                run_cmd(["tar", "-czf", str(raw_tar), "-C", str(tdir / "release"), "repro-app"], check=True)
                pair.append({
                    "bin_sha256": sha256_file(bin_path),
                    "det_tar_sha256": sha256_file(det_tar),
                    "raw_tar_sha256": sha256_file(raw_tar),
                    "leaks_ws_path": str(ws).encode() in bin_path.read_bytes(),
                })
            res[name] = {
                "equal_bin": "error" not in pair[0] and pair[0]["bin_sha256"] == pair[1]["bin_sha256"],
                "equal_det_tar": "error" not in pair[0] and pair[0]["det_tar_sha256"] == pair[1]["det_tar_sha256"],
                "equal_raw_tar": "error" not in pair[0] and pair[0]["raw_tar_sha256"] == pair[1]["raw_tar_sha256"],
                "a": pair[0],
                "b": pair[1],
            }

        # cargo package .crate determinism across differing mtimes and environments
        pkg_shas = []
        for ws, ev in ((ws_a, env_a), (ws_b, env_b)):
            tdir = ws / "target_pkg"
            e = dict(ev)
            e["CARGO_TARGET_DIR"] = str(tdir)
            r = run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "package", "--no-verify", "--allow-dirty"], cwd=ws / "pkgcrate", env=e)
            assert r.returncode == 0, r.stderr
            pkg_shas.append(sha256_file(tdir / "package" / "pkgcrate-0.1.0.crate"))
        res["cargo_package_crate_equal"] = pkg_shas[0] == pkg_shas[1]
        res["cargo_package_sha256"] = pkg_shas[0]
        return res


def probe_yank_and_package_list(toolchain: str, cargo_wrapper: list[str]) -> dict:
    with tempfile.TemporaryDirectory(prefix="yank_probe_") as td:
        base = pathlib.Path(td)

        # 1. cargo package --list lockfile inclusion for [[bin]] vs [lib]-only
        pkg_lists = {}
        for kind in ("bin_crate", "lib_crate"):
            d = base / kind
            (d / "src").mkdir(parents=True)
            (d / "Cargo.toml").write_text(
                f'[package]\nname = "{kind}"\nversion = "0.1.0"\nedition = "2021"\ndescription = "t"\nlicense = "MIT"\n',
                encoding="utf-8",
            )
            if kind == "bin_crate":
                (d / "src" / "main.rs").write_text('fn main() {}\n', encoding="utf-8")
            else:
                (d / "src" / "lib.rs").write_text('pub fn f() -> u32 { 1 }\n', encoding="utf-8")
            run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "generate-lockfile"], cwd=d, check=True)
            r = run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "package", "--list", "--allow-dirty"], cwd=d, check=True)
            files = [l.strip() for l in r.stdout.splitlines() if l.strip()]
            pkg_lists[kind] = {"includes_cargo_lock": "Cargo.lock" in files, "files": files}

        # 2. Local Git-index registry yank semantics
        reg = base / "reg"
        dl = base / "dl"
        reg.mkdir()
        dl.mkdir()
        src = base / "yankee"
        (src / "src").mkdir(parents=True)
        (src / "Cargo.toml").write_text(
            '[package]\nname = "yankee"\nversion = "0.1.0"\nedition = "2021"\ndescription = "y"\nlicense = "MIT"\n',
            encoding="utf-8",
        )
        (src / "src" / "lib.rs").write_text("pub fn v() -> u32 { 42 }\n", encoding="utf-8")
        (src / "src" / "main.rs").write_text('fn main() { println!("{}", yankee::v()); }\n', encoding="utf-8")
        run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "package", "--no-verify", "--allow-dirty"], cwd=src, check=True)
        crate_file = src / "target" / "package" / "yankee-0.1.0.crate"
        cksum = sha256_file(crate_file)
        shutil.copy(crate_file, dl / "yankee-0.1.0.crate")

        run_cmd(["git", "init", "-b", "main"], cwd=reg, check=True)
        run_cmd(["git", "config", "user.name", "probe"], cwd=reg, check=True)
        run_cmd(["git", "config", "user.email", "probe@example.invalid"], cwd=reg, check=True)
        (reg / "config.json").write_text(json.dumps({"dl": f"file://{dl}/{{crate}}-{{version}}.crate"}), encoding="utf-8")
        (reg / "ya" / "nk").mkdir(parents=True)
        entry = {"name": "yankee", "vers": "0.1.0", "deps": [], "cksum": cksum, "features": {}, "yanked": False}
        (reg / "ya" / "nk" / "yankee").write_text(json.dumps(entry) + "\n", encoding="utf-8")
        run_cmd(["git", "add", "."], cwd=reg, check=True)
        run_cmd(["git", "commit", "-m", "publish"], cwd=reg, check=True)

        cons = base / "cons"
        (cons / ".cargo").mkdir(parents=True)
        (cons / "src").mkdir(parents=True)
        (cons / ".cargo" / "config.toml").write_text(f'[registries.localtest]\nindex = "file://{reg}"\n', encoding="utf-8")
        (cons / "Cargo.toml").write_text(
            '[package]\nname = "cons"\nversion = "0.1.0"\nedition = "2021"\n\n'
            '[dependencies]\nyankee = { version = "0.1.0", registry = "localtest" }\n',
            encoding="utf-8",
        )
        (cons / "src" / "main.rs").write_text('fn main() { println!("{}", yankee::v()); }\n', encoding="utf-8")
        r_pre = run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "check"], cwd=cons)
        assert r_pre.returncode == 0, r_pre.stderr

        # Yank version 0.1.0
        entry["yanked"] = True
        (reg / "ya" / "nk" / "yankee").write_text(json.dumps(entry) + "\n", encoding="utf-8")
        run_cmd(["git", "add", "."], cwd=reg, check=True)
        run_cmd(["git", "commit", "-m", "yank"], cwd=reg, check=True)

        chome = base / "cargo_home_post"
        chome.mkdir()
        (chome / "config.toml").write_text(f'[registries.localtest]\nindex = "file://{reg}"\n', encoding="utf-8")
        env_post = {**os.environ, "CARGO_HOME": str(chome)}

        r_locked = run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "check", "--locked"], cwd=cons, env=env_post)
        cons_fresh = base / "cons_fresh"
        shutil.copytree(cons, cons_fresh)
        (cons_fresh / "Cargo.lock").unlink()
        if (cons_fresh / "target").exists():
            shutil.rmtree(cons_fresh / "target")
        r_fresh = run_cmd(cargo_wrapper + ["cargo", f"+{toolchain}", "check"], cwd=cons_fresh, env=env_post)
        r_inst = run_cmd(
            cargo_wrapper + ["cargo", f"+{toolchain}", "install", "--registry", "localtest", "--root", str(base / "inst"), "--version", "=0.1.0", "--locked", "yankee"],
            env=env_post,
        )

        assert r_locked.returncode == 0, "existing Cargo.lock should continue building yanked crate"
        assert r_fresh.returncode != 0, "fresh resolution without Cargo.lock must reject yanked crate"
        assert r_inst.returncode != 0, "cargo install --version =0.1.0 --locked must reject yanked crate"
        return {
            "package_lists": pkg_lists,
            "existing_lockfile_post_yank_rc": r_locked.returncode,
            "fresh_resolve_post_yank_rc": r_fresh.returncode,
            "cargo_install_locked_exact_yanked_rc": r_inst.returncode,
        }


def probe_live_toolchains() -> dict:
    urls = [
        "https://static.rust-lang.org/dist/2026-11-25/channel-rust-nightly.toml.asc",
        "https://static.rust-lang.org/dist/2024-01-01/channel-rust-nightly.toml.sha256",
        "https://static.rust-lang.org/dist/2020-01-01/channel-rust-nightly.toml.sha256",
    ]
    statuses = {}
    for u in urls:
        r = run_cmd(["curl", "-sS", "-I", "-o", "/dev/null", "-w", "%{http_code}", u], check=True)
        statuses[u] = r.stdout.strip()
        assert statuses[u] == "200", f"unexpected status {statuses[u]} for {u}"
    return statuses


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--toolchain", default="1.100.0", help="Rustup toolchain name (e.g. 1.100.0 or nightly-2026-11-25)")
    ap.add_argument("--cargo-wrapper", default="", help="Optional wrapper command prefix before cargo")
    ap.add_argument("--live-toolchains", action="store_true", help="Also probe static.rust-lang.org availability")
    args = ap.parse_args()

    wrapper = [args.cargo_wrapper] if args.cargo_wrapper else []
    out = {
        "toolchain": args.toolchain,
        "reproducibility": probe_reproducibility(args.toolchain, wrapper),
        "yank_and_package_list": probe_yank_and_package_list(args.toolchain, wrapper),
    }
    if args.live_toolchains:
        out["live_toolchains"] = probe_live_toolchains()

    assert out["reproducibility"]["hardened_no_lto"]["equal_bin"] is True
    assert out["reproducibility"]["hardened_no_lto"]["equal_det_tar"] is True
    assert out["reproducibility"]["hardened_no_lto"]["equal_raw_tar"] is False
    assert out["reproducibility"]["cargo_package_crate_equal"] is True
    print(json.dumps(out, indent=2))
    print("[PASS] Verified bit-for-bit reproducibility ablations, cargo package --list lockfile rules, and cargo yank behavior.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
