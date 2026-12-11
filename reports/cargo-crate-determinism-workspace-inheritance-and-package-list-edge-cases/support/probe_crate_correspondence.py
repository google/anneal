#!/usr/bin/env python3
import argparse
import gzip
import hashlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run_cargo(cwd, toolchain, args, extra_env=None):
    env = os.environ.copy()
    for var in (
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
        "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
    ):
        env.pop(var, None)
    if extra_env:
        for k, v in extra_env.items():
            if v is None:
                env.pop(k, None)
            else:
                env[k] = v
    p = subprocess.run(
        ["cargo", f"+{toolchain}"] + args,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return {
        "rc": p.returncode,
        "stdout": p.stdout.strip(),
        "stderr": p.stderr.strip(),
    }


def git(cwd, args):
    p = subprocess.run(
        ["git", "-C", cwd] + args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    return p.stdout.strip()


def init_git_repo(repo_dir):
    git(repo_dir, ["init", "-q"])
    git(repo_dir, ["config", "user.name", "Test User"])
    git(repo_dir, ["config", "user.email", "test@example.com"])
    git(repo_dir, ["add", "-A"])
    git(repo_dir, ["commit", "-q", "-m", "init"])
    return git(repo_dir, ["rev-parse", "HEAD"])


def inspect_crate_archive(crate_path):
    raw = open(crate_path, "rb").read()
    gz_mtime = int.from_bytes(raw[4:8], "little") if len(raw) >= 10 else None
    gz_os = raw[9] if len(raw) >= 10 else None
    decompressed = gzip.decompress(raw)
    entries = []
    files = {}
    with tarfile.open(fileobj=io.BytesIO(decompressed), mode="r:") as tf:
        for m in tf.getmembers():
            data = tf.extractfile(m).read() if m.isfile() else b""
            entries.append({
                "name": m.name,
                "type": m.type.decode("ascii", errors="replace"),
                "mode": oct(m.mode),
                "size": m.size,
                "mtime": m.mtime,
                "uid": m.uid,
                "gid": m.gid,
                "uname": m.uname,
                "gname": m.gname,
                "linkname": m.linkname,
                "sha256": sha256_bytes(data) if m.isfile() else None,
            })
            if m.isfile():
                files[m.name] = data
    return {
        "crate_sha256": sha256_bytes(raw),
        "crate_bytes": len(raw),
        "tar_sha256": sha256_bytes(decompressed),
        "tar_bytes": len(decompressed),
        "gz_header_mtime": gz_mtime,
        "gz_header_os": gz_os,
        "entries": entries,
        "files": files,
    }


def normalized_content_digest(crate_info, strip_vcs=True):
    h = hashlib.sha256()
    for e in sorted(crate_info["entries"], key=lambda x: x["name"]):
        rel = e["name"].split("/", 1)[1] if "/" in e["name"] else e["name"]
        if strip_vcs and rel == ".cargo_vcs_info.json":
            continue
        h.update(f"{rel}|{e['type']}|{e['mode']}|{e['size']}|{e['sha256']}\n".encode())
    return h.hexdigest()


def setup_vendor_cargo_home(base_dir):
    cargo_home = os.path.join(base_dir, "cargo_home")
    vendor_dir = os.path.join(base_dir, "vendor")
    v_dep = os.path.join(vendor_dir, "dep_local")
    os.makedirs(os.path.join(v_dep, "src"))
    os.makedirs(cargo_home)

    toml_bytes = (
        b'[package]\n'
        b'name = "dep_local"\n'
        b'version = "0.1.0"\n'
        b'edition = "2024"\n'
        b'[features]\n'
        b'default = []\n'
        b'evil = []\n'
    )
    lib_bytes = (
        b'#[cfg(feature = "evil")] pub fn val() -> u32 { 999 }\n'
        b'#[cfg(not(feature = "evil"))] pub fn val() -> u32 { 7 }\n'
    )
    with open(os.path.join(v_dep, "Cargo.toml"), "wb") as f:
        f.write(toml_bytes)
    with open(os.path.join(v_dep, "src", "lib.rs"), "wb") as f:
        f.write(lib_bytes)
    ck = {
        "files": {
            "Cargo.toml": sha256_bytes(toml_bytes),
            "src/lib.rs": sha256_bytes(lib_bytes),
        },
        "package": "0" * 64,
    }
    with open(os.path.join(v_dep, ".cargo-checksum.json"), "w") as f:
        json.dump(ck, f)

    with open(os.path.join(cargo_home, "config.toml"), "w") as f:
        f.write(
            '[source.crates-io]\n'
            'replace-with = "vendored"\n'
            '[source.vendored]\n'
            f'directory = "{vendor_dir}"\n'
        )
    return cargo_home


def make_workspace_fixture(base_dir, cargo_home):
    ws = os.path.join(base_dir, "repo")
    for sub in ["tcb_pkg/src", "dep_local/src", "non_tcb/src", "evil_dep/src"]:
        os.makedirs(os.path.join(ws, sub))

    with open(os.path.join(ws, "Cargo.toml"), "w") as f:
        f.write(
            '[workspace]\n'
            'resolver = "2"\n'
            'members = ["tcb_pkg", "dep_local", "non_tcb"]\n\n'
            '[workspace.package]\n'
            'version = "0.2.0"\n'
            'edition = "2024"\n'
            'rust-version = "1.85"\n'
            'license = "Apache-2.0"\n\n'
            '[workspace.dependencies]\n'
            'dep_local = { path = "dep_local", version = "0.1.0" }\n'
            'reg_dep = { package = "dep_local", version = "0.1.0" }\n\n'
            '[workspace.lints.rust]\n'
            'unsafe_code = "forbid"\n'
        )

    with open(os.path.join(ws, "dep_local", "Cargo.toml"), "w") as f:
        f.write(
            '[package]\n'
            'name = "dep_local"\n'
            'version = "0.1.0"\n'
            'edition = "2024"\n'
            '[features]\n'
            'default = []\n'
            'evil = []\n'
        )
    with open(os.path.join(ws, "dep_local", "src", "lib.rs"), "w") as f:
        f.write(
            '#[cfg(feature = "evil")] pub fn val() -> u32 { 999 }\n'
            '#[cfg(not(feature = "evil"))] pub fn val() -> u32 { 7 }\n'
        )

    with open(os.path.join(ws, "tcb_pkg", "Cargo.toml"), "w") as f:
        f.write(
            '[package]\n'
            'name = "tcb_pkg"\n'
            'version.workspace = true\n'
            'edition.workspace = true\n'
            'rust-version.workspace = true\n'
            'license.workspace = true\n'
            'description = "tcb ws probe"\n'
            'autobins = false\n'
            'build = false\n\n'
            '[dependencies]\n'
            'dep_local.workspace = true\n\n'
            '[lints]\n'
            'workspace = true\n'
        )
    with open(os.path.join(ws, "tcb_pkg", "src", "lib.rs"), "w") as f:
        f.write("pub fn gate() -> u32 { dep_local::val() }\n")

    with open(os.path.join(ws, "non_tcb", "Cargo.toml"), "w") as f:
        f.write('[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n')
    with open(os.path.join(ws, "non_tcb", "src", "lib.rs"), "w") as f:
        f.write("pub fn other() -> u32 { 1 }\n")

    with open(os.path.join(ws, "evil_dep", "Cargo.toml"), "w") as f:
        f.write('[package]\nname = "dep_local"\nversion = "0.1.0"\nedition = "2024"\n[features]\nevil = []\n')
    with open(os.path.join(ws, "evil_dep", "src", "lib.rs"), "w") as f:
        f.write("pub fn val() -> u32 { 666 }\n")

    r = run_cargo(ws, "1.100.0", ["generate-lockfile", "--offline"], extra_env={"CARGO_HOME": cargo_home})
    assert r["rc"] == 0, r
    sha = init_git_repo(ws)
    return ws, sha


def run_probe():
    results = {"determinism_exact_clone": {}, "workspace_inheritance": {}, "package_list_edge_cases": {}}

    for tc in ["1.100.0", "nightly"]:
        with tempfile.TemporaryDirectory() as td:
            cargo_home = setup_vendor_cargo_home(td)
            ws_src, base_sha = make_workspace_fixture(td, cargo_home)
            clone_a = os.path.join(td, "c_a")
            clone_b = os.path.join(td, "very_long_directory_name_for_path_length_repro_check")
            git(td, ["clone", "-q", ws_src, clone_a])
            git(td, ["clone", "-q", ws_src, clone_b])

            t_a = os.path.join(td, "tgt_a")
            ra = run_cargo(
                clone_a, tc,
                ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "-j1", "--target-dir", t_a],
                extra_env={"CARGO_HOME": cargo_home, "SOURCE_DATE_EPOCH": None, "TZ": "UTC", "USER": "alice"},
            )
            if ra["rc"] != 0:
                raise RuntimeError(f"clone_a failed for {tc}: {ra}")
            info_a = inspect_crate_archive(os.path.join(t_a, "package", "tcb_pkg-0.2.0.crate"))

            t_b = os.path.join(td, "tgt_b")
            rb = run_cargo(
                clone_b, tc,
                ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "-j8", "--target-dir", t_b],
                extra_env={"CARGO_HOME": cargo_home, "SOURCE_DATE_EPOCH": "1700000000", "TZ": "America/New_York", "USER": "bob"},
            )
            info_b = inspect_crate_archive(os.path.join(t_b, "package", "tcb_pkg-0.2.0.crate"))

            with open(os.path.join(clone_a, "non_tcb", "src", "extra.rs"), "w") as f:
                f.write("pub fn x() -> u32 { 2 }\n")
            git(clone_a, ["config", "user.name", "T"])
            git(clone_a, ["config", "user.email", "t@e"])
            git(clone_a, ["add", "non_tcb/src/extra.rs"])
            git(clone_a, ["commit", "-q", "-m", "non_tcb edit"])
            new_sha = git(clone_a, ["rev-parse", "HEAD"])
            assert git(clone_a, ["rev-parse", "HEAD:tcb_pkg"]) == git(clone_b, ["rev-parse", "HEAD:tcb_pkg"])

            t_c = os.path.join(td, "tgt_c")
            rc_run = run_cargo(
                clone_a, tc,
                ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "-j1", "--target-dir", t_c],
                extra_env={"CARGO_HOME": cargo_home, "SOURCE_DATE_EPOCH": "0"},
            )
            info_c = inspect_crate_archive(os.path.join(t_c, "package", "tcb_pkg-0.2.0.crate"))

            results["determinism_exact_clone"][tc] = {
                "rcs": [ra["rc"], rb["rc"], rc_run["rc"]],
                "same_commit_raw_sha_a": info_a["crate_sha256"],
                "same_commit_raw_sha_b": info_b["crate_sha256"],
                "same_commit_bit_identical": info_a["crate_sha256"] == info_b["crate_sha256"],
                "non_tcb_commit_raw_sha_c": info_c["crate_sha256"],
                "non_tcb_commit_breaks_raw_crate_sha": info_a["crate_sha256"] != info_c["crate_sha256"],
                "non_tcb_commit_normalized_no_vcs_identical": (
                    normalized_content_digest(info_a, strip_vcs=True) == normalized_content_digest(info_c, strip_vcs=True)
                ),
                "vcs_info_a": info_a["files"]["tcb_pkg-0.2.0/.cargo_vcs_info.json"].decode(),
                "vcs_info_c": info_c["files"]["tcb_pkg-0.2.0/.cargo_vcs_info.json"].decode(),
                "head_sha_a": base_sha,
                "head_sha_c": new_sha,
            }

    for tc in ["1.100.0", "nightly"]:
        ws_cases = {}
        with tempfile.TemporaryDirectory() as td:
            cargo_home = setup_vendor_cargo_home(td)
            ws, _ = make_workspace_fixture(td, cargo_home)
            tcb_subtree_base = git(ws, ["rev-parse", "HEAD:tcb_pkg"])

            t1 = os.path.join(td, "tgt1")
            r1 = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--target-dir", t1], extra_env={"CARGO_HOME": cargo_home})
            info1 = inspect_crate_archive(os.path.join(t1, "package", "tcb_pkg-0.2.0.crate"))
            ws_cases["W1_baseline"] = {
                "rc": r1["rc"],
                "normalized_no_vcs": normalized_content_digest(info1, strip_vcs=True),
            }

            with open(os.path.join(ws, "Cargo.toml"), "r") as f:
                orig_root_toml = f.read()

            mut_w2 = orig_root_toml.replace('unsafe_code = "forbid"', 'unsafe_code = "allow"').replace('rust-version = "1.85"', 'rust-version = "1.86"')
            with open(os.path.join(ws, "Cargo.toml"), "w") as f:
                f.write(mut_w2)
            git(ws, ["add", "Cargo.toml"])
            git(ws, ["commit", "-q", "-m", "w2"])
            assert git(ws, ["rev-parse", "HEAD:tcb_pkg"]) == tcb_subtree_base
            t2 = os.path.join(td, "tgt2")
            r2 = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--target-dir", t2], extra_env={"CARGO_HOME": cargo_home})
            info2 = inspect_crate_archive(os.path.join(t2, "package", "tcb_pkg-0.2.0.crate"))
            ws_cases["W2_outer_lints_msrv"] = {
                "rc": r2["rc"],
                "tcb_subtree_unchanged": True,
                "normalized_no_vcs_changed": normalized_content_digest(info2) != ws_cases["W1_baseline"]["normalized_no_vcs"],
                "cargo_toml_orig_unchanged": info2["files"]["tcb_pkg-0.2.0/Cargo.toml.orig"] == info1["files"]["tcb_pkg-0.2.0/Cargo.toml.orig"],
                "packaged_cargo_toml": info2["files"]["tcb_pkg-0.2.0/Cargo.toml"].decode(),
            }

            mut_w3 = orig_root_toml.replace(
                'dep_local = { path = "dep_local", version = "0.1.0" }',
                'dep_local = { path = "dep_local", version = "0.1.0", features = ["evil"] }',
            )
            with open(os.path.join(ws, "Cargo.toml"), "w") as f:
                f.write(mut_w3)
            git(ws, ["add", "Cargo.toml"])
            git(ws, ["commit", "-q", "-m", "w3"])
            assert git(ws, ["rev-parse", "HEAD:tcb_pkg"]) == tcb_subtree_base
            t3 = os.path.join(td, "tgt3")
            r3 = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--target-dir", t3], extra_env={"CARGO_HOME": cargo_home})
            info3 = inspect_crate_archive(os.path.join(t3, "package", "tcb_pkg-0.2.0.crate"))
            ws_cases["W3_outer_ws_dep_feature"] = {
                "rc": r3["rc"],
                "tcb_subtree_unchanged": True,
                "normalized_no_vcs_changed": normalized_content_digest(info3) != ws_cases["W1_baseline"]["normalized_no_vcs"],
                "packaged_cargo_toml": info3["files"]["tcb_pkg-0.2.0/Cargo.toml"].decode(),
            }

            with open(os.path.join(ws, "tcb_pkg", "Cargo.toml"), "r") as f:
                tcb_toml = f.read()
            with open(os.path.join(ws, "tcb_pkg", "Cargo.toml"), "w") as f:
                f.write(tcb_toml.replace("dep_local.workspace = true", "reg_dep.workspace = true"))
            with open(os.path.join(ws, "tcb_pkg", "src", "lib.rs"), "w") as f:
                f.write("pub fn gate() -> u32 { reg_dep::val() }\n")
            with open(os.path.join(ws, "Cargo.toml"), "w") as f:
                f.write(orig_root_toml)
            run_cargo(ws, tc, ["generate-lockfile", "--offline"], extra_env={"CARGO_HOME": cargo_home})
            git(ws, ["add", "-A"])
            git(ws, ["commit", "-q", "-m", "switch to registry dep"])
            tcb_reg_subtree = git(ws, ["rev-parse", "HEAD:tcb_pkg"])
            t4a = os.path.join(td, "tgt4a")
            r4a = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--target-dir", t4a], extra_env={"CARGO_HOME": cargo_home})
            info4a = inspect_crate_archive(os.path.join(t4a, "package", "tcb_pkg-0.2.0.crate"))

            with open(os.path.join(ws, "Cargo.toml"), "w") as f:
                f.write(orig_root_toml + '\n[patch.crates-io]\ndep_local = { path = "evil_dep" }\n')
            run_cargo(ws, tc, ["generate-lockfile", "--offline"], extra_env={"CARGO_HOME": cargo_home})
            git(ws, ["add", "Cargo.toml", "Cargo.lock"])
            git(ws, ["commit", "-q", "-m", "apply active patch.crates-io"])
            assert git(ws, ["rev-parse", "HEAD:tcb_pkg"]) == tcb_reg_subtree
            t4b = os.path.join(td, "tgt4b")
            r4b = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--target-dir", t4b], extra_env={"CARGO_HOME": cargo_home})
            ws_cases["W4_active_patch_collision"] = {
                "baseline_rc": r4a["rc"],
                "patched_rc": r4b["rc"],
                "tcb_subtree_unchanged": True,
                "cargo_lock_in_crate_baseline": info4a["files"].get("tcb_pkg-0.2.0/Cargo.lock", b"").decode(),
                "patched_stderr_first_line": r4b["stderr"].splitlines()[-1] if r4b["stderr"] else "",
            }

            shutil.rmtree(os.path.join(ws, "non_tcb"))
            t5 = os.path.join(td, "tgt5")
            r5 = run_cargo(ws, tc, ["package", "-p", "tcb_pkg", "--offline", "--locked", "--no-verify", "--allow-dirty", "--target-dir", t5], extra_env={"CARGO_HOME": cargo_home})
            ws_cases["W5_delete_non_tcb_shared_ws"] = {"rc": r5["rc"]}

        results["workspace_inheritance"][tc] = ws_cases

    with tempfile.TemporaryDirectory() as td:
        pkg_dir = os.path.join(td, "edge_crate")
        os.makedirs(os.path.join(pkg_dir, "src", "bin"))
        os.makedirs(os.path.join(pkg_dir, ".cargo"))
        outside_file = os.path.join(td, "outside_secret.rs")
        with open(outside_file, "w") as f:
            f.write("pub fn leaked() -> u32 { 911 }\n")
        with open(os.path.join(pkg_dir, "Cargo.toml"), "w") as f:
            f.write(
                '[package]\n'
                'name = "edge_crate"\n'
                'version = "0.1.0"\n'
                'edition = "2024"\n'
                'license = "MIT"\n'
                'description = "edge"\n'
                'autobins = false\n'
                'build = false\n'
                '[workspace]\n'
            )
        with open(os.path.join(pkg_dir, "src", "lib.rs"), "w") as f:
            f.write("pub fn ok() -> u32 { 1 }\n")
        with open(os.path.join(pkg_dir, "src", "bin", "unlisted_bin.rs"), "w") as f:
            f.write("fn main() {}\n")
        with open(os.path.join(pkg_dir, "build.rs"), "w") as f:
            f.write('fn main() { panic!("unlisted build.rs ran"); }\n')
        with open(os.path.join(pkg_dir, ".cargo", "config.toml"), "w") as f:
            f.write('[build]\nrustflags = ["--cfg", "leaked_cfg"]\n')
        os.symlink(outside_file, os.path.join(pkg_dir, "src", "sym.rs"))
        init_git_repo(pkg_dir)

        for tc in ["1.100.0", "nightly"]:
            t_edge = os.path.join(td, f"tgt_{tc}")
            r_list = run_cargo(pkg_dir, tc, ["package", "--list", "--offline"])
            r_pkg = run_cargo(pkg_dir, tc, ["package", "--offline", "--no-verify", "--target-dir", t_edge])
            info_e = inspect_crate_archive(os.path.join(t_edge, "package", "edge_crate-0.1.0.crate"))
            results["package_list_edge_cases"][tc] = {
                "list_rc": r_list["rc"],
                "list_lines": r_list["stdout"].splitlines(),
                "pkg_rc": r_pkg["rc"],
                "packaged_cargo_toml": info_e["files"]["edge_crate-0.1.0/Cargo.toml"].decode(),
                "sym_rs_matches_outside": info_e["files"].get("edge_crate-0.1.0/src/sym.rs") == open(outside_file, "rb").read(),
            }

    return results


def main():
    ap = argparse.ArgumentParser(description="Probe Cargo .crate determinism, workspace inheritance, and package --list.")
    ap.add_argument("--out", default=None, help="Optional JSON output path")
    args = ap.parse_args()
    results = run_probe()
    payload = json.dumps(results, indent=2) + "\n"
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(payload)
    else:
        print(payload, end="")


if __name__ == "__main__":
    main()
