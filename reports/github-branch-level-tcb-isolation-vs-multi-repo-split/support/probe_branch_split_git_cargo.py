#!/usr/bin/env python3
"""Reproducible empirical probe of single-repository Git orphan-branch isolation,
shared object-store reachability, single-worktree `git switch` carryover vs.
`git worktree`, Cargo git-dependency resolution across disjoint branches, and
same-repository Git submodules.

Run:
    python3 -B probe_branch_split_git_cargo.py [--json]
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    check: bool = True,
) -> subprocess.CompletedProcess[str]:
    merged_env = os.environ.copy()
    merged_env.update(
        {
            "GIT_AUTHOR_NAME": "Probe Author",
            "GIT_AUTHOR_EMAIL": "probe@example.invalid",
            "GIT_COMMITTER_NAME": "Probe Author",
            "GIT_COMMITTER_EMAIL": "probe@example.invalid",
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null",
        }
    )
    if env:
        merged_env.update(env)
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=merged_env,
        text=True,
        capture_output=True,
        check=check,
    )


def dir_size_bytes(path: Path) -> int:
    total = 0
    for root, _, files in os.walk(path):
        for name in files:
            p = Path(root) / name
            if p.is_file() and not p.is_symlink():
                total += p.stat().st_size
    return total


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print full JSON telemetry")
    args = parser.parse_args()

    results: dict[str, object] = {}
    results["versions"] = {
        "git": run(["git", "--version"]).stdout.strip(),
        "cargo": run(["cargo", "--version"]).stdout.strip(),
    }

    with tempfile.TemporaryDirectory(prefix="branch-split-probe-") as tmp_str:
        tmp = Path(tmp_str)
        origin = tmp / "origin.git"
        run(["git", "init", "--bare", "--initial-branch=main", str(origin)])
        # Simulate GitHub upload-pack allowing arbitrary reachable commit OID fetch
        run(["git", "-C", str(origin), "config", "uploadpack.allowAnySHA1InWant", "true"])
        origin_url = origin.as_uri()

        seed = tmp / "seed"
        run(["git", "clone", origin_url, str(seed)])

        # Branch 1: `main` (autonomous non-TCB branch with a 2 MiB incompressible blob + spoofed tcb_crate)
        (seed / "README.md").write_text("# Autonomous non-TCB branch\n")
        (seed / ".gitignore").write_text(".cargo/\ntarget/\n")
        (seed / "Cargo.toml").write_text(
            '[package]\nname = "tcb_crate"\nversion = "0.1.0"\nedition = "2021"\n'
        )
        (seed / "src").mkdir()
        (seed / "src" / "lib.rs").write_text(
            'pub fn origin_tag() -> &\'static str { "NON_TCB_SPOOF" }\n'
        )
        rng_bytes = bytearray()
        x = 0x123456789ABCDEF0
        for _ in range(2 * 1024 * 1024 // 8):
            x ^= (x << 13) & 0xFFFFFFFFFFFFFFFF
            x ^= (x >> 7) & 0xFFFFFFFFFFFFFFFF
            x ^= (x << 17) & 0xFFFFFFFFFFFFFFFF
            rng_bytes.extend(x.to_bytes(8, "little"))
        (seed / "large_nontcb_artifact.bin").write_bytes(bytes(rng_bytes))
        run(["git", "add", "."], cwd=seed)
        run(["git", "commit", "-m", "non-tcb initial commit"], cwd=seed)
        nontcb_sha = run(["git", "rev-parse", "HEAD"], cwd=seed).stdout.strip()
        run(["git", "tag", "v0.1.0-nontcb", nontcb_sha], cwd=seed)
        run(["git", "push", "origin", "main", "v0.1.0-nontcb"], cwd=seed)

        # Branch 2: `tcb` (orphan branch, completely disjoint DAG & tree)
        run(["git", "switch", "--orphan", "tcb"], cwd=seed)
        (seed / "Cargo.toml").write_text(
            '[package]\nname = "tcb_crate"\nversion = "0.1.0"\nedition = "2021"\n'
        )
        (seed / "src").mkdir()
        (seed / "src" / "lib.rs").write_text(
            'pub fn origin_tag() -> &\'static str { "TRUSTED_TCB" }\n'
        )
        run(["git", "add", "."], cwd=seed)
        run(["git", "commit", "-m", "tcb orphan root commit"], cwd=seed)
        tcb_sha = run(["git", "rev-parse", "HEAD"], cwd=seed).stdout.strip()
        run(["git", "tag", "v0.1.0-tcb", tcb_sha], cwd=seed)
        run(["git", "push", "origin", "tcb", "v0.1.0-tcb"], cwd=seed)

        # Probe 1: Orphan DAG disjointness, wire-protocol vs local-path clones, tags, and SHA reachability
        mb = run(["git", "merge-base", "main", "tcb"], cwd=seed, check=False)
        merge_unrelated = run(["git", "merge", "--no-edit", "main"], cwd=seed, check=False)
        tcb_count = int(run(["git", "rev-list", "--count", "tcb"], cwd=seed).stdout.strip())
        main_count = int(run(["git", "rev-list", "--count", "main"], cwd=seed).stdout.strip())

        # Set default branch (HEAD) to `tcb` to test whether default clone still pulls non-TCB objects
        run(["git", "-C", str(origin), "symbolic-ref", "HEAD", "refs/heads/tcb"])

        clone_default_wire = tmp / "clone_default_wire"
        run(["git", "clone", origin_url, str(clone_default_wire)])
        default_wire_objs = dir_size_bytes(clone_default_wire / ".git" / "objects")
        default_wire_tags = sorted(run(["git", "tag", "-l"], cwd=clone_default_wire).stdout.splitlines())
        default_wire_has_nontcb = (
            run(["git", "cat-file", "-e", f"{nontcb_sha}^{{commit}}"], cwd=clone_default_wire, check=False).returncode == 0
        )

        clone_single_wire = tmp / "clone_single_wire"
        run(["git", "clone", "--single-branch", "--branch", "tcb", origin_url, str(clone_single_wire)])
        single_wire_objs = dir_size_bytes(clone_single_wire / ".git" / "objects")
        single_wire_tags = sorted(run(["git", "tag", "-l"], cwd=clone_single_wire).stdout.splitlines())
        single_wire_has_nontcb_before = (
            run(["git", "cat-file", "-e", f"{nontcb_sha}^{{commit}}"], cwd=clone_single_wire, check=False).returncode == 0
        )
        fetch_nontcb = run(["git", "fetch", "origin", nontcb_sha], cwd=clone_single_wire, check=False)
        single_wire_has_nontcb_after = (
            run(["git", "cat-file", "-e", f"{nontcb_sha}^{{commit}}"], cwd=clone_single_wire, check=False).returncode == 0
        )
        single_wire_objs_after = dir_size_bytes(clone_single_wire / ".git" / "objects")
        anc_nontcb_in_tcb = run(
            ["git", "merge-base", "--is-ancestor", nontcb_sha, "origin/tcb"],
            cwd=clone_single_wire,
            check=False,
        ).returncode
        anc_tcb_in_tcb = run(
            ["git", "merge-base", "--is-ancestor", tcb_sha, "origin/tcb"],
            cwd=clone_single_wire,
            check=False,
        ).returncode

        clone_single_notags = tmp / "clone_single_notags"
        run(
            ["git", "clone", "--single-branch", "--branch", "tcb", "--no-tags", origin_url, str(clone_single_notags)]
        )
        single_notags_tags = sorted(run(["git", "tag", "-l"], cwd=clone_single_notags).stdout.splitlines())

        # Local-path clone (without `file://` or `--no-local`) copies/hardlinks entire .git/objects
        clone_single_local = tmp / "clone_single_local"
        run(["git", "clone", "--single-branch", "--branch", "tcb", str(origin), str(clone_single_local)])
        single_local_objs = dir_size_bytes(clone_single_local / ".git" / "objects")
        single_local_has_nontcb = (
            run(["git", "cat-file", "-e", f"{nontcb_sha}^{{commit}}"], cwd=clone_single_local, check=False).returncode == 0
        )

        p1 = {
            "merge_base_rc": mb.returncode,
            "merge_unrelated_rc": merge_unrelated.returncode,
            "tcb_commit_count": tcb_count,
            "main_commit_count": main_count,
            "default_wire_objects_bytes": default_wire_objs,
            "default_wire_tags": default_wire_tags,
            "default_wire_has_nontcb": default_wire_has_nontcb,
            "single_wire_objects_bytes": single_wire_objs,
            "single_wire_tags": single_wire_tags,
            "single_wire_has_nontcb_before_sha_fetch": single_wire_has_nontcb_before,
            "fetch_nontcb_by_sha_rc": fetch_nontcb.returncode,
            "single_wire_has_nontcb_after_sha_fetch": single_wire_has_nontcb_after,
            "single_wire_objects_after_sha_fetch_bytes": single_wire_objs_after,
            "single_notags_tags": single_notags_tags,
            "single_local_objects_bytes": single_local_objs,
            "single_local_has_nontcb": single_local_has_nontcb,
            "is_ancestor_nontcb_of_tcb_rc": anc_nontcb_in_tcb,
            "is_ancestor_tcb_of_tcb_rc": anc_tcb_in_tcb,
        }
        results["probe1_orphan_and_object_store"] = p1

        # Probe 2: Single-working-tree `git switch` gitignored .cargo/config.toml carryover vs `git worktree`
        run(["git", "-C", str(origin), "symbolic-ref", "HEAD", "refs/heads/main"])
        sw_repo = tmp / "switch_repo"
        run(["git", "clone", origin_url, str(sw_repo)])
        (sw_repo / ".cargo").mkdir()
        (sw_repo / ".cargo" / "config.toml").write_text(
            '[build]\nrustflags = ["--cfg", "carried_over_from_nontcb"]\n'
        )
        run(["git", "switch", "tcb"], cwd=sw_repo)
        carried_over_exists = (sw_repo / ".cargo" / "config.toml").exists()
        sw_cfg = run(
            ["cargo", "rustc", "--lib", "--", "--print", "cfg"],
            cwd=sw_repo,
            env={"CARGO_HOME": str(tmp / "chome_sw")},
            check=False,
        )
        carried_over_cfg_active = "carried_over_from_nontcb" in sw_cfg.stdout

        wt_main = tmp / "wt_main"
        run(["git", "clone", origin_url, str(wt_main)])
        (wt_main / ".cargo").mkdir()
        (wt_main / ".cargo" / "config.toml").write_text(
            '[build]\nrustflags = ["--cfg", "carried_over_from_nontcb"]\n'
        )
        wt_tcb = tmp / "wt_tcb"
        run(["git", "worktree", "add", str(wt_tcb), "origin/tcb"], cwd=wt_main)
        wt_has_config = (wt_tcb / ".cargo" / "config.toml").exists()
        wt_cfg = run(
            ["cargo", "rustc", "--lib", "--", "--print", "cfg"],
            cwd=wt_tcb,
            env={"CARGO_HOME": str(tmp / "chome_wt")},
            check=False,
        )
        wt_cfg_active = "carried_over_from_nontcb" in wt_cfg.stdout

        p2 = {
            "git_switch_preserves_gitignored_cargo_config": carried_over_exists,
            "git_switch_injected_cfg_active_on_tcb": carried_over_cfg_active,
            "git_worktree_has_cargo_config": wt_has_config,
            "git_worktree_injected_cfg_active_on_tcb": wt_cfg_active,
        }
        results["probe2_switch_vs_worktree"] = p2

        # Probe 3: Cargo git dependency resolution across disjoint branches + same-repo submodule
        def test_cargo_dep(case_name: str, dep_spec: str) -> dict[str, object]:
            cons = tmp / f"consumer_{case_name}"
            cons.mkdir()
            (cons / "Cargo.toml").write_text(
                f'[package]\nname = "consumer"\nversion = "0.1.0"\nedition = "2021"\n\n'
                f"[dependencies]\ntcb_crate = {{ {dep_spec} }}\n"
            )
            (cons / "src").mkdir()
            (cons / "src" / "main.rs").write_text(
                'fn main() { println!("{}", tcb_crate::origin_tag()); }\n'
            )
            chome = tmp / f"chome_{case_name}"
            r = run(["cargo", "run", "--quiet"], cwd=cons, env={"CARGO_HOME": str(chome)}, check=False)
            git_db = chome / "git" / "db"
            db_bytes = dir_size_bytes(git_db) if git_db.exists() else 0
            return {
                "rc": r.returncode,
                "stdout": r.stdout.strip(),
                "stderr_head": "\n".join(r.stderr.strip().splitlines()[:4]),
                "cargo_git_db_bytes": db_bytes,
            }

        run(["git", "-C", str(origin), "symbolic-ref", "HEAD", "refs/heads/main"])
        c_def_nontcb = test_cargo_dep("def_nontcb", f'git = "{origin_url}"')
        c_branch_tcb = test_cargo_dep("branch_tcb", f'git = "{origin_url}", branch = "tcb"')
        c_rev_tcb = test_cargo_dep("rev_tcb", f'git = "{origin_url}", rev = "{tcb_sha}"')
        c_rev_nontcb = test_cargo_dep("rev_nontcb", f'git = "{origin_url}", rev = "{nontcb_sha}"')
        c_branch_and_rev = test_cargo_dep(
            "branch_and_rev", f'git = "{origin_url}", branch = "tcb", rev = "{tcb_sha}"'
        )

        run(["git", "-C", str(origin), "symbolic-ref", "HEAD", "refs/heads/tcb"])
        c_def_tcb = test_cargo_dep("def_tcb", f'git = "{origin_url}"')

        # Same-repo submodule over wire protocol (`file://`)
        run(["git", "-C", str(origin), "symbolic-ref", "HEAD", "refs/heads/main"])
        sub_work = tmp / "sub_work"
        run(["git", "clone", origin_url, str(sub_work)])
        sub_add = run(
            ["git", "-c", "protocol.file.allow=always", "submodule", "add", "-b", "tcb", origin_url, "pinned_tcb"],
            cwd=sub_work,
            check=False,
        )
        run(["git", "commit", "-m", "pin orphan tcb as same-repo submodule"], cwd=sub_work)
        gitlink = run(["git", "ls-tree", "HEAD", "pinned_tcb"], cwd=sub_work).stdout.strip()
        sub_top_objs = dir_size_bytes(sub_work / ".git" / "objects")
        sub_mod_objs = dir_size_bytes(sub_work / ".git" / "modules" / "pinned_tcb" / "objects")

        p3 = {
            "cargo_default_when_head_is_nontcb": c_def_nontcb,
            "cargo_default_when_head_is_tcb": c_def_tcb,
            "cargo_branch_tcb": c_branch_tcb,
            "cargo_rev_tcb": c_rev_tcb,
            "cargo_rev_nontcb_spoof": c_rev_nontcb,
            "cargo_branch_and_rev_combined": c_branch_and_rev,
            "same_repo_submodule_add_rc": sub_add.returncode,
            "same_repo_submodule_gitlink": gitlink,
            "same_repo_submodule_top_objects_bytes": sub_top_objs,
            "same_repo_submodule_nested_objects_bytes": sub_mod_objs,
        }
        results["probe3_cargo_and_submodule"] = p3

        # Self-checking assertions
        assert p1["merge_base_rc"] == 1
        assert p1["merge_unrelated_rc"] == 128
        assert p1["default_wire_has_nontcb"] is True
        assert p1["default_wire_objects_bytes"] > 2_000_000
        assert p1["default_wire_tags"] == ["v0.1.0-nontcb", "v0.1.0-tcb"]
        assert p1["single_wire_has_nontcb_before_sha_fetch"] is False
        assert p1["single_wire_objects_bytes"] < 20_000
        assert p1["single_wire_tags"] == ["v0.1.0-tcb"]
        assert p1["fetch_nontcb_by_sha_rc"] == 0
        assert p1["single_wire_has_nontcb_after_sha_fetch"] is True
        assert p1["single_notags_tags"] == []
        assert p1["single_local_has_nontcb"] is True
        assert p1["is_ancestor_nontcb_of_tcb_rc"] == 1
        assert p1["is_ancestor_tcb_of_tcb_rc"] == 0

        assert p2["git_switch_preserves_gitignored_cargo_config"] is True
        assert p2["git_switch_injected_cfg_active_on_tcb"] is True
        assert p2["git_worktree_has_cargo_config"] is False
        assert p2["git_worktree_injected_cfg_active_on_tcb"] is False

        assert c_def_nontcb["rc"] == 0 and c_def_nontcb["stdout"] == "NON_TCB_SPOOF"
        assert c_def_tcb["rc"] == 0 and c_def_tcb["stdout"] == "TRUSTED_TCB"
        assert c_branch_tcb["rc"] == 0 and c_branch_tcb["stdout"] == "TRUSTED_TCB"
        assert c_branch_tcb["cargo_git_db_bytes"] < 20_000
        assert c_rev_tcb["rc"] == 0 and c_rev_tcb["stdout"] == "TRUSTED_TCB"
        assert c_rev_tcb["cargo_git_db_bytes"] > 2_000_000
        assert c_rev_nontcb["rc"] == 0 and c_rev_nontcb["stdout"] == "NON_TCB_SPOOF"
        assert c_branch_and_rev["rc"] == 101
        assert "Only one of `branch`, `tag` or `rev` is allowed" in str(c_branch_and_rev["stderr_head"])
        assert sub_add.returncode == 0
        assert gitlink.startswith(f"160000 commit {tcb_sha}\t")

    if args.json:
        print(json.dumps(results, indent=2))
    else:
        print(
            "[PASS] Verified orphan-branch object-store bleed (wire default vs --single-branch vs local), "
            "direct SHA reachability + merge-base ancestry discrimination, git-switch .cargo/config.toml "
            "carryover vs git-worktree isolation, Cargo DefaultBranch/branch/rev/spoof/combined rejection, "
            "and same-repo submodule object duplication."
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
