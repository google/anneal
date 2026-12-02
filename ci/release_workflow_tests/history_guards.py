# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""First-parent and version history guards over simulated repositories."""

from __future__ import annotations

from .support import (
    os,
    Path,
    sha256_bytes,
    subprocess,
    tempfile,
)


class HistoryGuardCases:
    """History guard tests of `ReleaseWorkflowTests`."""

    def test_first_parent_guard_handles_large_history_without_sigpipe(self) -> None:
        host_job = self.jobs["anneal-host-archive"]
        [guard_step] = [
            s
            for s in host_job["steps"]
            if s.get("name") == "Verify first-parent commit ancestry and TCB manifest"
        ]
        # Replace only the network `git fetch` line while running the exact
        # `git rev-list --first-parent` + `grep -Fxq` + TCB guard logic on a
        # repository whose first-parent history exceeds the 64 KiB Linux pipe
        # buffer (`2000 * 41 > 65536` bytes), matching at line 1 (`HEAD`).
        script = guard_step["run"].replace(
            "git fetch --force origin \\\n"
            "  +refs/heads/main:refs/remotes/origin/main \\\n"
            "  '+refs/tags/anneal-*:refs/tags/anneal-*'",
            "true",
        )
        with tempfile.TemporaryDirectory(prefix="anneal-sigpipe-guard-") as tmp:
            tmp_path = Path(tmp)
            repo = tmp_path / "repo"
            runner_temp = tmp_path / "runner_temp"
            runner_temp.mkdir()
            (repo / "trusted").mkdir(parents=True)
            for name in ("Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"):
                (repo / name).write_text(f"# {name}\n", encoding="utf-8")
            manifest_lines = []
            for name in ("Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"):
                digest = sha256_bytes(
                    (repo / name).read_bytes()
                )
                manifest_lines.append(f"{digest}  {name}\n")
            (repo / "trusted/root-manifest.sha256").write_text(
                "".join(manifest_lines), encoding="utf-8"
            )
            subprocess.run(
                ["git", "init", "-q", "--initial-branch=main", str(repo)],
                check=True,
            )
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                [
                    "git",
                    "-c",
                    "user.name=T",
                    "-c",
                    "user.email=t@e",
                    "commit",
                    "-qm",
                    "c0",
                ],
                cwd=repo,
                check=True,
            )
            base_tree = subprocess.check_output(
                ["git", "rev-parse", "HEAD^{tree}"], cwd=repo, text=True
            ).strip()
            head_sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=repo, text=True
            ).strip()
            # Build 2,000 first-parent commits (>80 KiB of SHA lines) rapidly
            # via `git fast-import` so line-1 matches exercise >64 KiB output.
            fi_lines = []
            for idx in range(1, 2001):
                msg = f"c{idx}\n"
                fi_lines.append("commit refs/heads/main\n")
                fi_lines.append(f"mark :{idx}\n")
                fi_lines.append("committer T <t@e> 1700000000 +0000\n")
                fi_lines.append(f"data {len(msg)}\n{msg}")
                if idx == 1:
                    fi_lines.append(f"from {head_sha}\n")
                else:
                    fi_lines.append(f"from :{idx - 1}\n")
            subprocess.run(
                ["git", "fast-import", "--quiet"],
                cwd=repo,
                input="".join(fi_lines),
                text=True,
                check=True,
            )
            tip_sha = subprocess.check_output(
                ["git", "rev-parse", "refs/heads/main"], cwd=repo, text=True
            ).strip()
            subprocess.run(
                ["git", "update-ref", "refs/remotes/origin/main", tip_sha],
                cwd=repo,
                check=True,
            )
            unrelated_sha = subprocess.check_output(
                [
                    "git",
                    "-c",
                    "user.name=T",
                    "-c",
                    "user.email=t@e",
                    "commit-tree",
                    base_tree,
                    "-m",
                    "orphan",
                ],
                cwd=repo,
                text=True,
            ).strip()

            ok = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", script],
                cwd=repo,
                env={
                    **os.environ,
                    "HARNESS_SHA": tip_sha,
                    "COMMIT": head_sha,
                    "RUNNER_TEMP": str(runner_temp),
                },
                capture_output=True,
                text=True,
            )
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

            bad = subprocess.run(
                ["bash", "--noprofile", "--norc", "-c", script],
                cwd=repo,
                env={
                    **os.environ,
                    "HARNESS_SHA": tip_sha,
                    "COMMIT": unrelated_sha,
                    "RUNNER_TEMP": str(runner_temp),
                },
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad.returncode, 0)

    def test_release_notes_excludes_experimental_by_default(self) -> None:
        import importlib.util
        import sys

        rn_path = (
            Path(__file__).resolve().parents[2] / ".github/release_notes.py"
        )
        spec = importlib.util.spec_from_file_location("release_notes", rn_path)
        assert spec is not None and spec.loader is not None
        rn = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = rn
        try:
            spec.loader.exec_module(rn)
        finally:
            sys.modules.pop(spec.name, None)

        with tempfile.TemporaryDirectory(prefix="anneal-rn-exp-") as tmp:
            repo = Path(tmp)
            subprocess.run(
                ["git", "init", "-q", "--initial-branch=main", str(repo)],
                check=True,
            )
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "T",
                "GIT_AUTHOR_EMAIL": "t@e",
                "GIT_COMMITTER_NAME": "T",
                "GIT_COMMITTER_EMAIL": "t@e",
            }
            (repo / "anneal/src").mkdir(parents=True)
            (repo / "anneal/src/lib.rs").write_text("pub fn a() {}\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-qm", "base"], cwd=repo, env=env, check=True
            )
            base_sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=repo, text=True
            ).strip()

            (repo / "experimental/demo").mkdir(parents=True)
            (repo / "experimental/demo/x.rs").write_text("fn x() {}\n", encoding="utf-8")
            (repo / "anneal/experimental/demo").mkdir(parents=True)
            (repo / "anneal/experimental/demo/y.rs").write_text("fn y() {}\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-qm", "exp only"], cwd=repo, env=env, check=True
            )

            (repo / "anneal/src/lib.rs").write_text("pub fn b() {}\n", encoding="utf-8")
            subprocess.run(["git", "add", "."], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-qm", "real change"], cwd=repo, env=env, check=True
            )
            tip_sha = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=repo, text=True
            ).strip()

            default_commits = rn.list_scoped_commits(repo, tip_sha, base_sha, (".",))
            self.assertEqual([c.subject for c in default_commits], ["real change"])

            # Trailing slash on `anneal/` or leading `./anneal` still excludes
            # `anneal/experimental/`.
            for path_arg in ("anneal/", "./anneal", "./anneal/"):
                anneal_commits = rn.list_scoped_commits(
                    repo, tip_sha, base_sha, (path_arg,)
                )
                self.assertEqual(
                    [c.subject for c in anneal_commits],
                    ["real change"],
                    path_arg,
                )

            # Explicit `--path experimental/demo` includes experimental commits.
            exp_commits = rn.list_scoped_commits(
                repo, tip_sha, base_sha, ("experimental/demo",)
            )
            self.assertEqual([c.subject for c in exp_commits], ["exp only"])
