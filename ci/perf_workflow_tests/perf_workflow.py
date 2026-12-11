# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Workflow tests for the performance workflow."""

from __future__ import annotations

import copy
import hashlib
import subprocess
import tarfile

from .support import (
    ANNEAL_DIR,
    BUDGETS_PATH,
    find_workflow_step,
    json,
    load_workflow,
    _make_record,
    os,
    Path,
    perf_tracking,
    WORKFLOW_PATH,
    WorkflowRepoFixture,
)

_ACTIONS_RUNTIME_VARS = (
    "ACTIONS_CACHE_URL",
    "ACTIONS_RESULTS_URL",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_RUNTIME_URL",
)


class PerfWorkflowStaticCases:
    """`PerfWorkflowStaticTests` methods for the performance workflow's static
    structure."""

    def setUp(self):
        self.workflow = load_workflow(WORKFLOW_PATH)

    def _assert_dispatch_and_credential_hardening(self, workflow: dict):
        jobs = workflow["jobs"]
        self.assertEqual(list(jobs.keys()), ["collect", "collect-and-publish"])

        collect_job = jobs["collect"]
        publish_job = jobs["collect-and-publish"]
        expected_if = (
            "github.repository == 'google/anneal' && github.ref == 'refs/heads/main'"
        )
        self.assertEqual(collect_job["if"], expected_if)
        self.assertEqual(publish_job["if"], expected_if)
        self.assertEqual(collect_job["permissions"], {"contents": "read"})
        self.assertEqual(publish_job["permissions"], {"contents": "write"})
        self.assertEqual(publish_job["needs"], "collect")
        self.assertEqual(
            publish_job["name"], "Collect and publish performance telemetry"
        )

        # Collect job steps: validate-ref -> checkout -> manifest -> ... ->
        # fetch-targets -> collect -> prepare-publish -> upload-stage ->
        # check-budgets.
        c_steps = collect_job["steps"]
        c_ids = [s.get("id") for s in c_steps]
        v_idx = c_ids.index("validate-ref")
        co_idx = c_ids.index("checkout")
        m_idx = c_ids.index("manifest")
        nix_idx = c_ids.index("nix")
        fetch_idx = c_ids.index("fetch-targets")
        col_idx = c_ids.index("collect")
        prep_idx = c_ids.index("prepare-publish")
        up_idx = c_ids.index("upload-stage")
        chk_idx = c_ids.index("check-budgets")
        self.assertLess(v_idx, co_idx)
        self.assertLess(co_idx, m_idx)
        self.assertLess(m_idx, fetch_idx)
        self.assertLess(fetch_idx, col_idx)
        self.assertLess(col_idx, prep_idx)
        self.assertEqual(prep_idx + 1, up_idx)
        self.assertEqual(up_idx + 1, chk_idx)
        self.assertEqual(chk_idx, len(c_steps) - 1)

        self.assertIn(
            'test "$GITHUB_REF" = refs/heads/main', c_steps[v_idx]["run"]
        )
        checkout = c_steps[co_idx]
        self.assertEqual(checkout["with"].get("ref"), "refs/heads/main")
        self.assertEqual(checkout["with"].get("fetch-depth"), "0")
        self.assertEqual(checkout["with"].get("persist-credentials"), "false")

        manifest = c_steps[m_idx]
        self.assertEqual(
            manifest.get("env", {}).get("TRIGGER_SHA"), "${{ github.sha }}"
        )
        self.assertIn('test "$GITHUB_REF" = refs/heads/main', manifest["run"])
        self.assertIn(
            "git fetch --force origin +refs/heads/main:refs/remotes/origin/main",
            manifest["run"],
        )
        self.assertIn(
            "git rev-list --first-parent refs/remotes/origin/main",
            manifest["run"],
        )
        self.assertIn('grep -Fxq -- "$head_sha"', manifest["run"])
        self.assertIn('grep -Fxq -- "$TRIGGER_SHA"', manifest["run"])
        self.assertIn('checkout --quiet -B main "$TRIGGER_SHA"', manifest["run"])
        self.assertIn('test "$(git rev-parse HEAD)" = "$TRIGGER_SHA"', manifest["run"])

        nix = c_steps[nix_idx]
        self.assertEqual(nix.get("with", {}).get("github-token"), "")

        fetch = c_steps[fetch_idx]
        self.assertIn("fetch_zerocopy_dogfood.py", fetch["run"])

        prep = c_steps[prep_idx]
        self.assertIn(
            "/usr/bin/env -u GITHUB_ENV -u GITHUB_PATH -u GITHUB_OUTPUT",
            prep["run"],
        )
        self.assertIn("perf_tracking.py", prep["run"])
        self.assertIn("write-proof-units", prep["run"])
        self.assertIn("--main-only", prep["run"])
        self.assertIn("append-semantics-detail", prep["run"])
        self.assertIn("render_perf_dashboard.py", prep["run"])

        self.assertEqual(
            c_steps[up_idx].get("uses"), "./.github/actions/upload-file-artifact"
        )
        self.assertEqual(c_steps[chk_idx].get("continue-on-error"), "true")

        for step in c_steps:
            step_env = step.get("env", {})
            step_run = step.get("run", "")
            self.assertNotIn("GH_TOKEN", step_env)
            for secret_tok in (
                "GH_TOKEN",
                "GIT_CONFIG_VALUE_0",
                "AUTHORIZATION: basic",
                "github.token",
            ):
                self.assertNotIn(secret_tok, step_run)
            for val in step_env.values():
                self.assertNotIn("github.token", str(val))
            self.assertNotIn("${{", step_run)
            if step.get("id") != "upload-stage":
                for tok in _ACTIONS_RUNTIME_VARS:
                    self.assertEqual(step_env.get(tok), "")
            uses = step.get("uses", "")
            if uses and uses != "./.github/actions/upload-file-artifact":
                if uses.startswith("actions/checkout@"):
                    self.assertEqual(
                        step.get("with", {}).get("persist-credentials"), "false"
                    )
                else:
                    self.assertEqual(step.get("with", {}).get("github-token"), "")

        # Publish job: fresh VM with zero repo checkout, zero Python, zero sudo.
        p_steps = publish_job["steps"]
        p_ids = [s.get("id") for s in p_steps]
        self.assertEqual(
            p_ids,
            [
                "validate-publish",
                "download-stage-1",
                "retry-download-1",
                "download-stage-2",
                "retry-download-2",
                "download-stage-3",
                "verify-download",
                "publish",
                "enforce-budgets",
            ],
        )
        self.assertIn(
            'test "$GITHUB_REF" = refs/heads/main', p_steps[0]["run"]
        )
        dl_ids = {"download-stage-1", "download-stage-2", "download-stage-3"}
        for dl in (s for s in p_steps if s.get("id") in dl_ids):
            self.assertRegex(
                dl["uses"], r"^actions/download-artifact@[0-9a-f]{40}$"
            )
            self.assertEqual(
                dl.get("with", {}).get("artifact-ids"),
                "${{ needs.collect.outputs.artifact_id }}",
            )
            self.assertNotIn("pattern", dl.get("with", {}))
        self.assertEqual(p_steps[1].get("continue-on-error"), "true")
        self.assertEqual(p_steps[3].get("continue-on-error"), "true")
        self.assertIn('test -s "$STAGE_ARCHIVE"', p_steps[6]["run"])

        publish = p_steps[7]
        self.assertEqual(publish.get("name"), "Publish telemetry and dashboard")
        self.assertEqual(
            publish.get("shell"), "/usr/bin/bash --noprofile --norc -e {0}"
        )
        pub_env = publish.get("env", {})
        self.assertEqual(pub_env.get("GH_TOKEN"), "${{ github.token }}")
        for cleared in ("BASH_ENV", "ENV", "LD_PRELOAD", "LD_LIBRARY_PATH"):
            self.assertEqual(pub_env.get(cleared), "")
        self.assertEqual(pub_env.get("GIT_CONFIG_GLOBAL"), "/dev/null")
        self.assertEqual(pub_env.get("GIT_CONFIG_NOSYSTEM"), "1")
        self.assertEqual(
            pub_env.get("PATH"),
            "/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin",
        )
        self.assertIn("/usr/bin/env -i", publish["run"])
        self.assertIn("safe_git()", publish["run"])
        self.assertIn("/usr/bin/sha256sum --check --strict", publish["run"])
        self.assertNotIn("export GIT_CONFIG_VALUE_0", publish["run"])

        for step in p_steps:
            step_env = step.get("env", {})
            step_run = step.get("run", "")
            uses = step.get("uses", "")
            self.assertFalse(uses.startswith("actions/checkout@"))
            for forbidden in (
                "python3",
                "perf_tracking.py",
                "render_perf_dashboard.py",
                "sudo",
            ):
                self.assertNotIn(forbidden, step_run)
            if step.get("id") != "publish":
                self.assertNotIn("GH_TOKEN", step_env)
                for val in step_env.values():
                    self.assertNotIn("github.token", str(val))
            if step.get("id") not in dl_ids:
                for tok in _ACTIONS_RUNTIME_VARS:
                    self.assertEqual(step_env.get(tok), "")
            self.assertNotIn("${{", step_run)

    def test_triggers_permissions_and_concurrency_are_fork_safe(self):
        on_cfg = self.workflow["on"]
        self.assertEqual(on_cfg["workflow_dispatch"], {})
        for disabled_or_unsafe_trigger in (
            "push",
            "schedule",
            "pull_request",
            "pull_request_target",
            "issue_comment",
            "workflow_run",
        ):
            self.assertNotIn(disabled_or_unsafe_trigger, on_cfg)

        self.assertEqual(self.workflow["permissions"], {})
        self.assertEqual(
            self.workflow["concurrency"],
            {"group": "anneal-perf-tracking", "cancel-in-progress": "false"},
        )

    def test_job_pinning_env_stripping_and_token_scoping(self):
        self._assert_dispatch_and_credential_hardening(self.workflow)

        collect_job = self.workflow["jobs"]["collect"]
        self.assertEqual(collect_job["runs-on"], "ubuntu-24.04")
        self.assertEqual(collect_job["timeout-minutes"], "45")

        c_steps = collect_job["steps"]
        c_ids = [s.get("id") for s in c_steps]
        col_idx = c_ids.index("collect")
        sandbox = next(s for s in c_steps if s.get("id") == "sandbox")
        self.assertIn("bubblewrap", sandbox["run"])
        self.assertIn("/etc/apparmor.d/bwrap", sandbox["run"])
        self.assertIn("bwrap --unshare-all", sandbox["run"])
        self.assertIn("-- /true", sandbox["run"])
        checkout = next(s for s in c_steps if s.get("id") == "checkout")
        self.assertRegex(checkout["uses"], r"^actions/checkout@[0-9a-f]{40}$")
        nix = next(s for s in c_steps if s.get("id") == "nix")
        self.assertRegex(
            nix["uses"],
            r"^DeterminateSystems/determinate-nix-action@[0-9a-f]{40}$",
        )
        collect = next(s for s in c_steps if s.get("id") == "collect")
        fetch_targets = next(
            s for s in c_steps if s.get("id") == "fetch-targets"
        )
        self.assertLess(
            c_ids.index("unpack"), c_ids.index("fetch-targets")
        )
        self.assertLess(c_ids.index("fetch-targets"), col_idx)
        self.assertIn("fetch_zerocopy_dogfood.py", fetch_targets["run"])
        self.assertIn("ci/pins/zerocopy-dogfood.json", fetch_targets["run"])
        self.assertIn("bwrap --unshare-all", collect["run"])
        self.assertIn('--bind "$collect_tmp" /tmp', collect["run"])
        self.assertNotIn("--tmpfs /tmp", collect["run"])
        self.assertIn('--ro-bind "$PWD" "$PWD"', collect["run"])
        self.assertIn("perf_tracking.py collect", collect["run"])
        self.assertIn("--target-crate", collect["run"])
        self.assertIn("--git-repo", collect["run"])
        self.assertIn("perf_tracking.py validate", collect["run"])
        self.assertIn("perf_tracking.py validate-proof-units", collect["run"])
        self.assertIn("perf_tracking.py validate-semantics-detail", collect["run"])
        self.assertNotIn("check-budgets", collect["run"])

        prepare = next(s for s in c_steps if s.get("id") == "prepare-publish")
        self.assertIn("check_perf_zone2_clean.py", prepare["run"])
        self.assertIn("--repo-url", prepare["run"])
        self.assertEqual(
            prepare["env"]["HISTORY_PATH"],
            "${{ runner.temp }}/anneal-perf-records.jsonl",
        )

        check_budgets = next(s for s in c_steps if s.get("id") == "check-budgets")
        self.assertIn("perf_tracking.py check-budgets", check_budgets["run"])
        self.assertIn("--budgets ci/perf_budgets.json", check_budgets["run"])
        self.assertIn('--history "$HISTORY_PATH"', check_budgets["run"])
        self.assertEqual(
            check_budgets["env"]["HISTORY_PATH"],
            "${{ runner.temp }}/anneal-perf-records.jsonl",
        )

        manifest_step = next(s for s in c_steps if s.get("id") == "manifest")
        self.assertIn(
            "sha256sum --check --strict trusted/root-manifest.sha256",
            manifest_step["run"],
        )
        for forbidden in (".cargo", "rust-toolchain", "rust-toolchain.toml", ".gitmodules"):
            self.assertIn(forbidden, manifest_step["run"])

    def test_dispatch_and_credential_hardening_negative_controls(self):
        def _mutate_and_expect_fail(mutator):
            wf = copy.deepcopy(self.workflow)
            mutator(wf)
            with self.assertRaises(AssertionError):
                self._assert_dispatch_and_credential_hardening(wf)

        # 1. Dropping `&& github.ref == 'refs/heads/main'` on either job fails.
        _mutate_and_expect_fail(
            lambda wf: wf["jobs"]["collect"].__setitem__(
                "if", "github.repository == 'google/anneal'"
            )
        )
        _mutate_and_expect_fail(
            lambda wf: wf["jobs"]["collect-and-publish"].__setitem__(
                "if", "github.repository == 'google/anneal'"
            )
        )
        # 2. Granting `contents: write` to the collect job fails.
        _mutate_and_expect_fail(
            lambda wf: wf["jobs"]["collect"]["permissions"].__setitem__(
                "contents", "write"
            )
        )
        # 3. Dropping `ref: refs/heads/main` from checkout fails.
        _mutate_and_expect_fail(
            lambda wf: next(
                s for s in wf["jobs"]["collect"]["steps"] if s.get("id") == "checkout"
            )["with"].pop("ref")
        )
        # 4. Dropping `github-token: ''` from determinate-nix-action fails.
        _mutate_and_expect_fail(
            lambda wf: next(
                s for s in wf["jobs"]["collect"]["steps"] if s.get("id") == "nix"
            )["with"].pop("github-token")
        )
        # 5. Dropping first-parent or `$GITHUB_REF` check from manifest fails.
        def _drop_fp(wf):
            m = next(
                s for s in wf["jobs"]["collect"]["steps"] if s.get("id") == "manifest"
            )
            m["run"] = m["run"].replace(
                "git rev-list --first-parent refs/remotes/origin/main", "true"
            )

        _mutate_and_expect_fail(_drop_fp)

        def _drop_gref(wf):
            m = next(
                s for s in wf["jobs"]["collect"]["steps"] if s.get("id") == "manifest"
            )
            m["run"] = m["run"].replace('test "$GITHUB_REF" = refs/heads/main', "true")

        _mutate_and_expect_fail(_drop_gref)

        # 6. Exposing `GH_TOKEN` or `GIT_CONFIG_VALUE_0` in `prepare-publish`.
        _mutate_and_expect_fail(
            lambda wf: next(
                s
                for s in wf["jobs"]["collect"]["steps"]
                if s.get("id") == "prepare-publish"
            )["env"].__setitem__("GH_TOKEN", "${{ github.token }}")
        )
        mut_gitcfg = copy.deepcopy(self.workflow)
        prep_cfg = next(
            s
            for s in mut_gitcfg["jobs"]["collect"]["steps"]
            if s.get("id") == "prepare-publish"
        )
        prep_cfg["run"] += "\nexport GIT_CONFIG_VALUE_0=secret\n"
        with self.assertRaises(AssertionError) as gitcfg_err:
            self._assert_dispatch_and_credential_hardening(mut_gitcfg)
        self.assertIn("GIT_CONFIG_VALUE_0", str(gitcfg_err.exception))
        # 7. Running Python telemetry scripts inside `publish` fails.
        def _add_py_to_publish(wf):
            pub = next(
                s
                for s in wf["jobs"]["collect-and-publish"]["steps"]
                if s.get("id") == "publish"
            )
            pub["run"] += "\n/usr/bin/python3 -I -B ci/perf_tracking.py append a b\n"

        _mutate_and_expect_fail(_add_py_to_publish)


class PerfWorkflowPublishExecutionCases:
    """`PerfWorkflowPublishExecutionTests` methods for executing the performance
    workflow's ref-guard, prepare, publish, and budget steps."""

    def setUp(self):
        self.workflow = load_workflow(WORKFLOW_PATH)
        self.validate_ref_script = find_workflow_step(
            self.workflow, "collect", step_id="validate-ref"
        )["run"]
        self.manifest_script = find_workflow_step(
            self.workflow, "collect", step_id="manifest"
        )["run"]
        self.prepare_script = find_workflow_step(
            self.workflow, "collect", step_id="prepare-publish"
        )["run"]
        self.check_budgets_script = find_workflow_step(
            self.workflow, "collect", step_id="check-budgets"
        )["run"]
        self.publish_script = find_workflow_step(
            self.workflow, "collect-and-publish", step_id="publish"
        )["run"]
        self.enforce_budgets_script = find_workflow_step(
            self.workflow, "collect-and-publish", step_id="enforce-budgets"
        )["run"]

    def _run_prepare(
        self,
        *,
        fx: WorkflowRepoFixture,
        bare_repo: Path,
        record: dict,
        tmp_root: Path,
        summary_path: Path,
        stage_archive: Path,
    ):
        rec_path = tmp_root / "record.json"
        rec_path.write_text(json.dumps(record), encoding="utf-8")
        pu_path = tmp_root / "proof-units.json"
        sd_path = tmp_root / "semantics-detail.json"
        ts = "2026-11-23T06:00:00Z"
        pu = perf_tracking.build_proof_units_payload(
            unit_entries=[],
            commit_meta=record["commit"],
            repo="google/anneal",
            evaluated_at_utc=ts,
        )
        sd = perf_tracking.build_semantics_detail_row(
            anneal_root=ANNEAL_DIR,
            commit_meta=record["commit"],
            repo="google/anneal",
            profile=record["environment"]["profile"],
            evaluated_at_utc=ts,
            unit_entries=[],
            measured_categories=["verify", "zerocopy_proofs"],
        )
        pu_path.write_text(json.dumps(pu), encoding="utf-8")
        sd_path.write_text(json.dumps(sd), encoding="utf-8")
        runner_temp = tmp_root / "runner_temp"
        runner_temp.mkdir(exist_ok=True)
        history_repo = tmp_root / "history_repo"
        if not (history_repo / ".git").exists():
            subprocess.run(
                ["git", "init", "--quiet", str(history_repo)],
                check=True,
                capture_output=True,
            )
        gh_out = tmp_root / "github_output.txt"
        gh_out.write_text("", encoding="utf-8")
        env = os.environ.copy()
        env.pop("GH_TOKEN", None)
        env.pop("GIT_CONFIG_VALUE_0", None)
        env.update(
            {
                "ANNEAL_PERF_REPO_ROOT": str(history_repo),
                "REPO_REMOTE_URL": bare_repo.as_uri(),
                "RECORD_PATH": str(rec_path),
                "PROOF_UNITS_PATH": str(pu_path),
                "SEMANTICS_DETAIL_PATH": str(sd_path),
                "HISTORY_PATH": str(runner_temp / "anneal-perf-records.jsonl"),
                "STAGE_ARCHIVE": str(stage_archive),
                "PROFILE_NAME": "github-ubuntu-24.04-x86_64",
                "RUNNER_TEMP": str(runner_temp),
                "GITHUB_STEP_SUMMARY": str(summary_path),
                "GITHUB_OUTPUT": str(gh_out),
            }
        )
        res = fx.run_bash(self.prepare_script, cwd=ANNEAL_DIR, env=env, strict=False)
        digest = ""
        for line in gh_out.read_text(encoding="utf-8").splitlines():
            if line.startswith("stage_sha256="):
                digest = line.split("=", 1)[1].strip()
        return res, digest

    def _run_publish_only(
        self,
        *,
        fx: WorkflowRepoFixture,
        bare_repo: Path,
        tmp_root: Path,
        stage_archive: Path,
        stage_sha256: str,
        extra_env: dict[str, str] | None = None,
    ):
        runner_temp = tmp_root / "runner_temp"
        runner_temp.mkdir(exist_ok=True)
        env = os.environ.copy()
        env.update(
            {
                "GH_TOKEN": "test-dummy-token",
                "REPO_REMOTE_URL": bare_repo.as_uri(),
                "STAGE_ARCHIVE": str(stage_archive),
                "STAGE_SHA256": stage_sha256,
                "RUNNER_TEMP": str(runner_temp),
                "BASH_ENV": "",
                "ENV": "",
                "LD_PRELOAD": "",
                "LD_LIBRARY_PATH": "",
                "GIT_CONFIG_GLOBAL": "/dev/null",
                "GIT_CONFIG_NOSYSTEM": "1",
            }
        )
        if extra_env:
            env.update(extra_env)
        return fx.run_bash(self.publish_script, cwd=ANNEAL_DIR, env=env, strict=False)

    def _run_publish(
        self,
        *,
        fx: WorkflowRepoFixture,
        bare_repo: Path,
        record: dict,
        tmp_root: Path,
        summary_path: Path,
    ):
        stage_archive = tmp_root / "anneal-perf-stage.tar.gz"
        prep_res, digest = self._run_prepare(
            fx=fx,
            bare_repo=bare_repo,
            record=record,
            tmp_root=tmp_root,
            summary_path=summary_path,
            stage_archive=stage_archive,
        )
        if prep_res.returncode != 0:
            return prep_res
        return self._run_publish_only(
            fx=fx,
            bare_repo=bare_repo,
            tmp_root=tmp_root,
            stage_archive=stage_archive,
            stage_sha256=digest,
        )

    def test_validate_ref_and_manifest_first_parent_guard(self):
        manifest_offline = self.manifest_script.replace(
            "git fetch --force origin +refs/heads/main:refs/remotes/origin/main",
            "true",
        )
        with WorkflowRepoFixture(prefix="anneal-perf-refguard-") as fx:
            repo = fx.root / "repo"
            runner_temp = fx.root / "runner_temp"
            runner_temp.mkdir()
            (repo / "trusted").mkdir(parents=True)
            manifest_lines = []
            for name in ("Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"):
                data = f"# {name}\n".encode("utf-8")
                (repo / name).write_bytes(data)
                manifest_lines.append(
                    f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                )
            (repo / "trusted/root-manifest.sha256").write_text(
                "".join(manifest_lines), encoding="utf-8"
            )
            fx.git(fx.root, "init", "-q", "--initial-branch=main", str(repo))
            fx.git(repo, "add", ".")
            fx.git(
                repo, "-c", "user.name=T", "-c", "user.email=t@e", "commit", "-qm", "c0"
            )
            base_tree = fx.git(repo, "rev-parse", "HEAD^{tree}").stdout.strip()
            head_sha = fx.git(repo, "rev-parse", "HEAD").stdout.strip()
            # Build 2,000 first-parent commits (>80 KiB) so `grep -Fxq` on the
            # temp file verifies no SIGPIPE on large histories.
            fi_lines = []
            for idx in range(1, 2001):
                msg = f"c{idx}\n"
                parent = head_sha if idx == 1 else f":{idx - 1}"
                fi_lines.append(
                    f"commit refs/heads/main\nmark :{idx}\n"
                    f"committer T <t@e> 1700000000 +0000\n"
                    f"data {len(msg)}\n{msg}from {parent}\n"
                )
                if idx == 2000:
                    newer = "newer tip commit\n"
                    fi_lines.append(
                        f"M 100644 inline newer.txt\ndata {len(newer)}\n{newer}"
                    )
            subprocess.run(
                ["git", "fast-import", "--quiet"],
                cwd=repo,
                input="".join(fi_lines),
                text=True,
                check=True,
            )
            tip_sha = fx.git(repo, "rev-parse", "refs/heads/main").stdout.strip()
            self.assertNotEqual(tip_sha, head_sha)
            fx.git(repo, "checkout", "--force", "--quiet", "--detach", tip_sha)
            self.assertTrue((repo / "newer.txt").is_file())
            fx.git(repo, "update-ref", "refs/remotes/origin/main", tip_sha)
            side_sha = fx.git(
                repo,
                "-c",
                "user.name=T",
                "-c",
                "user.email=t@e",
                "commit-tree",
                base_tree,
                "-m",
                "side",
            ).stdout.strip()

            base_env = {
                **os.environ,
                "GITHUB_REF": "refs/heads/main",
                "GITHUB_WORKSPACE": str(repo),
                "RUNNER_TEMP": str(runner_temp),
                "TRIGGER_SHA": head_sha,
            }
            ok_ref = fx.run_bash(
                self.validate_ref_script, cwd=repo, env=base_env, strict=False
            )
            self.assertEqual(ok_ref.returncode, 0, ok_ref.stdout + ok_ref.stderr)
            ok_man = fx.run_bash(
                manifest_offline, cwd=repo, env=base_env, strict=False
            )
            self.assertEqual(ok_man.returncode, 0, ok_man.stdout + ok_man.stderr)
            self.assertEqual(fx.git(repo, "rev-parse", "HEAD").stdout.strip(), head_sha)
            self.assertEqual(
                fx.git(repo, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip(),
                "main",
            )
            self.assertFalse((repo / "newer.txt").exists())

            bad_ref_env = {**base_env, "GITHUB_REF": "refs/heads/feature"}
            self.assertNotEqual(
                fx.run_bash(
                    self.validate_ref_script, cwd=repo, env=bad_ref_env, strict=False
                ).returncode,
                0,
            )
            self.assertNotEqual(
                fx.run_bash(
                    manifest_offline, cwd=repo, env=bad_ref_env, strict=False
                ).returncode,
                0,
            )
            bad_trig_env = {**base_env, "TRIGGER_SHA": side_sha}
            self.assertNotEqual(
                fx.run_bash(
                    manifest_offline, cwd=repo, env=bad_trig_env, strict=False
                ).returncode,
                0,
            )
            fx.git(repo, "checkout", "--quiet", "--detach", side_sha)
            self.assertNotEqual(
                fx.run_bash(
                    manifest_offline, cwd=repo, env=base_env, strict=False
                ).returncode,
                0,
            )

    def test_orphan_creation_cotenancy_idempotency_and_cas_retry(self):
        with WorkflowRepoFixture(prefix="anneal-perf-pub-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "step_summary.md"

            # 1. Initial creation on empty remote creates orphan benchmark-data.
            rec1 = _make_record(1, 1000, subject="First commit")
            res1 = self._run_publish(
                fx=fx, bare_repo=bare, record=rec1, tmp_root=root, summary_path=summary
            )
            self.assertEqual(res1.returncode, 0, res1.stdout + res1.stderr)
            self.assertIn("First commit", summary.read_text(encoding="utf-8"))

            inspect = fx.clone_repo(bare, "inspect", branch="benchmark-data")
            self.assertTrue((inspect / "anneal/records.jsonl").is_file())
            self.assertTrue((inspect / "anneal/proof-units.json").is_file())
            self.assertTrue((inspect / "anneal/semantics-detail.jsonl").is_file())
            self.assertTrue((inspect / "dashboard/index.html").is_file())
            self.assertTrue((inspect / "dashboard/data.json").is_file())

            # 2. Pre-existing sibling branch files survive publishes.
            (inspect / "external").mkdir(parents=True, exist_ok=True)
            (inspect / "external/index.html").write_text(
                "<html>Sibling</html>\n", encoding="utf-8"
            )
            (inspect / "external/data.js").write_text(
                "window.SIBLING_DATA = {};\n", encoding="utf-8"
            )
            fx.git(inspect, "config", "user.name", "Test")
            fx.git(inspect, "config", "user.email", "t@example.com")
            fx.commit_all(
                inspect,
                "Add sibling files",
                paths=("external/index.html", "external/data.js"),
            )
            fx.git(inspect, "push", "-q", "origin", "benchmark-data")

            # 3. Idempotent same-SHA rerun keeps 1 record and sibling files.
            res_dup = self._run_publish(
                fx=fx, bare_repo=bare, record=rec1, tmp_root=root, summary_path=summary
            )
            self.assertEqual(res_dup.returncode, 0, res_dup.stdout + res_dup.stderr)

            # 4. Disjoint sibling push CAS retry succeeds on attempt 2.
            concurrent_work = fx.clone_repo(
                bare, "concurrent_work", branch="benchmark-data"
            )
            fx.git(concurrent_work, "config", "user.name", "Other")
            fx.git(concurrent_work, "config", "user.email", "o@example.com")
            (concurrent_work / "external/index.html").write_text(
                "<html>Sibling v2</html>\n", encoding="utf-8"
            )
            concurrent_sha = fx.commit_all(
                concurrent_work,
                "Concurrent sibling push",
                paths=("external/index.html",),
            )
            fx.git(
                bare,
                "--git-dir",
                str(bare),
                "fetch",
                "--quiet",
                str(concurrent_work),
                f"{concurrent_sha}:refs/tmp/concurrent",
            )
            marker = root / "cas_hook_fired"
            fx.write_executable(
                bare / "hooks/pre-receive",
                "#!/usr/bin/env bash\nset -euo pipefail\nunset GIT_QUARANTINE_PATH\n"
                f"if [ ! -f '{marker}' ]; then\n"
                f"  touch '{marker}'\n"
                f"  git update-ref refs/heads/benchmark-data '{concurrent_sha}'\n"
                "  echo 'simulated concurrent push race' >&2\n  exit 1\nfi\n",
            )

            rec3 = _make_record(3, 3000, subject="Third commit")
            res_cas = self._run_publish(
                fx=fx, bare_repo=bare, record=rec3, tmp_root=root, summary_path=summary
            )
            self.assertEqual(res_cas.returncode, 0, res_cas.stdout + res_cas.stderr)
            self.assertIn("conflicted; retrying", res_cas.stderr)

            fx.git(inspect, "fetch", "--quiet", "origin", "benchmark-data")
            fx.git(inspect, "checkout", "--quiet", "FETCH_HEAD")
            self.assertEqual(
                (inspect / "external/index.html").read_text(encoding="utf-8"),
                "<html>Sibling v2</html>\n",
            )
            self.assertEqual(
                (inspect / "external/data.js").read_text(encoding="utf-8"),
                "window.SIBLING_DATA = {};\n",
            )
            final_records = perf_tracking.load_records_jsonl(
                inspect / "anneal/records.jsonl"
            )
            self.assertEqual(
                [r["commit"]["sha"] for r in final_records],
                [rec1["commit"]["sha"], rec3["commit"]["sha"]],
            )

            # Non-main and older-main commits must not regress proof-units.json.
            (bare / "hooks/pre-receive").unlink()
            for br, ts, sid in (("feat/x", 9000, 10), ("main", 1500, 11)):
                ro = _make_record(sid, ts)
                ro["commit"]["branch"] = br
                res_ro = self._run_publish(
                    fx=fx,
                    bare_repo=bare,
                    record=ro,
                    tmp_root=root,
                    summary_path=summary,
                )
                self.assertEqual(res_ro.returncode, 0, res_ro.stdout + res_ro.stderr)
            fx.git(inspect, "pull", "--ff-only", "-q", "origin", "benchmark-data")
            self.assertEqual(
                perf_tracking.load_proof_units(
                    inspect / "anneal/proof-units.json"
                )["commit_sha"],
                rec3["commit"]["sha"],
            )

            # 5. Conflicting concurrent update to `anneal/records.jsonl` fails
            # closed rather than clobbering.
            stage_conflict = root / "stage_conflict.tar.gz"
            rec4 = _make_record(4, 4000, subject="Fourth commit")
            prep_ok, digest_conflict = self._run_prepare(
                fx=fx,
                bare_repo=bare,
                record=rec4,
                tmp_root=root,
                summary_path=summary,
                stage_archive=stage_conflict,
            )
            self.assertEqual(prep_ok.returncode, 0, prep_ok.stdout + prep_ok.stderr)

            conflict_work = fx.clone_repo(
                bare, "conflict_work", branch="benchmark-data"
            )
            fx.git(conflict_work, "config", "user.name", "Other")
            fx.git(conflict_work, "config", "user.email", "o@example.com")
            perf_tracking.append_record(
                conflict_work / "anneal/records.jsonl",
                _make_record(5, 5000, subject="Concurrent telemetry racer"),
            )
            fx.commit_all(
                conflict_work, "Concurrent telemetry push", paths=("anneal/records.jsonl",)
            )
            fx.git(conflict_work, "push", "-q", "origin", "benchmark-data")

            res_conflict = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=stage_conflict,
                stage_sha256=digest_conflict,
            )
            self.assertNotEqual(res_conflict.returncode, 0)
            self.assertIn("modified anneal/records.jsonl", res_conflict.stderr)

            # 6. Conflicting concurrent update to proof-units.json or
            # semantics-detail.jsonl also fails closed.
            for idx, (rel_path, mut_fn) in enumerate(
                (
                    (
                        "anneal/proof-units.json",
                        lambda p: p.write_text(
                            json.dumps(
                                perf_tracking.build_proof_units_payload(
                                    unit_entries=[],
                                    commit_meta=_make_record(20, 20000)["commit"],
                                    repo="google/anneal",
                                    evaluated_at_utc="2026-12-01T00:00:00Z",
                                )
                            ),
                            encoding="utf-8",
                        ),
                    ),
                    (
                        "anneal/semantics-detail.jsonl",
                        lambda p: perf_tracking.append_semantics_detail(
                            p,
                            perf_tracking.build_semantics_detail_row(
                                anneal_root=ANNEAL_DIR,
                                commit_meta=_make_record(21, 21000)["commit"],
                                repo="google/anneal",
                                profile="github-ubuntu-24.04-x86_64",
                                evaluated_at_utc="2026-12-01T00:00:00Z",
                                unit_entries=[],
                                measured_categories=["verify"],
                            ),
                        ),
                    ),
                ),
                start=1,
            ):
                st_arc = root / f"stage_race_{idx}.tar.gz"
                rec_race = _make_record(30 + idx, 30000 + idx)
                prep_r, dig_r = self._run_prepare(
                    fx=fx,
                    bare_repo=bare,
                    record=rec_race,
                    tmp_root=root,
                    summary_path=summary,
                    stage_archive=st_arc,
                )
                self.assertEqual(prep_r.returncode, 0, prep_r.stdout + prep_r.stderr)
                fx.git(conflict_work, "pull", "--ff-only", "-q", "origin", "benchmark-data")
                mut_fn(conflict_work / rel_path)
                fx.commit_all(conflict_work, f"Race {rel_path}", paths=(rel_path,))
                fx.git(conflict_work, "push", "-q", "origin", "benchmark-data")
                res_r = self._run_publish_only(
                    fx=fx,
                    bare_repo=bare,
                    tmp_root=root,
                    stage_archive=st_arc,
                    stage_sha256=dig_r,
                )
                self.assertNotEqual(res_r.returncode, 0)
                self.assertIn(rel_path, res_r.stderr)

    def test_publish_rejects_bad_digest_symlink_and_traversal_archives(self):
        with WorkflowRepoFixture(prefix="anneal-perf-badarc-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "summary.md"
            stage_arc = root / "stage.tar.gz"
            prep, digest = self._run_prepare(
                fx=fx,
                bare_repo=bare,
                record=_make_record(1, 1000),
                tmp_root=root,
                summary_path=summary,
                stage_archive=stage_arc,
            )
            self.assertEqual(prep.returncode, 0, prep.stdout + prep.stderr)

            # 1. Wrong SHA-256 digest fails closed.
            bad_dig = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=stage_arc,
                stage_sha256="0" * 64,
            )
            self.assertNotEqual(bad_dig.returncode, 0)

            # 2. Archive containing a symlink fails closed before extraction.
            sym_arc = root / "sym.tar.gz"
            with tarfile.open(sym_arc, "w:gz") as tf:
                info = tarfile.TarInfo("dashboard/escape")
                info.type = tarfile.SYMTYPE
                info.linkname = "/etc/passwd"
                tf.addfile(info)
            sym_res = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=sym_arc,
                stage_sha256=hashlib.sha256(sym_arc.read_bytes()).hexdigest(),
            )
            self.assertNotEqual(sym_res.returncode, 0)
            self.assertIn("disallowed archive entry type", sym_res.stderr)

            # 3. Archive containing `../` traversal fails closed.
            trav_arc = root / "trav.tar.gz"
            with tarfile.open(trav_arc, "w:gz") as tf:
                payload = b"evil\n"
                info = tarfile.TarInfo("../escape.txt")
                info.size = len(payload)
                import io

                tf.addfile(info, io.BytesIO(payload))
            trav_res = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=trav_arc,
                stage_sha256=hashlib.sha256(trav_arc.read_bytes()).hexdigest(),
            )
            self.assertNotEqual(trav_res.returncode, 0)
            self.assertIn("disallowed archive entry path", trav_res.stderr)

    def test_publish_neutralizes_env_git_config(self):
        with WorkflowRepoFixture(prefix="anneal-perf-envgit-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "summary.md"
            stage_arc = root / "stage.tar.gz"
            prep, digest = self._run_prepare(
                fx=fx,
                bare_repo=bare,
                record=_make_record(1, 1000, subject="Env git test"),
                tmp_root=root,
                summary_path=summary,
                stage_archive=stage_arc,
            )
            self.assertEqual(prep.returncode, 0, prep.stdout + prep.stderr)

            evil_hooks = root / "evil_hooks"
            evil_hooks.mkdir()
            pwn_marker = root / "hook_ran"
            fx.write_executable(
                evil_hooks / "pre-commit",
                f"#!/usr/bin/env bash\ntouch '{pwn_marker}'\nexit 1\n",
            )
            res = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=stage_arc,
                stage_sha256=digest,
                extra_env={
                    "GIT_CONFIG_PARAMETERS": f"'core.hooksPath={evil_hooks}'",
                    "GIT_CONFIG_COUNT": "1",
                    "GIT_CONFIG_KEY_0": "core.hooksPath",
                    "GIT_CONFIG_VALUE_0": str(evil_hooks),
                    "GIT_EXEC_PATH": str(evil_hooks),
                },
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertFalse(pwn_marker.exists())

    def test_publish_retry_succeeds_after_ambiguous_push_error(self):
        with WorkflowRepoFixture(prefix="anneal-perf-ambig-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "step_summary.md"

            rec1 = _make_record(1, 1000, subject="First commit")
            res1 = self._run_publish(
                fx=fx, bare_repo=bare, record=rec1, tmp_root=root, summary_path=summary
            )
            self.assertEqual(res1.returncode, 0, res1.stdout + res1.stderr)

            stage_arc = root / "stage_rec2.tar.gz"
            rec2 = _make_record(2, 2000, subject="Second commit")
            prep2, digest2 = self._run_prepare(
                fx=fx,
                bare_repo=bare,
                record=rec2,
                tmp_root=root,
                summary_path=summary,
                stage_archive=stage_arc,
            )
            self.assertEqual(prep2.returncode, 0, prep2.stdout + prep2.stderr)

            # Extract the staged archive to build the exact landed commit.
            landed_work = fx.clone_repo(bare, "landed_work", branch="benchmark-data")
            fx.git(landed_work, "config", "user.name", "Other")
            fx.git(landed_work, "config", "user.email", "o@example.com")
            with tarfile.open(stage_arc, "r:gz") as tf:
                tf.extractall(root / "unpacked", filter="data")
            for src in (root / "unpacked/anneal").rglob("*"):
                if src.is_file():
                    dst = landed_work / src.relative_to(root / "unpacked")
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(src.read_bytes())
            for src in (root / "unpacked/dashboard").rglob("*"):
                if src.is_file():
                    dst = landed_work / src.relative_to(root / "unpacked")
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(src.read_bytes())
            landed_sha = fx.commit_all(
                landed_work,
                "Record Anneal performance telemetry",
                paths=("anneal", "dashboard"),
            )
            fx.git(
                bare,
                "--git-dir",
                str(bare),
                "fetch",
                "--quiet",
                str(landed_work),
                f"{landed_sha}:refs/tmp/landed",
            )

            marker = root / "ambiguous_push_fired"
            fx.write_executable(
                bare / "hooks/pre-receive",
                "#!/usr/bin/env bash\nset -euo pipefail\nunset GIT_QUARANTINE_PATH\n"
                f"if [ ! -f '{marker}' ]; then\n"
                f"  touch '{marker}'\n"
                f"  git update-ref refs/heads/benchmark-data '{landed_sha}'\n"
                "  echo 'simulated post-commit transport error' >&2\n  exit 1\nfi\n",
            )

            res2 = self._run_publish_only(
                fx=fx,
                bare_repo=bare,
                tmp_root=root,
                stage_archive=stage_arc,
                stage_sha256=digest2,
            )
            self.assertEqual(res2.returncode, 0, res2.stdout + res2.stderr)
            self.assertIn("conflicted; retrying", res2.stderr)

            inspect = fx.clone_repo(bare, "inspect", branch="benchmark-data")
            final_records = perf_tracking.load_records_jsonl(
                inspect / "anneal/records.jsonl"
            )
            self.assertEqual(
                [r["commit"]["sha"] for r in final_records],
                [rec1["commit"]["sha"], rec2["commit"]["sha"]],
            )

    def test_ls_remote_error_surfaces_stderr_and_fails_closed(self):
        with WorkflowRepoFixture(prefix="anneal-perf-lsremote-") as fx:
            root = fx.root
            missing_remote = root / "nonexistent-remote.git"
            summary = root / "summary.md"
            res = self._run_publish(
                fx=fx,
                bare_repo=missing_remote,
                record=_make_record(1, 1000),
                tmp_root=root,
                summary_path=summary,
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("Failed probing remote benchmark-data branch", res.stderr)
            self.assertIn("does not appear to be a git repository", res.stderr)

    def test_publish_persists_budget_breach_before_check_budgets_fails(self):
        with WorkflowRepoFixture(prefix="anneal-perf-breach-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "step_summary.md"

            breach_rec = _make_record(1, 1000, subject="Breach archive budget")
            breach_rec["metrics"]["artifact_size.archive.omnibus_tar_zst_bytes"] = (
                2_000_000_000
            )
            pub_res = self._run_publish(
                fx=fx, bare_repo=bare, record=breach_rec, tmp_root=root, summary_path=summary
            )
            self.assertEqual(pub_res.returncode, 0, pub_res.stdout + pub_res.stderr)
            self.assertIn("budget_breach", summary.read_text(encoding="utf-8"))

            inspect = fx.clone_repo(bare, "inspect", branch="benchmark-data")
            dash_data = json.loads(
                (inspect / "dashboard/data.json").read_text(encoding="utf-8")
            )
            self.assertEqual(len(dash_data["commits"]), 1)
            self.assertTrue(
                any(
                    a["kind"] == "budget_breach"
                    and a["metric"] == "artifact_size.archive.omnibus_tar_zst_bytes"
                    for a in dash_data["anomalies"]
                )
            )

            rec_path = fx.write_file("breach_record.json", json.dumps(breach_rec))
            env = os.environ.copy()
            env["RECORD_PATH"] = str(rec_path)
            env["HISTORY_PATH"] = str(root / "runner_temp/anneal-perf-records.jsonl")
            chk_res = fx.run_bash(
                self.check_budgets_script, cwd=ANNEAL_DIR, env=env, strict=False
            )
            self.assertNotEqual(chk_res.returncode, 0)
            self.assertIn("BUDGET VIOLATION", chk_res.stderr)
            self.assertIn("omnibus_tar_zst_bytes", chk_res.stderr)

            enf_fail = fx.run_bash(
                self.enforce_budgets_script,
                cwd=ANNEAL_DIR,
                env={**os.environ, "BUDGET_OUTCOME": "failure"},
                strict=False,
            )
            self.assertNotEqual(enf_fail.returncode, 0)
            self.assertIn(
                "::error title=Performance budget violation::", enf_fail.stdout
            )
            self.assertIn("outcome=failure", enf_fail.stdout)
            self.assertIn("Check performance budgets", enf_fail.stdout)
            enf_ok = fx.run_bash(
                self.enforce_budgets_script,
                cwd=ANNEAL_DIR,
                env={**os.environ, "BUDGET_OUTCOME": "success"},
                strict=False,
            )
            self.assertEqual(enf_ok.returncode, 0)

    def test_omnibus_budget_ceiling_accommodates_current_archive_with_headroom(self):
        budgets = json.loads(BUDGETS_PATH.read_text(encoding="utf-8"))
        rule = next(
            r
            for r in budgets["budgets"]
            if r.get("pattern") == "artifact_size.archive.omnibus_tar_zst_bytes"
        )
        self.assertEqual(rule["max_value"], 943_718_400)

        rec = _make_record(1, 1000)
        rec["metrics"]["artifact_size.archive.omnibus_tar_zst_bytes"] = 802_309_416
        with WorkflowRepoFixture(prefix="anneal-perf-ok-") as fx:
            rec_path = fx.write_file("record.json", json.dumps(rec))
            hist_path = fx.write_file("history.jsonl", "")
            env = os.environ.copy()
            env["RECORD_PATH"] = str(rec_path)
            env["HISTORY_PATH"] = str(hist_path)
            chk_res = fx.run_bash(
                self.check_budgets_script, cwd=ANNEAL_DIR, env=env, strict=False
            )
            self.assertEqual(chk_res.returncode, 0, chk_res.stdout + chk_res.stderr)

    def test_publish_hands_history_to_check_budgets_for_t_proof_regression_gate(self):
        with WorkflowRepoFixture(prefix="anneal-perf-tproof-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "step_summary.md"
            history_path = root / "runner_temp/anneal-perf-records.jsonl"

            def _t_proof_record(idx: int, val: float) -> dict:
                rec = _make_record(idx, 1000 + idx * 60, subject=f"Commit {idx}")
                rec["metrics"]["zerocopy_proofs.suite.t_proof_ms_per_fn"] = val
                rec["metrics"]["zerocopy_proofs.suite.verified_functions_count"] = 25
                return rec

            # Seed 5 baseline commits at 1000.0 ms/fn on benchmark-data.
            for idx in range(1, 6):
                res = self._run_publish(
                    fx=fx,
                    bare_repo=bare,
                    record=_t_proof_record(idx, 1000.0),
                    tmp_root=root,
                    summary_path=summary,
                )
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertTrue(history_path.is_file())

            # +15.0% delta passes check-budgets with persisted history.
            rec_ok = _t_proof_record(6, 1150.0)
            pub_ok = self._run_publish(
                fx=fx,
                bare_repo=bare,
                record=rec_ok,
                tmp_root=root,
                summary_path=summary,
            )
            self.assertEqual(pub_ok.returncode, 0, pub_ok.stdout + pub_ok.stderr)
            rec_ok_path = fx.write_file("rec_ok.json", json.dumps(rec_ok))
            env = os.environ.copy()
            env["RECORD_PATH"] = str(rec_ok_path)
            env["HISTORY_PATH"] = str(history_path)
            chk_ok = fx.run_bash(
                self.check_budgets_script, cwd=ANNEAL_DIR, env=env, strict=False
            )
            self.assertEqual(chk_ok.returncode, 0, chk_ok.stdout + chk_ok.stderr)

            # +16.0% regression is published first, then fails check-budgets.
            rec_bad = _t_proof_record(7, 1160.0)
            pub_bad = self._run_publish(
                fx=fx,
                bare_repo=bare,
                record=rec_bad,
                tmp_root=root,
                summary_path=summary,
            )
            self.assertEqual(pub_bad.returncode, 0, pub_bad.stdout + pub_bad.stderr)
            self.assertIn("budget_breach", summary.read_text(encoding="utf-8"))
            rec_bad_path = fx.write_file("rec_bad.json", json.dumps(rec_bad))
            env["RECORD_PATH"] = str(rec_bad_path)
            chk_bad = fx.run_bash(
                self.check_budgets_script, cwd=ANNEAL_DIR, env=env, strict=False
            )
            self.assertNotEqual(chk_bad.returncode, 0)
            self.assertIn("BUDGET VIOLATION", chk_bad.stderr)
            self.assertIn("zerocopy_proofs.suite.t_proof_ms_per_fn", chk_bad.stderr)

    def test_prepare_publish_fails_closed_on_zone2_leak_in_stage(self):
        with WorkflowRepoFixture(prefix="anneal-perf-z2leak-") as fx:
            root = fx.root
            bare = fx.init_repo("remote.git", bare=True)
            summary = root / "summary.md"
            stage_arc = root / "stage.tar.gz"
            rec = _make_record(1, 1000, subject="Good subject")
            # Leak an internal URL inside `environment.cpu_model` (Lane 1).
            rec["environment"]["cpu_model"] = "Host at http://" + "go/" + "internal-fleet"
            res, _ = self._run_prepare(
                fx=fx,
                bare_repo=bare,
                record=rec,
                tmp_root=root,
                summary_path=summary,
                stage_archive=stage_arc,
            )
            self.assertEqual(res.returncode, 3, res.stdout + res.stderr)
            self.assertFalse(stage_arc.exists())
            self.assertIn("ZONE-2 SANITIZER VIOLATION", res.stderr)
