# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""The `anneal-pr-hygiene.yml` workflow that runs `check_pr_hygiene.py`."""

from .support import (
    find_workflow_step,
    load_workflow,
    os,
    re,
    REPO_ROOT,
    SOURCE,
    tomllib,
    WorkflowRepoFixture,
)


class PrHygieneWorkflowCases:
    """`check_pr_hygiene.py` reads Git history and PR event metadata, which
    `ci-core` sandboxes do not provide, so it runs in its own workflow. The
    job is required, but its diff and commit-message checks are waivable
    with a `Skip-pr-hygiene:` trailer on the PR's tip commit."""

    PATH = REPO_ROOT / ".github/workflows/anneal-pr-hygiene.yml"
    ON_PR = "github.event_name == 'pull_request'"
    ON_MERGE_GROUP = "github.event_name == 'merge_group'"

    def setUp(self):
        self.workflow = load_workflow(self.PATH)
        self.job = self.workflow["jobs"]["pr-hygiene"]
        self.step = find_workflow_step(
            self.workflow, "pr-hygiene", step_name="Run PR hygiene check"
        )

    def test_pr_hygiene_workflow_is_read_only(self):
        wf = self.workflow
        self.assertEqual(wf["name"], "Anneal PR Hygiene")
        self.assertEqual(wf["permissions"], {})
        # Merge group runs have no checkout, so no `anneal/` directory
        # exists for a workflow-level default to enter.
        self.assertNotIn("defaults", wf)
        self.assertEqual(list(wf["jobs"]), ["pr-hygiene"])
        job = self.job
        self.assertEqual(job["name"], "PR hygiene")
        self.assertEqual(job["runs-on"], "ubuntu-latest")
        # The fork approval step lists the PR's reviews.
        self.assertEqual(
            job["permissions"], {"contents": "read", "pull-requests": "read"}
        )
        self.assertNotIn("defaults", job)
        self.assertEqual(job["env"], {
            "ACTIONS_CACHE_URL": "",
            "ACTIONS_RESULTS_URL": "",
            "ACTIONS_RUNTIME_TOKEN": "",
            "ACTIONS_RUNTIME_URL": "",
        })

    def test_triggers_and_concurrency(self):
        wf = self.workflow
        self.assertEqual(set(wf["on"]), {"pull_request", "merge_group"})
        # `edited` re-checks retitled and retargeted PRs.
        self.assertEqual(
            wf["on"]["pull_request"],
            {"types": ["opened", "synchronize", "reopened", "edited"]},
        )
        self.assertIn(wf["on"]["merge_group"], (None, "", {}))
        # A merge group run must report for its exact commit.
        self.assertEqual(wf["concurrency"], {
            "group": "${{ github.workflow }}-${{ github.ref }}",
            "cancel-in-progress": "${{ " + self.ON_PR + " }}",
        })

    def test_every_pull_request_event_runs_the_full_check(self):
        # A fast path for description-only edits would let an edit replace
        # a failing result for the same head with a passing one.
        self.assertNotIn("github.event.changes", self.PATH.read_text())
        steps = self.job["steps"]
        self.assertEqual(
            [s.get("if") for s in steps],
            [self.ON_PR, self.ON_PR,
             "${{ !cancelled() && " + self.ON_PR + " }}",
             "${{ !cancelled() && " + self.ON_PR + " }}",
             self.ON_MERGE_GROUP],
        )
        checkout = steps[0]
        self.assertEqual(
            checkout["uses"],
            "actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1",
        )
        # `merge_base(base, head)` needs history; no token may persist.
        self.assertEqual(
            checkout["with"],
            {"fetch-depth": "0", "persist-credentials": "false"},
        )
        # The fork approval step runs before any checked-out code.
        self.assertEqual(steps[1]["name"], "Require owner approval on fork PRs")
        self.assertIs(steps[2], self.step)
        self.assertNotIn("working-directory", self.step)

    def test_merge_group_step_needs_no_checkout(self):
        step = self.job["steps"][-1]
        self.assertEqual(step["name"], "Skip PR hygiene on merge groups")
        self.assertNotIn("uses", step)
        self.assertNotIn("working-directory", step)
        self.assertNotIn("${{", step["run"])
        with WorkflowRepoFixture(prefix="anneal-pr-hygiene-mq-") as fx:
            empty = fx.mkdir("workspace")
            res = fx.run_bash(step["run"], cwd=empty)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("::notice::", res.stdout)

    def test_title_regex_matches_commit_policy(self):
        checks_cfg = tomllib.loads((REPO_ROOT / "ci/checks.toml").read_text())
        policy = checks_cfg["commit_policy"]["forbid_message_regex"]
        self.assertEqual(policy, r"\b[T]ODO\b")
        flags = re.findall(r"--forbid-pr-title-regex '([^']*)'",
                           self.step["run"])
        self.assertEqual(flags, [policy])
        # Title equality applies only to single-commit PRs and is checked
        # by publishing tooling, not here.
        self.assertNotIn("--pr-title ", self.step["run"])

    def test_pr_hygiene_step_reads_event_data_from_env(self):
        step = self.step
        # Event data reaches the script only through `env`, never by
        # template expansion inside `run`.
        self.assertNotIn("${{", step["run"])
        self.assertEqual(step["env"], {
            "PR_BASE_SHA": "${{ github.event.pull_request.base.sha }}",
            "PR_HEAD_SHA": "${{ github.event.pull_request.head.sha }}",
            "PR_AUTHOR_TYPE": "${{ github.event.pull_request.user.type }}",
            "PR_TITLE": "${{ github.event.pull_request.title }}",
        })
        self.assertIn("set -euo pipefail", step["run"])

    def test_pr_hygiene_step_behavior(self):
        step = self.step
        marker = "TO" + "DO"
        trailer = "Agent-authored-by: AI agent acting on joshlf's behalf"
        with WorkflowRepoFixture(prefix="anneal-pr-hygiene-step-") as fx:
            root = fx.init_repo("repo")
            fx.write_bytes(
                "repo/ci/check_pr_hygiene.py",
                (SOURCE / "check_pr_hygiene.py").read_bytes(),
            )
            rules = (
                "<!-- code-review-rules:begin -->\nR\n"
                "<!-- code-review-rules:end -->\n"
            )
            fx.write_file("repo/AGENTS.md", rules)
            fx.write_file("repo/THIRD_PARTY_NOTICES.md", "# Notices\n")
            base = fx.commit_all(root, "init")
            fx.write_file("repo/ci/new.py", "X = 1\n")
            head = fx.commit_all(root, "[ci] Add a file without a header")
            summary = fx.root / "summary.md"

            def run(author_type="User", title="[ci] Add a file", sha=None):
                env = os.environ.copy()
                env.pop("GITHUB_STEP_SUMMARY", None)
                env.update(
                    PR_BASE_SHA=base,
                    PR_HEAD_SHA=sha or head,
                    PR_AUTHOR_TYPE=author_type,
                    PR_TITLE=title,
                    GITHUB_STEP_SUMMARY=str(summary),
                )
                return fx.run_bash(step["run"], cwd=root, env=env)

            res = run()
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("[header] ci/new.py", res.stderr)
            self.assertNotIn("--skip-commit-messages", res.stderr)
            res = run(author_type="Bot")
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("skipped: --skip-commit-messages", res.stderr)
            res = run(title=f"[ci] Add a file ({marker})")
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("[pr-title-policy]", res.stderr)
            self.assertFalse(summary.exists())

            # The tip commit waives the header finding loudly.
            fx.git(root, "commit", "-q", "--amend", "-m",
                   "[ci] Add a file without a header\n\n"
                   "Skip-pr-hygiene: header -- Fixture without a header.\n"
                   f"{trailer}\n")
            waived = fx.git(root, "rev-parse", "HEAD").stdout.strip()
            res = run(sha=waived)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("::warning file=ci/new.py,line=1,",
                          res.stdout)
            self.assertIn("Fixture without a header.", summary.read_text())
            # A waiver cannot cover the title policy.
            res = run(sha=waived, title=f"{marker}: header")
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("[pr-title-policy]", res.stderr)

    def test_fork_step_reads_event_data_from_env(self):
        step = self.job["steps"][1]
        self.assertEqual(step["name"], "Require owner approval on fork PRs")
        self.assertNotIn("${{", step["run"])
        self.assertEqual(step["env"], {
            "PR_BASE_REF": "${{ github.event.pull_request.base.ref }}",
            "PR_HEAD_SHA": "${{ github.event.pull_request.head.sha }}",
            "PR_HEAD_REPO":
                "${{ github.event.pull_request.head.repo.full_name }}",
            "PR_NUMBER": "${{ github.event.pull_request.number }}",
            "REPO": "${{ github.repository }}",
            "GH_TOKEN": "${{ github.token }}",
            "API_URL": "${{ github.api_url }}",
        })
        self.assertIn("set -euo pipefail", step["run"])
        # The script and owner list come from the live base branch, never
        # the fork's checkout, and run in isolated mode.
        self.assertIn('base="refs/remotes/origin/$PR_BASE_REF"', step["run"])
        self.assertIn('git show "$base:ci/check_fork_approval.py"',
                      step["run"])
        self.assertIn('git show "$base:ci/checks.toml"', step["run"])
        self.assertIn('python3 -I -B "$RUNNER_TEMP/check_fork_approval.py"',
                      step["run"])

    def test_fork_step_behavior(self):
        from test_check_fork_approval import fake_github, review

        step = self.job["steps"][1]
        with WorkflowRepoFixture(prefix="anneal-pr-hygiene-fork-") as fx:
            root = fx.init_repo("repo")
            fx.write_file("repo/README.md", "x\n")
            no_script = fx.commit_all(root, "init")
            fx.write_bytes(
                "repo/ci/check_fork_approval.py",
                (SOURCE / "check_fork_approval.py").read_bytes(),
            )
            fx.write_file("repo/ci/checks.toml",
                          "[tcb]\nowner_user_ids = [1, 2]\n")
            base = fx.commit_all(root, "add the check")
            fx.write_file("repo/ci/checks.toml",
                          "[tcb]\nowner_user_ids = [1, 2, 3]\n")
            newer = fx.commit_all(root, "add an owner")
            # The fork branches from `base`, rewrites the check to pass, and
            # adds itself as an owner.
            fx.git(root, "checkout", "-q", "-b", "fork", base)
            fx.write_file("repo/ci/check_fork_approval.py",
                          "import sys\nsys.exit(0)\n")
            fx.write_file("repo/ci/checks.toml",
                          "[tcb]\nowner_user_ids = [1, 2, 9]\n")
            fx.write_file("repo/json.py", "import sys\nsys.exit(0)\n")
            head = fx.commit_all(root, "fork edits")
            runner_temp = fx.mkdir("runner-temp")

            def run(url, head_repo="evil/r", base_commit=newer):
                fx.git(root, "update-ref", "refs/remotes/origin/main",
                       base_commit)
                env = os.environ.copy()
                env.update(
                    PR_BASE_REF="main",
                    PR_HEAD_SHA=head,
                    PR_HEAD_REPO=head_repo,
                    PR_NUMBER="7",
                    REPO="o/r",
                    GH_TOKEN="tok",
                    API_URL=url,
                    RUNNER_TEMP=str(runner_temp),
                )
                return fx.run_bash(step["run"], cwd=root, env=env)

            unapproved = [review(9, "APPROVED", head),
                          review(2, "APPROVED", base)]
            with fake_github(unapproved) as url:
                res = run(url, head_repo="o/r", base_commit=no_script)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("Not a fork PR", res.stdout)
                res = run(url)
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                self.assertIn("::error::", res.stdout)
                # A deleted fork has no head repository name.
                res = run(url, head_repo="")
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                # Before the check exists on the base branch, forks fail.
                res = run(url, base_commit=no_script)
                self.assertNotEqual(res.returncode, 0,
                                    res.stdout + res.stderr)
            with fake_github([review(2, "APPROVED", head)]) as url:
                res = run(url)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            # The owner list is read from the base branch as fetched, not
            # from the commit the PR was opened against.
            with fake_github([review(3, "APPROVED", head)]) as url:
                res = run(url, base_commit=base)
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                res = run(url)
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

    def test_phase0_tripwire_diff_step_reads_event_data_from_env(self):
        step = find_workflow_step(
            self.workflow,
            "pr-hygiene",
            step_name="Run Phase-0 tripwire and Miri corpus diff checks",
        )
        self.assertNotIn("${{", step["run"])
        self.assertEqual(step["env"], {
            "PR_BASE_SHA": "${{ github.event.pull_request.base.sha }}",
            "PR_HEAD_SHA": "${{ github.event.pull_request.head.sha }}",
        })
        self.assertIn("set -euo pipefail", step["run"])
        self.assertIn("ci/check_phase0_tripwires.py", step["run"])
        self.assertIn("--mode", step["run"])
        self.assertIn("phase0-diff", step["run"])
        self.assertIn("phase1-cleanup", step["run"])
        self.assertIn("ci/run_miri_ub_oracle.py", step["run"])
        self.assertIn("--check-monotonic-ids", step["run"])

    def test_phase0_tripwire_diff_step_behavior(self):
        step = find_workflow_step(
            self.workflow,
            "pr-hygiene",
            step_name="Run Phase-0 tripwire and Miri corpus diff checks",
        )
        with WorkflowRepoFixture(prefix="anneal-phase0-diff-step-") as fx:
            root = fx.init_repo("repo")
            fx.write_bytes(
                "repo/ci/check_phase0_tripwires.py",
                (SOURCE / "check_phase0_tripwires.py").read_bytes(),
            )
            for py_file in (SOURCE / "tripwire_checker").glob("*.py"):
                fx.write_bytes(
                    f"repo/ci/tripwire_checker/{py_file.name}",
                    py_file.read_bytes(),
                )
            fx.write_file(
                "repo/Cargo.toml",
                '[workspace]\nmembers = ["tests/rustc-capture"]\n',
            )
            fx.write_file(
                "repo/tests/rustc-capture/Cargo.toml",
                '[package]\nname = "rc-tests"\nversion = "0.1.0"\nedition = "2024"\n',
            )
            base_tw = (REPO_ROOT / "trusted/rustc-capture/src/tripwires.rs").read_text(
                encoding="utf-8"
            )
            fx.write_file("repo/trusted/rustc-capture/src/tripwires.rs", base_tw)
            fx.write_bytes(
                "repo/tests/rustc-capture/tests/phase0_tripwires.rs",
                (REPO_ROOT / "tests/rustc-capture/tests/phase0_tripwires.rs").read_bytes(),
            )
            base = fx.commit_all(root, "init")

            def run_step(base_sha: str, head_sha: str):
                env = os.environ.copy()
                env.update(PR_BASE_SHA=base_sha, PR_HEAD_SHA=head_sha)
                return fx.run_bash(step["run"], cwd=root, env=env)

            # 1. Unrelated file edits skip phase0-diff cleanly.
            fx.write_file("repo/docs/note.md", "hi\n")
            unrelated = fx.commit_all(root, "docs edit")
            res = run_step(base, unrelated)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            # 2. Infrastructure edit outside mutable fences skips phase0-diff.
            fx.git(root, "checkout", "-q", base)
            fx.write_file(
                "repo/trusted/rustc-capture/src/tripwires.rs",
                base_tw + "\n// infra comment\n",
            )
            infra = fx.commit_all(root, "infra edit")
            res = run_step(base, infra)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            # 3. Valid Phase-0 containment passes; leaking an extra file fails.
            fx.git(root, "checkout", "-q", base)
            empty_slice = "pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[];"
            self.assertIn(empty_slice, base_tw)
            tw_added = base_tw.replace(
                empty_slice,
                "pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[\n"
                "    PHASE0_TRIPWIRE!(\n"
                '        bug_id: "DIFF-TEST-0123456789ab",\n'
                '        issue: "https://github.com/google/anneal/issues/1",\n'
                '        owner: "joshlf",\n'
                '        added_date: "2026-12-09",\n'
                '        scope: "test",\n'
                '        rationale: "test containment",\n'
                '        regression_test: "tests/rustc-capture/tests/phase0_test.rs::test_tripwire",\n'
                "        activation: TripwireActivation::Always,\n"
                "        predicate: |_body| false,\n"
                "    ),\n"
                "];",
                1,
            )
            fx.write_file("repo/trusted/rustc-capture/src/tripwires.rs", tw_added)
            fx.write_file(
                "repo/tests/rustc-capture/tests/phase0_test.rs",
                '#[test]\nfn test_tripwire() {\n    assert!("unsupported DIFF-TEST-0123456789ab".len() > 0);\n}\n',
            )
            phase0_ok = fx.commit_all(root, "add valid phase0 tripwire")
            res = run_step(base, phase0_ok)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            fx.write_file("repo/docs/unrelated.md", "oops\n")
            phase0_bad = fx.commit_all(root, "leak outside phase0 containment")
            res = run_step(base, phase0_bad)
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("phase0-diff forbids non-tripwire file edits", res.stderr)

            # 4. Removing an active tripwire runs phase1-cleanup and enforces
            # the flipped test.
            fx.git(root, "checkout", "-q", phase0_ok)
            fx.write_file("repo/trusted/rustc-capture/src/tripwires.rs", base_tw)
            fx.write_file(
                "repo/tests/rustc-capture/tests/phase0_test.rs",
                "#[test]\nfn test_tripwire() {\n    assert!(true);\n}\n",
            )
            phase1_ok = fx.commit_all(root, "clean phase1 removal")
            res = run_step(phase0_ok, phase1_ok)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
