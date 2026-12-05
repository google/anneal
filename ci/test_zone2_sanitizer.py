#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for the two-lane Zone-2 sanitizer (`check_perf_zone2_clean.py`)."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import check_perf_zone2_clean as sanitizer
import perf_tracking
import render_perf_dashboard


def _make_perf_record(sha_idx: int = 1, subject: str = "Clean commit") -> dict:
    sha = f"{sha_idx:040x}"
    return {
        "schema": perf_tracking.RECORD_SCHEMA,
        "commit": {
            "sha": sha,
            "short_sha": sha[:12],
            "timestamp": "2026-12-01T00:00:00Z",
            "unix_ts": 1796083200 + sha_idx,
            "subject": subject,
            "branch": "main",
        },
        "environment": {
            "profile": "github-ubuntu-24.04-x86_64",
            "os": "Linux",
            "arch": "x86_64",
            "cpu_model": "AMD EPYC 7763 64-Core Processor",
            "vcpu_count": 4,
            "ram_total_kib": 16374212,
            "lean_version": "4.34.1",
            "rustc_version": "rustc 1.98.0-nightly",
        },
        "sampling": {
            "verify_repeats": 3,
            "aggregation": "median",
            "rss_method": "usr_bin_time",
        },
        "metrics": {"verify.scalar.cold_prebuilt_total_ms": 100.0},
    }


def _stage_fixture(
    root: Path,
    *,
    label: str = "scalar cold prebuilt total",
    subject: str = "Clean commit",
    zone: str = "z2-public",
    extra_js: str = "console.log('ok');",
    write_zst: bool = True,
) -> Path:
    stage = root / "stage"
    (stage / "anneal" / "records").mkdir(parents=True, exist_ok=True)
    (stage / "dashboard").mkdir(parents=True, exist_ok=True)
    rec = _make_perf_record(1, subject=subject)
    (stage / "anneal" / "records.jsonl").write_text(
        json.dumps(rec, sort_keys=True) + "\n", encoding="utf-8"
    )
    if write_zst and shutil.which("zstd"):
        zst = subprocess.run(
            ["zstd", "-q", "-9", "-c"],
            input=(json.dumps(rec, sort_keys=True) + "\n").encode("utf-8"),
            capture_output=True,
            check=True,
        ).stdout
        (stage / "anneal" / "records" / "2026-W49.jsonl.zst").write_bytes(zst)
    manifest = {
        "schema": "anneal-perf-manifest/v2",
        "zone": zone,
        "descriptors": {
            "verify.scalar.cold_prebuilt_total_ms": {
                "label": label,
                "unit": "ms",
                "zone": zone,
            }
        },
    }
    (stage / "dashboard" / "manifest.json").write_text(
        json.dumps(manifest), encoding="utf-8"
    )
    (stage / "dashboard" / "commits.json").write_text(
        json.dumps(
            {
                "schema": "anneal-perf-commits/v1",
                "zone": zone,
                "sha": [rec["commit"]["short_sha"]],
                "subject": [subject],
            }
        ),
        encoding="utf-8",
    )
    (stage / "dashboard" / "app.js").write_text(
        extra_js, encoding="utf-8"
    )
    return stage


class Zone2SanitizerTests(unittest.TestCase):
    def _load_default_policy(
        self, hashed_path: Path | None = None
    ) -> sanitizer.SanitizerPolicy:
        return sanitizer.load_policy(
            sanitizer.DEFAULT_POLICY_PATH,
            hashed_path or sanitizer.DEFAULT_HASHED_PATH,
        )

    def test_lane1_blocks_internal_identifiers_and_deletes_stage(self):
        policy = self._load_default_policy()
        bad_labels = [
            "see " + "go/" + "design-doc",
            "see " + "http://" + "go/" + "design-doc",
            "see " + "//" + "go/" + "design-doc",
            "see " + "http://" + "go/" + "no-go",
            "see " + "//" + "go/" + "no-go",
            "prefix " + "GO/" + "design-doc",
            "link " + "go/" + "no-go-launch",
            "sub " + "go/" + "no-go/launch",
            "dot " + "go/" + "no-go.internal",
            "ver " + "go/" + "no-go.v2",
            "q " + "yaqs/" + "no-go",
            "run " + "xid/" + "no-go",
            "tracked in " + "b/" + "123456789",
            "url " + "https://" + "b/" + "123456789",
            "landed in " + "cl/" + "987654321",
            "url " + "http://" + "cl/" + "987654321",
            "question " + "yaqs/" + "7654321",
            "run " + "xid/" + "12345678",
            "fix " + "fxr/" + "654321",
            "chat " + "conversation" + "://conv-123",
            "saved 100 USD",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, bad in enumerate(bad_labels):
                with self.subTest(bad=bad):
                    stage = _stage_fixture(Path(tmp) / f"s{idx}", label=bad)
                    res = sanitizer.sanitize_stage_dir(stage, policy)
                    self.assertEqual(res["rc"], 3)
                    self.assertFalse(stage.exists())

    def test_extra_denylist_and_exact_case_hashed_tokens(self):
        salt = "test-salt-99"
        exact_dig = hashlib.sha256(f"{salt}:ACRO".encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            hashed = root / "hashed.toml"
            hashed.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\n'
                "sha256_tokens = []\n"
                f'sha256_exact_tokens = ["{exact_dig}"]\n',
                encoding="utf-8",
            )
            extra = root / "extra.txt"
            extra.write_text(
                "internal\\.example\\.invalid\n/corpfs-priv/\n",
                encoding="utf-8",
            )
            policy = sanitizer.load_policy(
                sanitizer.DEFAULT_POLICY_PATH,
                hashed,
                extra_denylist_path=extra,
            )
            for idx, bad in enumerate(
                ("see internal.example.invalid", "read /corpfs-priv/data", "metric ACRO hit")
            ):
                st = _stage_fixture(root / f"e{idx}", label=bad)
                res = sanitizer.sanitize_stage_dir(st, policy)
                self.assertEqual(res["rc"], 3, bad)
                self.assertFalse(st.exists())
                # Sanitizer findings must never echo matched secrets or regexes.
                for _, _, tag in res["findings"]:
                    self.assertNotIn("internal.example.invalid", tag)
                    self.assertNotIn("/corpfs-priv/", tag)
                    self.assertNotIn("ACRO", tag)
            st_ok = _stage_fixture(root / "ok_case", label="Acro normal title")
            self.assertEqual(sanitizer.sanitize_stage_dir(st_ok, policy)["rc"], 0)
            self.assertTrue(st_ok.exists())

    def test_lane1_allows_benign_public_paths_and_urls(self):
        policy = self._load_default_policy()
        clean_labels = [
            "src/algo/example.rs",
            "/home/runner/.cargo/registry",
            "https://github.com/google/anneal/pull/533",
            "https://github.com/google/anneal/blob/main/" + "b/" + "12345678.txt",
            "vendor/lib/" + "go" + "/src/mod." + "go",
            "Terence Tao lemma",
            "Standalone go/" + "no-go gate",
            "Standalone GO/" + "NO-GO gate",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, clean in enumerate(clean_labels):
                with self.subTest(clean=clean):
                    stage = _stage_fixture(Path(tmp) / f"c{idx}", label=clean)
                    res = sanitizer.sanitize_stage_dir(stage, policy)
                    self.assertEqual(res["rc"], 0, res)
                    self.assertTrue(stage.exists())

    def test_lane1_unescapes_json_slashes_in_js_and_rejects_bad_zone(self):
        policy = self._load_default_policy()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # JSON-escaped slash inside JS fails Lane 1.
            s1 = _stage_fixture(
                root / "esc",
                extra_js='var u = "go' + '\\/' + 'internal-doc";',
            )
            res1 = sanitizer.sanitize_stage_dir(s1, policy)
            self.assertEqual(res1["rc"], 3)
            self.assertFalse(s1.exists())

            # Missing or non-public `zone` fails Lane 1.
            s2 = _stage_fixture(root / "zone_bad", zone="z0-corp")
            res2 = sanitizer.sanitize_stage_dir(s2, policy)
            self.assertEqual(res2["rc"], 3)
            self.assertFalse(s2.exists())

            s3 = _stage_fixture(root / "zone_missing")
            mpath = s3 / "dashboard" / "manifest.json"
            mobj = json.loads(mpath.read_text(encoding="utf-8"))
            del mobj["zone"]
            mpath.write_text(json.dumps(mobj), encoding="utf-8")
            res3 = sanitizer.sanitize_stage_dir(s3, policy)
            self.assertEqual(res3["rc"], 3)
            self.assertFalse(s3.exists())

            for fname, schema in (
                ("latest.json", "anneal-perf-latest/v1"),
                ("commits.json", "anneal-perf-commits/v1"),
            ):
                s4 = _stage_fixture(root / f"zone_{fname}")
                target = s4 / "dashboard" / fname
                target.write_text(
                    json.dumps({"schema": schema, "ok": 1}),
                    encoding="utf-8",
                )
                res4 = sanitizer.sanitize_stage_dir(s4, policy)
                self.assertEqual(res4["rc"], 3, fname)
                self.assertFalse(s4.exists())

    def test_hashed_atomic_lowercase_registry_catches_variants(self):
        salt = "test-salt-42"
        secret_tok = "cobalt"
        digest = hashlib.sha256(f"{salt}:{secret_tok}".encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            hashed_toml = root / "hashed.toml"
            hashed_toml.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\n'
                f'sha256_tokens = ["{digest}"]\n',
                encoding="utf-8",
            )
            policy = self._load_default_policy(hashed_toml)
            for idx, variant in enumerate(
                (
                    "CobaltTf",
                    "cobalt2",
                    "cobalt_l_tf",
                    "COBALT-run",
                    "xCobalt",
                )
            ):
                with self.subTest(variant=variant):
                    st = _stage_fixture(root / f"h{idx}", label=variant)
                    res = sanitizer.sanitize_stage_dir(st, policy)
                    self.assertEqual(res["rc"], 3)
                    self.assertFalse(st.exists())

    def test_hashed_exact_compound_tokens_are_case_sensitive(self):
        salt = "exact-salt-7"
        compound = "Proj-Alpha_9"
        digest = hashlib.sha256(f"{salt}:{compound}".encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            hashed_toml = root / "hashed.toml"
            hashed_toml.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\n'
                "sha256_tokens = []\n"
                f'sha256_exact_tokens = ["{digest}"]\n',
                encoding="utf-8",
            )
            policy = self._load_default_policy(hashed_toml)
            # Exact-case compound identifier fails closed.
            st_exact = _stage_fixture(root / "exact", label=f"tag {compound} end")
            res_exact = sanitizer.sanitize_stage_dir(st_exact, policy)
            self.assertEqual(res_exact["rc"], 3)
            self.assertFalse(st_exact.exists())
            # Different case does not match sha256_exact_tokens.
            st_miss = _stage_fixture(root / "miss", label="tag proj-alpha_9 end")
            res_miss = sanitizer.sanitize_stage_dir(st_miss, policy)
            self.assertEqual(res_miss["rc"], 0, res_miss)

    def test_duplicate_json_keys_fail_closed_and_delete_stage(self):
        policy = self._load_default_policy()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Duplicate "zone" key trying to hide z0-corp behind z2-public.
            st1 = _stage_fixture(root / "dup_zone")
            (st1 / "dashboard" / "manifest.json").write_text(
                '{"schema":"anneal-perf-manifest/v2","zone":"z0-corp","zone":"z2-public"}',
                encoding="utf-8",
            )
            res1 = sanitizer.sanitize_stage_dir(st1, policy)
            self.assertEqual(res1["rc"], 3)
            self.assertFalse(st1.exists())

            # Duplicate key hiding forbidden token in JSONL.
            st2 = _stage_fixture(root / "dup_jsonl")
            (st2 / "records.jsonl").write_text(
                '{"label":"' + "b/" + '123456789","label":"clean","zone":"z2-public"}\n',
                encoding="utf-8",
            )
            res2 = sanitizer.sanitize_stage_dir(st2, policy)
            self.assertEqual(res2["rc"], 3)
            self.assertFalse(st2.exists())

            # Symlinked summary_file is rejected fail-closed.
            st3 = _stage_fixture(root / "sym_sum", subject="Fix " + "b/" + "123456789")
            real_sum = root / "real_summary.md"
            real_sum.write_text("", encoding="utf-8")
            sym_sum = root / "sym_summary.md"
            sym_sum.symlink_to(real_sum)
            with self.assertRaises(ValueError):
                sanitizer.sanitize_stage_dir(st3, policy, summary_file=sym_sum)

    def test_flat_delimited_keys_cannot_bypass_lane1_zone_or_subject_skips(
        self,
    ):
        policy = self._load_default_policy()
        leak = "see " + "go/" + "secret-plan"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cases = [
                (
                    "dotted_zone",
                    "dashboard/manifest.json",
                    {
                        "schema": "anneal-perf-manifest/v2",
                        "zone": "z2-public",
                        "adapter.zone": leak,
                    },
                ),
                (
                    "nested_dotted_zone",
                    "dashboard/manifest.json",
                    {
                        "schema": "anneal-perf-manifest/v2",
                        "zone": "z2-public",
                        "receipt_refs": {"backends.foo.zone": leak},
                    },
                ),
                (
                    "flat_commit_subject",
                    "dashboard/manifest.json",
                    {
                        "schema": "anneal-perf-manifest/v2",
                        "zone": "z2-public",
                        "commit.subject": leak,
                    },
                ),
                (
                    "flat_latest_subject",
                    "dashboard/manifest.json",
                    {
                        "schema": "anneal-perf-manifest/v2",
                        "zone": "z2-public",
                        "latest_commit.subject": leak,
                    },
                ),
                (
                    "flat_feed_subject",
                    "dashboard/manifest.json",
                    {
                        "schema": "anneal-perf-manifest/v2",
                        "zone": "z2-public",
                        "feed[0].subject": leak,
                    },
                ),
                (
                    "flat_commits_subject_idx",
                    "dashboard/commits.json",
                    {
                        "schema": "anneal-perf-commits/v1",
                        "zone": "z2-public",
                        "subject": ["Clean"],
                        "subject[0]": leak,
                    },
                ),
            ]
            for name, rel_path, payload in cases:
                st = _stage_fixture(root / name)
                (st / rel_path).write_text(
                    json.dumps(payload), encoding="utf-8"
                )
                res = sanitizer.sanitize_stage_dir(st, policy)
                self.assertEqual(res["rc"], 3, f"{name}: {res}")
                self.assertFalse(st.exists(), name)

    def test_lane2_redacts_dirty_subjects_and_keeps_benign_ones(self):
        policy = self._load_default_policy()
        benign = [
            "Fix a/" + "b/c path normalization",
            "Prepare go/" + "no-go checklist",
            "Confirm go/" + "no-go.",
            "Go/" + "No-Go check for v0.3",
            "Verify Terence T" + "ao bound",
        ]
        dirty = [
            "Fix bug (" + "b/" + "000012345)",
            "Port from " + "http://" + "go/" + "internal-perf",
            "Check " + "GO/" + "NO-GO-" + "launch",
            "Check a/" + "b/c-internal.example.com",
            "Check a/" + "b/c.corp",
            "Check go/" + "no-go.corp",
            "Open " + "conversation" + "://conv-42",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for idx, subj in enumerate(benign):
                st = _stage_fixture(root / f"b{idx}", subject=subj)
                res = sanitizer.sanitize_stage_dir(st, policy)
                self.assertEqual(res["rc"], 0, res)
                self.assertEqual(res["quarantined"], 0)
                commits = json.loads(
                    (st / "dashboard" / "commits.json").read_text()
                )
                self.assertEqual(commits["subject"][0], subj)

            for idx, subj in enumerate(dirty):
                st = _stage_fixture(root / f"d{idx}", subject=subj)
                summary = root / f"sum{idx}.md"
                res = sanitizer.sanitize_stage_dir(
                    st, policy, summary_file=summary
                )
                self.assertEqual(res["rc"], 0, res)
                self.assertGreaterEqual(res["quarantined"], 2)
                self.assertTrue(st.exists())
                commits = json.loads(
                    (st / "dashboard" / "commits.json").read_text()
                )
                self.assertEqual(
                    commits["subject"][0], "[redacted-by-zone2-sanitizer]"
                )
                rec_line = json.loads(
                    (st / "anneal" / "records.jsonl").read_text().splitlines()[0]
                )
                self.assertEqual(
                    rec_line["commit"]["subject"],
                    "[redacted-by-zone2-sanitizer]",
                )
                self.assertIn("redacted", summary.read_text(encoding="utf-8"))

    def test_lane2_redacts_v1_html_inline_subjects_and_cli_exit_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = root / "stage_v1"
            (stage / "anneal").mkdir(parents=True)
            (stage / "dashboard").mkdir(parents=True)
            dirty_subj = "Sync from " + "b/" + "123456789"
            rec = _make_perf_record(1, subject=dirty_subj)
            (stage / "anneal" / "records.jsonl").write_text(
                json.dumps(rec) + "\n", encoding="utf-8"
            )
            bundle = render_perf_dashboard.build_dashboard_bundle([rec])
            (stage / "dashboard" / "data.json").write_text(
                json.dumps(bundle), encoding="utf-8"
            )
            inline = render_perf_dashboard.serialize_inline_json(bundle)
            (stage / "dashboard" / "index.html").write_text(
                '<script id="anneal-perf-inline-data" type="application/json">'
                f"{inline}</script>",
                encoding="utf-8",
            )
            rc = sanitizer.main(["--stage-dir", str(stage)])
            self.assertEqual(rc, 0)
            html_after = (
                stage / "dashboard" / "index.html"
            ).read_text(encoding="utf-8")
            self.assertNotIn("123456789", html_after)
            self.assertIn("[redacted-by-zone2-sanitizer]", html_after)

            # Fail-closed CLI check exits 3 and removes stage dir.
            bad_stage = _stage_fixture(
                root / "bad_cli", label="see " + "go/" + "secret-doc"
            )
            proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(Path(__file__).resolve().parent / "check_perf_zone2_clean.py"),
                    "--stage-dir",
                    str(bad_stage),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 3)
            self.assertFalse(bad_stage.exists())
            self.assertNotIn("secret-doc", proc.stderr)
            self.assertNotIn("go/" + "secret-doc", proc.stderr)

    def test_html_slice_offset_and_zst_index_rehash_after_redaction(self):
        policy = self._load_default_policy()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # Long redacted subject must not shift offsets past </script> tag.
            st_html = _stage_fixture(root / "html_slice")
            long_subj = (
                "Sync " + "a" * 200 + " from " + "b/" + "987654321"
            )
            inline_json = json.dumps(
                {
                    "schema": "anneal-perf-manifest/v2",
                    "zone": "z2-public",
                    "commit": {"subject": long_subj},
                }
            )
            bad_html = (
                "<html><body>"
                '<script id="anneal-perf-inline-data" type="application/json">'
                f"{inline_json}</script>"
                "<div>" + "go/" + "immediate-after-script" + "</div>"
                "</body></html>"
            )
            (st_html / "dashboard" / "index.html").write_text(
                bad_html, encoding="utf-8"
            )
            res_html = sanitizer.sanitize_stage_dir(st_html, policy)
            self.assertEqual(res_html["rc"], 3)
            self.assertFalse(st_html.exists())

            # Redacting .jsonl.zst updates index.json sha256 + zst_bytes.
            if shutil.which("zstd"):
                st_arc = _stage_fixture(root / "arc_roundtrip")
                rec_dir = st_arc / "anneal" / "records"
                rec_dir.mkdir(parents=True, exist_ok=True)
                dirty_rec = _make_perf_record(
                    7, subject="Fix issue (" + "b/" + "55555555)"
                )
                body = (json.dumps(dirty_rec) + "\n").encode("utf-8")
                compressed = sanitizer._compress_zst(body, "2026-W49.jsonl.zst")
                arc_file = rec_dir / "2026-W49.jsonl.zst"
                arc_file.write_bytes(compressed)
                index_obj = {
                    "schema": "anneal-perf-archive-index/v1",
                    "granularity": "iso_week",
                    "weeks": {
                        "2026-W49": {
                            "rows": 1,
                            "sha256": hashlib.sha256(body).hexdigest(),
                            "zst_bytes": len(compressed),
                        }
                    },
                }
                (rec_dir / "index.json").write_text(
                    json.dumps(index_obj), encoding="utf-8"
                )
                res_arc = sanitizer.sanitize_stage_dir(st_arc, policy)
                self.assertEqual(res_arc["rc"], 0, res_arc)
                new_body = sanitizer._decompress_zst(
                    arc_file.read_bytes(), "2026-W49.jsonl.zst"
                )
                updated_idx = json.loads((rec_dir / "index.json").read_text())
                meta = updated_idx["weeks"]["2026-W49"]
                self.assertEqual(
                    meta["sha256"], hashlib.sha256(new_body).hexdigest()
                )
                self.assertEqual(meta["zst_bytes"], len(arc_file.read_bytes()))
                self.assertIn("[redacted-by-zone2-sanitizer]", new_body.decode())

                # Non-object sibling index.json (e.g. `[]`) fails closed and
                # deletes stage_dir instead of raising AttributeError.
                st_bad_idx = _stage_fixture(root / "bad_idx_list")
                bad_rec_dir = st_bad_idx / "anneal" / "records"
                bad_rec_dir.mkdir(parents=True, exist_ok=True)
                (bad_rec_dir / "2026-W49.jsonl.zst").write_bytes(compressed)
                (bad_rec_dir / "index.json").write_text("[]", encoding="utf-8")
                res_bad_idx = sanitizer.sanitize_stage_dir(st_bad_idx, policy)
                self.assertEqual(res_bad_idx["rc"], 3, res_bad_idx)
                self.assertFalse(st_bad_idx.exists())

            # Summary markdown allows exempted commit terms and redacts dirty
            # commit subjects via Lane 2 while rejecting leaks in other lines.
            salt = "md-test-salt"
            tao_dig = hashlib.sha256(f"{salt}:tao".encode()).hexdigest()
            hashed_p = root / "md_hashed.toml"
            hashed_p.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\nsha256_tokens = ["{tao_dig}"]\n',
                encoding="utf-8",
            )
            md_policy = sanitizer.load_policy(
                sanitizer.DEFAULT_POLICY_PATH, hashed_p
            )
            # Out-of-tree subject exemptions scrub false friends of hashed
            # tokens before Lane-1 scanning.
            exempt_p = root / "md_subject_exemptions.txt"
            exempt_p.write_text(
                "# false friends\n(?i:\\bTerence\\s+Tao\\b)\n", encoding="utf-8"
            )
            md_policy_ex = sanitizer.load_policy(
                sanitizer.DEFAULT_POLICY_PATH,
                hashed_p,
                extra_subject_exemptions_path=exempt_p,
            )
            st_md = root / "md_stage"
            st_md.mkdir()
            md_ok = st_md / "summary.md"
            md_ok.write_text(
                "- **Commit:** `abc123def456` — Terence Tao bound\n"
                "- **Profile:** `linux-x86_64`\n",
                encoding="utf-8",
            )
            res_md = sanitizer.sanitize_stage_dir(st_md, md_policy_ex)
            self.assertEqual(res_md["rc"], 0, res_md)
            self.assertIn("Terence Tao bound", md_ok.read_text(encoding="utf-8"))
            # Without the exemption file, the hashed token redacts the subject.
            res_md_noex = sanitizer.sanitize_stage_dir(st_md, md_policy)
            self.assertEqual(res_md_noex["rc"], 0, res_md_noex)
            self.assertNotIn("Terence Tao bound", md_ok.read_text(encoding="utf-8"))

            md_ok.write_text(
                "- **Commit:** `abc123def456` — Fix " + "b/" + "99999999\n"
                "- **Profile:** `linux-x86_64`\n",
                encoding="utf-8",
            )
            res_red = sanitizer.sanitize_stage_dir(st_md, md_policy)
            self.assertEqual(res_red["rc"], 0, res_red)
            self.assertIn(
                "[redacted-by-zone2-sanitizer]", md_ok.read_text(encoding="utf-8")
            )

            st_md_bad = root / "md_bad"
            st_md_bad.mkdir()
            (st_md_bad / "summary.md").write_text(
                "- **Commit:** `abc` — Clean\n"
                "- **Profile:** " + "go/" + "secret-doc\n",
                encoding="utf-8",
            )
            self.assertEqual(
                sanitizer.sanitize_stage_dir(st_md_bad, md_policy)["rc"], 3
            )
            self.assertFalse(st_md_bad.exists())

            # Non-string nested "zone" fields (null / false / bool) fail closed.
            for bad_zval in (None, False, 0):
                st_nz = root / f"nz_{type(bad_zval).__name__}"
                st_nz.mkdir()
                (st_nz / "data.json").write_text(
                    json.dumps({"nested": {"zone": bad_zval}}),
                    encoding="utf-8",
                )
                self.assertEqual(
                    sanitizer.sanitize_stage_dir(st_nz, md_policy)["rc"], 3
                )
                self.assertFalse(st_nz.exists())

    def test_stderr_and_findings_never_echo_json_keys_dup_keys_or_zone_values(
        self,
    ):
        script = Path(__file__).resolve().parent / "check_perf_zone2_clean.py"
        salt = "diag-salt-11"
        ident_secret = "cobalt"
        ident_dig = hashlib.sha256(f"{salt}:{ident_secret}".encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            hashed = root / "hashed.toml"
            hashed.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\n'
                f'sha256_tokens = ["{ident_dig}"]\n',
                encoding="utf-8",
            )
            cases = [
                (
                    "non_ident_key",
                    json.dumps(
                        {
                            "schema": "anneal-perf-manifest/v2",
                            "zone": "z2-public",
                            "go/" + "secret-key": "clean",
                        }
                    ),
                    ("secret-key", "go/" + "secret-key"),
                ),
                (
                    "ident_hashed_key",
                    json.dumps(
                        {
                            "schema": "anneal-perf-manifest/v2",
                            "zone": "z2-public",
                            "CobaltSecretKey": "clean",
                        }
                    ),
                    ("CobaltSecretKey", "Cobalt"),
                ),
                (
                    "parent_key_with_bad_child",
                    json.dumps(
                        {
                            "schema": "anneal-perf-manifest/v2",
                            "zone": "z2-public",
                            "parent_secret_bucket": {"zone": "z0-private-tag"},
                        }
                    ),
                    ("parent_secret_bucket", "z0-private-tag"),
                ),
                (
                    "top_level_zone_value",
                    json.dumps(
                        {
                            "schema": "anneal-perf-manifest/v2",
                            "zone": "z0-secret-zone-val",
                        }
                    ),
                    ("z0-secret-zone-val",),
                ),
                (
                    "duplicate_json_key",
                    '{"schema":"anneal-perf-manifest/v2","zone":"z2-public",'
                    '"dup_secret_key":1,"dup_secret_key":2}',
                    ("dup_secret_key",),
                ),
            ]
            for name, raw_json, forbidden_echoes in cases:
                with self.subTest(case=name):
                    st = _stage_fixture(root / name)
                    (st / "dashboard" / "manifest.json").write_text(
                        raw_json, encoding="utf-8"
                    )
                    proc = subprocess.run(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            str(script),
                            "--stage-dir",
                            str(st),
                            "--hashed-denylist",
                            str(hashed),
                        ],
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(proc.returncode, 3, proc.stderr)
                    self.assertFalse(st.exists())
                    self.assertIn("ZONE-2 SANITIZER VIOLATION", proc.stderr)
                    for secret in forbidden_echoes:
                        self.assertNotIn(secret, proc.stderr)

    def test_explicit_hashed_denylist_overrides_ambient_env_even_for_default_path(
        self,
    ):
        script = Path(__file__).resolve().parent / "check_perf_zone2_clean.py"
        repo_root = Path(__file__).resolve().parent.parent
        salt = "env-override-salt"
        tok = "amber"
        dig = hashlib.sha256(f"{salt}:{tok}".encode()).hexdigest()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ambient_hashed = root / "ambient_hashed.toml"
            ambient_hashed.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\n'
                f'sha256_tokens = ["{dig}"]\n',
                encoding="utf-8",
            )
            env = dict(os.environ)
            env["ANNEAL_ZONE2_HASHED_DENYLIST"] = str(ambient_hashed)

            # Without --hashed-denylist, ambient env var is honored and rejects.
            st_env = _stage_fixture(root / "env_used", label="amber benchmark")
            proc_env = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(script),
                    "--stage-dir",
                    str(st_env),
                ],
                cwd=repo_root,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_env.returncode, 3, proc_env.stderr)
            self.assertFalse(st_env.exists())

            # Explicit --hashed-denylist matching DEFAULT_HASHED_PATH (both
            # absolute and relative) takes precedence over ambient env var.
            for mode, cli_arg in (
                ("abs_default", str(sanitizer.DEFAULT_HASHED_PATH)),
                ("rel_default", "ci/zone2_hashed_tokens.toml"),
            ):
                with self.subTest(mode=mode):
                    st_cli = _stage_fixture(
                        root / f"cli_{mode}", label="amber benchmark"
                    )
                    proc_cli = subprocess.run(
                        [
                            sys.executable,
                            "-I",
                            "-B",
                            str(script),
                            "--stage-dir",
                            str(st_cli),
                            "--hashed-denylist",
                            cli_arg,
                        ],
                        cwd=repo_root,
                        env=env,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(proc_cli.returncode, 0, proc_cli.stderr)
                    self.assertTrue(st_cli.exists())

    def test_lane1_blocks_internal_domains_and_allows_public_domains(self):
        policy = self._load_default_policy()
        bad_domains = [
            "build01.internal.corp.example.com",
            "https://source.corp.example.com/x",
            "prod-db.c.example-internal.net",
            "Hosted at build01.internal.corp.example.com.",
            "https://ci.internal/job/1",
            "http://git.corp:8080/repo",
            "srv01.prod.intranet",
            "host.home.arpa",
            "db.localdomain",
            "user@build01.prod.internal",
            "internal-ci.example.dev",
            "my-corp.example.org",
        ]
        benign_labels = [
            "https://github.com/google/anneal/pull/595",
            "https://anneal.rs/bench",
            "https://google.github.io/anneal/",
            "Std.Internal.Parsec",
            "anneal.foo.internal .olean size",
            "anneal.internal.int .olean size",
            "anneal.private.app cold j1",
            "anneal.private.io cold j1",
            "src/internal/mod.rs",
            "foo-internal.rs",
            "run-internal.sh",
            "obj.internal.foo",
            "my_corp.py",
            "acorp.example.com",
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for idx, bad in enumerate(bad_domains):
                with self.subTest(bad=bad):
                    st = _stage_fixture(root / f"dom_bad_{idx}", label=bad)
                    res = sanitizer.sanitize_stage_dir(st, policy)
                    self.assertEqual(res["rc"], 3, f"{bad}: {res}")
                    self.assertFalse(st.exists())
            for idx, ok in enumerate(benign_labels):
                with self.subTest(ok=ok):
                    st = _stage_fixture(root / f"dom_ok_{idx}", label=ok)
                    res = sanitizer.sanitize_stage_dir(st, policy)
                    self.assertEqual(res["rc"], 0, f"{ok}: {res}")
                    self.assertTrue(st.exists())
            # Lane 2 redacts internal domains in commit subjects cleanly.
            st_l2 = _stage_fixture(
                root / "dom_l2",
                subject="Sync mirror from https://source.corp.example.com/x",
            )
            res_l2 = sanitizer.sanitize_stage_dir(st_l2, policy)
            self.assertEqual(res_l2["rc"], 0, res_l2)
            self.assertGreaterEqual(res_l2["quarantined"], 2)
            commits = json.loads(
                (st_l2 / "dashboard" / "commits.json").read_text(encoding="utf-8")
            )
            self.assertEqual(
                commits["subject"][0], "[redacted-by-zone2-sanitizer]"
            )

    def test_case_insensitive_extensions_json_zst_and_non_regular_entries(
        self,
    ):
        policy = self._load_default_policy()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Uppercase .JSON must still undergo structured JSON parsing
            # (catching non-public zone, dup keys, and \uXXXX escapes).
            for name, payload in (
                (
                    "upper_zone",
                    '{"schema":"anneal-perf-manifest/v2","zone":"z0-corp"}',
                ),
                (
                    "upper_dup",
                    '{"schema":"anneal-perf-manifest/v2","zone":"z2-public",'
                    '"a":1,"a":2}',
                ),
                (
                    "upper_uesc",
                    '{"schema":"anneal-perf-manifest/v2","zone":"z2-public",'
                    '"label":"\\u0067o/secret-plan"}',
                ),
            ):
                with self.subTest(case=name):
                    st = _stage_fixture(root / name)
                    (st / "dashboard" / "EXTRA.JSON").write_text(
                        payload, encoding="utf-8"
                    )
                    res = sanitizer.sanitize_stage_dir(st, policy)
                    self.assertEqual(res["rc"], 3, res)
                    self.assertFalse(st.exists())

            # Compressed .json.zst undergoes structured parsing and re-packs.
            if shutil.which("zstd"):
                st_bad_zst = _stage_fixture(root / "bad_json_zst")
                bad_zst_bytes = sanitizer._compress_zst(
                    b'{"schema":"anneal-perf-manifest/v2","zone":"z0-corp"}',
                    "BAD.JSON.ZST",
                )
                (st_bad_zst / "dashboard" / "BAD.JSON.ZST").write_bytes(
                    bad_zst_bytes
                )
                res_bad = sanitizer.sanitize_stage_dir(st_bad_zst, policy)
                self.assertEqual(res_bad["rc"], 3, res_bad)
                self.assertFalse(st_bad_zst.exists())

                st_red_zst = _stage_fixture(root / "red_json_zst")
                red_doc = {
                    "schema": "anneal-perf-commits/v1",
                    "zone": "z2-public",
                    "subject": ["Fix " + "b/" + "123456789"],
                }
                (st_red_zst / "dashboard" / "COMMITS.JSON.ZST").write_bytes(
                    sanitizer._compress_zst(
                        json.dumps(red_doc).encode("utf-8"), "COMMITS.JSON.ZST"
                    )
                )
                res_red = sanitizer.sanitize_stage_dir(st_red_zst, policy)
                self.assertEqual(res_red["rc"], 0, res_red)
                raw_out = sanitizer._decompress_zst(
                    (st_red_zst / "dashboard" / "COMMITS.JSON.ZST").read_bytes(),
                    "COMMITS.JSON.ZST",
                )
                parsed_out = json.loads(raw_out.decode("utf-8"))
                self.assertEqual(
                    parsed_out["subject"], ["[redacted-by-zone2-sanitizer]"]
                )

            # Non-regular entries (FIFOs) fail closed and delete stage_dir.
            if hasattr(os, "mkfifo"):
                st_fifo = _stage_fixture(root / "fifo_stage")
                os.mkfifo(st_fifo / "dashboard" / "pipe.fifo")
                res_fifo = sanitizer.sanitize_stage_dir(st_fifo, policy)
                self.assertEqual(res_fifo["rc"], 3, res_fifo)
                self.assertFalse(st_fifo.exists())

    def test_load_policy_rejects_empty_or_zero_width_config_fields(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            base_bad_policies = [
                (
                    "empty_redaction_marker",
                    'schema = "anneal-zone2-denylist/v1"\n'
                    'required_zone = "z2-public"\n'
                    'redaction_marker = "   "\n'
                    '[tokenizer]\nsplit_patterns = ["(?<=[a-z])(?=[A-Z])"]\n',
                ),
                (
                    "empty_subject_exemption",
                    'schema = "anneal-zone2-denylist/v1"\n'
                    'required_zone = "z2-public"\n'
                    'redaction_marker = "[redacted]"\n'
                    '[lane2]\nsubject_exemptions = [""]\n'
                    '[tokenizer]\nsplit_patterns = ["(?<=[a-z])(?=[A-Z])"]\n',
                ),
                (
                    "zero_width_subject_exemption",
                    'schema = "anneal-zone2-denylist/v1"\n'
                    'required_zone = "z2-public"\n'
                    'redaction_marker = "[redacted]"\n'
                    '[lane2]\nsubject_exemptions = ["a*"]\n'
                    '[tokenizer]\nsplit_patterns = ["(?<=[a-z])(?=[A-Z])"]\n',
                ),
                (
                    "empty_split_pattern",
                    'schema = "anneal-zone2-denylist/v1"\n'
                    'required_zone = "z2-public"\n'
                    'redaction_marker = "[redacted]"\n'
                    '[tokenizer]\nsplit_patterns = [""]\n',
                ),
            ]
            for name, toml_text in base_bad_policies:
                with self.subTest(case=name):
                    p = root / f"{name}.toml"
                    p.write_text(toml_text, encoding="utf-8")
                    with self.assertRaises(ValueError):
                        sanitizer.load_policy(p, sanitizer.DEFAULT_HASHED_PATH)

            # Custom redaction_marker is interpolated into summary warning.
            custom_pol_path = root / "custom_marker.toml"
            custom_pol_path.write_text(
                'schema = "anneal-zone2-denylist/v1"\n'
                'required_zone = "z2-public"\n'
                'redaction_marker = "[custom-redacted]"\n'
                "[lane1]\n"
                'shortlink_patterns = [\n'
                "  '(?:(?<=://)|(?<=//)|(?<![A-Za-z0-9_./-]))(?i:b)/[0-9]{5,}',\n"
                "]\n"
                "[tokenizer]\n"
                'split_patterns = ["(?<=[a-z])(?=[A-Z])"]\n',
                encoding="utf-8",
            )
            custom_pol = sanitizer.load_policy(
                custom_pol_path, sanitizer.DEFAULT_HASHED_PATH
            )
            st_custom = _stage_fixture(
                root / "custom_sum", subject="Fix " + "b/" + "123456789"
            )
            sum_path = root / "custom_summary.md"
            res_custom = sanitizer.sanitize_stage_dir(
                st_custom, custom_pol, summary_file=sum_path
            )
            self.assertEqual(res_custom["rc"], 0, res_custom)
            self.assertIn(
                "`[custom-redacted]`", sum_path.read_text(encoding="utf-8")
            )

            # Rendered dashboard with a Lean module ending in `.Internal`
            # passes Zone-2 sanitization cleanly (rc=0).
            pol = self._load_default_policy()
            rec = _make_perf_record(1, subject="Add internal helper")
            rec["metrics"][
                "artifact_size.module.anneal_foo_internal.olean_bytes"
            ] = 4096
            rec["metrics"]["theory_elab.anneal_internal_int.cold_j1_ms"] = 12.5
            rec["metrics"]["theory_elab.anneal_private_app.cold_j1_ms"] = 8.0
            st_lean = root / "lean_internal_mod"
            (st_lean / "anneal").mkdir(parents=True)
            (st_lean / "dashboard").mkdir(parents=True)
            (st_lean / "anneal" / "records.jsonl").write_text(
                json.dumps(rec) + "\n", encoding="utf-8"
            )
            bundle = render_perf_dashboard.build_dashboard_bundle([rec])
            (st_lean / "dashboard" / "data.json").write_text(
                json.dumps(bundle), encoding="utf-8"
            )
            if hasattr(render_perf_dashboard, "render_html"):
                html_text = render_perf_dashboard.render_html(bundle)
            else:
                inline = render_perf_dashboard.serialize_inline_json(bundle)
                html_text = (
                    '<script id="anneal-perf-inline-data" '
                    f'type="application/json">{inline}</script>'
                )
            (st_lean / "dashboard" / "index.html").write_text(
                html_text, encoding="utf-8"
            )
            res_lean = sanitizer.sanitize_stage_dir(st_lean, pol)
            self.assertEqual(res_lean["rc"], 0, res_lean)
            self.assertEqual(res_lean["quarantined"], 0)

            # Malformed out-of-tree hashed denylist or exemption patterns must
            # not echo sensitive plaintext values to CI stderr.
            script = Path(__file__).resolve().parent / "check_perf_zone2_clean.py"
            bad_hashed = root / "bad_hashed.toml"
            bad_hashed.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                'salt = "s"\n'
                'sha256_tokens = ["supersecret_plaintext_token"]\n',
                encoding="utf-8",
            )
            st_bh = _stage_fixture(root / "st_bad_hashed")
            proc_bh = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(script),
                    "--stage-dir",
                    str(st_bh),
                    "--hashed-denylist",
                    str(bad_hashed),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bh.returncode, 3)
            self.assertFalse(st_bh.exists())
            self.assertNotIn("supersecret_plaintext_token", proc_bh.stderr)

            bad_ex = root / "bad_exemptions.txt"
            bad_ex.write_text("(?:secret_zero_width)*\n", encoding="utf-8")
            st_be = _stage_fixture(root / "st_bad_ex")
            proc_be = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(script),
                    "--stage-dir",
                    str(st_be),
                    "--extra-subject-exemptions-file",
                    str(bad_ex),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_be.returncode, 3)
            self.assertFalse(st_be.exists())
            self.assertNotIn("secret_zero_width", proc_be.stderr)


if __name__ == "__main__":
    unittest.main()
