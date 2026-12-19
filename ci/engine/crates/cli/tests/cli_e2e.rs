// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use std::{
    fs,
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
    str::FromStr as _,
    time::Duration,
};

use anneal_ci::{
    BuildWorkspaceArgs, CheckMetaDocument, CliError, GateArgs, LocalArgs, PlanArgs, RunCheckArgs,
    SelfCheckArgs, run_build_workspace, run_check, run_gate, run_local, run_plan, run_self_check,
};
use anneal_ci_git_bare::BareRepo;
use anneal_ci_model::{CheckOutcome, Claim, ClaimPayload, TargetArch};
use anneal_ci_sigstore::{
    GITHUB_ACTIONS_ISSUER, GITHUB_HOSTED_RUNNER_ENV, OID_FULCIO_BUILD_SIGNER_URI,
    OID_FULCIO_BUILD_TRIGGER, OID_FULCIO_ISSUER, OID_FULCIO_RUNNER_ENV,
    OID_FULCIO_SOURCE_REPO_DIGEST, OID_FULCIO_SOURCE_REPO_ID, OID_FULCIO_SOURCE_REPO_OWNER_ID,
    OID_FULCIO_SOURCE_REPO_OWNER_URI, OID_FULCIO_SOURCE_REPO_REF, OID_FULCIO_SOURCE_REPO_URI,
    TrustRoot, generate_ephemeral_p256_key, sign_claim_with_ephemeral_key,
};
use der::{
    Encode as _,
    asn1::{BitString, OctetString, UtcTime, Utf8StringRef},
    oid::ObjectIdentifier,
};
use p256::ecdsa::{DerSignature, SigningKey, signature::Signer as _};
use x509_cert::{
    Certificate, TbsCertificate, Version,
    ext::{Extension, pkix::BasicConstraints},
    name::Name,
    serial_number::SerialNumber,
    spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned},
    time::{Time, Validity},
};

const TEST_ENGINE_SHA: &str = "1111111111111111111111111111111111111111";

fn create_bare_commit(
    git_dir: &Path,
    parents: &[&str],
    files: &[(&str, &[u8])],
    message: &str,
) -> String {
    let mut tree_entries = Vec::new();
    // Build nested trees using a minimal recursive helper via `git hash-object`
    // + `git mktree`.
    #[derive(Default)]
    struct DirNode {
        blobs: std::collections::BTreeMap<String, String>,
        dirs: std::collections::BTreeMap<String, DirNode>,
    }

    fn insert(node: &mut DirNode, parts: &[&str], oid: String) {
        if parts.len() == 1 {
            node.blobs.insert(parts[0].to_string(), oid);
        } else {
            insert(node.dirs.entry(parts[0].to_string()).or_default(), &parts[1..], oid);
        }
    }

    fn write_tree(git_dir: &Path, node: &DirNode) -> String {
        let mut buf = Vec::new();
        for (name, oid) in &node.blobs {
            buf.extend_from_slice(format!("100644 blob {oid}\t{name}\0").as_bytes());
        }
        for (name, sub) in &node.dirs {
            let sub_oid = write_tree(git_dir, sub);
            buf.extend_from_slice(format!("040000 tree {sub_oid}\t{name}\0").as_bytes());
        }
        let mut child = Command::new("git")
            .arg("--git-dir")
            .arg(git_dir)
            .args(["mktree", "-z"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(&buf).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success(), "mktree failed: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    }

    let mut root = DirNode::default();
    for &(path, content) in files {
        let mut child = Command::new("git")
            .arg("--git-dir")
            .arg(git_dir)
            .args(["hash-object", "-w", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(content).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let oid = String::from_utf8(out.stdout).unwrap().trim().to_string();
        let parts: Vec<&str> = path.split('/').collect();
        insert(&mut root, &parts, oid);
        tree_entries.push(path);
    }

    let tree_oid = write_tree(git_dir, &root);
    let mut cmd = Command::new("git");
    cmd.arg("--git-dir").arg(git_dir).args(["commit-tree", &tree_oid]);
    for p in parents {
        cmd.arg("-p").arg(p);
    }
    cmd.arg("-m")
        .arg(message)
        .env("GIT_AUTHOR_NAME", "Test")
        .env("GIT_AUTHOR_EMAIL", "test@example.com")
        .env("GIT_AUTHOR_DATE", "1750000000 +0000")
        .env("GIT_COMMITTER_NAME", "Test")
        .env("GIT_COMMITTER_EMAIL", "test@example.com")
        .env("GIT_COMMITTER_DATE", "1750000000 +0000");
    let out = cmd.output().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

fn sample_manifest_toml() -> String {
    format!(
        r#"
schema_version = 2
cas_epoch = 3

[repo]
slug = "google/anneal"
id = "1470611610"
owner = "google"
owner_id = "1342004"
default_branch = "main"
trusted_workflow_path = ".github/workflows/_ci-trusted-impl.yml"
trusted_engine_shas = ["{TEST_ENGINE_SHA}"]

[tcb]
owner_user_ids = [1001, 1002]
allow_owner_self_approval = false

[envs.anneal-base]
dockerfile = "envs/anneal-base.Dockerfile"
context_paths = ["envs/**"]

[envs.anneal-verify]
dockerfile = "envs/anneal-verify.Dockerfile"
base_env = "anneal-base"

[data_blobs.vendor-crates]
mount_path = "/opt/anneal-cargo-vendor"
input_paths = ["Cargo.lock"]

[stage1.ws_bundle]
id = "ws-bundle"
env = "anneal-verify"
data_blobs = ["vendor-crates"]
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-rustc-capture-v1"
key_inputs = ["trusted/rustc-capture/**"]
read_inputs = ["trusted/rustc-capture/**"]
max_artifact_bytes = 536870912
omit_root_cargo_toml = true
command = ["/bin/sh", "-c", "[ ! -e /work/Cargo.toml ] && [ -f /scratch/Cargo.lock ] && echo cap > $ANNEAL_SUB_SANDBOX_OUT/cap.bin"]

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-ws-nextest-archive-v1"
key_inputs = ["trusted/**"]
read_inputs = ["trusted/**"]
max_artifact_bytes = 2147483648
disable_lean_elab = true
command = ["/bin/sh", "-c", "echo nextest > $ANNEAL_SUB_SANDBOX_OUT/archive.bin"]

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-bundled-oleans-v1"
key_inputs = ["theory/**"]
read_inputs = ["theory/**"]
max_artifact_bytes = 1073741824
command = ["/bin/sh", "-c", "echo oleans > $ANNEAL_SUB_SANDBOX_OUT/oleans.bin"]

[[checks]]
id = "lint-and-tools"
env = "anneal-base"
input_paths = ["theory/**"]
command = ["/bin/sh", "-c", "echo lint-ok"]

[[checks]]
id = "audit-pass1"
env = "anneal-verify"
data_blobs = ["vendor-crates"]
input_paths = ["theory/**"]
command = ["/bin/sh", "-c", "echo audit-ok"]
"#
    )
}

fn mint_test_ca_and_leaf(
    commit_sha: &str,
    not_before: u64,
    not_after: u64,
) -> (String, SigningKey, Vec<u8>) {
    let oid_ec_pub = ObjectIdentifier::new_unwrap("1.2.840.10045.2.1");
    let oid_p256 = ObjectIdentifier::new_unwrap("1.2.840.10045.3.1.7");
    let oid_ecdsa_sha256 = ObjectIdentifier::new_unwrap("1.2.840.10045.4.3.2");
    let oid_bc = ObjectIdentifier::new_unwrap("2.5.29.19");

    let sign_cert = |serial: u8,
                     issuer: &Name,
                     subject: &Name,
                     subj_key: &SigningKey,
                     iss_key: &SigningKey,
                     exts: Vec<Extension>|
     -> Certificate {
        let vk = subj_key.verifying_key();
        let pub_bytes = vk.to_encoded_point(false);
        let spki = SubjectPublicKeyInfoOwned {
            algorithm: AlgorithmIdentifierOwned {
                oid: oid_ec_pub,
                parameters: Some(der::Any::encode_from(&oid_p256).unwrap()),
            },
            subject_public_key: BitString::from_bytes(pub_bytes.as_bytes()).unwrap(),
        };
        let sig_alg = AlgorithmIdentifierOwned { oid: oid_ecdsa_sha256, parameters: None };
        let tbs = TbsCertificate {
            version: Version::V3,
            serial_number: SerialNumber::new(&[serial]).unwrap(),
            signature: sig_alg.clone(),
            issuer: issuer.clone(),
            validity: Validity {
                not_before: Time::UtcTime(
                    UtcTime::from_unix_duration(Duration::from_secs(not_before)).unwrap(),
                ),
                not_after: Time::UtcTime(
                    UtcTime::from_unix_duration(Duration::from_secs(not_after)).unwrap(),
                ),
            },
            subject: subject.clone(),
            subject_public_key_info: spki,
            issuer_unique_id: None,
            subject_unique_id: None,
            extensions: Some(exts),
        };
        let tbs_der = tbs.to_der().unwrap();
        let sig: DerSignature = iss_key.sign(&tbs_der);
        Certificate {
            tbs_certificate: tbs,
            signature_algorithm: sig_alg,
            signature: BitString::from_bytes(sig.as_bytes()).unwrap(),
        }
    };

    let ca_key = SigningKey::from_bytes(&[0x5au8; 32].into()).unwrap();
    let ca_name = Name::from_str("CN=Test CLI Fulcio CA").unwrap();
    let bc = BasicConstraints { ca: true, path_len_constraint: Some(1) };
    let ca_cert = sign_cert(
        1,
        &ca_name,
        &ca_name,
        &ca_key,
        &ca_key,
        vec![Extension {
            extn_id: oid_bc,
            critical: true,
            extn_value: OctetString::new(bc.to_der().unwrap()).unwrap(),
        }],
    );
    let tr = TrustRoot::from_der_certs(&[ca_cert.to_der().unwrap()]).unwrap();
    let ca_pem = tr.to_pem_strings().unwrap().join("\n");

    let leaf_key = generate_ephemeral_p256_key().unwrap();
    let fulcio_exts = vec![
        (OID_FULCIO_ISSUER, GITHUB_ACTIONS_ISSUER.to_string()),
        (
            OID_FULCIO_BUILD_SIGNER_URI,
            format!(
                "https://github.com/google/anneal/.github/workflows/_ci-trusted-impl.yml@{TEST_ENGINE_SHA}"
            ),
        ),
        (OID_FULCIO_RUNNER_ENV, GITHUB_HOSTED_RUNNER_ENV.to_string()),
        (OID_FULCIO_SOURCE_REPO_URI, "https://github.com/google/anneal".to_string()),
        (OID_FULCIO_SOURCE_REPO_DIGEST, commit_sha.to_string()),
        (OID_FULCIO_SOURCE_REPO_REF, "refs/heads/main".to_string()),
        (OID_FULCIO_SOURCE_REPO_ID, "1470611610".to_string()),
        (OID_FULCIO_SOURCE_REPO_OWNER_URI, "https://github.com/google".to_string()),
        (OID_FULCIO_SOURCE_REPO_OWNER_ID, "1342004".to_string()),
        (OID_FULCIO_BUILD_TRIGGER, "push".to_string()),
    ];
    let x509_exts: Vec<Extension> = fulcio_exts
        .into_iter()
        .map(|(oid, val)| Extension {
            extn_id: oid,
            critical: false,
            extn_value: OctetString::new(Utf8StringRef::new(&val).unwrap().to_der().unwrap())
                .unwrap(),
        })
        .collect();
    let leaf_cert =
        sign_cert(2, &ca_name, &Name::from_str("CN=Leaf").unwrap(), &leaf_key, &ca_key, x509_exts);
    (ca_pem, leaf_key, leaf_cert.to_der().unwrap())
}

#[test]
fn e2e_plan_run_check_build_workspace_and_7_clause_gate() {
    let tmp = tempfile::tempdir().unwrap();
    let bare_dir = tmp.path().join("repo.git");
    let _repo = BareRepo::init_bare(&bare_dir).unwrap();

    let codeowners = b"/.github/** @joshlf\n/ci/** @joshlf\n/Cargo.toml @joshlf\n/Cargo.lock @joshlf\n/flake.nix @joshlf\n/flake.lock @joshlf\n";
    let base_sha = create_bare_commit(
        &bare_dir,
        &[],
        &[
            (".github/CODEOWNERS", codeowners),
            ("Cargo.toml", b"[workspace]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("trusted/rustc-capture/lib.rs", b"pub fn cap() {}\n"),
            ("theory/a.lean", b"def a := 1\n"),
            ("envs/anneal-base.Dockerfile", b"FROM scratch\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
        ],
        "base",
    );
    let pr_sha = create_bare_commit(
        &bare_dir,
        &[&base_sha],
        &[
            (".github/CODEOWNERS", codeowners),
            ("Cargo.toml", b"[workspace]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("trusted/rustc-capture/lib.rs", b"pub fn cap() {}\n"),
            ("theory/a.lean", b"def a := 2\n"),
            ("envs/anneal-base.Dockerfile", b"FROM scratch\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
        ],
        "pr unowned change",
    );

    let manifest_path = tmp.path().join("checks.toml");
    fs::write(&manifest_path, sample_manifest_toml()).unwrap();

    let gql_path = tmp.path().join("mq.json");
    let gql = serde_json::json!({
        "data": {
            "repository": {
                "mergeQueue": {
                    "entries": {
                        "nodes": [{
                            "position": 1,
                            "headCommit": { "oid": pr_sha },
                            "baseCommit": { "oid": base_sha },
                            "pullRequest": {
                                "number": 7,
                                "isCrossRepository": false,
                                "headRefOid": pr_sha,
                                "headRepositoryOwner": { "login": "google" },
                                "author": { "login": "contrib" },
                                "reviews": { "nodes": [] }
                            }
                        }]
                    }
                }
            }
        }
    });
    fs::write(&gql_path, gql.to_string()).unwrap();

    let now = 1_750_000_500i64;
    let plan_path = tmp.path().join("plan.json");
    let summary_path = tmp.path().join("summary.md");
    let plan_args = PlanArgs {
        manifest: manifest_path.clone(),
        repo: Some(bare_dir.clone()),
        remote_url: None,
        refspec: vec![],
        commit: pr_sha.clone(),
        base: base_sha.clone(),
        event: "merge_group".to_string(),
        graphql_file: Some(gql_path.clone()),
        github_graphql_url: String::new(),
        registry: None,
        token: None,
        trust_root: None,
        cached_claims_out_dir: None,
        offline: true,
        ttl_secs: 3600,
        out: plan_path.clone(),
        manifest_out: None,
        summary_out: Some(summary_path.clone()),
        now_unix: Some(now),
    };
    let mut plan = run_plan(&plan_args).unwrap();
    assert!(plan.tcb_approved);
    assert!(plan.needs_envs);
    assert_eq!(plan.missing_envs, vec!["anneal-base", "anneal-verify"]);
    assert_eq!(plan.missing_blobs, vec!["vendor-crates"]);
    assert!(!plan.needs_ws_bundle);
    assert_eq!(plan.stage1_sub_sandbox_digests.len(), 3);
    for (slot, digest) in &plan.stage1_sub_sandbox_digests {
        assert!(
            digest.as_str().starts_with("ksha256-") && digest.as_str().len() == 72,
            "unexpected ksha256 digest for `{slot}`: `{digest}`"
        );
    }
    assert_eq!(plan.required_checks.len(), 2);
    assert!(fs::read_to_string(&summary_path).unwrap().contains("anneal-ci plan"));

    // Materialize host source checkout for `build-workspace`, `run-check`, and
    // `local`!
    let src_dir = tmp.path().join("src");
    fs::create_dir_all(src_dir.join("trusted/rustc-capture")).unwrap();
    fs::create_dir_all(src_dir.join("theory")).unwrap();
    fs::write(src_dir.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(src_dir.join("Cargo.lock"), b"version = 4\n").unwrap();
    fs::write(src_dir.join("trusted/rustc-capture/lib.rs"), b"pub fn cap() {}\n").unwrap();
    fs::write(src_dir.join("theory/a.lean"), b"def a := 2\n").unwrap();

    // Test Stage-1b `build-workspace` across all 3 isolated bwrap
    // sub-sandboxes!
    let ws_out = tmp.path().join("ws-out");
    let ws_manifest = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: pr_sha.clone(),
        source_dir: src_dir.clone(),
        scratch_dir: Some(tmp.path().join("ws-scratch")),
        out_dir: ws_out.clone(),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: None,
    })
    .unwrap();
    assert_eq!(ws_manifest.artifacts.len(), 3);
    assert!(ws_manifest.artifacts.iter().all(|a| a.archive_path.is_relative()));
    assert!(ws_out.join("ws-bundle-manifest.json").exists());

    // Run `lint-and-tools` via `run-check` inside live `bwrap`, and mark
    // `audit-pass1` as verified cached hit!
    let meta_dir = tmp.path().join("metas");
    fs::create_dir_all(&meta_dir).unwrap();
    let check_summary = tmp.path().join("check-summary.md");
    let lint_meta = run_check(&RunCheckArgs {
        check_id: "lint-and-tools".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        source_dir: src_dir.clone(),
        scratch_dir: Some(tmp.path().join("chk-scratch")),
        ws_bundle_manifest: Some(ws_out.join("ws-bundle-manifest.json")),
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        ephemeral_env_dir: None,
        event_name: None,
        oci_image: None,
        blob_dirs: vec![],
        meta_out: Some(meta_dir.join("check-meta-lint-and-tools.json")),
        meta_dir: None,
        summary_out: Some(check_summary.clone()),
        timeout_secs: Some(30),
    })
    .unwrap();
    assert_eq!(lint_meta.outcome, CheckOutcome::Passed);
    assert!(!lint_meta.tainted);
    let chk_md = fs::read_to_string(&check_summary).unwrap();
    assert!(chk_md.contains("./ci/anneal-ci local lint-and-tools"));

    // Mark `audit-pass1` as cached_hit in plan and produce a real 8-OID
    // Sigstore Bundle0_3!
    let (ca_pem, leaf_key, leaf_der) = mint_test_ca_and_leaf(&pr_sha, 1_750_000_000, 1_750_010_000);
    let tr_path = tmp.path().join("trust-root.pem");
    fs::write(&tr_path, &ca_pem).unwrap();

    let audit_planned =
        plan.required_checks.iter_mut().find(|c| c.check_id == "audit-pass1").unwrap();
    audit_planned.cached_hit = true;
    let audit_digest = audit_planned.action_digest.clone();
    fs::write(&plan_path, serde_json::to_string_pretty(&plan).unwrap()).unwrap();

    let claim = Claim {
        schema_version: 2,
        cas_epoch: 3,
        job_workflow_sha: TEST_ENGINE_SHA.to_string(),
        commit_sha: pr_sha.clone(),
        created_at_unix: now,
        source_ref: Some("refs/heads/main".to_string()),
        event_name: Some("push".to_string()),
        payload: ClaimPayload::Check {
            check_id: "audit-pass1".to_string(),
            action_digest: audit_digest,
            outcome: CheckOutcome::Passed,
            arch: TargetArch::X86_64,
            shard: None,
        },
    };
    let bundle = sign_claim_with_ephemeral_key(&claim, &leaf_key, &leaf_der, &[], None).unwrap();
    let claims_dir = tmp.path().join("cached-claims");
    fs::create_dir_all(&claims_dir).unwrap();
    fs::write(
        claims_dir.join("audit-pass1.bundle.json"),
        serde_json::to_string_pretty(&bundle).unwrap(),
    )
    .unwrap();

    // Running `run-check` on a `cached_hit == true` check MUST skip cleanly and
    // NOT write meta!
    let skip_meta_path = meta_dir.join("check-meta-audit-pass1.json");
    let skip_meta = run_check(&RunCheckArgs {
        check_id: "audit-pass1".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        source_dir: src_dir.clone(),
        scratch_dir: None,
        ws_bundle_manifest: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        ephemeral_env_dir: None,
        event_name: None,
        oci_image: None,
        blob_dirs: vec![],
        meta_out: Some(skip_meta_path.clone()),
        meta_dir: Some(meta_dir.clone()),
        summary_out: Some(check_summary.clone()),
        timeout_secs: Some(30),
    })
    .unwrap();
    assert_eq!(skip_meta.outcome, CheckOutcome::SkippedCached);
    assert!(!skip_meta_path.exists(), "cached-hit run-check must not write check-meta file");

    // Run 7-clause `gate` -> MUST PASS!
    let base_gate_args = GateArgs {
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        meta_dir: meta_dir.clone(),
        cached_claims_dir: Some(claims_dir.clone()),
        trust_root: Some(tr_path.clone()),
        event: "merge_group".to_string(),
        publish_statuses: vec![
            "publish-envs=skipped".to_string(),
            "publish-ws-caches=success".to_string(),
            "publish-receipts=success".to_string(),
        ],
        publish_envs: None,
        publish_ws_caches: None,
        publish_receipts: None,
        graphql_file: Some(gql_path.clone()),
        github_graphql_url: None,
        token: None,
        repo: Some(bare_dir.clone()),
        now_unix: Some(now),
    };
    let verdict = run_gate(&base_gate_args).unwrap();
    assert_eq!(verdict.clauses_passed, 7);
    assert_eq!(verdict.executed_passed, 1);
    assert_eq!(verdict.cached_verified, 1);

    // Negative gate checks:
    // Clause 1: expired plan
    let mut expired = GateArgs {
        now_unix: Some(now + 4000),
        ..GateArgs {
            manifest: base_gate_args.manifest.clone(),
            plan: base_gate_args.plan.clone(),
            meta_dir: base_gate_args.meta_dir.clone(),
            cached_claims_dir: base_gate_args.cached_claims_dir.clone(),
            trust_root: base_gate_args.trust_root.clone(),
            event: base_gate_args.event.clone(),
            publish_statuses: base_gate_args.publish_statuses.clone(),
            publish_envs: None,
            publish_ws_caches: None,
            publish_receipts: None,
            graphql_file: None,
            github_graphql_url: None,
            token: None,
            repo: None,
            now_unix: None,
        }
    };
    assert!(run_gate(&expired).is_err());

    // Clause 3: failed publisher
    expired.now_unix = Some(now);
    expired.publish_statuses = vec!["publish-receipts=failure".to_string()];
    assert!(matches!(run_gate(&expired), Err(CliError::GateFailed { clause: 3, .. })));

    // Clause 6: cancelled check fails closed
    let bad_meta_dir = tmp.path().join("bad-metas");
    fs::create_dir_all(&bad_meta_dir).unwrap();
    let mut cancelled_meta: CheckMetaDocument = lint_meta.clone();
    cancelled_meta.outcome = CheckOutcome::Cancelled;
    fs::write(
        bad_meta_dir.join("check-meta-lint-and-tools.json"),
        serde_json::to_string_pretty(&cancelled_meta).unwrap(),
    )
    .unwrap();
    let cancelled_gate = GateArgs {
        manifest: base_gate_args.manifest.clone(),
        plan: base_gate_args.plan.clone(),
        meta_dir: bad_meta_dir,
        cached_claims_dir: base_gate_args.cached_claims_dir.clone(),
        trust_root: base_gate_args.trust_root.clone(),
        event: base_gate_args.event.clone(),
        publish_statuses: base_gate_args.publish_statuses.clone(),
        publish_envs: None,
        publish_ws_caches: None,
        publish_receipts: None,
        graphql_file: None,
        github_graphql_url: None,
        token: None,
        repo: None,
        now_unix: Some(now),
    };
    assert!(matches!(run_gate(&cancelled_gate), Err(CliError::GateFailed { clause: 6, .. })));

    // Clause 7: missing trust root rejects reused cached claim
    let no_tr_gate = GateArgs {
        manifest: base_gate_args.manifest.clone(),
        plan: base_gate_args.plan.clone(),
        meta_dir: base_gate_args.meta_dir.clone(),
        cached_claims_dir: base_gate_args.cached_claims_dir.clone(),
        trust_root: None,
        event: base_gate_args.event.clone(),
        publish_statuses: base_gate_args.publish_statuses.clone(),
        publish_envs: None,
        publish_ws_caches: None,
        publish_receipts: None,
        graphql_file: None,
        github_graphql_url: None,
        token: None,
        repo: None,
        now_unix: Some(now),
    };
    assert!(matches!(run_gate(&no_tr_gate), Err(CliError::GateFailed { clause: 7, .. })));

    // Test `anneal-ci local` with `--backend nix` and `--backend native`
    let local_res = run_local(&LocalArgs {
        check_id: Some("lint-and-tools".to_string()),
        changed: false,
        pr: false,
        backend: "nix".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        source_dir: src_dir.clone(),
        rootfs_dir: None,
        bwrap: None,
        scratch_dir: None,
        oci_image: None,
        blob_dirs: vec![],
        base_ref: "HEAD".to_string(),
        meta_out: None,
    })
    .unwrap();
    assert_eq!(local_res, vec![("lint-and-tools".to_string(), 0, false)]);

    let native_res = run_local(&LocalArgs {
        check_id: Some("lint-and-tools".to_string()),
        changed: false,
        pr: false,
        backend: "native".to_string(),
        shard: None,
        manifest: manifest_path,
        source_dir: src_dir,
        rootfs_dir: None,
        bwrap: None,
        scratch_dir: None,
        oci_image: None,
        blob_dirs: vec![],
        base_ref: "HEAD".to_string(),
        meta_out: None,
    })
    .unwrap();
    assert_eq!(native_res, vec![("lint-and-tools".to_string(), 0, true)]);
}

#[test]
fn e2e_self_check_validates_manifest_codeowners_and_workflows() {
    let tmp = tempfile::tempdir().unwrap();
    let manifest_path = tmp.path().join("checks.toml");
    fs::write(&manifest_path, sample_manifest_toml()).unwrap();

    let co_path = tmp.path().join("CODEOWNERS");
    fs::write(
        &co_path,
        "/.github/** @joshlf @jswrenn @mdittmer\n/ci/** @joshlf @jswrenn @mdittmer\n/Cargo.toml @joshlf\n/Cargo.lock @joshlf\n/flake.nix @joshlf\n/flake.lock @joshlf\n",
    )
    .unwrap();

    let wf_dir = tmp.path().join("workflows");
    fs::create_dir_all(&wf_dir).unwrap();
    fs::write(
        wf_dir.join("_ci-trusted-impl.yml"),
        r#"
name: CI Trusted Impl
on:
  workflow_call:
permissions:
  contents: read
jobs:
  lint-and-tools:
    runs-on: ubuntu-latest
    steps:
      - run: /tmp/anneal-ci run-check lint-and-tools
  audit-pass1:
    runs-on: ubuntu-latest
    steps:
      - run: /tmp/anneal-ci run-check audit-pass1
  publish-receipts:
    runs-on: ubuntu-latest
    permissions:
      id-token: write
      packages: write
    steps:
      - run: /tmp/anneal-ci publish-receipts --plan "$RUNNER_TEMP/plan.json"
"#,
    )
    .unwrap();

    let report = run_self_check(&SelfCheckArgs {
        manifest: manifest_path.clone(),
        workflows_dir: wf_dir.clone(),
        codeowners: Some(co_path.clone()),
        cargo_lock: None,
        repo_root: tmp.path().to_path_buf(),
        verify_paths: false,
    })
    .unwrap();
    assert_eq!(report.manifest_checks, 2);
    assert_eq!(report.workflows_scanned, 1);
    assert!(!report.paths_verified);

    // Injecting a `pull_request_target` workflow MUST fail self-check!
    fs::write(wf_dir.join("evil.yml"), "on:\n  pull_request_target:\njobs:\n  x:\n    steps: []\n")
        .unwrap();
    assert!(
        run_self_check(&SelfCheckArgs {
            manifest: manifest_path,
            workflows_dir: wf_dir,
            codeowners: Some(co_path),
            cargo_lock: None,
            repo_root: tmp.path().to_path_buf(),
            verify_paths: false,
        })
        .is_err()
    );
}

#[test]
fn e2e_prepare_env_prepare_blob_and_publish_guardrails() {
    use anneal_ci::{
        PrepareBlobArgs, PrepareEnvArgs, PublishCommonArgs, run_prepare_blob, run_prepare_env,
        run_publish_receipts,
    };

    let tmp = tempfile::tempdir().unwrap();
    let bare_dir = tmp.path().join("repo.git");
    let _repo = BareRepo::init_bare(&bare_dir).unwrap();
    let sha = create_bare_commit(
        &bare_dir,
        &[],
        &[
            ("Cargo.lock", b"version = 4\n"),
            ("envs/anneal-base.Dockerfile", b"FROM scratch\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
            ("theory/a.lean", b"def a := 1\n"),
        ],
        "init",
    );

    let manifest_path = tmp.path().join("checks.toml");
    fs::write(&manifest_path, sample_manifest_toml()).unwrap();

    // 1. prepare-env produces env-meta + verified archive (with
    // filename-relative artifact_path)
    let envs_out = tmp.path().join("envs-out");
    let env_meta = run_prepare_env(&PrepareEnvArgs {
        env_id: Some("anneal-base".to_string()),
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha.clone(),
        prebuilt_archive: None,
        source_dir: None,
        build_docker: false,
        arch: None,
        include_blobs: false,
        out_dir: envs_out.clone(),
    })
    .unwrap();
    assert!(env_meta.env_digest.as_str().starts_with("isha256-"));
    assert_eq!(env_meta.artifact_path, std::path::PathBuf::from("anneal-base.tar.zst"));
    assert!(envs_out.join(&env_meta.artifact_path).exists());

    // 2. prepare-blob enforces inert CARGO_HOME on vendor-crates
    let good_vendor = tmp.path().join("vendor-good");
    fs::create_dir_all(good_vendor.join("serde/src")).unwrap();
    fs::write(good_vendor.join("serde/src/lib.rs"), b"").unwrap();
    let blobs_out = tmp.path().join("blobs-out");
    let blob_meta = run_prepare_blob(&PrepareBlobArgs {
        blob_id: "vendor-crates".to_string(),
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha.clone(),
        source_dir: Some(good_vendor),
        build: false,
        out_dir: blobs_out.clone(),
    })
    .unwrap();
    assert!(blob_meta.blob_digest.as_str().starts_with("dsha256-"));
    assert_eq!(blob_meta.artifact_path, std::path::PathBuf::from("vendor-crates.tar.zst"));
    assert!(blobs_out.join(&blob_meta.artifact_path).exists());

    // Non-inert vendor dir with `.cargo/config.toml` MUST fail closed!
    let bad_vendor = tmp.path().join("vendor-bad");
    fs::create_dir_all(bad_vendor.join(".cargo")).unwrap();
    fs::write(bad_vendor.join(".cargo/config.toml"), b"[build]\n").unwrap();
    assert!(
        run_prepare_blob(&PrepareBlobArgs {
            blob_id: "vendor-crates".to_string(),
            manifest: manifest_path.clone(),
            plan: None,
            repo: Some(bare_dir.clone()),
            commit: sha.clone(),
            source_dir: Some(bad_vendor),
            build: false,
            out_dir: tmp.path().join("blobs-bad"),
        })
        .is_err()
    );

    // 3. publish-receipts MUST fail closed on `pull_request` event or
    // `tcb_approved == false`!
    let now = 1_750_000_500i64;
    let plan_path = tmp.path().join("pr-plan.json");
    let _pr_plan = run_plan(&PlanArgs {
        manifest: manifest_path.clone(),
        repo: Some(bare_dir),
        remote_url: None,
        refspec: vec![],
        commit: sha.clone(),
        base: sha,
        event: "pull_request".to_string(),
        graphql_file: None,
        github_graphql_url: String::new(),
        registry: None,
        token: None,
        trust_root: None,
        cached_claims_out_dir: None,
        offline: true,
        ttl_secs: 3600,
        out: plan_path.clone(),
        manifest_out: None,
        summary_out: None,
        now_unix: Some(now),
    })
    .unwrap();

    let pub_err = run_publish_receipts(&PublishCommonArgs {
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        meta_dir: tmp.path().join("metas"),
        tier3_dir: None,
        registry: None,
        registry_token: None,
        oidc_url: Some("http://127.0.0.1:1/oidc".to_string()),
        oidc_token: Some("tok".to_string()),
        fulcio_url: Some("http://127.0.0.1:1".to_string()),
        job_workflow_sha: Some(TEST_ENGINE_SHA.to_string()),
        event_name: "pull_request".to_string(),
        source_ref: Some("refs/pull/1/merge".to_string()),
        now_unix: Some(now),
    })
    .unwrap_err();
    assert!(pub_err.to_string().contains("publishing forbidden on event"));

    // Even if caller fakes event_name="merge_group", plan.tcb_approved == false
    // MUST fail closed!
    let pub_err2 = run_publish_receipts(&PublishCommonArgs {
        manifest: manifest_path,
        plan: plan_path,
        meta_dir: tmp.path().join("metas"),
        tier3_dir: None,
        registry: None,
        registry_token: None,
        oidc_url: Some("http://127.0.0.1:1/oidc".to_string()),
        oidc_token: Some("tok".to_string()),
        fulcio_url: Some("http://127.0.0.1:1".to_string()),
        job_workflow_sha: Some(TEST_ENGINE_SHA.to_string()),
        event_name: "merge_group".to_string(),
        source_ref: Some("refs/heads/gh-readonly-queue/main/pr-1".to_string()),
        now_unix: Some(now),
    })
    .unwrap_err();
    assert!(pub_err2.to_string().contains("tcb_approved == false"));

    // 4. Smoke-test compiled `anneal-ci` binary `--help` lists all subcommands!
    let bin = env!("CARGO_BIN_EXE_anneal-ci");
    let out = Command::new(bin).arg("--help").output().unwrap();
    assert!(out.status.success());
    let help = String::from_utf8_lossy(&out.stdout);
    for sub in [
        "plan",
        "prepare-env",
        "prepare-blob",
        "build-workspace",
        "run-check",
        "publish-envs",
        "publish-ws-caches",
        "publish-receipts",
        "gate",
        "local",
        "self-check",
    ] {
        assert!(help.contains(sub), "CLI --help missing subcommand `{sub}`");
    }
}

#[test]
fn all_workflow_anneal_ci_invocations_parse_against_real_cli() {
    use clap::Parser as _;

    let repo_root =
        Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().parent().unwrap();
    let wf_dir = if repo_root.join("workflows").is_dir() {
        repo_root.join("workflows")
    } else {
        repo_root.parent().unwrap().join(".github/workflows")
    };
    let mut parsed_count = 0usize;

    for entry in fs::read_dir(&wf_dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("yml") {
            continue;
        }
        let content = fs::read_to_string(&path).unwrap();
        let lines: Vec<&str> = content.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            let trimmed = lines[i].trim();
            if trimmed.starts_with("\"${RUNNER_TEMP}/anneal-ci\"") {
                let mut combined = trimmed.to_string();
                while combined.ends_with('\\') && i + 1 < lines.len() {
                    combined.pop();
                    i += 1;
                    combined.push(' ');
                    combined.push_str(lines[i].trim());
                }
                let raw_tokens: Vec<String> =
                    combined.split_whitespace().map(|t| t.trim_matches('"').to_string()).collect();
                assert!(!raw_tokens.is_empty());
                let mut argv = vec!["anneal-ci".to_string()];
                for tok in raw_tokens.into_iter().skip(1) {
                    if tok == "${BUNDLE_ARGS[@]}" {
                        argv.push("--bundle".to_string());
                        argv.push("/tmp/runner/ws-bundle".to_string());
                        continue;
                    }
                    if tok == "${SHARD_ARGS[@]}" {
                        argv.push("--shard".to_string());
                        argv.push("1/4".to_string());
                        continue;
                    }
                    // Replace shell env placeholders with realistic dummy
                    // values.
                    let sub = tok
                        .replace("${RUNNER_TEMP}", "/tmp/runner")
                        .replace("${EVENT_NAME}", "merge_group")
                        .replace("${TARGET_SHA}", "0123456789abcdef0123456789abcdef01234567")
                        .replace("${CHECK_ID}", "lint-and-tools")
                        .replace("${SHARD}", "1/4")
                        .replace("${SAFE_SHARD}", "1-4")
                        .replace("${META_SUFFIX}", "lint-and-tools")
                        .replace("${PUBLISH_ENVS_RESULT}", "success")
                        .replace("${PUBLISH_WS_CACHES_RESULT}", "success")
                        .replace("${PUBLISH_RECEIPTS_RESULT}", "success");
                    argv.push(sub);
                }
                // Provide `GITHUB_EVENT_NAME` dummy if `publish-*` doesn't pass
                // `--event-name`.
                let mut parse_argv = argv.clone();
                if matches!(
                    parse_argv.get(1).map(String::as_str),
                    Some("publish-envs" | "publish-ws-caches" | "publish-receipts")
                ) && !parse_argv.iter().any(|a| a == "--event-name")
                {
                    parse_argv.push("--event-name".to_string());
                    parse_argv.push("merge_group".to_string());
                }
                anneal_ci::Cli::try_parse_from(&parse_argv).unwrap_or_else(|err| {
                    panic!(
                        "Workflow {} invocation failed CLI parse: {:?}\nError: {err}",
                        path.display(),
                        argv
                    )
                });
                parsed_count += 1;
            }
            i += 1;
        }
    }

    assert!(
        parsed_count >= 16,
        "expected >= 16 anneal-ci invocations across workflows/*.yml, found {parsed_count}"
    );
}

#[test]
fn graphql_query_requests_author_user_database_id_and_login() {
    assert!(
        anneal_ci::MERGE_QUEUE_GRAPHQL_QUERY
            .contains("author { ... on User { databaseId login } }"),
        "MERGE_QUEUE_GRAPHQL_QUERY must query `author {{ ... on User {{ databaseId login }} }}`"
    );
}

#[test]
fn self_check_verifies_target_repo_paths_and_checked_roots_boundary() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();

    // Create target-repo structure with `trusted/`, `ci/`,
    // `.github/CODEOWNERS`, and declared scripts.
    fs::create_dir_all(root.join(".github/workflows")).unwrap();
    fs::create_dir_all(root.join("ci/docker")).unwrap();
    fs::create_dir_all(root.join("ci/checks")).unwrap();
    fs::create_dir_all(root.join("ci/guard_mutation")).unwrap();
    fs::create_dir_all(root.join("ci/fixtures/guard_mutation")).unwrap();
    fs::create_dir_all(root.join("trusted/audit/src")).unwrap();
    fs::create_dir_all(root.join("trusted/lean/Trusted/Vetted")).unwrap();
    fs::create_dir_all(root.join("trusted/rustc-capture/src")).unwrap();

    fs::write(root.join("ci/docker/anneal-base.Dockerfile"), b"FROM scratch\n").unwrap();
    fs::write(root.join("ci/checks/lint.py"), b"print('ok')\n").unwrap();
    fs::write(root.join("trusted/audit/src/lib.rs"), b"pub fn a() {}\n").unwrap();
    fs::write(root.join("trusted/lean/Trusted/Vetted/Core.lean"), b"def c := 1\n").unwrap();
    // Candidate-allowlisted files (permitted to stay unowned per
    // EXTERNAL_CONTRACTS §4.3)
    fs::write(root.join("trusted/lean/Trusted/MirSemantics.lean"), b"def m := 1\n").unwrap();
    fs::write(root.join("trusted/lean/candidate-manifest.json"), b"{}\n").unwrap();
    fs::write(root.join("trusted/rustc-capture/src/lower.rs"), b"pub fn l() {}\n").unwrap();
    fs::write(root.join("ci/guard_mutation/mir_core.toml"), b"k = 1\n").unwrap();
    fs::write(root.join("ci/fixtures/guard_mutation/f1.rs"), b"fn f() {}\n").unwrap();
    fs::write(root.join("ci/stdlib_intrinsics.toml"), b"i = 1\n").unwrap();

    let manifest_toml = format!(
        r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"
trusted_engine_shas = ["{TEST_ENGINE_SHA}"]

[tcb]
owner_user_ids = [1001]

[envs.anneal-base]
dockerfile = "ci/docker/anneal-base.Dockerfile"

[[checks]]
id = "lint"
env = "anneal-base"
command = ["python3", "-I", "-B", "/work/ci/checks/lint.py"]
"#
    );
    let manifest_path = root.join("ci/checks.toml");
    fs::write(&manifest_path, &manifest_toml).unwrap();

    let wf_dir = root.join(".github/workflows");
    fs::write(
        wf_dir.join("ci.yml"),
        r#"
name: CI
on: [push]
permissions:
  contents: read
jobs:
  lint:
    runs-on: ubuntu-latest
    steps:
      - run: /tmp/anneal-ci run-check lint
"#,
    )
    .unwrap();

    let codeowners_path = root.join(".github/CODEOWNERS");
    let valid_co = r#"
/.github/** @joshlf
/ci/checks.toml @joshlf
/ci/checks/** @joshlf
/ci/docker/** @joshlf
/ci/engine/** @joshlf
/ci/pins/** @joshlf
/Cargo.toml @joshlf
/Cargo.lock @joshlf
/flake.nix @joshlf
/flake.lock @joshlf
/trusted/audit/** @joshlf
/trusted/lean/Trusted/Vetted/** @joshlf
.cargo/ @joshlf
"#;
    fs::write(&codeowners_path, valid_co).unwrap();

    // Auto-enabled when `repo_root/trusted/` exists!
    let report = run_self_check(&SelfCheckArgs {
        manifest: manifest_path.clone(),
        workflows_dir: wf_dir.clone(),
        codeowners: None,
        cargo_lock: None,
        repo_root: root.to_path_buf(),
        verify_paths: false,
    })
    .unwrap();
    assert!(report.paths_verified);
    assert!(report.boundary_files_checked >= 10);

    // 1. Adding an unowned non-allowlisted file under `trusted/` MUST fail
    // boundary completeness!
    let rogue_trusted = root.join("trusted/unowned_tcb.rs");
    fs::write(&rogue_trusted, b"pub fn rogue() {}\n").unwrap();
    let boundary_err = run_self_check(&SelfCheckArgs {
        manifest: manifest_path.clone(),
        workflows_dir: wf_dir.clone(),
        codeowners: None,
        cargo_lock: None,
        repo_root: root.to_path_buf(),
        verify_paths: true,
    })
    .unwrap_err();
    assert!(
        boundary_err.to_string().contains("trusted/unowned_tcb.rs"),
        "expected unowned_tcb.rs boundary error, got: {boundary_err}"
    );
    fs::remove_file(&rogue_trusted).unwrap();

    // 2. Missing declared check script `/work/ci/checks/lint.py` MUST fail
    // `--verify-paths`!
    fs::remove_file(root.join("ci/checks/lint.py")).unwrap();
    let missing_script_err = run_self_check(&SelfCheckArgs {
        manifest: manifest_path.clone(),
        workflows_dir: wf_dir.clone(),
        codeowners: None,
        cargo_lock: None,
        repo_root: root.to_path_buf(),
        verify_paths: true,
    })
    .unwrap_err();
    assert!(
        missing_script_err.to_string().contains("ci/checks/lint.py"),
        "expected missing script error, got: {missing_script_err}"
    );
    fs::write(root.join("ci/checks/lint.py"), b"print('ok')\n").unwrap();

    // 3. Missing declared Dockerfile MUST fail `--verify-paths`!
    fs::remove_file(root.join("ci/docker/anneal-base.Dockerfile")).unwrap();
    let missing_df_err = run_self_check(&SelfCheckArgs {
        manifest: manifest_path,
        workflows_dir: wf_dir,
        codeowners: None,
        cargo_lock: None,
        repo_root: root.to_path_buf(),
        verify_paths: true,
    })
    .unwrap_err();
    assert!(
        missing_df_err.to_string().contains("ci/docker/anneal-base.Dockerfile"),
        "expected missing dockerfile error, got: {missing_df_err}"
    );

    // 4. Clean-room repo self-check (`manifest/checks.toml` + `workflows/`)
    // continues passing!
    // (`manifest/checks.toml` uses target-repo `ci/` overlay paths, so
    // `--verify-paths` applies to
    // target overlays tested in steps 1-3 above.)
    let cleanroom_root =
        Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().parent().unwrap();
    let mut _shadow_wf_guard: Option<tempfile::TempDir> = None;
    let (manifest_path, workflows_dir, effective_root, is_deployed) = if cleanroom_root
        .join("manifest/checks.toml")
        .is_file()
    {
        (
            cleanroom_root.join("manifest/checks.toml"),
            cleanroom_root.join("workflows"),
            cleanroom_root.to_path_buf(),
            false,
        )
    } else {
        let deployed_root = cleanroom_root.parent().unwrap().to_path_buf();
        let v2_manifest = cleanroom_root.join("checks.v2.toml");
        let manifest =
            if v2_manifest.is_file() { v2_manifest } else { cleanroom_root.join("checks.toml") };
        let wf_dir = {
            // Audit all deployed CI workflows (excluding manual
            // `workflow_dispatch`-only crates.io `release.yml`, which uses
            // `cargo publish` OIDC outside the CI trust boundary).
            let shadow_wfs = tempfile::tempdir().unwrap();
            for entry in fs::read_dir(deployed_root.join(".github/workflows")).unwrap() {
                let entry = entry.unwrap();
                let name = entry.file_name();
                let name_str = name.to_string_lossy();
                if !name_str.ends_with(".yml") && !name_str.ends_with(".yaml") {
                    continue;
                }
                if name_str == "release.yml" {
                    continue;
                }
                fs::copy(entry.path(), shadow_wfs.path().join(&name)).unwrap();
            }
            let path = shadow_wfs.path().to_path_buf();
            _shadow_wf_guard = Some(shadow_wfs);
            path
        };
        (manifest, wf_dir, deployed_root, true)
    };
    let cleanroom_rep = run_self_check(&SelfCheckArgs {
        manifest: manifest_path,
        workflows_dir,
        codeowners: None,
        cargo_lock: None,
        repo_root: effective_root,
        verify_paths: false,
    })
    .unwrap();
    assert_eq!(cleanroom_rep.paths_verified, is_deployed);
    assert!(cleanroom_rep.manifest_checks >= 17);
}

#[test]
fn local_command_prints_captured_stderr_or_stdout_tail_on_failure() {
    let tmp = tempfile::tempdir().unwrap();
    let src = tmp.path().join("repo");
    fs::create_dir_all(&src).unwrap();

    let manifest_path = tmp.path().join("checks.toml");
    fs::write(
        &manifest_path,
        r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"

[tcb]
owner_user_ids = [1001]

[envs.anneal-base]
dockerfile = "envs/anneal-base.Dockerfile"

[[checks]]
id = "fail-stderr"
env = "anneal-base"
command = ["/bin/sh", "-c", "i=1; while [ $i -le 100 ]; do echo err-line-$i >&2; i=$((i+1)); done; exit 7"]

[[checks]]
id = "fail-stdout-only"
env = "anneal-base"
command = ["/bin/sh", "-c", "echo stdout-diagnostic-marker; exit 9"]
"#,
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_anneal-ci");

    // 1. Failing check with 100 stderr lines -> last 80 lines printed to stderr
    // (lines 21..=100)
    let out1 = Command::new(bin)
        .args([
            "local",
            "fail-stderr",
            "--backend",
            "native",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--source-dir",
            src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out1.status.success());
    let stderr1 = String::from_utf8_lossy(&out1.stderr);
    assert!(stderr1.contains("err-line-100"), "expected err-line-100 in stderr:\n{stderr1}");
    assert!(stderr1.contains("err-line-21"), "expected err-line-21 in stderr:\n{stderr1}");
    assert!(
        !stderr1.contains("err-line-20\n"),
        "expected stderr capped to last 80 lines (err-line-20 should be omitted):\n{stderr1}"
    );

    // 2. Failing check with empty stderr and non-empty stdout -> stdout
    // fallback printed to stderr
    let out2 = Command::new(bin)
        .args([
            "local",
            "fail-stdout-only",
            "--backend",
            "native",
            "--manifest",
            manifest_path.to_str().unwrap(),
            "--source-dir",
            src.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out2.status.success());
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        stderr2.contains("stdout-diagnostic-marker"),
        "expected stdout fallback diagnostic in stderr:\n{stderr2}"
    );
}

#[test]
fn checkout_free_plan_reads_manifest_from_bare_tree_and_writes_manifest_out() {
    let tmp = tempfile::tempdir().unwrap();
    let bare_dir = tmp.path().join("repo.git");
    let _repo = BareRepo::init_bare(&bare_dir).unwrap();

    let manifest_toml = sample_manifest_toml();
    let sha = create_bare_commit(
        &bare_dir,
        &[],
        &[
            ("ci/checks.toml", manifest_toml.as_bytes()),
            ("Cargo.toml", b"[workspace]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("trusted/rustc-capture/lib.rs", b"pub fn cap() {}\n"),
            ("theory/a.lean", b"def a := 1\n"),
            ("envs/anneal-base.Dockerfile", b"FROM scratch\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
        ],
        "checkout-free manifest commit",
    );

    let plan_out = tmp.path().join("out/plan.json");
    let manifest_out = tmp.path().join("out/validated-checks.toml");
    let plan = run_plan(&PlanArgs {
        // Deliberately relative path that does NOT exist on disk in cwd or tmp!
        manifest: std::path::PathBuf::from("ci/checks.toml"),
        repo: Some(bare_dir),
        remote_url: None,
        refspec: vec![],
        commit: sha.clone(),
        base: sha,
        event: "push".to_string(),
        graphql_file: None,
        github_graphql_url: String::new(),
        registry: None,
        token: None,
        trust_root: None,
        cached_claims_out_dir: None,
        offline: true,
        ttl_secs: 3600,
        out: plan_out.clone(),
        manifest_out: Some(manifest_out.clone()),
        summary_out: None,
        now_unix: Some(1_750_000_500),
    })
    .unwrap();

    assert!(plan.tcb_approved);
    assert!(plan.needs_envs);
    assert_eq!(plan.missing_envs, vec!["anneal-base", "anneal-verify"]);
    assert_eq!(plan.missing_blobs, vec!["vendor-crates"]);
    assert_eq!(fs::read_to_string(&manifest_out).unwrap(), manifest_toml);

    // Verify `prepare-env` can read digests from `--plan` when neither `--repo`
    // nor `.git` exists,
    // and skips cleanly when `--build-docker` sees `needs_envs == false`.
    let mut warm_plan = plan;
    warm_plan.needs_envs = false;
    warm_plan.missing_envs.clear();
    warm_plan.missing_blobs.clear();
    let warm_plan_path = tmp.path().join("out/warm-plan.json");
    fs::write(&warm_plan_path, serde_json::to_string_pretty(&warm_plan).unwrap()).unwrap();

    let skipped = anneal_ci::run_prepare_env_batch(&anneal_ci::PrepareEnvArgs {
        env_id: None,
        manifest: manifest_out.clone(),
        plan: Some(warm_plan_path),
        repo: None,
        commit: "HEAD".to_string(),
        prebuilt_archive: None,
        source_dir: Some(tmp.path().join("no-git-dir")),
        build_docker: true,
        arch: Some("x86_64".to_string()),
        include_blobs: true,
        out_dir: tmp.path().join("skipped-envs"),
    })
    .unwrap();
    assert!(skipped.is_empty());

    // Verify `prepare-env` without `--repo` / `.git` still prepares from
    // `--plan`!
    let from_plan = anneal_ci::run_prepare_env(&anneal_ci::PrepareEnvArgs {
        env_id: Some("anneal-base".to_string()),
        manifest: manifest_out.clone(),
        plan: Some(plan_out.clone()),
        repo: None,
        commit: "HEAD".to_string(),
        prebuilt_archive: None,
        source_dir: Some(tmp.path().join("no-git-dir")),
        build_docker: false,
        arch: None,
        include_blobs: false,
        out_dir: tmp.path().join("plan-only-envs"),
    })
    .unwrap();
    assert_eq!(from_plan.env_id, "anneal-base");
    assert!(tmp.path().join("plan-only-envs").join(&from_plan.artifact_path).exists());

    // Verify `build-workspace` without `--repo` or `.git` falls back to
    // `plan.stage1_sub_sandbox_digests`
    // while still enforcing forbidden-override scanning on `source_dir`!
    let no_git_src = tmp.path().join("no-git-src");
    fs::create_dir_all(no_git_src.join("trusted/rustc-capture")).unwrap();
    fs::create_dir_all(no_git_src.join("theory")).unwrap();
    fs::write(no_git_src.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(no_git_src.join("Cargo.lock"), b"version = 4\n").unwrap();
    fs::write(no_git_src.join("trusted/rustc-capture/lib.rs"), b"pub fn cap() {}\n").unwrap();
    fs::write(no_git_src.join("theory/a.lean"), b"def a := 1\n").unwrap();

    let ws_fallback = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_out.clone(),
        plan: Some(plan_out.clone()),
        repo: None,
        commit: "HEAD".to_string(),
        source_dir: no_git_src.clone(),
        scratch_dir: Some(tmp.path().join("ws-fallback-scratch")),
        out_dir: tmp.path().join("ws-fallback-out"),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: None,
    })
    .unwrap();
    assert_eq!(ws_fallback.artifacts.len(), 3);

    // Injecting `.cargo/config.toml` into `no_git_src` MUST STILL fail
    // forbidden-override scan!
    fs::create_dir_all(no_git_src.join(".cargo")).unwrap();
    fs::write(no_git_src.join(".cargo/config.toml"), b"[build]\n").unwrap();
    let err = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_out,
        plan: Some(plan_out),
        repo: None,
        commit: "HEAD".to_string(),
        source_dir: no_git_src,
        scratch_dir: Some(tmp.path().join("ws-bad-scratch")),
        out_dir: tmp.path().join("ws-bad-out"),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: None,
    })
    .unwrap_err();
    assert!(matches!(err, CliError::GitBare(_)));
}

#[test]
fn prepare_env_and_build_workspace_auto_open_checkout_dot_git_and_local_handles_readonly_home() {
    let tmp = tempfile::tempdir().unwrap();
    let checkout = tmp.path().join("checkout");
    fs::create_dir_all(checkout.join("trusted/rustc-capture")).unwrap();
    fs::create_dir_all(checkout.join("theory")).unwrap();
    fs::create_dir_all(checkout.join("envs")).unwrap();
    fs::create_dir_all(checkout.join("ci")).unwrap();

    fs::write(checkout.join("ci/checks.toml"), sample_manifest_toml()).unwrap();
    fs::write(checkout.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(checkout.join("Cargo.lock"), b"version = 4\n").unwrap();
    fs::write(checkout.join("trusted/rustc-capture/lib.rs"), b"pub fn cap() {}\n").unwrap();
    fs::write(checkout.join("theory/a.lean"), b"def a := 1\n").unwrap();
    fs::write(checkout.join("envs/anneal-base.Dockerfile"), b"FROM scratch\n").unwrap();
    fs::write(checkout.join("envs/anneal-verify.Dockerfile"), b"FROM scratch\n").unwrap();

    let run_git = |args: &[&str]| {
        let out = Command::new("git")
            .arg("-C")
            .arg(&checkout)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap().trim().to_string()
    };
    run_git(&["init", "-b", "main"]);
    run_git(&["add", "."]);
    run_git(&["commit", "-m", "init"]);
    let head_sha = run_git(&["rev-parse", "HEAD"]);

    // 1. `prepare-env` with `--repo` omitted automatically opens
    // `<source-dir>/.git`!
    let env_meta = anneal_ci::run_prepare_env(&anneal_ci::PrepareEnvArgs {
        env_id: Some("anneal-base".to_string()),
        manifest: checkout.join("ci/checks.toml"),
        plan: None,
        repo: None,
        commit: head_sha.clone(),
        prebuilt_archive: None,
        source_dir: Some(checkout.clone()),
        build_docker: false,
        arch: None,
        include_blobs: false,
        out_dir: tmp.path().join("dot-git-envs"),
    })
    .unwrap();
    assert!(env_meta.env_digest.as_str().starts_with("isha256-"));

    // 2. `build-workspace` with `--repo` omitted automatically opens
    // `<source-dir>/.git`!
    let ws = run_build_workspace(&BuildWorkspaceArgs {
        manifest: checkout.join("ci/checks.toml"),
        plan: None,
        repo: None,
        commit: head_sha,
        source_dir: checkout.clone(),
        scratch_dir: Some(tmp.path().join("dot-git-ws-scratch")),
        out_dir: tmp.path().join("dot-git-ws-out"),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: None,
    })
    .unwrap();
    assert_eq!(ws.artifacts.len(), 3);

    // 3. `anneal-ci local` succeeds even when `$HOME` is unwritable (falls back
    // to temp dir)!
    let ro_home = tmp.path().join("ro-home");
    fs::create_dir_all(&ro_home).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o555)).unwrap();
    }
    let bin = env!("CARGO_BIN_EXE_anneal-ci");
    let out = Command::new(bin)
        .args([
            "local",
            "lint-and-tools",
            "--backend",
            "native",
            "--manifest",
            checkout.join("ci/checks.toml").to_str().unwrap(),
            "--source-dir",
            checkout.to_str().unwrap(),
        ])
        .env("HOME", &ro_home)
        .env_remove("XDG_CACHE_HOME")
        .output()
        .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let _ = fs::set_permissions(&ro_home, fs::Permissions::from_mode(0o755));
    }
    assert!(
        out.status.success(),
        "local failed under read-only HOME: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn build_workspace_tier2_and_tier3_cache_roundtrip_pruning_and_security_guards() {
    use std::{
        collections::BTreeMap,
        io::{BufRead as _, BufReader, Read as _},
        net::TcpListener,
        sync::{Arc, RwLock},
    };

    use anneal_ci::{
        PublishCommonArgs, Tier3CacheDescriptor, run_publish_receipts, run_publish_ws_caches,
    };
    use anneal_ci_cas_ghcr::{
        CasTag, OCI_MANIFEST_MEDIA_TYPE, OciClient, RegistryConfig, sha256_digest_prefixed,
    };
    use anneal_ci_model::{CacheTier, ManifestV2};

    // Minimal synchronous OCI Distribution v1.1 fake registry for cache tests.
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let reg_addr = listener.local_addr().unwrap();
    let reg_url = format!("http://{reg_addr}");
    let blobs: Arc<RwLock<BTreeMap<String, Vec<u8>>>> = Arc::new(RwLock::new(BTreeMap::new()));
    let manifests: Arc<RwLock<BTreeMap<String, Vec<u8>>>> = Arc::new(RwLock::new(BTreeMap::new()));
    {
        let b = Arc::clone(&blobs);
        let m = Arc::clone(&manifests);
        std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let b = Arc::clone(&b);
                let m = Arc::clone(&m);
                std::thread::spawn(move || {
                    let mut stream = stream;
                    let mut reader = BufReader::new(stream.try_clone().unwrap());
                    let mut req_line = String::new();
                    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
                        return;
                    }
                    let parts: Vec<&str> = req_line.split_whitespace().collect();
                    if parts.len() < 2 {
                        return;
                    }
                    let (method, target) = (parts[0], parts[1]);
                    let mut content_len = 0usize;
                    loop {
                        let mut line = String::new();
                        if reader.read_line(&mut line).unwrap_or(0) == 0 {
                            break;
                        }
                        if line == "\r\n" || line == "\n" {
                            break;
                        }
                        if let Some((k, v)) = line.split_once(':')
                            && k.trim().eq_ignore_ascii_case("content-length")
                        {
                            content_len = v.trim().parse().unwrap_or(0);
                        }
                    }
                    let mut body = vec![0u8; content_len];
                    if content_len > 0 {
                        let _ = reader.read_exact(&mut body);
                    }
                    let (path, query) = target.split_once('?').unwrap_or((target, ""));
                    if method == "POST" && path.ends_with("/blobs/uploads/") {
                        let loc = path.trim_end_matches('/').to_string() + "/u1";
                        let r = format!(
                            "HTTP/1.1 202 Accepted\r\nLocation: {loc}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        );
                        let _ = stream.write_all(r.as_bytes());
                        return;
                    }
                    if method == "PUT" && path.contains("/blobs/uploads/") {
                        let dig = query
                            .split('&')
                            .find_map(|p| p.strip_prefix("digest="))
                            .unwrap_or("")
                            .to_string();
                        b.write().unwrap().insert(dig.clone(), body);
                        let r = format!(
                            "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {dig}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                        );
                        let _ = stream.write_all(r.as_bytes());
                        return;
                    }
                    if let Some(idx) = path.find("/blobs/") {
                        let dig = &path[idx + "/blobs/".len()..];
                        if let Some(data) = b.read().unwrap().get(dig) {
                            let hdr = format!(
                                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nDocker-Content-Digest: {dig}\r\nConnection: close\r\n\r\n",
                                data.len()
                            );
                            let _ = stream.write_all(hdr.as_bytes());
                            if method != "HEAD" {
                                let _ = stream.write_all(data);
                            }
                        } else {
                            let _ = stream.write_all(
                                b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                            );
                        }
                        return;
                    }
                    if let Some(idx) = path.find("/manifests/") {
                        let reference = &path[idx + "/manifests/".len()..];
                        if method == "PUT" {
                            let dig = sha256_digest_prefixed(&body);
                            let mut map = m.write().unwrap();
                            map.insert(reference.to_string(), body.clone());
                            map.insert(dig.clone(), body);
                            let r = format!(
                                "HTTP/1.1 201 Created\r\nDocker-Content-Digest: {dig}\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                            );
                            let _ = stream.write_all(r.as_bytes());
                            return;
                        }
                        if let Some(data) = m.read().unwrap().get(reference) {
                            let dig = sha256_digest_prefixed(data);
                            let hdr = format!(
                                "HTTP/1.1 200 OK\r\nContent-Type: {OCI_MANIFEST_MEDIA_TYPE}\r\nContent-Length: {}\r\nDocker-Content-Digest: {dig}\r\nConnection: close\r\n\r\n",
                                data.len()
                            );
                            let _ = stream.write_all(hdr.as_bytes());
                            if method != "HEAD" {
                                let _ = stream.write_all(data);
                            }
                        } else {
                            let _ = stream.write_all(
                                b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
                            );
                        }
                    }
                });
            }
        });
    }

    let tmp = tempfile::tempdir().unwrap();
    let bare_dir = tmp.path().join("repo.git");
    let _repo = BareRepo::init_bare(&bare_dir).unwrap();

    let manifest_toml = format!(
        r#"
schema_version = 2
cas_epoch = 3

[repo]
slug = "google/anneal"
id = "1470611610"
owner = "google"
owner_id = "1342004"
default_branch = "main"
trusted_workflow_path = ".github/workflows/_ci-trusted-impl.yml"
trusted_engine_shas = ["{TEST_ENGINE_SHA}"]

[tcb]
owner_user_ids = [1001]
allow_owner_self_approval = true

[envs.anneal-verify]
dockerfile = "envs/anneal-verify.Dockerfile"

[data_blobs.vendor-crates]
mount_path = "/opt/anneal-cargo-vendor"
input_paths = ["Cargo.lock", "Cargo.toml"]

[stage1.ws_bundle]
id = "ws-bundle"
env = "anneal-verify"
data_blobs = ["vendor-crates"]
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-ws-nextest-archive-v1"
key_inputs = ["trusted/**"]
read_inputs = ["trusted/**"]
base_cache_slot = "anneal-ws-rust-target-base-v1"
max_artifact_bytes = 2147483648
disable_lean_elab = true
command = [
  "/bin/sh", "-c",
  "T=/scratch/ws-nextest-extracted/target; mkdir -p $T/debug/deps $T/debug/incremental/inc1 $T/debug/build/zstd; if [ -f $T/debug/deps/libcached.rlib ]; then echo HIT > $ANNEAL_SUB_SANDBOX_OUT/tier3-status.txt; else echo COLD > $ANNEAL_SUB_SANDBOX_OUT/tier3-status.txt; fi; echo rlib > $T/debug/deps/libcached.rlib; echo so > $T/debug/deps/libproc.so; echo inc > $T/debug/incremental/inc1/a.bin; echo lock > $T/debug/.cargo-lock; printf '#!/bin/sh\\n' > $T/debug/deps/huge_test_bin && chmod 0755 $T/debug/deps/huge_test_bin; printf '#!/bin/sh\\n' > $T/debug/anneal-diff && chmod 0755 $T/debug/anneal-diff; echo out > $ANNEAL_SUB_SANDBOX_OUT/archive.bin"
]

[[checks]]
id = "audit-pass1"
env = "anneal-verify"
matrix = ["1/2", "2/2"]
post_audit_caches = ["anneal-bundled-oleans-base-v1"]
input_paths = ["trusted/**"]
command = ["/bin/true"]
"#
    );
    let manifest_path = tmp.path().join("checks.toml");
    fs::write(&manifest_path, &manifest_toml).unwrap();

    let sha1 = create_bare_commit(
        &bare_dir,
        &[],
        &[
            ("Cargo.toml", b"[workspace]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
            ("trusted/lib.rs", b"pub fn v() -> u32 { 1 }\n"),
        ],
        "commit 1",
    );
    let sha2 = create_bare_commit(
        &bare_dir,
        &[&sha1],
        &[
            ("Cargo.toml", b"[workspace]\n"),
            ("Cargo.lock", b"version = 4\n"),
            ("envs/anneal-verify.Dockerfile", b"FROM scratch\n"),
            ("trusted/lib.rs", b"pub fn v() -> u32 { 2 }\n"),
        ],
        "commit 2 (source edit only, same Cargo.lock)",
    );

    let src1 = tmp.path().join("src1");
    fs::create_dir_all(src1.join("trusted")).unwrap();
    fs::write(src1.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(src1.join("Cargo.lock"), b"version = 4\n").unwrap();
    fs::write(src1.join("trusted/lib.rs"), b"pub fn v() -> u32 { 1 }\n").unwrap();

    let now = 1_750_000_500i64;
    let (ca_pem, leaf_key, leaf_der) = mint_test_ca_and_leaf(&sha1, 1_750_000_000, 1_750_003_600);
    let ca_path = tmp.path().join("ca.pem");
    fs::write(&ca_path, &ca_pem).unwrap();

    // 1. Cold build on commit 1 with `--base-cache-out` produces Tier-2 +
    // pruned Tier-3.
    let out1 = tmp.path().join("ws-out1");
    let base_out1 = tmp.path().join("base-out1");
    let ws1 = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha1.clone(),
        source_dir: src1.clone(),
        scratch_dir: Some(tmp.path().join("scratch1")),
        out_dir: out1.clone(),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: Some(reg_url.clone()),
        token: None,
        trust_root: Some(ca_path.clone()),
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: Some(base_out1.clone()),
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: Some(now),
    })
    .unwrap();
    assert_eq!(ws1.artifacts.len(), 1);
    assert!(!ws1.artifacts[0].from_cache);
    let tier3_desc_path = base_out1.join("tier3-cache-anneal-ws-rust-target-base-v1.json");
    assert!(tier3_desc_path.is_file());
    let tier3_desc: Tier3CacheDescriptor =
        serde_json::from_str(&fs::read_to_string(&tier3_desc_path).unwrap()).unwrap();
    assert_eq!(tier3_desc.slot_id, "anneal-ws-rust-target-base-v1");
    assert!(tier3_desc.governing_check_id.is_empty());

    // Verify cold run saw COLD and pruned archive kept .rlib/.so while removing
    // incremental/, .cargo-lock, and extensionless debug executables!
    let check_t3_dir = tmp.path().join("check-t3");
    anneal_ci_sandbox::unpack_verified_artifact(
        &base_out1.join(&tier3_desc.archive_path),
        tier3_desc.sha256.as_deref().unwrap(),
        anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
        &check_t3_dir,
    )
    .unwrap();
    assert!(check_t3_dir.join("debug/deps/libcached.rlib").is_file());
    assert!(check_t3_dir.join("debug/deps/libproc.so").is_file());
    assert!(!check_t3_dir.join("debug/incremental").exists());
    assert!(!check_t3_dir.join("debug/.cargo-lock").exists());
    assert!(!check_t3_dir.join("debug/deps/huge_test_bin").exists());
    assert!(!check_t3_dir.join("debug/anneal-diff").exists());

    // 2. Upload signed Tier-2 (commit 1) and Tier-3 caches to fake registry.
    let oci = OciClient::new(RegistryConfig::with_base_url(&reg_url, "google/anneal/ci-cas", None));
    let t2_art = &ws1.artifacts[0];
    let t2_anchor = CasTag::anchor_for_cache(&t2_art.cache_key_digest);
    let t2_mdig = oci
        .put_tar_zstd_artifact_file(
            &t2_anchor,
            &out1.join(&t2_art.archive_path),
            Some(&t2_art.sha256),
        )
        .unwrap();
    let t2_claim = Claim {
        schema_version: 2,
        cas_epoch: 3,
        job_workflow_sha: TEST_ENGINE_SHA.to_string(),
        commit_sha: sha1.clone(),
        created_at_unix: now,
        source_ref: Some("refs/heads/main".to_string()),
        event_name: Some("push".to_string()),
        payload: ClaimPayload::Cache {
            slot_id: t2_art.slot_id.clone(),
            cache_key_digest: t2_art.cache_key_digest.clone(),
            oci_manifest_digest: t2_mdig,
            tier: CacheTier::Tier2Exact,
            read_inputs_eq_key_inputs: true,
        },
    };
    let t2_bundle =
        sign_claim_with_ephemeral_key(&t2_claim, &leaf_key, &leaf_der, &[], None).unwrap();
    oci.put_sigstore_claim(
        &CasTag::from(&t2_art.cache_key_digest),
        &serde_json::to_vec(&t2_bundle).unwrap(),
    )
    .unwrap();

    let t3_anchor = CasTag::anchor_for_cache(&tier3_desc.cache_key_digest);
    let t3_mdig = oci
        .put_tar_zstd_artifact_file(
            &t3_anchor,
            &base_out1.join(&tier3_desc.archive_path),
            tier3_desc.sha256.as_deref(),
        )
        .unwrap();
    let t3_claim = Claim {
        schema_version: 2,
        cas_epoch: 3,
        job_workflow_sha: TEST_ENGINE_SHA.to_string(),
        commit_sha: sha1.clone(),
        created_at_unix: now,
        source_ref: Some("refs/heads/main".to_string()),
        event_name: Some("push".to_string()),
        payload: ClaimPayload::Cache {
            slot_id: tier3_desc.slot_id.clone(),
            cache_key_digest: tier3_desc.cache_key_digest.clone(),
            oci_manifest_digest: t3_mdig,
            tier: CacheTier::Tier3Base,
            read_inputs_eq_key_inputs: false,
        },
    };
    let t3_bundle =
        sign_claim_with_ephemeral_key(&t3_claim, &leaf_key, &leaf_der, &[], None).unwrap();
    oci.put_sigstore_claim(
        &CasTag::from(&tier3_desc.cache_key_digest),
        &serde_json::to_vec(&t3_bundle).unwrap(),
    )
    .unwrap();

    // 3. Re-run commit 1 -> verified Tier-2 EXACT-KEY cache hit skips build!
    let out1_hit = tmp.path().join("ws-out1-hit");
    let ws1_hit = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha1.clone(),
        source_dir: src1.clone(),
        scratch_dir: Some(tmp.path().join("scratch1-hit")),
        out_dir: out1_hit.clone(),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: Some(reg_url.clone()),
        token: None,
        trust_root: Some(ca_path.clone()),
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: Some(now),
    })
    .unwrap();
    assert!(ws1_hit.artifacts[0].from_cache);
    assert_eq!(ws1_hit.artifacts[0].sha256, ws1.artifacts[0].sha256);

    // 4. Commit 2 (source edit -> Tier-2 MISS, same Cargo.lock -> Tier-3 HIT).
    let src2 = tmp.path().join("src2");
    fs::create_dir_all(src2.join("trusted")).unwrap();
    fs::write(src2.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(src2.join("Cargo.lock"), b"version = 4\n").unwrap();
    fs::write(src2.join("trusted/lib.rs"), b"pub fn v() -> u32 { 2 }\n").unwrap();

    let out2 = tmp.path().join("ws-out2");
    let ws2 = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha2.clone(),
        source_dir: src2.clone(),
        scratch_dir: Some(tmp.path().join("scratch2")),
        out_dir: out2.clone(),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: Some(reg_url.clone()),
        token: None,
        trust_root: Some(ca_path.clone()),
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: Some(now),
    })
    .unwrap();
    assert!(!ws2.artifacts[0].from_cache);
    let unpack2 = tmp.path().join("unpack2");
    anneal_ci_sandbox::unpack_verified_artifact(
        &out2.join(&ws2.artifacts[0].archive_path),
        &ws2.artifacts[0].sha256,
        anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
        &unpack2,
    )
    .unwrap();
    assert_eq!(
        fs::read_to_string(unpack2.join("tier3-status.txt")).unwrap().trim(),
        "HIT",
        "expected commit 2 sub-sandbox to see hydrated Tier-3 libcached.rlib"
    );

    // 5. Untrusted / tampered Tier-3 signature (wrong trust root -> Public Good
    // CA does NOT sign our test CA!) MUST fail open to COLD build!
    let out2_rogue = tmp.path().join("ws-out2-rogue");
    let ws2_rogue = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha2.clone(),
        source_dir: src2,
        scratch_dir: Some(tmp.path().join("scratch2-rogue")),
        out_dir: out2_rogue.clone(),
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: Some(reg_url.clone()),
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: Some(now),
    })
    .unwrap();
    let unpack2_rogue = tmp.path().join("unpack2-rogue");
    anneal_ci_sandbox::unpack_verified_artifact(
        &out2_rogue.join(&ws2_rogue.artifacts[0].archive_path),
        &ws2_rogue.artifacts[0].sha256,
        anneal_ci_cas_ghcr::ArchiveCompression::Zstd,
        &unpack2_rogue,
    )
    .unwrap();
    assert_eq!(
        fs::read_to_string(unpack2_rogue.join("tier3-status.txt")).unwrap().trim(),
        "COLD",
        "untrusted Tier-3 signature must be rejected fail-open"
    );

    // 5b. Tier-2 claim with untrusted CA MUST fail open and execute build!
    let out1_untrusted = tmp.path().join("ws-out1-untrusted");
    let ws1_untrusted = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path.clone(),
        plan: None,
        repo: Some(bare_dir.clone()),
        commit: sha1.clone(),
        source_dir: src1,
        scratch_dir: Some(tmp.path().join("scratch1-untrusted")),
        out_dir: out1_untrusted,
        slot: None,
        backend: "nix".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: Some(reg_url.clone()),
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: None,
        now_unix: Some(now),
    })
    .unwrap();
    assert!(!ws1_untrusted.artifacts[0].from_cache);

    // 6. Security barriers on `publish-ws-caches` and sharded
    // `publish-receipts`.
    let plan_path = tmp.path().join("push-plan.json");
    let push_plan = run_plan(&PlanArgs {
        manifest: manifest_path.clone(),
        repo: Some(bare_dir),
        remote_url: None,
        refspec: vec![],
        commit: sha1.clone(),
        base: sha1,
        event: "push".to_string(),
        graphql_file: None,
        github_graphql_url: String::new(),
        registry: None,
        token: None,
        trust_root: None,
        cached_claims_out_dir: None,
        offline: true,
        ttl_secs: 3600,
        out: plan_path.clone(),
        manifest_out: None,
        summary_out: None,
        now_unix: Some(now),
    })
    .unwrap();

    // 6a. When all Tier-2 artifacts are `from_cache == true` and no Tier-3
    // dir is passed, `publish-ws-caches` returns cleanly without OIDC.
    let skip_rep = run_publish_ws_caches(&PublishCommonArgs {
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        meta_dir: out1_hit,
        tier3_dir: None,
        registry: Some(reg_url.clone()),
        registry_token: None,
        oidc_url: Some("http://127.0.0.1:1/unused-oidc".to_string()),
        oidc_token: Some("tok".to_string()),
        fulcio_url: Some("http://127.0.0.1:1".to_string()),
        job_workflow_sha: Some(TEST_ENGINE_SHA.to_string()),
        event_name: "push".to_string(),
        source_ref: Some("refs/heads/main".to_string()),
        now_unix: Some(now),
    })
    .unwrap();
    assert!(skip_rep.published_tags.is_empty());
    assert_eq!(skip_rep.skipped_items.len(), 1);

    // 6b. Passing a post-audit Tier-3 cache (`anneal-bundled-oleans-base-v1`)
    // to `publish-ws-caches` MUST fail closed.
    let post_audit_t3_dir = tmp.path().join("post-audit-t3");
    fs::create_dir_all(&post_audit_t3_dir).unwrap();
    let bogus_desc = Tier3CacheDescriptor {
        slot_id: "anneal-bundled-oleans-base-v1".to_string(),
        governing_check_id: String::new(),
        cache_key_digest: tier3_desc.cache_key_digest.clone(),
        archive_path: std::path::PathBuf::from("dummy.tar.zst"),
        sha256: None,
    };
    fs::write(
        post_audit_t3_dir.join("tier3-cache-oleans.json"),
        serde_json::to_string_pretty(&bogus_desc).unwrap(),
    )
    .unwrap();
    let pa_err = run_publish_ws_caches(&PublishCommonArgs {
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        meta_dir: out1,
        tier3_dir: Some(post_audit_t3_dir.clone()),
        registry: Some(reg_url.clone()),
        registry_token: None,
        oidc_url: Some("http://127.0.0.1:1/unused-oidc".to_string()),
        oidc_token: Some("tok".to_string()),
        fulcio_url: Some("http://127.0.0.1:1".to_string()),
        job_workflow_sha: Some(TEST_ENGINE_SHA.to_string()),
        event_name: "push".to_string(),
        source_ref: Some("refs/heads/main".to_string()),
        now_unix: Some(now),
    })
    .unwrap_err();
    assert!(pa_err.to_string().contains("post-audit"));

    // 6c. Sharded governing check (`audit-pass1 (1/2)` passed, `2/2` missing):
    // `publish-receipts` MUST NOT publish the post-audit Tier-3 cache!
    let (_, _) = ManifestV2::parse_and_validate(&manifest_toml).unwrap();
    let shard1 =
        push_plan.required_checks.iter().find(|c| c.check_id == "audit-pass1 (1/2)").unwrap();
    let metas_partial = tmp.path().join("metas-partial");
    fs::create_dir_all(&metas_partial).unwrap();
    let shard1_meta = CheckMetaDocument {
        check_id: shard1.check_id.clone(),
        base_check_id: "audit-pass1".to_string(),
        shard: Some("1/2".to_string()),
        action_digest: shard1.action_digest.clone(),
        arch: TargetArch::X86_64,
        outcome: CheckOutcome::Failed,
        exit_code: 1,
        timed_out: false,
        tainted: false,
        backend: anneal_ci_sandbox::BackendKind::NixBwrap,
        duration_ms: 10,
        post_audit_caches: vec!["anneal-bundled-oleans-base-v1".to_string()],
    };
    fs::write(
        metas_partial.join("check-meta-audit1.json"),
        serde_json::to_string_pretty(&shard1_meta).unwrap(),
    )
    .unwrap();
    let gov_desc = Tier3CacheDescriptor {
        slot_id: "anneal-bundled-oleans-base-v1".to_string(),
        governing_check_id: "audit-pass1".to_string(),
        cache_key_digest: tier3_desc.cache_key_digest,
        archive_path: std::path::PathBuf::from("dummy.tar.zst"),
        sha256: None,
    };
    fs::write(
        post_audit_t3_dir.join("tier3-cache-oleans.json"),
        serde_json::to_string_pretty(&gov_desc).unwrap(),
    )
    .unwrap();
    let pr_rep = run_publish_receipts(&PublishCommonArgs {
        manifest: manifest_path,
        plan: plan_path,
        meta_dir: metas_partial,
        tier3_dir: Some(post_audit_t3_dir),
        registry: Some(reg_url),
        registry_token: None,
        oidc_url: Some("http://127.0.0.1:1/unused-oidc".to_string()),
        oidc_token: Some("tok".to_string()),
        fulcio_url: Some("http://127.0.0.1:1".to_string()),
        job_workflow_sha: Some(TEST_ENGINE_SHA.to_string()),
        event_name: "push".to_string(),
        source_ref: Some("refs/heads/main".to_string()),
        now_unix: Some(now),
    })
    .unwrap();
    assert!(pr_rep.published_tags.is_empty());
    assert!(
        pr_rep.skipped_items.iter().any(|s| s.contains("tier3:anneal-bundled-oleans-base-v1")),
        "expected partial-shard post-audit Tier-3 cache to be skipped, got: {:?}",
        pr_rep.skipped_items
    );
}

#[test]
fn ephemeral_pr_envs_hydrate_and_fail_closed_on_trusted_or_tampered() {
    use anneal_ci::{BlobMetaDocument, EnvMetaDocument};
    use anneal_ci_cas_ghcr::{load_oci_env_for_rootfs, sha256_digest_prefixed};

    let tmp = tempfile::tempdir().unwrap();
    let bare_dir = tmp.path().join("repo.git");
    let _bare = BareRepo::init_bare(&bare_dir).unwrap();
    let repo_dir = tmp.path().join("src");
    fs::create_dir_all(&repo_dir).unwrap();
    fs::write(repo_dir.join("Dockerfile"), "FROM scratch\n").unwrap();
    fs::write(repo_dir.join("pin.json"), "{}\n").unwrap();
    fs::write(repo_dir.join("hello.txt"), "hi\n").unwrap();
    let manifest_toml = r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"
owner = "google"
owner_id = "1342004"
default_branch = "main"
trusted_workflow_path = ".github/workflows/_ci-trusted-impl.yml"
trusted_engine_shas = ["1111111111111111111111111111111111111111"]

[tcb]
owner_user_ids = [1046063]
allow_owner_self_approval = true
owned_paths = []

[sandbox]
work_mount = "/work"
scratch_mount = "/scratch"
nextest_target_dir = "/scratch/ws-nextest-extracted/target"

[envs.anneal-base]
dockerfile = "Dockerfile"
arch = "x86_64"
context_paths = ["Dockerfile"]

[data_blobs.vendor-crates]
mount_path = "/opt/anneal-cargo-vendor"
env = "anneal-base"
arch = "x86_64"
input_paths = ["pin.json"]

[stage1.ws_bundle]
id = "ws-bundle"
env = "anneal-base"
data_blobs = ["vendor-crates"]
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-rustc-capture-v1"
key_inputs = ["hello.txt"]
read_inputs = ["hello.txt"]
output_dir = "/scratch/out/cap"
max_artifact_bytes = 536870912
command = ["/bin/sh", "-c", "mkdir -p \"$ANNEAL_SUB_SANDBOX_OUT\" && echo ok > \"$ANNEAL_SUB_SANDBOX_OUT/x.txt\""]

[[checks]]
id = "smoke"
env = "anneal-base"
data_blobs = ["vendor-crates"]
required = true
input_paths = ["hello.txt"]
command = ["/bin/true"]
"#;
    let manifest_path = tmp.path().join("checks.toml");
    fs::write(&manifest_path, manifest_toml).unwrap();
    let sha = create_bare_commit(
        &bare_dir,
        &[],
        &[("Dockerfile", b"FROM scratch\n"), ("pin.json", b"{}\n"), ("hello.txt", b"hi\n")],
        "init",
    );

    let plan_path = tmp.path().join("plan.json");
    let now = 1_750_000_000i64;
    let plan = run_plan(&PlanArgs {
        manifest: manifest_path.clone(),
        repo: Some(bare_dir.clone()),
        remote_url: None,
        refspec: vec![],
        base: sha.clone(),
        commit: sha.clone(),
        event: "pull_request".to_string(),
        graphql_file: None,
        github_graphql_url: String::new(),
        registry: None,
        token: None,
        trust_root: None,
        cached_claims_out_dir: None,
        offline: true,
        ttl_secs: 3600,
        out: plan_path.clone(),
        manifest_out: None,
        summary_out: None,
        now_unix: Some(now),
    })
    .unwrap();
    let planned_smoke = &plan.required_checks[0];
    let env_digest = planned_smoke.env_digest.clone();
    let blob_digest = planned_smoke.data_blobs.get("vendor-crates").unwrap().clone();

    let eph_dir = tmp.path().join("ephemeral-envs");
    fs::create_dir_all(&eph_dir).unwrap();

    // 1. Trusted events (`merge_group`, `push`) MUST fail closed immediately
    // when `--ephemeral-env-dir` is supplied on either `build-workspace` or
    // `run-check`.
    for trusted_ev in ["merge_group", "push"] {
        let ws_err = run_build_workspace(&BuildWorkspaceArgs {
            manifest: manifest_path.clone(),
            plan: Some(plan_path.clone()),
            repo: Some(bare_dir.clone()),
            commit: sha.clone(),
            source_dir: repo_dir.clone(),
            scratch_dir: None,
            out_dir: tmp.path().join(format!("ws-denied-{trusted_ev}")),
            slot: None,
            backend: "nix".to_string(),
            rootfs_dir: None,
            bwrap: None,
            registry: None,
            token: None,
            trust_root: None,
            env_cache_dir: None,
            blob_dirs: vec![],
            base_cache_out: None,
            ephemeral_env_dir: Some(eph_dir.clone()),
            event_name: Some(trusted_ev.to_string()),
            now_unix: Some(now),
        })
        .unwrap_err();
        assert!(
            ws_err.to_string().contains("--ephemeral-env-dir"),
            "unexpected error for build-workspace on {trusted_ev}: {ws_err}"
        );

        let chk_err = run_check(&RunCheckArgs {
            check_id: "smoke".to_string(),
            shard: None,
            manifest: manifest_path.clone(),
            plan: plan_path.clone(),
            source_dir: repo_dir.clone(),
            scratch_dir: None,
            ws_bundle_manifest: None,
            backend: "nix".to_string(),
            rootfs_dir: None,
            bwrap: None,
            registry: None,
            token: None,
            trust_root: None,
            env_cache_dir: None,
            ephemeral_env_dir: Some(eph_dir.clone()),
            event_name: Some(trusted_ev.to_string()),
            oci_image: None,
            blob_dirs: vec![],
            meta_out: None,
            meta_dir: None,
            summary_out: None,
            timeout_secs: Some(30),
        })
        .unwrap_err();
        assert!(
            chk_err.to_string().contains("--ephemeral-env-dir"),
            "unexpected error for run-check on {trusted_ev}: {chk_err}"
        );
    }

    // Helper to pack a single regular file into a `.tar.zst` archive.
    let write_tar_zst = |dest: &std::path::Path, entry_name: &str, body: &[u8]| -> String {
        let mut tar_buf = Vec::new();
        {
            let mut b = tar::Builder::new(&mut tar_buf);
            let mut hdr = tar::Header::new_gnu();
            hdr.set_size(body.len() as u64);
            hdr.set_mode(0o644);
            hdr.set_cksum();
            b.append_data(&mut hdr, entry_name, body).unwrap();
            b.finish().unwrap();
        }
        let mut child = Command::new("zstd")
            .args(["-q", "-1", "-c"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(&tar_buf).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let zst_bytes = out.stdout;
        fs::write(dest, &zst_bytes).unwrap();
        sha256_digest_prefixed(&zst_bytes)
    };

    let env_archive = eph_dir.join("anneal-base.tar.zst");
    let env_sha = write_tar_zst(&env_archive, "etc/anneal-marker", b"ephemeral-rootfs\n");
    let cfg_path = eph_dir.join("env-config-anneal-base.json");
    fs::write(&cfg_path, r#"{"config":{"Env":["PATH=/opt/anneal/bin:/usr/bin","ANNEAL_EPH=1"]}}"#)
        .unwrap();
    let env_meta = EnvMetaDocument {
        env_id: "anneal-base".to_string(),
        env_digest: env_digest.clone(),
        arch: TargetArch::X86_64,
        oci_manifest_digest: env_sha.clone(),
        artifact_path: std::path::PathBuf::from("anneal-base.tar.zst"),
        oci_config_path: Some(std::path::PathBuf::from("env-config-anneal-base.json")),
        sha256: env_sha.clone(),
    };
    fs::write(
        eph_dir.join("env-meta-anneal-base.json"),
        serde_json::to_string_pretty(&env_meta).unwrap(),
    )
    .unwrap();

    let blob_archive = eph_dir.join("vendor-crates.tar.zst");
    let blob_sha = write_tar_zst(&blob_archive, "crate.txt", b"vendored\n");
    let blob_meta = BlobMetaDocument {
        blob_id: "vendor-crates".to_string(),
        blob_digest: blob_digest.clone(),
        mount_path: "/opt/anneal-cargo-vendor".to_string(),
        arch: TargetArch::X86_64,
        oci_manifest_digest: blob_sha.clone(),
        artifact_path: std::path::PathBuf::from("vendor-crates.tar.zst"),
        sha256: blob_sha.clone(),
    };
    fs::write(
        eph_dir.join("blob-meta-vendor-crates.json"),
        serde_json::to_string_pretty(&blob_meta).unwrap(),
    )
    .unwrap();

    // 2. Under `pull_request` with `--backend rootfs` and a dummy unreachable
    // registry, `run_check` hydrates BOTH rootfs (+ `oci-env.json` sidecar!)
    // and `vendor-crates` data blob from `eph_dir` without touching GHCR.
    // (Use a fake bwrap stub that exits 0 so we don't require a real /bin/true
    // binary inside the minimal synthetic rootfs.)
    let fake_bwrap = tmp.path().join("fake-bwrap.sh");
    fs::write(&fake_bwrap, "#!/bin/sh\nexit 0\n").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&fake_bwrap, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let env_cache = tmp.path().join("env-cache");
    let meta = run_check(&RunCheckArgs {
        check_id: "smoke".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        source_dir: repo_dir.clone(),
        scratch_dir: Some(tmp.path().join("chk-eph-scratch")),
        ws_bundle_manifest: None,
        backend: "rootfs".to_string(),
        rootfs_dir: None,
        bwrap: Some(fake_bwrap.clone()),
        registry: Some("http://127.0.0.1:1".to_string()),
        token: None,
        trust_root: None,
        env_cache_dir: Some(env_cache.clone()),
        ephemeral_env_dir: Some(eph_dir.clone()),
        event_name: Some("pull_request".to_string()),
        oci_image: None,
        blob_dirs: vec![],
        meta_out: None,
        meta_dir: None,
        summary_out: None,
        timeout_secs: Some(30),
    })
    .unwrap();
    assert_eq!(meta.outcome, CheckOutcome::Passed);

    let extracted_rootfs = env_cache.join("envs").join(env_digest.as_str()).join("rootfs");
    assert_eq!(
        fs::read_to_string(extracted_rootfs.join("etc/anneal-marker")).unwrap(),
        "ephemeral-rootfs\n"
    );
    let oci_env = load_oci_env_for_rootfs(&extracted_rootfs).unwrap();
    assert_eq!(oci_env.get("ANNEAL_EPH").map(String::as_str), Some("1"));
    let extracted_blob = env_cache.join("blobs").join(blob_digest.as_str()).join("data");
    assert_eq!(fs::read_to_string(extracted_blob.join("crate.txt")).unwrap(), "vendored\n");

    // 3. Tampered archive SHA-256 MUST fail closed.
    let eph_tamper = tmp.path().join("eph-tamper");
    fs::create_dir_all(&eph_tamper).unwrap();
    fs::copy(&env_archive, eph_tamper.join("anneal-base.tar.zst")).unwrap();
    let mut bad_meta = env_meta.clone();
    bad_meta.sha256 = format!("sha256:{}", "0".repeat(64));
    fs::write(
        eph_tamper.join("env-meta-anneal-base.json"),
        serde_json::to_string_pretty(&bad_meta).unwrap(),
    )
    .unwrap();
    let tamper_err = run_check(&RunCheckArgs {
        check_id: "smoke".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        source_dir: repo_dir.clone(),
        scratch_dir: Some(tmp.path().join("chk-tamper-scratch")),
        ws_bundle_manifest: None,
        backend: "rootfs".to_string(),
        rootfs_dir: None,
        bwrap: Some(fake_bwrap.clone()),
        registry: Some("http://127.0.0.1:1".to_string()),
        token: None,
        trust_root: None,
        env_cache_dir: Some(tmp.path().join("cache-tamper")),
        ephemeral_env_dir: Some(eph_tamper),
        event_name: Some("pull_request".to_string()),
        oci_image: None,
        blob_dirs: vec![],
        meta_out: None,
        meta_dir: None,
        summary_out: None,
        timeout_secs: Some(30),
    })
    .unwrap_err();
    assert!(
        tamper_err.to_string().to_ascii_lowercase().contains("digest")
            || tamper_err.to_string().to_ascii_lowercase().contains("sha"),
        "expected digest mismatch error, got: {tamper_err}"
    );

    // 4. Path traversal (`..`) in `artifact_path` MUST fail closed.
    let eph_trav = tmp.path().join("eph-trav");
    fs::create_dir_all(&eph_trav).unwrap();
    let mut trav_meta = env_meta;
    trav_meta.artifact_path = std::path::PathBuf::from("../ephemeral-envs/anneal-base.tar.zst");
    fs::write(
        eph_trav.join("env-meta-anneal-base.json"),
        serde_json::to_string_pretty(&trav_meta).unwrap(),
    )
    .unwrap();
    let trav_err = run_check(&RunCheckArgs {
        check_id: "smoke".to_string(),
        shard: None,
        manifest: manifest_path.clone(),
        plan: plan_path.clone(),
        source_dir: repo_dir.clone(),
        scratch_dir: Some(tmp.path().join("chk-trav-scratch")),
        ws_bundle_manifest: None,
        backend: "rootfs".to_string(),
        rootfs_dir: None,
        bwrap: Some(fake_bwrap.clone()),
        registry: Some("http://127.0.0.1:1".to_string()),
        token: None,
        trust_root: None,
        env_cache_dir: Some(tmp.path().join("cache-trav")),
        ephemeral_env_dir: Some(eph_trav),
        event_name: Some("pull_request".to_string()),
        oci_image: None,
        blob_dirs: vec![],
        meta_out: None,
        meta_dir: None,
        summary_out: None,
        timeout_secs: Some(30),
    })
    .unwrap_err();
    assert!(
        trav_err.to_string().contains("escapes artifact directory"),
        "expected path traversal rejection, got: {trav_err}"
    );

    // 4b. Symlinked `env-meta-*.json` MUST fail closed.
    #[cfg(unix)]
    {
        let eph_sym = tmp.path().join("eph-sym");
        fs::create_dir_all(&eph_sym).unwrap();
        std::os::unix::fs::symlink(
            eph_dir.join("env-meta-anneal-base.json"),
            eph_sym.join("env-meta-anneal-base.json"),
        )
        .unwrap();
        let sym_err = run_check(&RunCheckArgs {
            check_id: "smoke".to_string(),
            shard: None,
            manifest: manifest_path.clone(),
            plan: plan_path.clone(),
            source_dir: repo_dir.clone(),
            scratch_dir: Some(tmp.path().join("chk-sym-scratch")),
            ws_bundle_manifest: None,
            backend: "rootfs".to_string(),
            rootfs_dir: None,
            bwrap: Some(fake_bwrap),
            registry: Some("http://127.0.0.1:1".to_string()),
            token: None,
            trust_root: None,
            env_cache_dir: Some(tmp.path().join("cache-sym")),
            ephemeral_env_dir: Some(eph_sym),
            event_name: Some("pull_request".to_string()),
            oci_image: None,
            blob_dirs: vec![],
            meta_out: None,
            meta_dir: None,
            summary_out: None,
            timeout_secs: Some(30),
        })
        .unwrap_err();
        assert!(
            sym_err.to_string().contains("symlink"),
            "expected symlink rejection, got: {sym_err}"
        );
    }

    // 5. `build-workspace` cleans up intermediate `stage-*` directories inside
    // `--out` so downstream uploads do not duplicate archives.
    let ws_out = tmp.path().join("ws-clean-out");
    let _ws = run_build_workspace(&BuildWorkspaceArgs {
        manifest: manifest_path,
        plan: Some(plan_path),
        repo: Some(bare_dir),
        commit: sha,
        source_dir: repo_dir,
        scratch_dir: None,
        out_dir: ws_out.clone(),
        slot: None,
        backend: "native".to_string(),
        rootfs_dir: None,
        bwrap: None,
        registry: None,
        token: None,
        trust_root: None,
        env_cache_dir: None,
        blob_dirs: vec![],
        base_cache_out: None,
        ephemeral_env_dir: None,
        event_name: Some("pull_request".to_string()),
        now_unix: Some(now),
    })
    .unwrap();
    assert!(ws_out.join("anneal-rustc-capture-v1.tar.zst").is_file());
    assert!(
        !ws_out.join("stage-anneal-rustc-capture-v1").exists(),
        "stage-* staging dir must be removed after packing"
    );
}
