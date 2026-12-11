// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust edge tests for `CandidateFeature`/`TrustTier`,
//! `parse_trusted_tier_directive`, `scan_lean_tree`,
//! `verify_bundled_resources`, and `anneal_audit::bundle` directory helpers.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::os::unix::fs::{PermissionsExt as _, symlink};
#[cfg(unix)]
use std::process::Command;
use std::{
    fs,
    path::{Path, PathBuf},
};

use anneal_audit::{
    CandidateFeature, Json, LOCKED_MIRI_COMMIT, PARTS, TrustTier, bundle, scan_lean_tree,
    verify_bundled_resources,
};
use cargo_anneal::parse_trusted_tier_directive;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

fn copy_canonical_bundle_tree(checkout: &Path, root: &Path) {
    let (_, manifest) = bundle::load_theory_bundle_manifest(checkout).unwrap();
    for rel in bundle::TRUSTED_BUNDLE_SOURCES
        .iter()
        .copied()
        .chain(bundle::PROVENANCE_SOURCES.iter().copied())
        .chain(std::iter::once(bundle::THEORY_BUNDLE_MANIFEST))
        .chain(manifest.modules.iter().map(|entry| entry.path.as_str()))
        .chain([
            "trusted/cargo-anneal/build.rs",
            "trusted/cargo-anneal/src/trusted_bundle.rs",
            "trusted/cargo-anneal/src/theory_bundle.rs",
        ])
    {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
}

#[test]
fn candidate_feature_and_trust_tier_round_trips_and_directive_parsing() {
    let features = [
        (CandidateFeature::Refinement, "refinement"),
        (CandidateFeature::StepResult, "step_result"),
        (CandidateFeature::Memory, "memory"),
        (CandidateFeature::MirAst, "mir_ast"),
        (CandidateFeature::MirSemantics, "mir_semantics"),
        (CandidateFeature::RustcCapture, "rustc_capture"),
    ];

    assert_eq!(TrustTier::parse("vetted"), Some(TrustTier::Vetted));
    assert_eq!(TrustTier::Vetted.render(), "vetted");

    for (variant, raw) in features {
        assert_eq!(variant.as_str(), raw);
        assert_eq!(CandidateFeature::parse(raw), Some(variant));

        let rendered = format!("candidate:{raw}");
        let parsed = TrustTier::parse(&rendered).unwrap();
        assert_eq!(parsed, TrustTier::Candidate(variant));
        assert_eq!(parsed.render(), rendered);
    }

    assert_eq!(CandidateFeature::parse(""), None);
    assert_eq!(CandidateFeature::parse("unknown"), None);
    for bad in [
        "",
        "Vetted",
        "vetted ",
        "candidate:",
        "candidate:unknown",
        "candidate:mir_ast ",
        "candidate:«mir_ast»",
    ] {
        assert_eq!(TrustTier::parse(bad), None, "expected None for {bad:?}");
    }

    // Missing directive.
    let err_missing =
        parse_trusted_tier_directive("Trusted.Foo", "prelude\nimport Init.Core\n", "preflight")
            .unwrap_err();
    assert_eq!((err_missing.code, err_missing.phase.as_str()), (1, "preflight"));
    assert!(
        err_missing
            .message
            .contains("missing `-- anneal-trust-tier: vetted` or `-- anneal-trust-tier: candidate:<feature>` in Trusted.Foo"),
        "{err_missing}"
    );

    // Valid single directives (vetted + all 6 candidate features).
    assert_eq!(
        parse_trusted_tier_directive(
            "Trusted.Foo",
            "-- anneal-trust-tier: vetted\nprelude\n",
            "preflight"
        )
        .unwrap(),
        TrustTier::Vetted
    );
    for (variant, raw) in features {
        let src = format!("-- anneal-trust-tier: candidate:{raw}\nprelude\n");
        assert_eq!(
            parse_trusted_tier_directive("Trusted.Foo", &src, "preflight").unwrap(),
            TrustTier::Candidate(variant)
        );
    }

    // Whitespace trimming (`\t`, `\r`, spaces) vs form-feed (`\x0c`).
    assert_eq!(
        parse_trusted_tier_directive(
            "Trusted.Foo",
            "\t  -- anneal-trust-tier:\t vetted \r\nprelude\n",
            "preflight"
        )
        .unwrap(),
        TrustTier::Vetted
    );
    let err_ff_prefix = parse_trusted_tier_directive(
        "Trusted.Foo",
        "\x0c-- anneal-trust-tier: vetted\n",
        "preflight",
    )
    .unwrap_err();
    assert_eq!(err_ff_prefix.code, 1);
    assert!(err_ff_prefix.message.contains("missing `-- anneal-trust-tier:"), "{err_ff_prefix}");

    let err_ff_suffix = parse_trusted_tier_directive(
        "Trusted.Foo",
        "-- anneal-trust-tier: vetted\x0c\n",
        "preflight",
    )
    .unwrap_err();
    assert_eq!(err_ff_suffix.code, 1);
    assert!(err_ff_suffix.message.contains("invalid trust tier"), "{err_ff_suffix}");

    // Multiple directives (mixed invalid/valid) always report `multiple`.
    for src in [
        "-- anneal-trust-tier: vetted\n-- anneal-trust-tier: candidate:mir_ast\n",
        "-- anneal-trust-tier: invalid_tier\n-- anneal-trust-tier: vetted\n",
        "-- anneal-trust-tier: vetted\n-- anneal-trust-tier: invalid_tier\n",
    ] {
        let err_multi = parse_trusted_tier_directive("Trusted.Foo", src, "preflight").unwrap_err();
        assert_eq!((err_multi.code, err_multi.phase.as_str()), (1, "preflight"));
        assert!(
            err_multi.message.contains("multiple trust tier directives in Trusted.Foo"),
            "{err_multi}"
        );
    }

    // Lean guillemet-escaped names (`«...»`) fail closed.
    for escaped in
        ["-- anneal-trust-tier: «vetted»\n", "-- anneal-trust-tier: candidate:«mir_ast»\n"]
    {
        let err_esc =
            parse_trusted_tier_directive("Trusted.Foo", escaped, "preflight").unwrap_err();
        assert_eq!((err_esc.code, err_esc.phase.as_str()), (1, "preflight"));
        assert!(err_esc.message.contains("invalid trust tier"), "{err_esc}");
    }
}

#[test]
fn scan_lean_tree_nested_allowlists_artifacts_umbrella_fifo_and_perms() {
    let tmp = tempfile::tempdir().unwrap();

    // 1. Top-level allowlisted files pass, while nested ones fail.
    let trusted_root = tmp.path().join("trusted_lean");
    fs::create_dir_all(trusted_root.join("Trusted")).unwrap();
    fs::write(trusted_root.join("Trusted.lean"), b"-- anneal-trust-tier: vetted\nprelude\n")
        .unwrap();
    fs::write(trusted_root.join("lean-toolchain"), b"leanprover/lean4:v4.35.0\n").unwrap();
    fs::write(trusted_root.join("foundation-lock.json"), b"{}\n").unwrap();
    let trusted_mods = scan_lean_tree(&trusted_root, "Trusted").unwrap();
    assert!(trusted_mods.contains_key("Trusted"));

    for nested in ["Trusted/lean-toolchain", "Trusted/foundation-lock.json"] {
        let p = trusted_root.join(nested);
        fs::write(&p, b"nested\n").unwrap();
        let err = scan_lean_tree(&trusted_root, "Trusted").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{nested}: {err}");
        assert!(
            err.message.contains(&format!("unexpected non-Lean file in source tree: {nested}")),
            "{nested}: {err}"
        );
        fs::remove_file(&p).unwrap();
    }

    let theory_root = tmp.path().join("theory");
    fs::create_dir_all(theory_root.join("Anneal")).unwrap();
    fs::write(theory_root.join("bundle-manifest.json"), b"{}\n").unwrap();
    fs::write(theory_root.join("Anneal/Sample.lean"), b"prelude\n").unwrap();
    let theory_mods = scan_lean_tree(&theory_root, "Anneal").unwrap();
    assert!(theory_mods.contains_key("Anneal.Sample"));

    let nested_manifest = theory_root.join("Anneal/bundle-manifest.json");
    fs::write(&nested_manifest, b"{}\n").unwrap();
    let err_nested_manifest = scan_lean_tree(&theory_root, "Anneal").unwrap_err();
    assert_eq!(
        (err_nested_manifest.code, err_nested_manifest.phase.as_str()),
        (1, "snapshot"),
        "{err_nested_manifest}"
    );
    assert!(
        err_nested_manifest
            .message
            .contains("unexpected non-Lean file in source tree: Anneal/bundle-manifest.json"),
        "{err_nested_manifest}"
    );
    fs::remove_file(&nested_manifest).unwrap();

    // 2. All 5 `PARTS` + `.ilean` rejected in both `"Trusted"` and `"Anneal"`.
    for (tree_root, prefix, stem) in
        [(&trusted_root, "Trusted", "Trusted/Sample"), (&theory_root, "Anneal", "Anneal/Sample")]
    {
        for ext in PARTS.iter().copied().chain(std::iter::once("ilean")) {
            let art = tree_root.join(format!("{stem}.{ext}"));
            fs::write(&art, b"artifact").unwrap();
            let err = scan_lean_tree(tree_root, prefix).unwrap_err();
            assert_eq!((err.code, err.phase.as_str()), (1, "snapshot"), "{prefix}.{ext}: {err}");
            assert!(
                err.message.contains("compiled artifact in source root"),
                "{prefix}.{ext}: {err}"
            );
            fs::remove_file(&art).unwrap();
        }
    }

    // 3. `Trusted.lean` replaced by a directory fails with missing umbrella.
    let dir_umbrella = tmp.path().join("trusted_dir_umbrella");
    fs::create_dir_all(dir_umbrella.join("Trusted.lean")).unwrap();
    let err_dir_umb = scan_lean_tree(&dir_umbrella, "Trusted").unwrap_err();
    assert_eq!((err_dir_umb.code, err_dir_umb.phase.as_str()), (1, "snapshot"));
    assert!(err_dir_umb.message.contains("missing Trusted.lean umbrella"), "{err_dir_umb}");

    // 4. Unix `mkfifo` non-regular file and `0o000` unsearchable subdirectory.
    #[cfg(unix)]
    {
        for (tree_root, prefix, sub_rel) in
            [(&trusted_root, "Trusted", "Trusted"), (&theory_root, "Anneal", "Anneal")]
        {
            let fifo = tree_root.join(format!("{sub_rel}/probe.fifo"));
            let status = Command::new("mkfifo").arg(&fifo).status().unwrap();
            assert!(status.success(), "mkfifo failed: {status}");
            let err_fifo = scan_lean_tree(tree_root, prefix).unwrap_err();
            assert_eq!((err_fifo.code, err_fifo.phase.as_str()), (1, "snapshot"), "{err_fifo}");
            assert!(err_fifo.message.contains("expected a regular file"), "{err_fifo}");
            fs::remove_file(&fifo).unwrap();
        }

        struct RestoreMode(PathBuf);
        impl Drop for RestoreMode {
            fn drop(&mut self) {
                let _ = fs::set_permissions(&self.0, fs::Permissions::from_mode(0o755));
            }
        }

        for (tree_root, prefix, sub_rel) in [
            (&trusted_root, "Trusted", "Trusted/Locked"),
            (&theory_root, "Anneal", "Anneal/Locked"),
        ] {
            let locked = tree_root.join(sub_rel);
            fs::create_dir_all(&locked).unwrap();
            let _guard = RestoreMode(locked.clone());
            fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
            // Skip cleanly when elevated privileges bypass `0o000` DAC checks.
            if fs::read_dir(&locked).is_ok() {
                drop(_guard);
                fs::remove_dir_all(&locked).unwrap();
                continue;
            }
            let err_perm = scan_lean_tree(tree_root, prefix).unwrap_err();
            assert_eq!((err_perm.code, err_perm.phase.as_str()), (2, "snapshot"), "{err_perm}");
            assert!(err_perm.message.contains("cannot read"), "{err_perm}");
            drop(_guard);
            fs::remove_dir_all(&locked).unwrap();
        }
    }
}

#[test]
fn verify_bundled_resources_and_bundle_directory_edges() {
    let checkout = repo_root();

    // 1. Live checkout `render_correspondence_provenance_from_checkout`.
    let live_prov_json = bundle::render_correspondence_provenance_from_checkout(&checkout).unwrap();
    let live_prov: Json = serde_json::from_str(&live_prov_json).unwrap();
    assert_eq!(live_prov["schema_version"], 1);
    assert_eq!(live_prov["upstream_commit"], LOCKED_MIRI_COMMIT);

    // 2. Missing `CORRESPONDENCE_ADAPTER_PATHS` or `CORRESPONDENCE_PROOF_PATHS`
    // entry fails with `"missing canonical bundle source"`.
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    copy_canonical_bundle_tree(&checkout, &root);
    verify_bundled_resources(&root).unwrap();

    for rel in [bundle::CORRESPONDENCE_ADAPTER_PATHS[0], bundle::CORRESPONDENCE_PROOF_PATHS[0]] {
        let p = root.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::remove_file(&p).unwrap();
        let err = verify_bundled_resources(&root).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "bundle-manifest"), "{rel}: {err}");
        assert!(
            err.message.contains(&format!("missing canonical bundle source: {rel}")),
            "{rel}: {err}"
        );
        fs::write(&p, orig).unwrap();
    }

    // 3. Missing or symlinked `trusted/correspondence/` or `correspondence/`
    // fails `render_correspondence_provenance_from_checkout`.
    for dir_rel in [bundle::CORRESPONDENCE_ADAPTER_DIR, bundle::CORRESPONDENCE_PROOF_DIR] {
        let dir_path = root.join(dir_rel);
        let saved = tmp.path().join("saved-corr-dir");
        fs::rename(&dir_path, &saved).unwrap();

        let err_missing =
            bundle::render_correspondence_provenance_from_checkout(&root).unwrap_err();
        assert!(
            matches!(err_missing, bundle::BundleError::Policy(ref m) if m.contains("must be a regular directory")),
            "{dir_rel} missing: {err_missing}"
        );

        #[cfg(unix)]
        {
            symlink(&saved, &dir_path).unwrap();
            let err_sym =
                bundle::render_correspondence_provenance_from_checkout(&root).unwrap_err();
            assert!(
                matches!(err_sym, bundle::BundleError::Policy(ref m) if m.contains("must be a regular directory")),
                "{dir_rel} symlink: {err_sym}"
            );
            fs::remove_file(&dir_path).unwrap();
        }

        fs::rename(&saved, &dir_path).unwrap();
    }
    bundle::render_correspondence_provenance_from_checkout(&root).unwrap();

    // 4. `validate_parent_directories` on clean, missing, file, traversal, and
    // symlinked ancestor directories.
    let vp_root = tmp.path().join("vp-root");
    fs::create_dir_all(vp_root.join("a/b")).unwrap();
    assert_eq!(
        bundle::validate_parent_directories(&vp_root, Path::new("a/b/leaf.txt"), "test parent")
            .unwrap(),
        vp_root.join("a/b")
    );
    for bad_rel in ["../leaf.txt", "/abs/leaf.txt"] {
        let err = bundle::validate_parent_directories(&vp_root, Path::new(bad_rel), "test parent")
            .unwrap_err();
        assert!(
            matches!(err, bundle::BundleError::Policy(ref m) if m.contains("invalid relative test parent path")),
            "{bad_rel}: {err}"
        );
    }
    let err_missing_parent = bundle::validate_parent_directories(
        &vp_root,
        Path::new("a/missing/leaf.txt"),
        "test parent",
    )
    .unwrap_err();
    assert!(
        matches!(err_missing_parent, bundle::BundleError::Policy(ref m) if m.contains("test parent must be a regular directory")),
        "{err_missing_parent}"
    );
    fs::write(vp_root.join("a/file_dir"), b"not-a-dir").unwrap();
    let err_file_parent = bundle::validate_parent_directories(
        &vp_root,
        Path::new("a/file_dir/leaf.txt"),
        "test parent",
    )
    .unwrap_err();
    assert!(
        matches!(err_file_parent, bundle::BundleError::Policy(ref m) if m.contains("test parent must be a regular directory")),
        "{err_file_parent}"
    );
    #[cfg(unix)]
    {
        symlink(vp_root.join("a/b"), vp_root.join("a/sym_dir")).unwrap();
        let err_sym_parent = bundle::validate_parent_directories(
            &vp_root,
            Path::new("a/sym_dir/leaf.txt"),
            "test parent",
        )
        .unwrap_err();
        assert!(
            matches!(err_sym_parent, bundle::BundleError::Policy(ref m) if m.contains("test parent must be a regular directory")),
            "{err_sym_parent}"
        );
    }

    // 5. `prepare_packaged_bundle_destination` and
    // `prepare_packaged_theory_destination` on clean vs symlinked ancestors.
    let pkg_root = tmp.path().join("pkg-root");
    fs::create_dir_all(pkg_root.join("trusted/cargo-anneal")).unwrap();
    let (bundle_dst, bundle_perms_absent) =
        bundle::prepare_packaged_bundle_destination(&pkg_root).unwrap();
    assert_eq!(bundle_dst, pkg_root.join(bundle::PACKAGED_BUNDLE_DESTINATION));
    assert!(bundle_perms_absent.is_none());
    assert!(pkg_root.join("trusted/cargo-anneal/packaged").is_dir());

    fs::write(&bundle_dst, b"// existing\n").unwrap();
    let (_, bundle_perms_present) = bundle::prepare_packaged_bundle_destination(&pkg_root).unwrap();
    assert!(bundle_perms_present.is_some());

    let pkg_root_theory = tmp.path().join("pkg-clean-theory");
    fs::create_dir_all(pkg_root_theory.join("trusted/cargo-anneal")).unwrap();
    let (theory_dst, theory_perms_absent) =
        bundle::prepare_packaged_theory_destination(&pkg_root_theory).unwrap();
    assert_eq!(theory_dst, pkg_root_theory.join(bundle::PACKAGED_THEORY_BUNDLE_DESTINATION));
    assert!(theory_perms_absent.is_none());
    assert!(pkg_root_theory.join("trusted/cargo-anneal/packaged").is_dir());

    fs::write(&theory_dst, b"{}\n").unwrap();
    let (_, theory_perms_present) =
        bundle::prepare_packaged_theory_destination(&pkg_root_theory).unwrap();
    assert!(theory_perms_present.is_some());

    #[cfg(unix)]
    {
        let sym_pkg_root = tmp.path().join("sym-pkg-root");
        let real_cargo_anneal = tmp.path().join("real-cargo-anneal");
        fs::create_dir_all(&real_cargo_anneal).unwrap();
        fs::create_dir_all(sym_pkg_root.join("trusted")).unwrap();
        symlink(&real_cargo_anneal, sym_pkg_root.join("trusted/cargo-anneal")).unwrap();

        let err_bundle_sym =
            bundle::prepare_packaged_bundle_destination(&sym_pkg_root).unwrap_err();
        assert!(
            matches!(err_bundle_sym, bundle::BundleError::Policy(ref m) if m.contains("bundle parent must be a regular directory")),
            "{err_bundle_sym}"
        );
        let err_theory_sym =
            bundle::prepare_packaged_theory_destination(&sym_pkg_root).unwrap_err();
        assert!(
            matches!(err_theory_sym, bundle::BundleError::Policy(ref m) if m.contains("bundle parent must be a regular directory")),
            "{err_theory_sym}"
        );
    }
}
