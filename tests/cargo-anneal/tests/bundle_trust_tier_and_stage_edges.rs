// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for trust tiers, `TargetRole` / prefix lattices, `module`
//! scanning, strict regular-file staging, sysroot verification, and bundles.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, fs, path::Path};

use cargo_anneal::{
    CandidateFeature, LOCKED_LEAN_X86_64_LINUX_SHA256, LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256,
    PrefixOrigin, TargetRole, TrustTier, UNPINNED_FOUNDATION_MODULES,
    bundle::{
        BundleError, THEORY_BUNDLE_MANIFEST, load_theory_bundle_manifest, parse_bundled_theory,
        render_bundled_theory, validate_bundle_source, validate_destination_path,
    },
    default_compile_workers, is_prefix_module, parse_trusted_tier_directive,
    read_regular_file_strict, regular, sha256_file, source_starts_with_module_keyword,
    stage_regular_file, verify_sysroot_foundation_dir, verify_sysroot_runtime_libs_for_sha,
};
use serde_json::json;
use sha2::{Digest, Sha256};

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn write_file(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, bytes).unwrap();
}

#[test]
fn trusted_tier_directive_candidate_features_and_whitespace_edges() {
    let cases = [
        (CandidateFeature::Refinement, "refinement"),
        (CandidateFeature::StepResult, "step_result"),
        (CandidateFeature::Memory, "memory"),
        (CandidateFeature::MirAst, "mir_ast"),
        (CandidateFeature::MirSemantics, "mir_semantics"),
        (CandidateFeature::RustcCapture, "rustc_capture"),
    ];
    for (feat, name) in cases {
        assert_eq!(CandidateFeature::parse(name), Some(feat));
        assert_eq!(feat.as_str(), name);
        let tier = TrustTier::Candidate(feat);
        let rendered = format!("candidate:{name}");
        assert_eq!(tier.render(), rendered);
        assert_eq!(TrustTier::parse(&rendered), Some(tier));
    }
    assert_eq!(TrustTier::Vetted.render(), "vetted");
    assert_eq!(TrustTier::parse("vetted"), Some(TrustTier::Vetted));
    for bad in
        ["", "unknown", "candidate:", "candidate:unknown", "candidate:\u{00AB}memory\u{00BB}"]
    {
        assert_eq!(CandidateFeature::parse(bad), None, "{bad:?}");
        assert_eq!(TrustTier::parse(bad), None, "{bad:?}");
    }

    assert_eq!(
        parse_trusted_tier_directive("Trusted.A", " \t-- anneal-trust-tier: \t vetted \r\n", "p")
            .unwrap(),
        TrustTier::Vetted
    );
    assert_eq!(
        parse_trusted_tier_directive(
            "Trusted.B",
            "prelude\n-- anneal-trust-tier: candidate:mir_semantics\n",
            "p"
        )
        .unwrap(),
        TrustTier::Candidate(CandidateFeature::MirSemantics)
    );

    // Form-feed (\x0C) is not trimmed by Lean `String.trimAscii`.
    let ff = parse_trusted_tier_directive(
        "Trusted.C",
        "-- anneal-trust-tier: vetted\x0C\n",
        "preflight",
    )
    .unwrap_err();
    assert!(ff.message.contains("invalid trust tier vetted\x0C in Trusted.C"), "{}", ff.message);

    // Guillemet-escaped names are rejected by Rust tier parsing.
    let guil = parse_trusted_tier_directive(
        "Trusted.D",
        "-- anneal-trust-tier: candidate:\u{00AB}memory\u{00BB}\n",
        "preflight",
    )
    .unwrap_err();
    assert!(guil.message.contains("invalid trust tier"), "{}", guil.message);

    // Multiple directives report `multiple` even if one directive is invalid.
    let multi = parse_trusted_tier_directive(
        "Trusted.E",
        "-- anneal-trust-tier: bogus\n-- anneal-trust-tier: vetted\n",
        "preflight",
    )
    .unwrap_err();
    assert!(
        multi.message.contains("multiple trust tier directives in Trusted.E"),
        "{}",
        multi.message
    );

    let missing = parse_trusted_tier_directive("Trusted.F", "prelude\n", "preflight").unwrap_err();
    assert!(
        missing.message.contains("missing `-- anneal-trust-tier: vetted`"),
        "{}",
        missing.message
    );
}

#[test]
fn target_role_allows_prefix_module_matrix_and_module_keyword_scanner() {
    use TargetRole::{Capture, Expected, Model, Proof, Specification};
    let roles = [Model, Capture, Specification, Expected, Proof];
    let expected = [
        // Model, Capture, Spec, Expected, Proof
        [true, false, false, false, false], // Model
        [true, true, false, false, false],  // Capture
        [true, false, true, false, false],  // Specification
        [true, true, true, true, false],    // Expected
        [true, true, true, true, true],     // Proof
    ];
    for (i, &src_role) in roles.iter().enumerate() {
        for (j, &dep_role) in roles.iter().enumerate() {
            assert_eq!(
                src_role.allows(dep_role),
                expected[i][j],
                "{src_role:?}.allows({dep_role:?})"
            );
        }
    }

    assert!(!is_prefix_module(PrefixOrigin::Foundation, "Init"));
    assert!(!is_prefix_module(PrefixOrigin::Foundation, "Trusted"));
    assert!(is_prefix_module(PrefixOrigin::Library, "Init.Core"));
    assert!(is_prefix_module(PrefixOrigin::Library, "Other"));
    assert!(is_prefix_module(PrefixOrigin::Source(Model), "Trusted"));
    assert!(is_prefix_module(PrefixOrigin::Source(Model), "Trusted.MirAst"));
    assert!(!is_prefix_module(PrefixOrigin::Source(Model), "TrustedFoo"));
    assert!(!is_prefix_module(PrefixOrigin::Source(Model), "Anneal"));
    assert!(is_prefix_module(PrefixOrigin::Source(Proof), "Anneal"));
    assert!(is_prefix_module(PrefixOrigin::Source(Proof), "Anneal.MirWp"));
    assert!(!is_prefix_module(PrefixOrigin::Source(Proof), "AnnealFoo"));
    assert!(!is_prefix_module(PrefixOrigin::Source(Proof), "UserProof"));
    for role in [Capture, Specification, Expected] {
        for m in ["Trusted", "Trusted.Foo", "Anneal", "Anneal.Foo"] {
            assert!(!is_prefix_module(PrefixOrigin::Source(role), m), "{role:?} {m}");
        }
    }

    for yes in [
        "module",
        "  \t\r\nmodule\n",
        "-- line comment\nmodule\nprelude",
        "/- outer /- nested -/ -/ module",
        "module--comment\n",
        "module/-c-/",
    ] {
        assert!(source_starts_with_module_keyword(yes.as_bytes()), "expected true for {yes:?}");
    }
    for no in ["", "-- only comment", "module_foo", "modulename", "/- module", "prelude\nmodule"] {
        assert!(!source_starts_with_module_keyword(no.as_bytes()), "expected false for {no:?}");
    }
}

#[test]
fn regular_staging_and_sysroot_runtime_and_foundation_checks() {
    if std::env::var_os("ANNEAL_COMPILE_WORKERS").is_none() {
        assert_eq!(default_compile_workers(1), 1);
    }
    assert!(UNPINNED_FOUNDATION_MODULES.contains(&"Init.Prelude"));

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let src_file = base.join("src.lean");
    let data = b"prelude\n";
    write_file(&src_file, data);

    regular(&src_file, "stage").unwrap();
    let (read_bytes, read_sha) =
        read_regular_file_strict(&src_file, Some(&src_file), "stage").unwrap();
    assert_eq!(read_bytes, data);
    assert_eq!(read_sha, sha256_hex(data));
    assert_eq!(read_sha, sha256_file(&src_file, "stage").unwrap());

    let wrong_canon = base.join("other.lean");
    write_file(&wrong_canon, b"x");
    assert!(read_regular_file_strict(&src_file, Some(&wrong_canon), "stage").is_err());
    assert!(regular(&base, "stage").is_err());
    assert!(regular(&base.join("missing.lean"), "stage").is_err());

    let staged = base.join("sub/dir/out.lean");
    let staged_sha = stage_regular_file(&src_file, &staged, "stage").unwrap();
    assert_eq!(staged_sha, read_sha);
    assert_eq!(fs::read(&staged).unwrap(), data);

    #[cfg(unix)]
    {
        let link = base.join("sym.lean");
        std::os::unix::fs::symlink(&src_file, &link).unwrap();
        assert!(regular(&link, "stage").is_err());
        assert!(read_regular_file_strict(&link, None, "stage").is_err());
        assert!(stage_regular_file(&link, &base.join("sym_out.lean"), "stage").is_err());
    }

    // Unknown SHA returns Ok(false); locked Linux SHA enforces bin/ and lib/.
    assert!(!verify_sysroot_runtime_libs_for_sha(&base, &"0".repeat(64)).unwrap());

    let tc = base.join("tc");
    write_file(&tc.join("bin/bad.so"), b"so");
    fs::create_dir_all(tc.join("lib")).unwrap();
    let bin_err =
        verify_sysroot_runtime_libs_for_sha(&tc, LOCKED_LEAN_X86_64_LINUX_SHA256).unwrap_err();
    assert!(bin_err.message.contains("bin/bad.so"), "{}", bin_err.message);
    fs::remove_file(tc.join("bin/bad.so")).unwrap();

    write_file(&tc.join("lib/evil.so"), b"so");
    let lib_err =
        verify_sysroot_runtime_libs_for_sha(&tc, LOCKED_LEAN_X86_64_LINUX_SHA256).unwrap_err();
    assert!(lib_err.message.contains("lib/evil.so"), "{}", lib_err.message);
    fs::remove_file(tc.join("lib/evil.so")).unwrap();

    let miss_err =
        verify_sysroot_runtime_libs_for_sha(&tc, LOCKED_LEAN_X86_64_LINUX_SHA256).unwrap_err();
    assert!(
        miss_err.message.contains("missing required Lean runtime shared library"),
        "{}",
        miss_err.message
    );

    write_file(&tc.join("lib/lean/libInit_shared.so"), b"tampered");
    let bad_sha =
        verify_sysroot_runtime_libs_for_sha(&tc, LOCKED_LEAN_X86_64_LINUX_SHA256).unwrap_err();
    assert!(
        bad_sha.message.contains("SHA-256 mismatch for lib/lean/libInit_shared.so"),
        "{}",
        bad_sha.message
    );

    // Sysroot foundation dir verification.
    let fnd_dir = base.join("sysroot_lib_lean");
    for pkg in ["Init", "Std", "Lean"] {
        fs::create_dir_all(fnd_dir.join(pkg)).unwrap();
    }
    let init_bytes = b"fake-init-olean";
    let core_bytes = b"fake-init-core-olean";
    let std_bytes = b"fake-std-olean";
    write_file(&fnd_dir.join("Init.olean"), init_bytes);
    write_file(&fnd_dir.join("Init/Core.olean"), core_bytes);
    write_file(&fnd_dir.join("Std.olean"), std_bytes);
    let fnd_set = BTreeSet::from(["Init".to_owned(), "Init.Core".to_owned()]);
    let mismatch = verify_sysroot_foundation_dir(
        &fnd_dir,
        &fnd_set,
        LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256,
    )
    .unwrap_err();
    assert!(mismatch.message.contains("manifest SHA-256 mismatch"), "{}", mismatch.message);

    let manifest_txt = format!(
        "Init.olean:{}\nInit/Core.olean:{}\nStd.olean:{}\n",
        sha256_hex(init_bytes),
        sha256_hex(core_bytes),
        sha256_hex(std_bytes)
    );
    let expected_fnd_sha = sha256_hex(manifest_txt.as_bytes());
    let extra_mods = verify_sysroot_foundation_dir(&fnd_dir, &fnd_set, &expected_fnd_sha).unwrap();
    assert_eq!(extra_mods, vec!["Std"]);

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(fnd_dir.join("Std.olean"), fnd_dir.join("Lean.olean")).unwrap();
        let sym_err =
            verify_sysroot_foundation_dir(&fnd_dir, &fnd_set, &expected_fnd_sha).unwrap_err();
        assert!(sym_err.message.contains("symlink forbidden in sysroot"), "{}", sym_err.message);
    }
}

#[test]
fn theory_bundle_manifest_and_bundle_path_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();

    // Missing manifest fails closed.
    let miss = load_theory_bundle_manifest(&root).unwrap_err();
    assert!(matches!(miss, BundleError::Policy(_)), "{miss}");
    assert!(
        miss.to_string().contains("bundle source parent must be a regular directory"),
        "{miss}"
    );

    let mir_wp = b"module\nprelude\n";
    let aux = b"prelude\n";
    let mir_sha = sha256_hex(mir_wp);
    let aux_sha = sha256_hex(aux);
    write_file(&root.join("theory/Anneal/MirWp.lean"), mir_wp);
    write_file(&root.join("theory/Anneal/ZExtra.lean"), aux);
    let manifest_json = json!({
        "schema_version": 1,
        "modules": [
            { "path": "theory/Anneal/MirWp.lean", "sha256": mir_sha },
            { "path": "theory/Anneal/ZExtra.lean", "sha256": aux_sha },
        ]
    });
    write_file(&root.join(THEORY_BUNDLE_MANIFEST), manifest_json.to_string().as_bytes());

    let (_, parsed_manifest) = load_theory_bundle_manifest(&root).unwrap();
    assert_eq!(parsed_manifest.modules.len(), 2);
    let rendered = render_bundled_theory(&root).unwrap();
    let bundled = parse_bundled_theory(&rendered).unwrap();
    assert_eq!(bundled.modules[0].path, "theory/Anneal/MirWp.lean");
    assert_eq!(bundled.modules[1].sha256, aux_sha);

    // Reject wrong schema_version, unknown fields, and uppercase hex digests.
    let upper_sha = mir_sha.to_ascii_uppercase();
    for (bad_manifest, needle) in [
        (json!({ "schema_version": 2, "modules": [] }), "unsupported schema_version 2"),
        (json!({ "schema_version": 1, "extra": 1, "modules": [] }), "unknown field `extra`"),
        (
            json!({
                "schema_version": 1,
                "modules": [{ "path": "theory/Anneal/MirWp.lean", "sha256": upper_sha }]
            }),
            "invalid lowercase SHA-256",
        ),
    ] {
        write_file(&root.join(THEORY_BUNDLE_MANIFEST), bad_manifest.to_string().as_bytes());
        let err = load_theory_bundle_manifest(&root).unwrap_err();
        assert!(err.to_string().contains(needle), "expected `{needle}`, got `{err}`");
    }

    // Destination and source path validation guards.
    assert!(validate_bundle_source(&root, "theory/../theory/Anneal/MirWp.lean").is_err());
    assert!(validate_bundle_source(&root, "theory/Anneal").is_err());
    let (absent_dest, perms_none) =
        validate_destination_path(&root, "theory/Anneal/New.lean").unwrap();
    assert_eq!(absent_dest, root.join("theory/Anneal/New.lean"));
    assert!(perms_none.is_none());
    let (_, perms_some) = validate_destination_path(&root, "theory/Anneal/MirWp.lean").unwrap();
    assert!(perms_some.is_some());
    assert!(validate_destination_path(&root, "theory/Anneal").is_err());

    #[cfg(unix)]
    {
        let link_file = root.join("theory/Anneal/Link.lean");
        std::os::unix::fs::symlink(root.join("theory/Anneal/MirWp.lean"), &link_file).unwrap();
        assert!(validate_bundle_source(&root, "theory/Anneal/Link.lean").is_err());
        assert!(validate_destination_path(&root, "theory/Anneal/Link.lean").is_err());

        let link_dir = root.join("theory/SymDir");
        std::os::unix::fs::symlink(root.join("theory/Anneal"), &link_dir).unwrap();
        assert!(validate_bundle_source(&root, "theory/SymDir/MirWp.lean").is_err());
        assert!(validate_destination_path(&root, "theory/SymDir/New.lean").is_err());
    }
}
