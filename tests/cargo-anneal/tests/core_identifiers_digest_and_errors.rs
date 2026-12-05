// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure unit-style integration checks for `cargo_anneal::core::{identifiers,
//! digest, error}` covering `.olean` header gating, `ModuleArtifacts` wire
//! layout, identifier/path predicates, iterative topological sorting,
//! `specification_manifest_sha256`, and structured `Failure` semantics.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    io,
};

use cargo_anneal::core::{
    digest::{
        SPECIFICATION_MANIFEST_VERSION, digest_to_hex, is_sha256_hex, sha256_bytes,
        specification_manifest_sha256,
    },
    error::Failure,
    identifiers::{
        IR_PARTS, ImportEdge, MAX_OLEAN_BYTES, ModuleArtifacts, OLEAN_PARTS, OLEAN_V2_MAGIC, PARTS,
        is_clean_relative_path, is_feature_name, is_lean_ident, topo_sort_modules,
        validate_olean_v2_header,
    },
};

fn edge(module: &str) -> ImportEdge {
    ImportEdge { module: module.to_owned(), import_all: false, is_exported: true, is_meta: false }
}

#[test]
fn validate_olean_v2_header_enforces_exact_magic_and_rejects_truncation_and_v3() {
    assert_eq!(OLEAN_V2_MAGIC, b"olean\x02");
    assert_eq!(MAX_OLEAN_BYTES, 256 * 1024 * 1024);

    validate_olean_v2_header(b"olean\x02", "Min.olean", "stage").unwrap();
    validate_olean_v2_header(b"olean\x02\x00\x00payload", "Full.olean", "stage").unwrap();

    for (bytes, len_str) in [(&b""[..], "0"), (&b"olean"[..], "5")] {
        let err = validate_olean_v2_header(bytes, "Short.olean", "door1").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "door1"));
        assert!(err.message.contains("Short.olean"), "{err}");
        assert!(err.message.contains(&format!("truncated header ({len_str} bytes")), "{err}");
    }

    for bad in [&b"olean\x03rest"[..], b"olean\x01rest", b"olean\x00rest", b"OLean\x02rest"] {
        let err = validate_olean_v2_header(bad, "Bad.olean", "door1").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "door1"));
        assert!(
            err.message.contains("unsupported or malformed .olean header in Bad.olean"),
            "{err}"
        );
    }
}

#[test]
fn module_artifacts_and_part_constants_preserve_wire_order_and_require_primary() {
    assert_eq!(OLEAN_PARTS, ["olean", "olean.server", "olean.private"]);
    assert_eq!(IR_PARTS, ["ir.sig", "ir"]);
    assert_eq!(PARTS, ["olean", "olean.server", "olean.private", "ir.sig", "ir"]);

    let missing = BTreeMap::from([
        ("olean.server", "A.olean.server".to_owned()),
        ("olean.private", "A.olean.private".to_owned()),
        ("ir.sig", "A.ir.sig".to_owned()),
        ("ir", "A.ir".to_owned()),
    ]);
    let err =
        ModuleArtifacts::from_available(&missing, "artifacts", || "custom missing".to_owned())
            .unwrap_err();
    assert_eq!(err, Failure::operational("artifacts", "custom missing"));

    let only_primary = BTreeMap::from([("olean", "A.olean".to_owned())]);
    let minimal = ModuleArtifacts::from_available(&only_primary, "artifacts", String::new).unwrap();
    assert_eq!(minimal.to_wire(), [&["A.olean".to_owned()][..], &[][..]]);

    let all = BTreeMap::from([
        ("ir", "M.ir".to_owned()),
        ("olean.private", "M.olean.private".to_owned()),
        ("olean", "M.olean".to_owned()),
        ("ir.sig", "M.ir.sig".to_owned()),
        ("olean.server", "M.olean.server".to_owned()),
    ]);
    let full = ModuleArtifacts::from_available(&all, "artifacts", String::new).unwrap();
    assert_eq!(
        full.to_wire(),
        [
            &["M.olean".to_owned(), "M.olean.server".to_owned(), "M.olean.private".to_owned(),][..],
            &["M.ir.sig".to_owned(), "M.ir".to_owned()][..],
        ]
    );

    // Check camelCase wire encoding expected by Lean header inspection.
    let encoded = serde_json::to_value(edge("Init.Core")).unwrap();
    assert_eq!(
        encoded,
        serde_json::json!({
            "module": "Init.Core",
            "importAll": false,
            "isExported": true,
            "isMeta": false,
        })
    );
    let roundtrip: ImportEdge = serde_json::from_value(encoded).unwrap();
    assert_eq!(roundtrip, edge("Init.Core"));
}

#[test]
fn identifier_feature_and_relative_path_validators_enforce_ascii_boundaries() {
    for valid in ["A", "z", "Trusted", "Mir_Wp2", "a0_Z9"] {
        assert!(is_lean_ident(valid), "expected valid ident: {valid:?}");
    }
    for invalid in ["", "_a", "2a", "a-b", "a.b", "a/b", "a b", "\u{03B1}", "a\u{00E9}"] {
        assert!(!is_lean_ident(invalid), "expected invalid ident: {invalid:?}");
    }

    for valid in ["a", "z", "ptr_profile", "v2_ops"] {
        assert!(is_feature_name(valid), "expected valid feature: {valid:?}");
    }
    for invalid in ["", "A", "Ptr", "_feat", "2feat", "a-b", "a.b", "a*b", "a,b", "a:b"] {
        assert!(!is_feature_name(invalid), "expected invalid feature: {invalid:?}");
    }

    for valid in ["lib.rs", "a/b/c.rs", ".dotfile", ".hidden/a..b.rs"] {
        assert!(is_clean_relative_path(valid), "expected clean path: {valid:?}");
    }
    for invalid in
        ["", ".", "..", "/", "/a", "./a", "a/./b", "a/../b", "a//b", "a/", "a\\b", "a\0b"]
    {
        assert!(!is_clean_relative_path(invalid), "expected unclean path: {invalid:?}");
    }
}

#[test]
fn topo_sort_modules_orders_waves_deterministically_and_rejects_cycles() {
    // Snapshot ready layers strictly before adding newly unlocked modules.
    let wave_map = BTreeMap::from([
        ("A".to_owned(), vec![edge("Init.Core")]),
        ("B".to_owned(), vec![edge("A")]),
        ("C".to_owned(), vec![]),
        ("Z".to_owned(), vec![edge("A"), edge("C")]),
    ]);
    let wave_pending: BTreeSet<String> = wave_map.keys().cloned().collect();
    let order = topo_sort_modules(wave_pending, &wave_map, "cycle").unwrap();
    assert_eq!(order, vec!["A", "C", "B", "Z"]);

    // Deep chain verifies iterative ordering without recursion stack overflow.
    const DEPTH: usize = 600;
    let mut chain_map = BTreeMap::new();
    let mut expected_chain = Vec::with_capacity(DEPTH);
    for idx in 0..DEPTH {
        let name = format!("M{idx:03}");
        let deps = if idx == 0 { Vec::new() } else { vec![edge(&format!("M{:03}", idx - 1))] };
        chain_map.insert(name.clone(), deps);
        expected_chain.push(name);
    }
    let chain_pending: BTreeSet<String> = chain_map.keys().cloned().collect();
    assert_eq!(topo_sort_modules(chain_pending, &chain_map, "cycle").unwrap(), expected_chain);

    // Self-import and multi-node cycles fail with policy code 1 in preflight.
    let self_cycle = BTreeMap::from([("Loop".to_owned(), vec![edge("Loop")])]);
    let err_self = topo_sort_modules(BTreeSet::from(["Loop".to_owned()]), &self_cycle, "self loop")
        .unwrap_err();
    assert_eq!(err_self, Failure::policy("preflight", "self loop"));

    let tri_cycle = BTreeMap::from([
        ("Leaf".to_owned(), vec![]),
        ("X".to_owned(), vec![edge("Y")]),
        ("Y".to_owned(), vec![edge("Z")]),
        ("Z".to_owned(), vec![edge("X"), edge("Leaf")]),
    ]);
    let err_tri =
        topo_sort_modules(tri_cycle.keys().cloned().collect(), &tri_cycle, "3-cycle").unwrap_err();
    assert_eq!(err_tri, Failure::policy("preflight", "3-cycle"));
}

#[test]
fn digest_and_specification_manifest_enforce_hex_and_domain_separation() {
    assert_eq!(digest_to_hex(&[]), "");
    assert_eq!(digest_to_hex(&[0x00, 0x0F, 0xA5, 0xFF]), "000fa5ff");

    let empty = sha256_bytes(b"");
    assert_eq!(empty, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert!(is_sha256_hex(&empty));
    assert!(!is_sha256_hex(&empty.to_ascii_uppercase()));
    assert!(!is_sha256_hex(&empty[..63]));
    assert!(!is_sha256_hex(&format!("{empty}0")));
    assert!(!is_sha256_hex(&format!("g{}", &empty[1..])));

    assert_eq!(SPECIFICATION_MANIFEST_VERSION, 2);
    let single = specification_manifest_sha256(
        "Spec.specs",
        &BTreeMap::from([("Spec".to_owned(), sha256_bytes(b"-- spec\n"))]),
    )
    .unwrap();
    assert_eq!(single, "546663c89af02b9e993aaef39b1ba77b29fb913d80b38c27b4da1d09a3fe1e78");

    let ab = BTreeMap::from([("A".to_owned(), "1".repeat(64)), ("B".to_owned(), "2".repeat(64))]);
    let ba = BTreeMap::from([("B".to_owned(), "2".repeat(64)), ("A".to_owned(), "1".repeat(64))]);
    let d_ab = specification_manifest_sha256("Spec.p", &ab).unwrap();
    assert_eq!(d_ab, specification_manifest_sha256("Spec.p", &ba).unwrap());
    assert_ne!(d_ab, specification_manifest_sha256("Spec.q", &ab).unwrap());

    // Distinct key/value splits do not collide under JSON framing.
    let split_a = BTreeMap::from([("ab".to_owned(), "c".repeat(64))]);
    let split_b = BTreeMap::from([("a".to_owned(), "bc".repeat(32))]);
    assert_ne!(
        specification_manifest_sha256("Spec.p", &split_a).unwrap(),
        specification_manifest_sha256("Spec.p", &split_b).unwrap()
    );
    assert_ne!(
        specification_manifest_sha256("Spec.p", &BTreeMap::new()).unwrap(),
        specification_manifest_sha256("Spec.p", &split_a).unwrap()
    );
}

#[test]
fn failure_preserves_exit_codes_reasons_equality_display_and_unwritable_flags() {
    let pol = Failure::policy("audit", "rejected");
    assert_eq!((pol.code, pol.phase.as_str(), pol.message.as_str()), (1, "audit", "rejected"));
    assert_eq!(pol.to_string(), "rejected");
    assert!(pol.reason.is_none());
    assert!(!pol.is_unwritable_io_error());

    let with_reason = pol.clone().with_reason("heartbeat_limit_exceeded");
    assert_eq!(with_reason.reason.as_deref(), Some("heartbeat_limit_exceeded"));
    assert_ne!(with_reason, pol);

    let custom = Failure::new(9, "custom", "nine");
    assert_eq!((custom.code, custom.phase.as_str()), (9, "custom"));

    let ro_flag = Failure::operational_io_kind("cache", "ro", io::ErrorKind::Other, true);
    assert!(ro_flag.is_unwritable_io_error());
    assert_eq!(ro_flag, Failure::operational("cache", "ro"));

    let ro_kind =
        Failure::operational_io_kind("cache", "erofs", io::ErrorKind::ReadOnlyFilesystem, false);
    assert!(ro_kind.is_unwritable_io_error());

    let denied =
        Failure::operational_io_kind("cache", "eacces", io::ErrorKind::PermissionDenied, false);
    assert!(denied.is_unwritable_io_error());

    let not_found = Failure::operational_io_kind("cache", "enoent", io::ErrorKind::NotFound, false);
    assert!(!not_found.is_unwritable_io_error());
}
