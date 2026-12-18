// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    io,
};

use cargo_anneal::core::{
    Failure, ImportEdge, ModuleArtifacts, OLEAN_V2_MAGIC, SanitizedBlock, SanitizedInline,
    digest_to_hex, escape_gfm_cell, format_fenced_code_block, format_gfm_code_cell,
    identifiers::is_feature_name,
    is_clean_relative_path, is_dangerous_unicode, is_lean_ident, is_sha256_hex,
    sanitize::{format_gfm_code_span, sanitize_inline_string},
    sha256_bytes, topo_sort_modules, validate_olean_v2_header,
};

#[test]
fn core_identifiers_olean_artifacts_import_edge_and_topo_sort() {
    validate_olean_v2_header(OLEAN_V2_MAGIC, "exact.olean", "phase-a").unwrap();
    validate_olean_v2_header(b"olean\x02\x00\xff", "long.olean", "phase-a").unwrap();

    for len in 0..OLEAN_V2_MAGIC.len() {
        let err = validate_olean_v2_header(&b"olean\x02"[..len], "t.olean", "door1").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "door1"), "len={len}: {err}");
        assert!(err.message.contains("truncated header"), "len={len}: {err}");
    }
    for bad in [&b"olean\x03"[..], b"oleam\x02", b"olean\x01", b"badmag"] {
        let err = validate_olean_v2_header(bad, "bad.olean", "door1").unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (2, "door1"), "{bad:?}: {err}");
        assert!(err.message.contains("unsupported or malformed .olean header"), "{err}");
    }

    let missing_olean =
        BTreeMap::from([("olean.server", "M.olean.server".to_owned()), ("ir", "M.ir".to_owned())]);
    let err = ModuleArtifacts::from_available(&missing_olean, "stage", || "no .olean".into())
        .unwrap_err();
    assert_eq!((err.code, err.phase.as_str(), err.message.as_str()), (2, "stage", "no .olean"));

    let full = BTreeMap::from([
        ("ir", "M.ir".to_owned()),
        ("extra", "M.extra".to_owned()),
        ("olean.private", "M.olean.private".to_owned()),
        ("ir.sig", "M.ir.sig".to_owned()),
        ("olean", "M.olean".to_owned()),
        ("olean.server", "M.olean.server".to_owned()),
    ]);
    let arts = ModuleArtifacts::from_available(&full, "stage", || "unreachable".into()).unwrap();
    assert_eq!(arts.olean_parts, vec!["M.olean", "M.olean.server", "M.olean.private"]);
    assert_eq!(arts.ir_parts, vec!["M.ir.sig", "M.ir"]);
    assert_eq!(arts.to_wire(), [&arts.olean_parts[..], &arts.ir_parts[..]]);

    let sparse = BTreeMap::from([
        ("olean", "S.olean".to_owned()),
        ("olean.private", "S.olean.private".to_owned()),
        ("ir", "S.ir".to_owned()),
    ]);
    let s_arts =
        ModuleArtifacts::from_available(&sparse, "stage", || "unreachable".into()).unwrap();
    assert_eq!(s_arts.olean_parts, vec!["S.olean", "S.olean.private"]);
    assert_eq!(s_arts.ir_parts, vec!["S.ir"]);

    let edge_json = r#"{"module":"Init.Core","importAll":false,"isExported":true,"isMeta":true}"#;
    let edge: ImportEdge = serde_json::from_str(edge_json).unwrap();
    assert_eq!(
        edge,
        ImportEdge {
            module: "Init.Core".into(),
            import_all: false,
            is_exported: true,
            is_meta: true
        }
    );
    assert_eq!(serde_json::to_string(&edge).unwrap(), edge_json);
    assert!(
        serde_json::from_str::<ImportEdge>(
            r#"{"module":"M","importAll":false,"isExported":true,"isMeta":false,"x":1}"#,
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<ImportEdge>(r#"{"module":"M","importAll":false,"isExported":true}"#)
            .is_err()
    );

    for good in ["A", "z", "Foo_Bar0", "a_1"] {
        assert!(is_lean_ident(good), "{good}");
    }
    for bad in ["", "0a", "_a", "a-b", "a.b", "a?", "α"] {
        assert!(!is_lean_ident(bad), "{bad}");
    }
    for good in ["a", "asm_1", "cfg0_x"] {
        assert!(is_feature_name(good), "{good}");
    }
    for bad in ["", "Foo", "aB", "0a", "_a", "a-b", "a,b", "*", "α"] {
        assert!(!is_feature_name(bad), "{bad}");
    }
    for good in ["a", "a/b/c.lean"] {
        assert!(is_clean_relative_path(good), "{good}");
    }
    for bad in ["", "/abs", ".", "..", "./a", "a/../b"] {
        assert!(!is_clean_relative_path(bad), "{bad}");
    }

    let mk_edge = |m: &str| ImportEdge {
        module: m.into(),
        import_all: false,
        is_exported: true,
        is_meta: false,
    };
    assert!(topo_sort_modules(BTreeSet::new(), &BTreeMap::new(), "cycle").unwrap().is_empty());

    // Snapshot ready layers sorted so unlocked `A` sorts after `Z`.
    let layer_map = BTreeMap::from([
        ("A".into(), vec![mk_edge("B")]),
        ("B".into(), vec![]),
        ("Z".into(), vec![mk_edge("External")]),
    ]);
    let pending: BTreeSet<String> = ["A", "B", "Z"].into_iter().map(str::to_owned).collect();
    assert_eq!(topo_sort_modules(pending, &layer_map, "cycle").unwrap(), vec!["B", "Z", "A"]);

    let diamond = BTreeMap::from([
        ("Top".into(), vec![mk_edge("L"), mk_edge("R")]),
        ("L".into(), vec![mk_edge("Base")]),
        ("R".into(), vec![mk_edge("Base")]),
        ("Base".into(), vec![]),
    ]);
    let d_set: BTreeSet<String> =
        ["Top", "L", "R", "Base"].into_iter().map(str::to_owned).collect();
    assert_eq!(topo_sort_modules(d_set, &diamond, "cycle").unwrap(), vec!["Base", "L", "R", "Top"]);

    for (label, edges) in [
        ("self", vec![("A", vec!["A"])]),
        ("two", vec![("A", vec!["B"]), ("B", vec!["A"])]),
        ("three", vec![("A", vec!["B"]), ("B", vec!["C"]), ("C", vec!["A"])]),
    ] {
        let map: BTreeMap<String, Vec<ImportEdge>> = edges
            .iter()
            .map(|(k, ds)| ((*k).into(), ds.iter().map(|d| mk_edge(d)).collect()))
            .collect();
        let set: BTreeSet<String> = map.keys().cloned().collect();
        let err = topo_sort_modules(set, &map, "import cycle detected").unwrap_err();
        assert_eq!(
            (err.code, err.phase.as_str(), err.message.as_str()),
            (1, "preflight", "import cycle detected"),
            "{label}"
        );
    }
}

#[test]
fn core_sanitize_unicode_boundaries_inline_block_and_gfm_formatting() {
    let dangerous_ranges: [(u32, u32); 27] = [
        (0x0000, 0x001F),
        (0x007F, 0x009F),
        (0x00AD, 0x00AD),
        (0x034F, 0x034F),
        (0x0600, 0x0605),
        (0x061C, 0x061C),
        (0x06DD, 0x06DD),
        (0x070F, 0x070F),
        (0x0890, 0x0891),
        (0x08E2, 0x08E2),
        (0x115F, 0x1160),
        (0x180E, 0x180E),
        (0x200B, 0x200F),
        (0x2028, 0x202E),
        (0x2060, 0x206F),
        (0x3164, 0x3164),
        (0xFE00, 0xFE0F),
        (0xFEFF, 0xFEFF),
        (0xFFA0, 0xFFA0),
        (0xFFF9, 0xFFFB),
        (0x110BD, 0x110BD),
        (0x110CD, 0x110CD),
        (0x13430, 0x1343F),
        (0x1BCA0, 0x1BCA3),
        (0x1D173, 0x1D17A),
        (0xE0000, 0xE007F),
        (0xE0100, 0xE01EF),
    ];
    for (lo, hi) in dangerous_ranges {
        for cp in [lo, hi] {
            let ch = char::from_u32(cp).unwrap();
            assert!(is_dangerous_unicode(ch), "U+{cp:04X} must be dangerous");
        }
        if lo > 0
            && let Some(prev) = char::from_u32(lo - 1)
        {
            assert!(!is_dangerous_unicode(prev), "U+{:04X} must be safe", lo - 1);
        }
        if let Some(next) = char::from_u32(hi + 1) {
            assert!(!is_dangerous_unicode(next), "U+{:04X} must be safe", hi + 1);
        }
    }

    let raw = "ok\n\r\t\u{0000}\u{007F}\u{202E}\u{E0001} αß";
    assert_eq!(
        SanitizedInline(raw).to_string(),
        "ok\\n\\r\\t\\u{0000}\\u{007F}\\u{202E}\\u{E0001} αß"
    );
    assert_eq!(sanitize_inline_string(raw), SanitizedInline(raw).to_string());

    assert_eq!(SanitizedBlock("").to_string(), "  | ");
    assert_eq!(
        SanitizedBlock("a\r\nb\rc\nd\te\u{202E}f").to_string(),
        "  | a\n  | b\n  | c\n  | d\\te\\u{202E}f"
    );

    assert_eq!(
        escape_gfm_cell("a\\|b`*_~<>[]&\r\t\n\u{001B}."),
        "a\\\\\\|b\\`\\*\\_\\~\\<\\>\\[\\]\\&\\r\\t\\n\\u{001B}."
    );
    assert_eq!(escape_gfm_cell("(plain: 1+2=3)"), "(plain: 1+2=3)");

    assert_eq!(format_gfm_code_span(""), "<code></code>");
    assert_eq!(format_gfm_code_span("`a"), "`` `a ``");
    assert_eq!(format_gfm_code_span("a`"), "`` a` ``");
    assert_eq!(format_gfm_code_span(" a "), "`  a  `");
    assert_eq!(format_gfm_code_span("   "), "`   `");
    assert_eq!(format_gfm_code_span("a|b"), "`a|b`");
    assert_eq!(format_gfm_code_span(r"a\|b"), r"`a\|b`");

    assert_eq!(format_gfm_code_cell(""), "<code></code>");
    assert_eq!(format_gfm_code_cell("`a"), "`` `a ``");
    assert_eq!(format_gfm_code_cell("a`"), "`` a` ``");
    assert_eq!(format_gfm_code_cell(" a "), "`  a  `");
    assert_eq!(format_gfm_code_cell("   "), "`   `");
    assert_eq!(format_gfm_code_cell("a|b"), r"`a\|b`");
    assert_eq!(format_gfm_code_cell(r"a\\|b"), r"`a\\\|b`");
    assert_eq!(format_gfm_code_cell(r"a\\\\|b"), r"`a\\\\\|b`");
    assert_eq!(
        format_gfm_code_cell(r"&<>\|`*_~[]\|"),
        "<code>&amp;&lt;&gt;&#92;&#124;&#96;&#42;&#95;&#126;&#91;&#93;&#92;&#124;</code>"
    );

    assert_eq!(format_fenced_code_block("txt", "a"), "```txt\na\n```");
    assert_eq!(format_fenced_code_block("txt", "a\n"), "```txt\na\n```");
    assert_eq!(
        format_fenced_code_block("rs`\n\u{001B}", "a\r\nb\r\tc\u{001B}```d"),
        "````rs\\n\\u{001B}\na\nb\\u{000D}\tc\\u{001B}```d\n````"
    );
}

#[test]
fn core_digest_and_failure_error_invariants() {
    assert_eq!(digest_to_hex(&[]), "");
    assert_eq!(digest_to_hex(&[0x00, 0x0f, 0xff]), "000fff");
    let empty_sha = sha256_bytes(b"");
    assert_eq!(empty_sha, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert!(is_sha256_hex(&empty_sha));
    assert!(is_sha256_hex(&empty_sha.to_ascii_uppercase()));
    assert!(!is_sha256_hex(&empty_sha[..63]));
    assert!(!is_sha256_hex(&format!("{empty_sha}0")));
    assert!(!is_sha256_hex(&format!("{}g", &empty_sha[..63])));
    assert!(!is_sha256_hex(&format!("{}G", &empty_sha[..63])));

    let custom = Failure::new(7, "p", "msg");
    assert_eq!((custom.code, custom.phase.as_str(), custom.message.as_str()), (7, "p", "msg"));
    assert_eq!(custom.reason, None);
    assert_eq!(custom.to_string(), "msg");
    assert!(!custom.is_unwritable_io_error());

    let pol = Failure::policy("p", "m");
    let op = Failure::operational("p", "m");
    let reasoned = pol.clone().with_reason("r");
    assert_eq!((pol.code, op.code), (1, 2));
    assert_eq!(reasoned.reason.as_deref(), Some("r"));
    assert_ne!(pol, op);
    assert_ne!(pol, reasoned);
    assert_ne!(pol, Failure::policy("q", "m"));
    assert_ne!(pol, Failure::policy("p", "n"));

    let ro_flag = Failure::operational_io_kind("p", "m", io::ErrorKind::NotFound, true);
    let perm = Failure::operational_io_kind("p", "m", io::ErrorKind::PermissionDenied, false);
    let rofs = Failure::operational_io_kind("p", "m", io::ErrorKind::ReadOnlyFilesystem, false);
    let other = Failure::operational_io_kind("p", "m", io::ErrorKind::NotFound, false);
    assert!(ro_flag.is_unwritable_io_error());
    assert!(perm.is_unwritable_io_error());
    assert!(rofs.is_unwritable_io_error());
    assert!(!other.is_unwritable_io_error());
    assert_eq!(ro_flag, op);
    assert_eq!(other, op);
}
