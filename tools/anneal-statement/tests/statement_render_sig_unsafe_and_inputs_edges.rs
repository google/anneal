// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering `render_statement_markdown` multi-kernel
//! metadata branches, `contract_is_unsafe` precedence, and leading qualifier
//! scanning in `signature_is_unsafe`.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    ProvenanceLabel, RenderInputs, VerificationStatement, build_statement,
    render_statement_markdown, schema::ExpandedContract, sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-render-sig-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().unwrap().join(p);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn base_statement(dir: &Path) -> VerificationStatement {
    let raw: Value =
        serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let mut insp: Value =
        serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha256_hex(&raw_bytes)));
    let rp = dir.join("receipt.json");
    let ip = dir.join("inspect.json");
    fs::write(&rp, raw_bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    let inputs = RenderInputs {
        receipt_path: rp,
        inspect_json_path: Some(ip),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    };
    build_statement(&inputs).unwrap()
}

fn contract_with_sig(sig: Option<&str>) -> ExpandedContract {
    ExpandedContract {
        identity: "crate::target_fn".to_owned(),
        normative_verified: Some(true),
        is_unsafe: None,
        signature: sig.map(str::to_owned),
        safety_pre: None,
        behavior_pre: None,
        post_return: None,
        max_steps: None,
        terminates: false,
        no_unwind: false,
        no_abort: false,
        require_inhabited: false,
    }
}

fn render_single_contract(base: &VerificationStatement, contract: ExpandedContract) -> String {
    let mut stmt = base.clone();
    stmt.field_provenance
        .insert("claim.expanded_contracts".to_owned(), ProvenanceLabel::SidecarBound);
    stmt.claim.expanded_contracts = vec![contract];
    render_statement_markdown(&stmt)
}

#[test]
fn render_multi_kernel_metadata_and_contract_safety_precedence() {
    let tmp = TempDir::new("meta");
    let base = base_statement(&tmp.0);

    // Skipped kernels alone count as multi-kernel metadata, so 0 passed
    // kernels must render "0 replay kernels passed" instead of "single-kernel".
    let mut skipped_only = base.clone();
    skipped_only.trusted_base.audit_mode = None;
    skipped_only.trusted_base.paranoid_quorum = None;
    skipped_only.trusted_base.kernels_passed.clear();
    skipped_only.trusted_base.kernels_skipped = vec!["lean4-alt".to_owned()];
    let md_skipped = render_statement_markdown(&skipped_only);
    assert!(
        md_skipped.contains("`none recorded` (0 replay kernels passed;")
            && md_skipped.contains("; skipped=`lean4-alt`)")
            && !md_skipped.contains("single-kernel"),
        "unexpected skipped-only kernel line:\n{md_skipped}"
    );

    let mut audit_only = base.clone();
    audit_only.trusted_base.audit_mode = Some("custom".to_owned());
    audit_only.trusted_base.paranoid_quorum = None;
    audit_only.trusted_base.kernels_passed.clear();
    audit_only.trusted_base.kernels_skipped.clear();
    let md_audit = render_statement_markdown(&audit_only);
    assert!(
        md_audit.contains("`none recorded` (0 replay kernels passed;")
            && !md_audit.contains("single-kernel"),
        "unexpected audit-only kernel line:\n{md_audit}"
    );

    let mut single_passed = base.clone();
    single_passed.trusted_base.audit_mode = None;
    single_passed.trusted_base.paranoid_quorum = None;
    single_passed.trusted_base.kernels_passed = vec!["lean4".to_owned()];
    single_passed.trusted_base.kernels_skipped.clear();
    let md_single = render_statement_markdown(&single_passed);
    assert!(
        md_single.contains("`lean4` (single-kernel;")
            && !md_single.contains("0 replay kernels passed"),
        "unexpected single-passed kernel line:\n{md_single}"
    );

    let mut plain_none = single_passed;
    plain_none.trusted_base.kernels_passed.clear();
    let md_plain = render_statement_markdown(&plain_none);
    assert!(
        md_plain.contains("`none recorded` (single-kernel;")
            && !md_plain.contains("0 replay kernels passed"),
        "unexpected plain-none kernel line:\n{md_plain}"
    );

    // Non-trivial `safety_pre` overrides `is_unsafe: Some(false)`.
    let mut c_safety_pre = contract_with_sig(Some("fn f()"));
    c_safety_pre.is_unsafe = Some(false);
    c_safety_pre.safety_pre = Some("x > 0".to_owned());
    let md_pre = render_single_contract(&base, c_safety_pre);
    assert!(
        md_pre.contains("Caller safety precondition")
            && md_pre.contains("Recorded non-normative safety precondition")
            && !md_pre.contains("Qualified UB-freedom guarantee")
            && !md_pre.contains("Unconditional guarantee"),
        "expected safety_pre to force unsafe rendering:\n{md_pre}"
    );

    // Normative `is_unsafe: Some(false)` beats `unsafe` text in `signature`.
    let mut c_safe = contract_with_sig(Some("unsafe fn f()"));
    c_safe.is_unsafe = Some(false);
    let md_safe = render_single_contract(&base, c_safe);
    assert!(
        md_safe.contains("Qualified UB-freedom guarantee")
            && !md_safe.contains("Caller safety precondition"),
        "expected normative is_unsafe=false to override signature:\n{md_safe}"
    );

    let mut c_norm_unsafe = contract_with_sig(None);
    c_norm_unsafe.is_unsafe = Some(true);
    let md_norm_unsafe = render_single_contract(&base, c_norm_unsafe);
    assert!(
        md_norm_unsafe.contains("Caller safety precondition")
            && !md_norm_unsafe.contains("Normative safety qualifier not recorded"),
        "expected normative is_unsafe=true rendering:\n{md_norm_unsafe}"
    );

    let md_unknown = render_single_contract(&base, contract_with_sig(None));
    assert!(
        md_unknown.contains("Normative safety qualifier not recorded")
            && !md_unknown.contains("Caller safety precondition")
            && !md_unknown.contains("Unconditional guarantee"),
        "expected unknown safety qualifier fallback:\n{md_unknown}"
    );
}

#[test]
fn render_signature_is_unsafe_leading_qualifiers_and_ident_boundaries() {
    let tmp = TempDir::new("qual");
    let base = base_statement(&tmp.0);

    let unsafe_sigs = [
        "unsafe fn f()",
        "  \tconst async default unsafe fn f()",
        "const unsafe fn f()",
        "async unsafe fn f()",
        "default unsafe fn f()",
        "  \nunsafe   fn f()",
    ];
    for sig in unsafe_sigs {
        let md = render_single_contract(&base, contract_with_sig(Some(sig)));
        assert!(
            md.contains("Caller safety precondition")
                && !md.contains("Normative safety qualifier not recorded")
                && !md.contains("Unconditional guarantee"),
            "signature {sig:?} should render as unsafe:\n{md}"
        );
    }

    let non_unsafe_sigs = [
        "",
        "   \t\n ",
        "fn f()",
        "const fn f()",
        "unsafe",
        "unsafe   ",
        "unsafe_helper fn f()",
        "_unsafe fn f()",
        "123 unsafe fn f()",
        "!unsafe fn f()",
        "foo_0 unsafe fn f()",
        "fn_foo()",
        "unsafe fn_foo()",
        "unsafe _fn()",
    ];
    for sig in non_unsafe_sigs {
        let md = render_single_contract(&base, contract_with_sig(Some(sig)));
        assert!(
            md.contains("Normative safety qualifier not recorded")
                && !md.contains("Caller safety precondition")
                && !md.contains("Unconditional guarantee"),
            "signature {sig:?} should render as unknown safety:\n{md}"
        );
    }
}

#[test]
fn render_signature_is_unsafe_pub_visibility_and_extern_abi_edges() {
    let tmp = TempDir::new("pubext");
    let base = base_statement(&tmp.0);

    // Includes no-space `pub(crate)unsafe` and nested `pub((a))` so skipping
    // the post-`)` `continue` or miscounting paren depth breaks parsing.
    let unsafe_sigs = [
        "pub unsafe fn f()",
        "pub   unsafe fn f()",
        "pub(crate) unsafe fn f()",
        "pub(crate)unsafe fn f()",
        "pub ( in crate::foo ) unsafe fn f()",
        "pub((a)) unsafe fn f()",
        "pub(in crate::(a)) unsafe fn f()",
        "extern unsafe fn f()",
        "extern   unsafe fn f()",
        "extern \"C\" unsafe fn f()",
        "extern\"C\" unsafe fn f()",
        "extern\"C\"unsafe fn f()",
        "extern \"C\\\"-unwind\" unsafe fn f()",
        "extern \"\\\\\" unsafe fn f()",
        "pub(crate) const async default extern \"C\" unsafe fn f()",
    ];
    for sig in unsafe_sigs {
        let md = render_single_contract(&base, contract_with_sig(Some(sig)));
        assert!(
            md.contains("Caller safety precondition")
                && !md.contains("Normative safety qualifier not recorded"),
            "signature {sig:?} should render as unsafe:\n{md}"
        );
    }

    let non_unsafe_sigs = [
        "pub(crate) fn f()",
        "pub",
        "pub   ",
        "pub()",
        "pub(crate",
        "pub((a) unsafe fn f()",
        "pub(crate) _bad unsafe fn f()",
        "pub unsafe",
        "extern",
        "extern   ",
        "extern \"C",
        "extern \"C\\",
        "extern \"C\" fn f()",
        "extern \"C\" _bad unsafe fn f()",
    ];
    for sig in non_unsafe_sigs {
        let md = render_single_contract(&base, contract_with_sig(Some(sig)));
        assert!(
            md.contains("Normative safety qualifier not recorded")
                && !md.contains("Caller safety precondition"),
            "signature {sig:?} should render as unknown safety:\n{md}"
        );
    }
}
