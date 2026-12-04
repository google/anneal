// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! 1-page Markdown and JSON renderers for `anneal-verification-statement/1`
//! and `anneal-verification-statement-diff/1`.

use std::fmt::Write as _;

use crate::{
    inputs::{is_internal_proof_hint_decl, is_nontrivial_post_return},
    schema::{
        DiffSeverity, ExpandedContract, HorizonRecord, InspectSource, ProvenanceLabel,
        ScrutinyLevel, StatementDiff, VerificationStatement,
    },
};

fn sanitize_inline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' | '\r' | '\t' => out.push(' '),
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

fn sanitize_table_cell(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '|' => out.push_str("\\|"),
            '\n' | '\r' | '\t' => out.push(' '),
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

fn max_backtick_run(s: &str) -> usize {
    let mut best = 0usize;
    let mut cur = 0usize;
    for b in s.bytes() {
        if b == b'`' {
            cur += 1;
            best = best.max(cur);
        } else {
            cur = 0;
        }
    }
    best
}

fn wrap_code_span(clean: &str) -> String {
    let fence_len = max_backtick_run(clean) + 1;
    let fence = "`".repeat(fence_len);
    let needs_pad = clean.starts_with('`') || clean.ends_with('`');
    if needs_pad { format!("{fence} {clean} {fence}") } else { format!("{fence}{clean}{fence}") }
}

/// Format an untrusted inline string safely as a Markdown code span outside
/// tables (preserves `|` verbatim so Rust closures like `ensures(|ret| ...)`
/// are not corrupted by literal backslashes).
fn format_inline_code(s: &str) -> String {
    wrap_code_span(&sanitize_inline(s))
}

/// Format an untrusted inline string safely as a Markdown code span inside a
/// GFM table cell (escapes `|` as `\|` so it cannot split table columns).
fn format_table_code(s: &str) -> String {
    wrap_code_span(&sanitize_table_cell(s))
}

/// Format a fenced code block using a fence strictly longer than any backtick
/// run in `body`.
fn format_fenced_block(lang: &str, body: &str) -> String {
    let clean: String = body.chars().filter(|c| *c == '\n' || !c.is_control()).collect();
    let fence_len = max_backtick_run(&clean).max(2) + 1;
    let fence = "`".repeat(fence_len);
    format!("{fence}{lang}\n{clean}\n{fence}\n")
}

fn short_sha(s: &str) -> String {
    s.chars().take(12).collect()
}

fn prov_badge(stmt: &VerificationStatement, key: &str, fallback: ProvenanceLabel) -> &'static str {
    let label = stmt.field_provenance.get(key).copied().unwrap_or(fallback);
    if stmt.inspect_source == InspectSource::Supplied {
        match label {
            ProvenanceLabel::Receipt | ProvenanceLabel::ReceiptRaw => {
                ProvenanceLabel::ReceiptSupplied.markdown_badge()
            }
            other => other.markdown_badge(),
        }
    } else {
        label.markdown_badge()
    }
}

/// Render a compact, 1-page GitHub-Flavored Markdown verification statement
/// with explicit per-field provenance labels.
pub fn render_statement_markdown(stmt: &VerificationStatement) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "# Anneal Verification Statement");
    let _ = writeln!(out);
    let taint_tag = if stmt.tainted { " | **Status:** **TAINTED**" } else { "" };
    let _ = writeln!(
        out,
        "**Schema:** {} | **Statement SHA-256:** {} | **Inspect:** {} | **Scrutiny:** {} {}{taint_tag}",
        format_inline_code(&stmt.schema),
        format_inline_code(&short_sha(&stmt.statement_sha256)),
        format_inline_code(stmt.inspect_source.as_str()),
        format_inline_code(stmt.scrutiny.as_str()),
        prov_badge(stmt, "scrutiny", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "> Provenance legend: `[receipt]` = live `cargo anneal inspect`; `[receipt-raw]` = raw receipt field not echoed by `inspect`; `[receipt-supplied — NOT live-verified]` = pre-captured `--inspect-json` cross-checked against raw receipt; `[sidecar-bound]` = file digest matched receipt; `[sidecar-unbound — NOT receipt-verified]` = informational only, NOT verified by the receipt."
    );
    let _ = writeln!(out);

    if stmt.inspect_source == InspectSource::Supplied {
        let _ = writeln!(
            out,
            "> [!WARNING]\n\
             > **Supplied `--inspect-json` input (NOT live-verified):** `cargo-anneal`\n\
             > was not executed live; inspect JSON was cross-checked against the raw\n\
             > receipt for internal consistency only. Run without `--inspect-json` for\n\
             > live `cargo anneal inspect` validation."
        );
        let _ = writeln!(out);
    }

    // Surface assurance qualifications, bounded/unknown horizon, taint, or
    // deferred obligations prominently at the top.
    let restricted_horizon = stmt.claim.horizon.as_ref().filter(|h| h.is_restricted());
    if stmt.tainted
        || !stmt.assumptions.deferred.is_empty()
        || restricted_horizon.is_some()
        || !stmt.claim.qualification_tags.is_empty()
    {
        let _ = writeln!(out, "> [!WARNING]");
        if !stmt.claim.qualification_tags.is_empty() {
            let _ = writeln!(
                out,
                "> **Qualified assurance (`[QUALIFIED]`)** {}: {}",
                prov_badge(stmt, "claim.qualification_tags", ProvenanceLabel::Receipt),
                format_code_list(&stmt.claim.qualification_tags, "none")
            );
        }
        if let Some(h) = restricted_horizon {
            let desc = match h {
                HorizonRecord::Bounded { k } => format!("bounded (k={k})"),
                HorizonRecord::Unknown { raw_kind } => format!("unknown ({raw_kind})"),
                HorizonRecord::Unbounded => "unbounded".to_owned(),
            };
            let _ = writeln!(
                out,
                "> **Verification horizon is restricted ({})** {}: claims hold only within this recorded horizon, NOT unconditionally.",
                format_inline_code(&desc),
                prov_badge(stmt, "claim.horizon", ProvenanceLabel::Receipt)
            );
        }
        if stmt.tainted {
            let scrutiny_note = if stmt.scrutiny == ScrutinyLevel::SorryDependent {
                "scrutiny downgraded to `sorry-dependent` (proof depends on `sorryAx`)"
            } else {
                "scrutiny capped at `kernel-checked`"
            };
            let _ = writeln!(
                out,
                "> **Receipt is TAINTED** ({scrutiny_note}) {}: {}",
                prov_badge(stmt, "assumptions.taint_reasons", ProvenanceLabel::Receipt),
                format_code_list(&stmt.assumptions.taint_reasons, "none")
            );
        }
        if !stmt.assumptions.deferred.is_empty() {
            let _ = writeln!(
                out,
                "> **Deferred obligations present** {}: {}",
                prov_badge(stmt, "assumptions.deferred", ProvenanceLabel::Receipt),
                format_code_list(&stmt.assumptions.deferred, "none")
            );
        }
        let _ = writeln!(out);
    }

    // Flag specs longer than the Rust code they cover right near the top.
    if !stmt.claim.spec_bloat_warnings.is_empty() {
        let _ = writeln!(out, "> [!WARNING]");
        let _ = writeln!(
            out,
            "> **Specification longer than covered Rust code** {}:",
            prov_badge(stmt, "claim.spec_bloat_warnings", ProvenanceLabel::SidecarBound)
        );
        for w in &stmt.claim.spec_bloat_warnings {
            let item_label = match &w.context {
                Some(ctx) => format!("({ctx})::{}", w.item_name),
                None => w.item_name.clone(),
            };
            let _ = writeln!(
                out,
                "> - {}: {} specification ({} lines) is longer than the Rust code it covers ({} lines)",
                format_inline_code(&w.source_path),
                format_inline_code(&item_label),
                w.spec_lines,
                w.rust_code_lines
            );
        }
        let _ = writeln!(out);
    }

    // Compact 1-page summary table.
    let _ = writeln!(out, "## Summary");
    let _ = writeln!(out);
    let _ = writeln!(out, "| Section | Field | Value | Provenance |");
    let _ = writeln!(out, "| :--- | :--- | :--- | :--- |");
    let _ = writeln!(
        out,
        "| Subject | Crate / Scope | {} ({} — {} item(s), {} source(s)) | {} |",
        format_table_code(&stmt.subject.crate_name),
        format_table_code(&stmt.subject.scope_kind),
        stmt.subject.items.len(),
        stmt.subject.source_digests.len(),
        prov_badge(stmt, "subject.crate_name", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(
        out,
        "| Subject | Receipt SHA-256 | {} | {} |",
        format_table_code(&stmt.subject.receipt_sha256),
        prov_badge(stmt, "subject.receipt_sha256", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(
        out,
        "| Claim | Kind(s) | {} | {} |",
        format_table_code(&stmt.claim.kinds.join(", ")),
        prov_badge(stmt, "claim.kinds", ProvenanceLabel::Receipt)
    );
    if !stmt.claim.non_normative_kinds.is_empty() {
        let _ = writeln!(
            out,
            "| Claim | Non-Normative Kind(s) | {} | {} |",
            format_table_code(&stmt.claim.non_normative_kinds.join(", ")),
            prov_badge(stmt, "claim.non_normative_kinds", ProvenanceLabel::SidecarUnbound)
        );
    }
    if let Some(h) = &stmt.claim.horizon {
        let _ = writeln!(
            out,
            "| Claim | Horizon | {} | {} |",
            format_table_code(&h.format_summary()),
            prov_badge(stmt, "claim.horizon", ProvenanceLabel::Receipt)
        );
    }
    let _ = writeln!(
        out,
        "| Claim | Theorem / Root | {} ({}) | {} |",
        format_table_code(&stmt.claim.theorem),
        format_table_code(&stmt.claim.canonical_root),
        prov_badge(stmt, "claim.theorem", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(
        out,
        "| Semantics | MIR Profile | {} (version {}) | {} |",
        format_table_code(&stmt.semantics.profile_id),
        format_table_code(
            &stmt
                .semantics
                .mir_profile_version
                .map_or_else(|| "unknown".to_owned(), |v| v.to_string())
        ),
        prov_badge(stmt, "semantics.mir_profile_version", ProvenanceLabel::Receipt)
    );
    if let Some(pc_sha) = &stmt.semantics.profile_card_sha256 {
        let declared_note = stmt
            .semantics
            .profile_card_declared_hash
            .as_deref()
            .map(|h| format!(" (declared content hash: {})", format_table_code(&short_sha(h))))
            .unwrap_or_default();
        let _ = writeln!(
            out,
            "| Semantics | Profile Card SHA-256 | {}{declared_note} | {} |",
            format_table_code(pc_sha),
            prov_badge(stmt, "semantics.profile_card_sha256", ProvenanceLabel::SidecarUnbound)
        );
    }
    let corr_desc = if stmt.semantics.correspondence_applicable {
        let qual_tag = stmt
            .semantics
            .correspondence_qualifiers
            .as_ref()
            .filter(|q| q.is_qualified())
            .map(|q| format!("; qualified: {}", format_table_code(&q.format_summary())))
            .unwrap_or_default();
        let rel_tag = stmt
            .semantics
            .correspondence_model_system_relation
            .as_ref()
            .map(|r| format!("; relation: {}", format_table_code(&r.format_summary())))
            .unwrap_or_default();
        format!(
            "applicable ({} / provenance {}{qual_tag}{rel_tag})",
            format_table_code(
                stmt.semantics.correspondence_claim_kind.as_deref().unwrap_or("unspecified")
            ),
            format_table_code(&short_sha(&stmt.semantics.correspondence_provenance_sha256))
        )
    } else {
        format!(
            "inapplicable ({})",
            format_table_code(
                stmt.semantics
                    .correspondence_inapplicable_reason
                    .as_deref()
                    .unwrap_or("undisclosed")
            )
        )
    };
    let _ = writeln!(
        out,
        "| Semantics | Correspondence | {corr_desc} | {} |",
        prov_badge(stmt, "semantics.correspondence_applicable", ProvenanceLabel::Receipt)
    );
    let kernels = if stmt.trusted_base.kernels_passed.is_empty() {
        "none recorded".to_owned()
    } else {
        stmt.trusted_base.kernels_passed.join(", ")
    };
    let is_ndjson_comparator = stmt.trusted_base.audit_mode.as_deref() == Some("ndjson_comparator");
    let has_multi_kernel_meta = stmt.trusted_base.audit_mode.is_some()
        || stmt.trusted_base.paranoid_quorum.is_some()
        || !stmt.trusted_base.kernels_passed.is_empty()
        || !stmt.trusted_base.kernels_skipped.is_empty();
    let quorum = match stmt.trusted_base.paranoid_quorum {
        Some(true) if is_ndjson_comparator && stmt.trusted_base.kernels_passed.len() >= 2 => {
            "quorum passed"
        }
        Some(true) if stmt.trusted_base.kernels_passed.is_empty() => "0 replay kernels passed",
        Some(true) => "paranoid flag set (requires ndjson_comparator + >=2 kernels for quorum)",
        Some(false) if stmt.trusted_base.kernels_passed.is_empty() => "0 replay kernels passed",
        Some(false) if !is_ndjson_comparator => "single-kernel (paranoid quorum not enabled)",
        Some(false) => "paranoid quorum disabled",
        None if is_ndjson_comparator && stmt.trusted_base.kernels_passed.len() >= 2 => {
            ">=2 kernels passed (no paranoid flag)"
        }
        None if has_multi_kernel_meta && stmt.trusted_base.kernels_passed.is_empty() => {
            "0 replay kernels passed"
        }
        None => "single-kernel",
    };
    let skipped_note = if stmt.trusted_base.kernels_skipped.is_empty() {
        String::new()
    } else {
        format!("; skipped={}", format_table_code(&stmt.trusted_base.kernels_skipped.join(", ")))
    };
    let _ = writeln!(
        out,
        "| Trusted Base | Kernels / Replay | {} ({quorum}; replay=`{}`, exact_type=`{}`, {} decls{skipped_note}) | {} |",
        format_table_code(&kernels),
        stmt.trusted_base.replay,
        stmt.trusted_base.exact_type,
        stmt.trusted_base.replayed_declarations,
        prov_badge(stmt, "trusted_base.kernels_passed", ProvenanceLabel::Receipt)
    );
    if let Some(rm_sha) = &stmt.trusted_base.root_manifest_sha256 {
        let _ = writeln!(
            out,
            "| Trusted Base | `root-manifest.sha256` | {} ({} entries; unverified sidecar) | {} |",
            format_table_code(rm_sha),
            stmt.trusted_base.root_manifest_entries.len(),
            prov_badge(stmt, "trusted_base.root_manifest_sha256", ProvenanceLabel::SidecarUnbound)
        );
    }
    let _ = writeln!(
        out,
        "| Trusted Base | Sandbox / Mode | {}, `experimental={}` | {} |",
        format_table_code(&format!("sandbox={}", stmt.trusted_base.elaboration_sandbox)),
        stmt.trusted_base.experimental,
        prov_badge(stmt, "trusted_base.elaboration_sandbox", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(
        out,
        "| Integrity | Taint / Deferred | {} taint(s), {} deferred, {} TCB shim(s), {} excluded item(s) | {} |",
        stmt.assumptions.taint_reasons.len(),
        stmt.assumptions.deferred.len(),
        stmt.assumptions.tcb_shims.len(),
        stmt.assumptions.excluded_items.len(),
        prov_badge(stmt, "assumptions.taint_reasons", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(
        out,
        "| Non-Vacuity | Status | {} ({} spec warning(s), {} waived inhabitation, {} refutation(s)) | {} |",
        format_table_code(&stmt.non_vacuity.status),
        stmt.non_vacuity.spec_warning_count,
        stmt.non_vacuity.waived_inhabitation_items.len(),
        stmt.non_vacuity.refutations.len(),
        prov_badge(stmt, "non_vacuity.status", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(out);

    // Verified items & Rust-surface specifications.
    let _ = writeln!(
        out,
        "## Verified Items & Claim Surface {}",
        prov_badge(stmt, "subject.items", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(out);
    if stmt.subject.items.is_empty() {
        let _ = writeln!(out, "- *(none)*");
    } else {
        for item in &stmt.subject.items {
            let _ = writeln!(out, "- {}", format_inline_code(item));
        }
    }
    if !stmt.claim.rust_surface_specs.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "**Rust-surface contracts** {}:",
            prov_badge(stmt, "claim.rust_surface_specs", ProvenanceLabel::SidecarBound)
        );
        for sp in &stmt.claim.rust_surface_specs {
            let flag = if sp.spec_longer_than_code { " **[SPEC > CODE]**" } else { "" };
            let _ = writeln!(
                out,
                "- {} in {} ({} spec line(s) vs {} Rust line(s)){flag}: {}",
                format_inline_code(&sp.item_name),
                format_inline_code(&sp.source_path),
                sp.spec_lines,
                sp.rust_code_lines,
                format_inline_code(&sp.attributes.join(" "))
            );
        }
    }
    if !stmt.claim.expanded_contracts.is_empty() {
        let env_basis = if stmt.inspect_source == InspectSource::Supplied {
            "receipt-supplied — NOT live-verified"
        } else {
            "receipt-verified"
        };
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "**Plain-English contract scope** {} *(envelope safety/effect flags are {env_basis}; clause text — `safety_pre`, `behavior_pre`, `post_return`, `max_steps` — is from `non_normative_context` and NOT live-verified against `Spec.lean`)*:",
            prov_badge(stmt, "claim.expanded_contracts", ProvenanceLabel::SidecarBound)
        );
        for c in &stmt.claim.expanded_contracts {
            render_plain_english_contract_scope(&mut out, stmt, c);
        }
    }
    let (hint_lean_names, visible_lean_names): (Vec<&String>, Vec<&String>) =
        stmt.claim.lean_names.iter().partition(|n| {
            is_internal_proof_hint_decl(n)
                || stmt.claim.hint_lean_names.iter().any(|h| h == n.as_str())
        });
    if !visible_lean_names.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "**Lean specification declarations** {}: {}",
            prov_badge(stmt, "claim.lean_names", ProvenanceLabel::Receipt),
            visible_lean_names.iter().map(|n| format_inline_code(n)).collect::<Vec<_>>().join(", ")
        );
    }
    if !hint_lean_names.is_empty() {
        let _ = writeln!(out);
        let _ = writeln!(
            out,
            "**Hints-namespace Lean declarations (not API guarantees)** {}: {}",
            prov_badge(stmt, "claim.lean_names", ProvenanceLabel::Receipt),
            hint_lean_names.iter().map(|n| format_inline_code(n)).collect::<Vec<_>>().join(", ")
        );
    }
    let _ = writeln!(out);

    // Assumptions & gaps.
    let _ = writeln!(
        out,
        "## Assumptions & Disclosed Gaps {}",
        prov_badge(stmt, "assumptions.disclosed_gaps", ProvenanceLabel::Receipt)
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "- **Axioms:** {}", format_code_list(&stmt.assumptions.axioms, "none"));
    if !stmt.assumptions.permitted_axioms.is_empty() {
        let _ = writeln!(
            out,
            "- **Permitted axioms:** {}",
            format_code_list(&stmt.assumptions.permitted_axioms, "none")
        );
    }
    let _ =
        writeln!(out, "- **TCB shims:** {}", format_code_list(&stmt.assumptions.tcb_shims, "none"));
    let _ = writeln!(
        out,
        "- **Excluded items:** {}",
        format_code_list(&stmt.assumptions.excluded_items, "none")
    );
    let _ = writeln!(
        out,
        "- **Excluded traits:** {}",
        format_code_list(&stmt.assumptions.scope_excluded_traits, "none")
    );
    let _ = writeln!(
        out,
        "- **Candidate / unstable features:** candidate={}, unstable={}",
        format_code_list(&stmt.assumptions.candidate_features, "none"),
        format_code_list(&stmt.assumptions.observed_anneal_unstable_features, "none")
    );
    if !stmt.assumptions.correspondence_taint_reasons.is_empty() {
        let _ = writeln!(
            out,
            "- **Correspondence taint reasons:** {}",
            format_code_list(&stmt.assumptions.correspondence_taint_reasons, "none")
        );
    }
    if let Some(rel) = &stmt.semantics.model_system_relation {
        let _ = writeln!(
            out,
            "- **Model-system relation:** {}",
            format_inline_code(&rel.format_summary())
        );
    }
    if let Some(crel) = &stmt.semantics.correspondence_model_system_relation {
        let _ = writeln!(
            out,
            "- **Correspondence model-system relation:** {}",
            format_inline_code(&crel.format_summary())
        );
    }
    if let Some(q) = &stmt.semantics.correspondence_qualifiers {
        let _ = writeln!(
            out,
            "- **Correspondence qualifiers:** {}",
            format_inline_code(&q.format_summary())
        );
    }
    if let Some(stage) = &stmt.trusted_base.assurance_stage {
        let _ = writeln!(out, "- **Assurance stage:** {}", format_inline_code(stage));
    }
    if !stmt.trusted_base.sorry_declarations.is_empty() {
        let _ = writeln!(
            out,
            "- **Sorry declarations:** {}",
            format_code_list(&stmt.trusted_base.sorry_declarations, "none")
        );
    }
    if !stmt.trusted_base.unhashed.is_empty() {
        let _ = writeln!(
            out,
            "- **Unhashed toolchain items:** {}",
            format_code_list(&stmt.trusted_base.unhashed, "none")
        );
    }
    if !stmt.trusted_base.mir_preserve_ub
        || stmt.trusted_base.opt_level != 0
        || stmt.trusted_base.debug_assertions
        || stmt.trusted_base.overflow_checks
    {
        let _ = writeln!(
            out,
            "- **Non-standard capture config:** `mir_preserve_ub={}`, `opt_level={}`, `debug_assertions={}`, `overflow_checks={}`",
            stmt.trusted_base.mir_preserve_ub,
            stmt.trusted_base.opt_level,
            stmt.trusted_base.debug_assertions,
            stmt.trusted_base.overflow_checks
        );
    }
    if !stmt.non_vacuity.refutations.is_empty() {
        let _ = writeln!(
            out,
            "- **Envelope refutations:** {}",
            format_code_list(&stmt.non_vacuity.refutations, "none")
        );
    }
    let _ = writeln!(
        out,
        "- **Assumed stubs:** {}",
        format_code_list(&stmt.assumptions.assumed_stubs, "none")
    );
    let _ = writeln!(
        out,
        "- **External contracts:** {}",
        format_code_list(&stmt.assumptions.external_contracts, "none")
    );
    let _ = writeln!(
        out,
        "- **Taint reasons:** {}",
        format_code_list(&stmt.assumptions.taint_reasons, "none (untainted)")
    );
    let _ = writeln!(
        out,
        "- **Deferred obligations:** {}",
        format_code_list(&stmt.assumptions.deferred, "none")
    );
    let _ = writeln!(
        out,
        "- **Kernels skipped:** {}",
        format_code_list(&stmt.trusted_base.kernels_skipped, "none")
    );
    let _ = writeln!(
        out,
        "- **Disclosed gaps:** {}",
        format_code_list(&stmt.assumptions.disclosed_gaps, "none")
    );
    if !stmt.assumptions.spec_warnings.is_empty() {
        let _ = writeln!(
            out,
            "- **Spec warnings:** {}",
            format_code_list(&stmt.assumptions.spec_warnings, "none")
        );
    }
    let _ = writeln!(out);

    // Reproducibility.
    let _ = writeln!(out, "## Reproduce");
    let _ = writeln!(out);
    out.push_str(&format_fenced_block("sh", &stmt.reproduce));
    out
}

/// Render a verification statement as pretty-printed JSON.
pub fn render_statement_json(stmt: &VerificationStatement) -> Result<String, String> {
    let mut s = serde_json::to_string_pretty(stmt)
        .map_err(|e| format!("failed to serialize statement JSON: {e}"))?;
    s.push('\n');
    Ok(s)
}

/// Render a statement diff as GitHub-Flavored Markdown.
pub fn render_diff_markdown(diff: &StatementDiff) -> String {
    let mut out = String::new();
    let status = if diff.has_regressions {
        "REGRESSIONS DETECTED"
    } else if diff.changes.is_empty() {
        "NO CHANGES"
    } else {
        "NO REGRESSIONS"
    };
    let _ = writeln!(out, "# Anneal Verification Statement Diff ({status})");
    let _ = writeln!(out);
    if !diff.verified_from_receipts {
        let _ = writeln!(
            out,
            "> [!WARNING]\n\
             > **Unverified diff inputs (NOT live receipt-verified):** this diff used\n\
             > pre-rendered statement JSON or supplied `--*-inspect-json` files rather\n\
             > than live `cargo anneal inspect` validation of Receipt v3 inputs.\n\
             > All provenance labels below are downgraded to `sidecar-unbound`. Pass\n\
             > `--base-receipt` and `--head-receipt` without `--*-inspect-json` for\n\
             > live receipt-verified diffs (`cargo anneal inspect --diff\n\
             > --no-regressions` remains the authoritative trusted CI gate)."
        );
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "- **Schema:** {}", format_inline_code(&diff.schema));
    let _ = writeln!(
        out,
        "- **Receipt-verified inputs:** `{}`",
        if diff.verified_from_receipts {
            "yes"
        } else {
            "no (unverified inputs: pre-rendered statements or supplied inspect JSON)"
        }
    );
    let _ = writeln!(
        out,
        "- **Base:** statement {} / receipt {}",
        format_inline_code(&short_sha(&diff.base_statement_sha256)),
        format_inline_code(&short_sha(&diff.base_receipt_sha256))
    );
    let _ = writeln!(
        out,
        "- **Head:** statement {} / receipt {}",
        format_inline_code(&short_sha(&diff.head_statement_sha256)),
        format_inline_code(&short_sha(&diff.head_receipt_sha256))
    );
    let _ = writeln!(
        out,
        "- **Items:** +{} added, -{} removed, {} unchanged",
        diff.added_items.len(),
        diff.removed_items.len(),
        diff.unchanged_items.len()
    );
    let _ = writeln!(out);
    if diff.changes.is_empty() {
        let _ = writeln!(out, "No verification changes between base and head.");
    } else {
        let _ = writeln!(out, "| Severity | Field | Change | Provenance |");
        let _ = writeln!(out, "| :--- | :--- | :--- | :--- |");
        for ch in &diff.changes {
            let sev = match ch.severity {
                DiffSeverity::Regression => "**regression**",
                DiffSeverity::Change => "change",
                DiffSeverity::Improvement => "improvement",
            };
            let prov = ch.provenance.map_or("`[unspecified]`", ProvenanceLabel::markdown_badge);
            let mut desc = sanitize_table_cell(&ch.summary);
            if let Some(target) = &ch.target {
                let _ = write!(desc, " on {}", format_table_code(target));
            }
            match (&ch.base_value, &ch.head_value) {
                (Some(b), Some(h)) => {
                    let _ = write!(desc, ": {} -> {}", format_table_code(b), format_table_code(h));
                }
                (Some(b), None) => {
                    let _ = write!(desc, ": {}", format_table_code(b));
                }
                (None, Some(h)) => {
                    let _ = write!(desc, ": {}", format_table_code(h));
                }
                (None, None) => {}
            }
            let _ = writeln!(out, "| {sev} | {} | {desc} | {prov} |", format_table_code(&ch.field));
        }
    }
    out
}

/// Render a statement diff as pretty-printed JSON.
pub fn render_diff_json(diff: &StatementDiff) -> Result<String, String> {
    let mut s = serde_json::to_string_pretty(diff)
        .map_err(|e| format!("failed to serialize statement diff JSON: {e}"))?;
    s.push('\n');
    Ok(s)
}

fn format_code_list(items: &[String], empty_label: &str) -> String {
    if items.is_empty() {
        empty_label.to_owned()
    } else {
        items.iter().map(|s| format_inline_code(s)).collect::<Vec<_>>().join(", ")
    }
}

/// Conservatively determines whether `c` describes an `unsafe fn`
/// (`Some(true)`), a safe `fn` (`Some(false)`), or an item whose safety
/// qualifier is unknown (`None`, failing closed without asserting
/// unconditional UB-freedom).
fn contract_is_unsafe(c: &ExpandedContract) -> Option<bool> {
    if c.safety_pre.as_deref().is_some_and(is_nontrivial_post_return) {
        return Some(true);
    }
    if let Some(is_u) = c.is_unsafe {
        return Some(is_u);
    }
    // Unchecked `signature` text can only tighten an unknown safety qualifier
    // toward `unsafe`, never assert safe UB-freedom without a normative
    // `is_unsafe: false`.
    match c.signature.as_deref().and_then(signature_is_unsafe) {
        Some(true) => Some(true),
        _ => None,
    }
}

/// Scans leading Rust function qualifiers before `fn` (`pub(...)`, `const`,
/// `async`, `default`, `extern "..."`, `unsafe`).
fn signature_is_unsafe(sig: &str) -> Option<bool> {
    let bytes = sig.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut saw_unsafe = false;
    while i < len {
        while i < len && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= len {
            break;
        }
        if !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
            return None;
        }
        let start = i;
        while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        let kw = &sig[start..i];
        match kw {
            "fn" => return Some(saw_unsafe),
            "unsafe" => saw_unsafe = true,
            "pub" => {
                while i < len && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i < len && bytes[i] == b'(' {
                    let mut depth = 0usize;
                    while i < len {
                        match bytes[i] {
                            b'(' => depth += 1,
                            b')' => {
                                depth = depth.saturating_sub(1);
                                i += 1;
                                if depth == 0 {
                                    break;
                                }
                                continue;
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                }
            }
            "extern" => {
                while i < len && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i < len && bytes[i] == b'"' {
                    i += 1;
                    while i < len && bytes[i] != b'"' {
                        if bytes[i] == b'\\' {
                            i += 1;
                        }
                        i += 1;
                    }
                    if i < len {
                        i += 1;
                    }
                }
            }
            "const" | "async" | "default" => {}
            _ => return None,
        }
    }
    None
}

fn render_normative_effects(c: &ExpandedContract) -> Option<String> {
    let mut parts: Vec<&'static str> = Vec::new();
    if c.terminates {
        parts.push("terminates");
    }
    match (c.no_unwind, c.no_abort) {
        (true, true) => parts.push("without panicking"),
        (true, false) => parts.push("without unwinding"),
        (false, true) => parts.push("without aborting"),
        (false, false) => {}
    }
    if parts.is_empty() { None } else { Some(parts.join(" ")) }
}

fn render_non_normative_clause(c: &ExpandedContract, include_step_bound: bool) -> Option<String> {
    let beh_pre = c.behavior_pre.as_deref().filter(|s| is_nontrivial_post_return(s));
    let raw_post = c.post_return.as_deref().filter(|s| is_nontrivial_post_return(s));
    let step_bound = if include_step_bound {
        c.terminates.then(|| c.max_steps.as_deref().filter(|ms| !ms.trim().is_empty())).flatten()
    } else {
        None
    };
    let step_suffix = step_bound
        .map(|ms| format!(" (recorded step bound: {} steps)", format_inline_code(ms)))
        .unwrap_or_default();
    match (beh_pre, raw_post, step_bound) {
        (Some(pre), Some(post), _) => Some(format!(
            "When {} holds, recorded postcondition {}{step_suffix}.",
            format_inline_code(pre),
            format_inline_code(post)
        )),
        (Some(pre), None, _) => {
            Some(format!("Recorded precondition {}{step_suffix}.", format_inline_code(pre)))
        }
        (None, Some(post), _) => {
            Some(format!("Recorded postcondition {}{step_suffix}.", format_inline_code(post)))
        }
        (None, None, Some(ms)) => {
            Some(format!("Recorded step bound: {} steps.", format_inline_code(ms)))
        }
        (None, None, None) => None,
    }
}

/// Derives receipt-level qualification strings so plain-English contract scope
/// lines never overstate bounded-horizon, tainted, sorry-dependent, deferred,
/// refuted, or otherwise qualified receipts as unconditional guarantees.
fn scope_qualification(stmt: &VerificationStatement) -> (bool, Option<String>) {
    let mut parts: Vec<String> = Vec::new();
    let mut blocks_unconditional = false;
    let has_restricted_horizon =
        stmt.claim.horizon.as_ref().is_some_and(HorizonRecord::is_restricted);
    if let Some(h) = stmt.claim.horizon.as_ref().filter(|h| h.is_restricted()) {
        blocks_unconditional = true;
        match h {
            HorizonRecord::Bounded { k } => parts.push(format!("bounded horizon k={k}")),
            HorizonRecord::Unknown { raw_kind } => {
                parts.push(format!("unknown horizon {}", format_inline_code(raw_kind)))
            }
            HorizonRecord::Unbounded => {}
        }
    }
    if stmt.scrutiny == ScrutinyLevel::SorryDependent {
        blocks_unconditional = true;
        parts.push("sorry-dependent".to_owned());
    } else if stmt.tainted {
        blocks_unconditional = true;
        parts.push("tainted".to_owned());
    }
    if !stmt.assumptions.deferred.is_empty() {
        blocks_unconditional = true;
        parts.push("deferred obligations".to_owned());
    }
    if !stmt.assumptions.assumed_stubs.is_empty() {
        blocks_unconditional = true;
        parts.push("assumed stubs".to_owned());
    }
    if !stmt.assumptions.external_contracts.is_empty() {
        blocks_unconditional = true;
        parts.push("external contracts".to_owned());
    }
    if !stmt.assumptions.disclosed_gaps.is_empty() {
        blocks_unconditional = true;
        parts.push("disclosed gaps".to_owned());
    }
    if !stmt.non_vacuity.refutations.is_empty() {
        blocks_unconditional = true;
        parts.push("envelope refutations".to_owned());
    }
    for tag in &stmt.claim.qualification_tags {
        if has_restricted_horizon && tag.starts_with("horizon=") {
            continue;
        }
        if tag != "horizon=unbounded" {
            blocks_unconditional = true;
        }
        let rendered = format_inline_code(tag);
        if !parts.iter().any(|p| p == &rendered) {
            parts.push(rendered);
        }
    }
    let summary = if parts.is_empty() { None } else { Some(parts.join(", ")) };
    (blocks_unconditional, summary)
}

fn render_plain_english_contract_scope(
    out: &mut String,
    stmt: &VerificationStatement,
    c: &ExpandedContract,
) {
    let _ = writeln!(out, "- {}:", format_inline_code(&c.identity));
    let safety_pre = c.safety_pre.as_deref().filter(|s| is_nontrivial_post_return(s));
    let (blocks_unconditional, qual_summary) = scope_qualification(stmt);
    let qual_tag =
        qual_summary.as_deref().map_or_else(String::new, |q| format!(" (qualified: {q})"));

    let unverified = c.normative_verified != Some(true)
        || stmt.field_provenance.get("claim.expanded_contracts")
            == Some(&ProvenanceLabel::SidecarUnbound);
    if unverified {
        let _ = writeln!(
            out,
            "  - **Unverified non-normative entry:** Not backed by a receipt-verified specification envelope entry; no UB-freedom or effect guarantee is claimed here."
        );
        if let Some(safety) = safety_pre {
            let _ = writeln!(
                out,
                "  - **Recorded non-normative safety precondition (NOT live-verified against `Spec.lean`):** {}",
                format_inline_code(safety)
            );
        }
        if let Some(clause) = render_non_normative_clause(c, false) {
            let _ = writeln!(
                out,
                "  - **Recorded non-normative clause (NOT live-verified against `Spec.lean`):** {clause}"
            );
        }
        return;
    }

    let normative_effects = render_normative_effects(c);
    let non_normative_clause = render_non_normative_clause(c, true);
    let effects_label = if stmt.inspect_source == InspectSource::Supplied {
        "Envelope-recorded effects"
    } else {
        "Envelope-verified effects"
    };

    match contract_is_unsafe(c) {
        Some(false) => {
            // Safe function: only UB-freedom (`WellFormed`) is gated solely by
            // `effectiveSafetyPre` (unconditional on all valid inputs). All
            // three effect flags (`terminates`, `noUnwind`, `noAbort`) in
            // `BodySatisfiesEntry` are gated by `effectiveBehaviorPre`
            // (`effectiveSafetyPre ∧ behaviorPre`), so they must be conditioned
            // on the `Spec.lean` behavioral precondition rather than claimed on
            // all valid inputs.
            if blocks_unconditional {
                let q = qual_summary.as_deref().unwrap_or("qualified");
                let _ = writeln!(
                    out,
                    "  - **Qualified UB-freedom guarantee ({q}):** Free of undefined behavior on all valid inputs within the recorded qualifications."
                );
            } else {
                let _ = writeln!(
                    out,
                    "  - **Unconditional guarantee{qual_tag}:** Free of undefined behavior on all valid inputs."
                );
            }
            if let Some(eff) = normative_effects {
                let _ = writeln!(
                    out,
                    "  - **{effects_label}{qual_tag}:** When the `Spec.lean` behavioral precondition holds, {eff}."
                );
            }
        }
        Some(true) => {
            let _ = writeln!(
                out,
                "  - **Caller safety precondition{qual_tag}:** `unsafe` function (caller must uphold its `Spec.lean` safety contract)."
            );
            if let Some(safety) = safety_pre {
                let _ = writeln!(
                    out,
                    "  - **Recorded non-normative safety precondition (NOT live-verified against `Spec.lean`):** {}",
                    format_inline_code(safety)
                );
            }
            if let Some(eff) = normative_effects {
                let _ = writeln!(
                    out,
                    "  - **{effects_label}{qual_tag}:** When caller safety and `Spec.lean` behavioral preconditions hold, {eff}."
                );
            }
        }
        None => {
            let _ = writeln!(
                out,
                "  - **Recorded envelope summary{qual_tag}:** Normative safety qualifier not recorded."
            );
            if let Some(eff) = normative_effects {
                let _ = writeln!(
                    out,
                    "  - **{effects_label}{qual_tag}:** When the `Spec.lean` preconditions hold, {eff}."
                );
            }
        }
    }

    if let Some(clause) = non_normative_clause {
        let _ = writeln!(
            out,
            "  - **Recorded non-normative clause (NOT live-verified against `Spec.lean`):** {clause}"
        );
    }
}
