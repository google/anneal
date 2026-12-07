// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `#[anneal::assume_stub]` and `--assume-stub` parsing and the
//! [`StubIndex`] of explicitly stubbed local items.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use rustc_hir as hir;
use rustc_hir::attrs::AttributeKind;
use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LocalDefId;
use rustc_span::sym;

use crate::{Failure, extract, ir};

use super::{CallableCollisionIndex, ExclusionIndex, callable, inline_mode_admitted};

/// Return `true` when `item` is an `#[anneal::assume_stub(...)]` tool
/// attribute.
pub(in crate::capture) fn is_anneal_assume_stub_attr(item: &hir::AttrItem) -> bool {
    let segments = item.path.segments.as_ref();
    segments.len() == 2
        && segments[0].as_str() == "anneal"
        && segments[1].as_str() == "assume_stub"
}

/// Resolve `def` to its `HirId` without panicking on synthetic
/// `MaybeOwner::Phantom` definitions (such as RPIT opaque-type lifetime
/// parameters `{opaque#0}::'a`), mirroring `rustc_middle/src/hir/map.rs`
/// lines 107-113 and `rustc_middle/src/hir/mod.rs` lines 489-500
/// (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
pub(in crate::capture) fn opt_local_hir_id(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<hir::HirId> {
    match tcx.hir_crate(()).owner(tcx, def) {
        hir::MaybeOwner::Owner(_) => Some(hir::HirId::make_owner(def)),
        hir::MaybeOwner::NonOwner(hir_id) => Some(hir_id),
        hir::MaybeOwner::Phantom => None,
    }
}

/// Parse and validate any `#[anneal::assume_stub(reason = "...")]` HIR tool
/// attribute attached to `def`.
///
/// Fails closed on duplicate attributes, missing or non-parenthesized
/// arguments, wrong or extra keys, non-string values, or empty/whitespace-only
/// reasons.
pub(in crate::capture) fn parse_assume_stub_attr(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<Option<String>> {
    let Some(hir_id) = opt_local_hir_id(tcx, def) else {
        return Ok(None);
    };
    let mut found: Option<String> = None;
    for attr in tcx.hir_attrs(hir_id) {
        let hir::Attribute::Unparsed(item) = attr else {
            continue;
        };
        if !is_anneal_assume_stub_attr(item) {
            continue;
        }
        if found.is_some() {
            return Err("duplicate `#[anneal::assume_stub(...)]` attribute is unsupported".into());
        }
        let hir::AttrArgs::Delimited(delim) = &item.args else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        if delim.delim != rustc_ast::token::Delimiter::Parenthesis {
            return Err(
                "`#[anneal::assume_stub]` requires parenthesized `reason = \"...\"`".into(),
            );
        }
        let Some(items) = attr.meta_item_list() else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        if items.len() != 1 {
            return Err(
                "`#[anneal::assume_stub]` expects exactly one `reason = \"...\"` argument".into(),
            );
        }
        let Some(meta) = items[0].meta_item() else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        let is_reason_key = meta.path.segments.len() == 1
            && meta.path.segments[0].ident.name.as_str() == "reason";
        if !is_reason_key {
            return Err(
                "`#[anneal::assume_stub]` requires a `reason = \"...\"` key-value argument".into(),
            );
        }
        let Some(reason_sym) = meta.value_str() else {
            return Err(
                "`#[anneal::assume_stub]` requires a string literal `reason = \"...\"`".into(),
            );
        };
        let reason = reason_sym.as_str();
        if reason.trim().is_empty() {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"`".into(),
            );
        }
        if reason.chars().any(|c| {
            c.is_control()
                || matches!(
                    c,
                    '\u{AD}'
                        | '\u{61C}'
                        | '\u{180E}'
                        | '\u{200B}'..='\u{200F}'
                        | '\u{2028}'..='\u{202E}'
                        | '\u{2060}'..='\u{206F}'
                        | '\u{FEFF}'
                )
        }) {
            return Err(
                "`#[anneal::assume_stub]` reason must not contain control or formatting characters"
                    .into(),
            );
        }
        found = Some(reason.to_owned());
    }
    Ok(found)
}

/// Validate HIR attributes on an explicitly stubbed `Fn`, `AssocFn`, or
/// `ForeignMod` `extern` function item.
///
/// Admits `#[anneal::assume_stub(reason = "...")]`, `#[target_feature(...)]`,
/// admitted `#[inline]` modes, `#[cold]`, `#[optimize(...)]`, and benign
/// doc/lint/clippy/rustfmt attributes; fails closed on any other unmodeled
/// attribute.
pub(in crate::capture) fn check_stub_hir_attrs(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<()> {
    let Some(hir_id) = opt_local_hir_id(tcx, def) else {
        return Err("stubbed item has no HIR node".into());
    };
    for attr in tcx.hir_attrs(hir_id) {
        match attr {
            hir::Attribute::Parsed(AttributeKind::Inline(inline, _))
                if inline_mode_admitted(inline) => {}
            hir::Attribute::Parsed(kind) => match kind {
                AttributeKind::AutomaticallyDerived
                | AttributeKind::CfgAttrTrace
                | AttributeKind::CfgTrace(_)
                | AttributeKind::Cold
                | AttributeKind::Deprecated { .. }
                | AttributeKind::Doc(_)
                | AttributeKind::DocComment { .. }
                | AttributeKind::DoNotRecommend
                | AttributeKind::MustUse { .. }
                | AttributeKind::OnConst { .. }
                | AttributeKind::OnMove { .. }
                | AttributeKind::OnUnimplemented { .. }
                | AttributeKind::OnUnknown { .. }
                | AttributeKind::OnUnmatchArgs { .. }
                | AttributeKind::Optimize(_, _)
                | AttributeKind::TargetFeature { .. } => {}
                other => {
                    return Err(format!(
                        "stubbed item: unmodeled attribute {other:?} is unsupported"
                    ));
                }
            },
            hir::Attribute::Unparsed(item) => {
                if is_anneal_assume_stub_attr(item) {
                    continue;
                }
                let segments = item.path.segments.as_ref();
                let is_lint_attr = segments.len() == 1
                    && matches!(
                        segments[0],
                        sym::allow | sym::warn | sym::deny | sym::forbid | sym::expect
                    );
                let is_tool_attr =
                    segments.len() >= 2 && matches!(segments[0].as_str(), "clippy" | "rustfmt");
                if !is_lint_attr && !is_tool_attr {
                    return Err(format!(
                        "stubbed item: unmodeled attribute `{}` is unsupported",
                        item.path
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Whether `def` is eligible to be stubbed as an external declaration:
/// a local `Fn` or `AssocFn` with a body, or a `ForeignMod` `extern` `Fn`
/// declaration (bodyless `Fn` whose parent is `DefKind::ForeignMod`).
pub(in crate::capture) fn is_stubbable_item(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind, has_body: bool) -> bool {
    match kind {
        DefKind::Fn | DefKind::AssocFn if has_body => true,
        DefKind::Fn if !has_body => {
            tcx.opt_local_parent(def).is_some_and(|parent| tcx.def_kind(parent) == DefKind::ForeignMod)
        }
        _ => false,
    }
}

/// Index of all explicitly stubbed local items (via `#[anneal::assume_stub]` or
/// `--assume-stub <def_path>`).
#[derive(Default)]
pub(in crate::capture) struct StubIndex {
    pub(in crate::capture) reasons: HashMap<LocalDefId, String>,
    pub(in crate::capture) matched_paths: HashMap<LocalDefId, String>,
}

impl StubIndex {
    pub(in crate::capture) fn is_stubbed(&self, def: LocalDefId) -> bool {
        self.reasons.contains_key(&def)
    }

    pub(in crate::capture) fn reason(&self, def: LocalDefId) -> Option<&str> {
        self.reasons.get(&def).map(String::as_str)
    }

    pub(in crate::capture) fn explicit_cli_path(&self, def: LocalDefId) -> Option<&str> {
        self.matched_paths.get(&def).map(String::as_str)
    }

    /// Return the path recorded in `configuration.assumed_stubs` and
    /// `manifest.census` for a stubbed item: the exact matched CLI
    /// `--assume-stub` selector (preserving unambiguous untrimmed visible-path
    /// parity with `cargo-anneal` and `anneal-spec-obligations`), the untrimmed
    /// visible path when an attribute-only `AssocFn` stub shares an `Impl` or
    /// `Trait` owner in `visible_owners`, or `extract::canonical_def_path`.
    pub(in crate::capture) fn emitted_path_with_visible_owners(
        &self,
        tcx: TyCtxt<'_>,
        def: LocalDefId,
        visible_owners: &HashSet<LocalDefId>,
    ) -> String {
        if let Some(matched) = self.matched_paths.get(&def) {
            return matched.clone();
        }
        if matches!(tcx.def_kind(def), DefKind::AssocFn)
            && tcx.opt_local_parent(def).is_some_and(|p| visible_owners.contains(&p))
        {
            return extract::untrimmed_visible_def_path(tcx, def);
        }
        extract::canonical_def_path(tcx, def)
    }

    /// Return all stubbed item paths (sorted and deduplicated), covering both
    /// `--assume-stub` CLI arguments and
    /// `#[anneal::assume_stub(reason = "...")]` attributes.
    pub(in crate::capture) fn sorted_paths_with_visible_owners(
        &self,
        tcx: TyCtxt<'_>,
        visible_owners: &HashSet<LocalDefId>,
    ) -> Vec<String> {
        let paths: BTreeSet<String> = self
            .reasons
            .keys()
            .map(|&def| self.emitted_path_with_visible_owners(tcx, def, visible_owners))
            .collect();
        paths.into_iter().collect()
    }

    /// Return `true` when `def` is a body-internal compiler-synthesized child
    /// (`Closure`, `AnonConst`, or `InlineConst`) nested strictly inside a
    /// stubbed function's skipped `hir::Body` expression (NOT in the function's
    /// signature, such as array-length `AnonConst`s in parameter/return types),
    /// without crossing any crate-wide or link-time escape hatch (`GlobalAsm`,
    /// `ForeignMod`, `ForeignTy`, `Impl`, `Static`, `Trait`, `Macro`, or
    /// another `Fn`/`AssocFn`).
    pub(in crate::capture) fn is_body_internal_child(&self, tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind) -> bool {
        if !matches!(kind, DefKind::Closure | DefKind::AnonConst | DefKind::InlineConst) {
            return false;
        }
        let Some(def_hir_id) = opt_local_hir_id(tcx, def) else {
            return false;
        };
        let mut stub_parent = None;
        let mut cur = tcx.opt_local_parent(def);
        while let Some(parent) = cur {
            if self.is_stubbed(parent) {
                stub_parent = Some(parent);
                break;
            }
            match tcx.def_kind(parent) {
                DefKind::Closure | DefKind::AnonConst | DefKind::InlineConst => {
                    cur = tcx.opt_local_parent(parent);
                }
                _ => return false,
            }
        }
        let Some(parent) = stub_parent else {
            return false;
        };
        let Some(parent_hir_id) = opt_local_hir_id(tcx, parent) else {
            return false;
        };
        let Some(body_id) = tcx.hir_node(parent_hir_id).body_id() else {
            return false;
        };
        let body_val_id = tcx.hir_body(body_id).value.hir_id;
        let mut cur_hir = def_hir_id;
        while cur_hir != parent_hir_id {
            if cur_hir == body_val_id {
                return true;
            }
            let next = tcx.parent_hir_id(cur_hir);
            if next == cur_hir {
                return false;
            }
            cur_hir = next;
        }
        false
    }
}

pub(in crate::capture) fn build_stub_index(
    tcx: TyCtxt<'_>,
    body_owners: &BTreeSet<u32>,
    cli_stubs: &BTreeSet<String>,
    exclusion_index: &ExclusionIndex,
) -> Result<StubIndex, Failure> {
    for stub in cli_stubs {
        if let Some(ext) = extract::shadowed_external_crate_prefix(tcx, stub) {
            return Err(Failure::unsupported(format!(
                "--assume-stub path `{stub}` is ambiguous: leading segment `{ext}` names an \
                 external crate"
            )));
        }
    }
    let mut index = StubIndex::default();
    let mut matched_cli = BTreeSet::new();
    let mut cli_ineligible: BTreeMap<String, Vec<(u32, DefKind)>> = BTreeMap::new();
    let mut collisions = CallableCollisionIndex::default();
    for stub in cli_stubs {
        collisions.mark_selector_checked(stub);
    }
    let mut errors = Vec::new();
    for def in tcx.iter_local_def_id() {
        let kind = tcx.def_kind(def);
        if kind == (DefKind::Impl { of_trait: true }) {
            collisions.record_trait_impl(tcx, def);
        }
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        if callable(kind) {
            collisions.record_def_with_paths(tcx, def, &canon, &visible);
        }
        let has_body = body_owners.contains(&def.local_def_index.as_u32());
        let eligible = is_stubbable_item(tcx, def, kind, has_body);
        let attr_reason = match parse_assume_stub_attr(tcx, def) {
            Ok(reason) => reason,
            Err(reason) => {
                errors.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: canon,
                    reason,
                });
                continue;
            }
        };
        let matched_canon = cli_stubs.contains(&canon) && !matches!(kind, DefKind::Field);
        let matched_visible =
            visible != canon && cli_stubs.contains(&visible) && !matches!(kind, DefKind::Field);
        if matched_canon && matched_visible {
            return Err(Failure::unsupported(format!(
                "duplicate --assume-stub selector: `{canon}` and `{visible}` name the same \
                 definition"
            )));
        }
        let cli_matched_path = if matched_canon {
            Some(canon.as_str())
        } else if matched_visible {
            Some(visible.as_str())
        } else {
            None
        };
        if attr_reason.is_none() && cli_matched_path.is_none() {
            continue;
        }
        if !eligible {
            if attr_reason.is_some() {
                errors.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: canon,
                    reason: format!(
                        "#[anneal::assume_stub] is supported only on `Fn`, `AssocFn` \
                         (with a body), and `ForeignMod` `extern` function items, not {kind:?}"
                    ),
                });
            } else if let Some(matched_path) = cli_matched_path {
                // Defer CLI mismatch errors until after the full local scan so
                // a type- or module-namespace sibling (`struct`, `enum`, `mod`)
                // sharing a canonical path with a value-namespace `fn` does
                // not block stubbing the function.
                cli_ineligible
                    .entry(matched_path.to_owned())
                    .or_default()
                    .push((def.local_def_index.as_u32(), kind));
            }
            continue;
        }
        if let Some(matched_path) = cli_matched_path {
            matched_cli.insert(matched_path.to_owned());
            index.matched_paths.insert(def, matched_path.to_owned());
        }
        collisions.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
        if let Some(tr) = exclusion_index.excluded_for_local(def) {
            errors.push(ir::Unsupported {
                def_id: def.local_def_index.as_u32(),
                path: canon,
                reason: format!(
                    "item cannot be both stubbed and excluded by --exclude-trait `{}`",
                    tr.as_str()
                ),
            });
            continue;
        }
        let reason = attr_reason.unwrap_or_else(|| "--assume-stub".to_owned());
        index.reasons.insert(def, reason);
    }
    collisions.check()?;
    collisions.check_shadowed_external_crates(tcx)?;
    for (path, entries) in cli_ineligible {
        if matched_cli.contains(&path) {
            continue;
        }
        for (def_id, kind) in entries {
            errors.push(ir::Unsupported {
                def_id,
                path: path.clone(),
                reason: format!(
                    "--assume-stub is supported only on `Fn`, `AssocFn` (with a body), \
                     and `ForeignMod` `extern` function items, not {kind:?}"
                ),
            });
        }
    }
    if !errors.is_empty() {
        return Err(Failure::unsupported_items(errors));
    }
    if &matched_cli != cli_stubs {
        let missing: Vec<&String> = cli_stubs.difference(&matched_cli).collect();
        return Err(Failure::unsupported(format!(
            "--assume-stub paths matched zero stubbable items: {missing:?}"
        )));
    }
    Ok(index)
}
