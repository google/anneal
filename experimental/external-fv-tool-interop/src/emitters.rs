// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Thin per-tool adapters emitting digest-pinned tool artifacts from the shared
//! specification core (`spec_core`):
//!
//! - Runtime checks (`#[cfg(anneal_checks)]`) with lowered `assert!` clauses
//!   and habitation counters;
//! - `proptest` guard-directed strategies with lowered `prop_assume!` /
//!   `prop_assert!` and accepted/generated habitation counters;
//! - Kani contracts with a contract-bearing wrapper carrying `kani::requires`
//!   and `kani::ensures` paired with `#[kani::proof_for_contract(...)]`,
//!   `#[cfg(any(kani, test))]` proof/playback harness, `kani::cover!`, and a
//!   matching stock `cargo test` concrete-playback shim;
//! - Stateright `impl Model` across all three state-bridge modes
//!   (`in_crate_view` wrapped in a `#[cfg(all(test, anneal_model_view))]`
//!   module, `model_view_trait`, `shadow_wrapper`), lowering guards, Cartesian
//!   action domains, `rust_handler` transitions, and `last_action` updates for
//!   real while disclosing any unlowered action or invariant in
//!   `unchecked_clauses`;
//! - TLA+/TLC `.tla` + `.cfg` with `EXTENDS Integers, Sequences`, `CONSTANTS`,
//!   parenthesized guards/effects, `_action` paired with `VIEW` excluding
//!   `_action`, and one isolated `Next<Action>BugControl` +
//!   `<Name><Action>BugControl.cfg` per mutated action.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    sha256::{rust_quote, sha256_hex},
    spec_core::{
        validate_ident, validate_rust_path, ActionArg, ClauseClass, Expr, ExprTy, FnContract,
        NamedClause, ProtocolSpec, StateBridgeMode,
    },
};

/// Returns an injective, case-preserving identifier/filename slug for `fn_path`
/// by pairing the readable `::`-flattened prefix with a 12-hex-char SHA-256
/// suffix of the exact `fn_path` string (preventing `a::b_c` vs `a_b::c` and
/// ASCII case collisions in filenames, wrappers, and uppercase statics).
pub fn fn_contract_slug(fn_path: &str) -> String {
    let readable = fn_path.replace("::", "_");
    let hash = sha256_hex(fn_path.as_bytes());
    format!("{readable}_{}", &hash[..12])
}

/// Capability set declared statically by each tool adapter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdapterCapabilities {
    pub tool: &'static str,
    pub max_clause_class: ClauseClass,
}

/// Emitted artifact bundle with explicit assumed/unchecked-clause disclosure.
/// Every entry in `checked_clauses` corresponds to an actually asserted check;
/// assumed preconditions (proptest/Kani `requires`) are tracked separately in
/// `assumed_clauses`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmittedBundle {
    pub spec_digest: String,
    pub files: Vec<(String, String)>,
    pub checked_clauses: Vec<String>,
    pub assumed_clauses: Vec<String>,
    pub unchecked_clauses: Vec<(String, String)>,
}

fn check_expr_ptr_bits(expr: &Expr, seen: &mut Option<u32>) -> Result<(), String> {
    match expr {
        Expr::Not(e) | Expr::Math(e) | Expr::IsPowerOfTwo(e) => check_expr_ptr_bits(e, seen),
        Expr::ForAllFinite { body, .. } => check_expr_ptr_bits(body, seen),
        Expr::Binary(op, l, r) => {
            if let crate::spec_core::BinOp::WrappingAdd(ty) = op {
                ty.validate()?;
                if ty.pointer_sized {
                    if let Some(prev) = *seen {
                        if prev != ty.bits {
                            return Err(format!(
                                "conflicting pointer-sized IntTy widths in contract: {prev} vs {}",
                                ty.bits
                            ));
                        }
                    } else {
                        *seen = Some(ty.bits);
                    }
                }
            }
            check_expr_ptr_bits(l, seen)?;
            check_expr_ptr_bits(r, seen)
        }
        Expr::Bool(_) | Expr::Int(_) | Expr::Var(_) | Expr::NonExecutable(_) => Ok(()),
    }
}

fn validate_fn_contract_idents(contract: &FnContract) -> Result<Option<u32>, String> {
    validate_rust_path(&contract.fn_path)?;
    contract.return_ty.validate()?;
    let mut ptr_bits: Option<u32> =
        if contract.return_ty.pointer_sized { Some(contract.return_ty.bits) } else { None };
    let fn_slug = fn_contract_slug(&contract.fn_path);
    let stat_slug = fn_slug.to_ascii_uppercase();
    let reserved_generated = [
        format!("contract_{fn_slug}"),
        format!("checked_{fn_slug}"),
        format!("verify_{fn_slug}"),
        format!("proptest_{fn_slug}"),
        format!("ANNEAL_HABITATION_HITS_{stat_slug}"),
        format!("PROPTEST_GENERATED_{stat_slug}"),
        format!("PROPTEST_ACCEPTED_{stat_slug}"),
    ];
    let mut seen_clauses: BTreeSet<&str> = BTreeSet::new();
    for c in contract.requires.iter().chain(contract.ensures.iter()) {
        if c.name.trim().is_empty() {
            return Err("contract clause name must not be empty".to_string());
        }
        if !seen_clauses.insert(c.name.as_str()) {
            return Err(format!("duplicate contract clause name `{}`", c.name));
        }
    }
    let mut seen_params = BTreeSet::new();
    for p in &contract.params {
        validate_ident(&p.name)?;
        p.ty.validate()?;
        if p.ty.pointer_sized {
            if let Some(prev) = ptr_bits {
                if prev != p.ty.bits {
                    return Err(format!(
                        "conflicting pointer-sized IntTy widths in contract: {prev} vs {}",
                        p.ty.bits
                    ));
                }
            } else {
                ptr_bits = Some(p.ty.bits);
            }
        }
        if p.name == "ret" {
            return Err("parameter name `ret` is reserved for return value".to_string());
        }
        if !contract.fn_path.contains("::") && p.name == contract.fn_path {
            return Err(format!("parameter `{}` shadows callee `{}`", p.name, contract.fn_path));
        }
        if reserved_generated.iter().any(|r| r == &p.name) {
            return Err(format!("parameter `{}` collides with emitted symbol", p.name));
        }
        if !seen_params.insert(p.name.as_str()) {
            return Err(format!("duplicate parameter name `{}`", p.name));
        }
        if p.power_of_two_guard {
            if p.ty.signed || p.ty.bits >= 128 {
                return Err(format!(
                    "power_of_two_guard on `{}` requires unsigned narrow integer type, got {}",
                    p.name,
                    p.ty.rust_name()
                ));
            }
            let has_req = contract.requires.iter().any(|c| {
                matches!(
                    &c.expr,
                    Expr::IsPowerOfTwo(inner)
                        if matches!(inner.as_ref(), Expr::Var(v) if v == &p.name)
                )
            });
            if !has_req {
                return Err(format!(
                    "power_of_two_guard on `{}` requires a matching `IsPowerOfTwo(Var({}))` requires clause",
                    p.name, p.name
                ));
            }
        }
    }
    for c in contract.requires.iter().chain(contract.ensures.iter()) {
        check_expr_ptr_bits(&c.expr, &mut ptr_bits)?;
    }
    Ok(ptr_bits)
}

const RESERVED_PROTOCOL_SYMS: &[&str] = &[
    "ACTION",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "ALIAS",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "Append",
    "BOOLEAN",
    "BY",
    "CASE",
    "CHECK_DEADLOCK",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "CONSTRAINT",
    "CONSTRAINTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "FALSE",
    "HAVE",
    "HIDE",
    "Head",
    "IF",
    "IN",
    "INIT",
    "INSTANCE",
    "INVARIANT",
    "INVARIANTS",
    "Init",
    "Int",
    "Integers",
    "LAMBDA",
    "LEMMA",
    "LET",
    "LOCAL",
    "Len",
    "MODULE",
    "NEW",
    "NEXT",
    "NONE",
    "Nat",
    "Next",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "POSTCONDITION",
    "PROOF",
    "PROPERTIES",
    "PROPERTY",
    "PROPOSITION",
    "PROVE",
    "QED",
    "RECURSIVE",
    "SF_",
    "SPECIFICATION",
    "STATE",
    "STRING",
    "SUBSET",
    "SUFFICES",
    "SYMMETRY",
    "SelectSeq",
    "Seq",
    "Sequences",
    "SubSeq",
    "TAKE",
    "TEMPORAL",
    "THEN",
    "THEOREM",
    "TRUE",
    "Tail",
    "UNCHANGED",
    "UNION",
    "USE",
    "VARIABLE",
    "VARIABLES",
    "VIEW",
    "View",
    "WF_",
    "WITH",
    "WITNESS",
    "_action",
    "last_action",
];

const RESERVED_STATERIGHT_LOCALS: &[&str] =
    &["state", "actions", "action", "next", "s", "last_action", "_action"];

fn is_reserved_tla_sym(name: &str) -> bool {
    RESERVED_PROTOCOL_SYMS.contains(&name) || name.starts_with("WF_") || name.starts_with("SF_")
}

fn validate_protocol_idents(proto: &ProtocolSpec) -> Result<(), String> {
    validate_ident(&proto.name)?;
    if is_reserved_tla_sym(&proto.name) {
        return Err(format!("protocol name `{}` is reserved", proto.name));
    }
    validate_rust_path(&proto.state_type)?;
    if proto.state_fields.is_empty() {
        return Err("protocol must declare at least one state field".to_string());
    }
    let mut global_syms: BTreeSet<String> = BTreeSet::new();
    for gen_ty in [
        proto.name.clone(),
        format!("{}State", proto.name),
        format!("{}Action", proto.name),
        format!("{}Model", proto.name),
    ] {
        global_syms.insert(gen_ty);
    }
    let mut reg_global = |name: &str, kind: &str| -> Result<(), String> {
        if is_reserved_tla_sym(name) {
            return Err(format!("{kind} `{name}` is reserved by protocol emitters"));
        }
        if !global_syms.insert(name.to_string()) {
            return Err(format!("duplicate or colliding protocol identifier `{name}` ({kind})"));
        }
        Ok(())
    };
    for f in &proto.state_fields {
        validate_ident(&f.name)?;
        validate_rust_path(&f.ty)?;
        reg_global(&f.name, "state_field")?;
    }
    for k in proto.params.keys() {
        validate_ident(k)?;
        if RESERVED_STATERIGHT_LOCALS.contains(&k.as_str()) {
            return Err(format!("param `{k}` collides with Stateright emitter local"));
        }
        reg_global(k, "param")?;
    }
    for a in &proto.actions {
        validate_ident(&a.name)?;
        reg_global(&a.name, "action")?;
        if a.bug_effect_tla.is_some() {
            reg_global(&format!("{}BugControl", a.name), "bug_control_action")?;
            reg_global(&format!("Next{}BugControl", a.name), "bug_control_next")?;
        }
        if let Some(h) = &a.rust_handler {
            validate_rust_path(h)?;
        }
    }
    for inv in &proto.invariants {
        validate_ident(&inv.name)?;
        reg_global(&inv.name, "invariant")?;
    }
    // Second pass after `global_syms` is complete so action arguments cannot
    // shadow any TLA+ module-level symbol or Stateright local binding.
    for a in &proto.actions {
        let mut seen_args: BTreeSet<&str> = BTreeSet::new();
        for arg in &a.args {
            validate_ident(&arg.name)?;
            validate_rust_path(&arg.rust_ty)?;
            if RESERVED_STATERIGHT_LOCALS.contains(&arg.name.as_str())
                || is_reserved_tla_sym(&arg.name)
                || global_syms.contains(&arg.name)
            {
                return Err(format!(
                    "action `{}` argument `{}` collides with reserved or module-level identifier",
                    a.name, arg.name
                ));
            }
            if !seen_args.insert(arg.name.as_str()) {
                return Err(format!("duplicate argument `{}` in action `{}`", arg.name, a.name));
            }
        }
    }
    Ok(())
}

fn lower_fn_clauses(
    clauses: &[NamedClause],
    var_types: &BTreeMap<String, ExprTy>,
    caps: &AdapterCapabilities,
    checked: &mut Vec<String>,
    unchecked: &mut Vec<(String, String)>,
) -> Vec<(String, String)> {
    let mut lowered = Vec::new();
    for c in clauses {
        let class = c.class();
        if class > caps.max_clause_class {
            let reason = match class {
                ClauseClass::FinitelyQuantified => "finitely_quantified_clause",
                ClauseClass::NonExecutable => "non_executable_clause",
                ClauseClass::Executable => "not_lowered",
            };
            unchecked.push((c.name.clone(), reason.to_string()));
            continue;
        }
        match c.expr.to_rust_bool_expr(var_types) {
            Ok(code) => {
                checked.push(c.name.clone());
                lowered.push((c.name.clone(), code));
            }
            Err(_) => {
                unchecked.push((c.name.clone(), "not_lowered".to_string()));
            }
        }
    }
    lowered
}

/// Emits a `#[cfg(anneal_checks)]` runtime wrapper with real `assert!` checks
/// for every lowered `requires`/`ensures` clause and an `AtomicU64` habitation
/// counter.
pub fn emit_runtime_checks(contract: &FnContract) -> Result<EmittedBundle, String> {
    let ptr_bits = validate_fn_contract_idents(contract)?;
    let caps =
        AdapterCapabilities { tool: "runtime_checks", max_clause_class: ClauseClass::Executable };
    let digest = contract.spec_closure_sha256();
    let req_types = contract.requires_var_types();
    let var_types = contract.var_types();
    let mut checked = Vec::new();
    let mut unchecked = Vec::new();
    let reqs =
        lower_fn_clauses(&contract.requires, &req_types, &caps, &mut checked, &mut unchecked);
    let enss = lower_fn_clauses(&contract.ensures, &var_types, &caps, &mut checked, &mut unchecked);

    let params_sig: Vec<String> =
        contract.params.iter().map(|p| format!("{}: {}", p.name, p.ty.rust_name())).collect();
    let fn_slug = fn_contract_slug(&contract.fn_path);
    let stat_slug = fn_slug.to_ascii_uppercase();
    let ptr_guard = ptr_bits.map_or_else(String::new, |bits| {
        format!("#[cfg(anneal_checks)]\nconst _: () = assert!(usize::BITS == {bits});\n")
    });
    let mut code = format!(
        concat!(
            "// spec_closure_sha256: {digest}\n",
            "{ptr_guard}",
            "#[cfg(anneal_checks)]\n",
            "static ANNEAL_HABITATION_HITS_{stat_slug}: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n",
            "#[cfg(anneal_checks)]\npub fn checked_{fn_slug}({params}) -> {ret_ty} {{\n"
        ),
        digest = digest, ptr_guard = ptr_guard, stat_slug = stat_slug, fn_slug = fn_slug,
        params = params_sig.join(", "), ret_ty = contract.return_ty.rust_name(),
    );
    for (name, expr) in &reqs {
        let msg = rust_quote(&format!("requires clause `{name}` failed"));
        code.push_str(&format!("    assert!({expr}, \"{{}}\", {msg});\n"));
    }
    code.push_str(&format!(
        "    ANNEAL_HABITATION_HITS_{stat_slug}.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n"
    ));
    let call_args: Vec<&str> = contract.params.iter().map(|p| p.name.as_str()).collect();
    code.push_str(&format!("    let ret = {}({});\n", contract.fn_path, call_args.join(", ")));
    for (name, expr) in &enss {
        let msg = rust_quote(&format!("ensures clause `{name}` failed"));
        code.push_str(&format!("    assert!({expr}, \"{{}}\", {msg});\n"));
    }
    code.push_str("    ret\n}\n");
    Ok(EmittedBundle {
        spec_digest: digest,
        files: vec![(format!("runtime_checks_{fn_slug}.rs"), code)],
        checked_clauses: checked,
        assumed_clauses: Vec::new(),
        unchecked_clauses: unchecked,
    })
}

/// Emits a guard-directed `proptest` harness with real `prop_assume!` /
/// `prop_assert!` checks and accepted/generated habitation counters.
/// Rejects `power_of_two_guard` unless the parameter is an unsigned narrow
/// integer with a matching `IsPowerOfTwo(Var(param))` requires clause.
pub fn emit_proptest_harness(contract: &FnContract, cases: u32) -> Result<EmittedBundle, String> {
    if cases == 0 {
        return Err("proptest cases must be at least 1".to_string());
    }
    let ptr_bits = validate_fn_contract_idents(contract)?;
    let caps = AdapterCapabilities { tool: "proptest", max_clause_class: ClauseClass::Executable };
    let digest = contract.spec_closure_sha256();
    let req_types = contract.requires_var_types();
    let var_types = contract.var_types();
    let mut checked = Vec::new();
    let mut assumed = Vec::new();
    let mut unchecked = Vec::new();
    let reqs =
        lower_fn_clauses(&contract.requires, &req_types, &caps, &mut assumed, &mut unchecked);
    let enss = lower_fn_clauses(&contract.ensures, &var_types, &caps, &mut checked, &mut unchecked);

    let mut strategies = Vec::new();
    for p in &contract.params {
        if p.power_of_two_guard {
            strategies.push(format!(
                "{} in (0u32..{}::BITS).prop_map(|k| 1{} << k)",
                p.name,
                p.ty.rust_name(),
                p.ty.rust_name()
            ));
        } else {
            strategies.push(format!("{} in any::<{}>()", p.name, p.ty.rust_name()));
        }
    }

    let fn_id = fn_contract_slug(&contract.fn_path);
    let stat_slug = fn_id.to_ascii_uppercase();
    let mut body = String::new();
    body.push_str(&format!(
        "        PROPTEST_GENERATED_{stat_slug}.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n"
    ));
    for (_, expr) in &reqs {
        body.push_str(&format!("        prop_assume!({expr});\n"));
    }
    body.push_str(&format!(
        "        PROPTEST_ACCEPTED_{stat_slug}.fetch_add(1, std::sync::atomic::Ordering::Relaxed);\n"
    ));
    let call_args: Vec<&str> = contract.params.iter().map(|p| p.name.as_str()).collect();
    body.push_str(&format!("        let ret = {}({});\n", contract.fn_path, call_args.join(", ")));
    for (name, expr) in &enss {
        let msg = rust_quote(&format!("ensures clause `{name}` failed"));
        body.push_str(&format!("        prop_assert!({expr}, \"{{}}\", {msg});\n"));
    }

    let ptr_guard = ptr_bits.map_or_else(String::new, |bits| {
        format!("const _: () = assert!(usize::BITS == {bits});\n")
    });
    let code = format!(
        concat!(
            "// spec_closure_sha256: {digest}\n",
            "{ptr_guard}",
            "static PROPTEST_GENERATED_{stat_slug}: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n",
            "static PROPTEST_ACCEPTED_{stat_slug}: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);\n",
            "proptest! {{\n",
            "    #![proptest_config(ProptestConfig::with_cases({cases}))]\n",
            "    #[test]\n",
            "    fn proptest_{fn_id}({strats}) {{\n",
            "{body}",
            "    }}\n",
            "}}\n"
        ),
        digest = digest,
        ptr_guard = ptr_guard,
        stat_slug = stat_slug,
        cases = cases,
        fn_id = fn_id,
        strats = strategies.join(", "),
        body = body,
    );
    Ok(EmittedBundle {
        spec_digest: digest,
        files: vec![(format!("proptest_{fn_id}.rs"), code)],
        checked_clauses: checked,
        assumed_clauses: assumed,
        unchecked_clauses: unchecked,
    })
}

/// Emits a contract-bearing wrapper `contract_<fn>` annotated with
/// `kani::requires` / `kani::ensures` (so parameter names are in scope under
/// `cfg(kani)`), a matching zero-arg `#[cfg(any(kani, test))]`
/// `kani::proof_for_contract(contract_<fn>)` harness with `kani::cover!` and
/// postcondition assertions, and a stock `cargo test` concrete-playback shim.
pub fn emit_kani_contract(
    contract: &FnContract,
    unwind: Option<u32>,
) -> Result<EmittedBundle, String> {
    let ptr_bits = validate_fn_contract_idents(contract)?;
    let caps = AdapterCapabilities { tool: "kani", max_clause_class: ClauseClass::Executable };
    let digest = contract.spec_closure_sha256();
    let req_types = contract.requires_var_types();
    let var_types = contract.var_types();
    let mut checked = Vec::new();
    let mut assumed = Vec::new();
    let mut unchecked = Vec::new();
    let reqs =
        lower_fn_clauses(&contract.requires, &req_types, &caps, &mut assumed, &mut unchecked);
    let enss = lower_fn_clauses(&contract.ensures, &var_types, &caps, &mut checked, &mut unchecked);

    let fn_slug = fn_contract_slug(&contract.fn_path);
    let wrapper_name = format!("contract_{fn_slug}");
    let params_sig: Vec<String> =
        contract.params.iter().map(|p| format!("{}: {}", p.name, p.ty.rust_name())).collect();
    let arg_names: Vec<&str> = contract.params.iter().map(|p| p.name.as_str()).collect();
    let unwind_attr = match unwind {
        Some(n) => format!("#[cfg_attr(kani, kani::unwind({n}))]\n"),
        None => "// loop-free target (universal with --unwinding-assertions)\n".to_string(),
    };

    let mut code = String::new();
    code.push_str(&format!("// spec_closure_sha256: {digest}\n"));
    if let Some(bits) = ptr_bits {
        code.push_str(&format!(
            "#[cfg(any(kani, test))]\nconst _: () = assert!(usize::BITS == {bits});\n"
        ));
    }
    code.push_str("#[cfg(any(kani, test))]\n");
    for (_, expr) in &reqs {
        code.push_str(&format!("#[cfg_attr(kani, kani::requires({expr}))]\n"));
    }
    for (_, expr) in &enss {
        code.push_str(&format!("#[cfg_attr(kani, kani::ensures(|&ret| {expr}))]\n"));
    }
    code.push_str(&format!(
        "pub fn {wrapper_name}({}) -> {} {{\n    {}({})\n}}\n\n",
        params_sig.join(", "),
        contract.return_ty.rust_name(),
        contract.fn_path,
        arg_names.join(", ")
    ));
    code.push_str("#[cfg(any(kani, test))]\n");
    let proof_attr = if reqs.is_empty() && enss.is_empty() {
        "#[cfg_attr(kani, kani::proof)]\n".to_string()
    } else {
        format!("#[cfg_attr(kani, kani::proof_for_contract({wrapper_name}))]\n")
    };
    code.push_str(&format!("{proof_attr}{unwind_attr}pub fn verify_{fn_slug}() {{\n"));
    for p in &contract.params {
        code.push_str(&format!("    let {}: {} = kani::any();\n", p.name, p.ty.rust_name()));
    }
    for (_, expr) in &reqs {
        code.push_str(&format!("    kani::assume({expr});\n"));
    }
    code.push_str("    kani::cover!(true, \"post_assumption_habitation\");\n");
    code.push_str(&format!("    let ret = {wrapper_name}({});\n", arg_names.join(", ")));
    for (name, expr) in &enss {
        let msg = rust_quote(&format!("ensures clause `{name}` failed"));
        code.push_str(&format!("    assert!({expr}, \"{{}}\", {msg});\n"));
    }
    code.push_str("}\n");

    Ok(EmittedBundle {
        spec_digest: digest,
        files: vec![(format!("kani_contract_{fn_slug}.rs"), code)],
        checked_clauses: checked,
        assumed_clauses: assumed,
        unchecked_clauses: unchecked,
    })
}

/// Emits the crate-level stock `cargo test` Kani concrete-playback shim once
/// per crate so multiple `emit_kani_contract` bundles coexist without colliding
/// on `mod kani` or `#[macro_export] kani_cover_shim`.
pub fn emit_kani_playback_shim() -> (String, String) {
    let shim = concat!(
        "// Stock `cargo test` concrete-playback shim (no cargo-kani required)\n",
        "#[cfg(all(test, not(kani)))]\n",
        "pub mod kani {\n",
        "    use std::cell::RefCell;\n",
        "    thread_local! { static QUEUE: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) }; }\n",
        "    pub trait PlaybackAny { fn from_le_bytes_vec(b: Vec<u8>) -> Self; }\n",
        "    macro_rules! impl_playback_int { ($($t:ty),*) => { $(impl PlaybackAny for $t {\n",
        "        fn from_le_bytes_vec(b: Vec<u8>) -> Self {\n",
        "            let arr: [u8; std::mem::size_of::<$t>()] = b.try_into().expect(\"integer byte width\");\n",
        "            <$t>::from_le_bytes(arr)\n",
        "        }\n",
        "    })* }; }\n",
        "    impl_playback_int!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);\n",
        "    pub fn concrete_playback_run<F: FnOnce()>(vals: Vec<Vec<u8>>, f: F) {\n",
        "        QUEUE.with(|q| *q.borrow_mut() = vals.into_iter().rev().collect());\n",
        "        f();\n",
        "    }\n",
        "    pub fn any<T: PlaybackAny>() -> T {\n",
        "        let bytes = QUEUE.with(|q| q.borrow_mut().pop().expect(\"concrete_vals exhausted\"));\n",
        "        T::from_le_bytes_vec(bytes)\n",
        "    }\n",
        "    pub fn assume(cond: bool) { assert!(cond, \"kani::assume failed in playback\"); }\n",
        "    #[macro_export]\n",
        "    macro_rules! kani_cover_shim { ($cond:expr, $msg:expr) => { assert!($cond, \"{}\", $msg); }; }\n",
        "    pub use crate::kani_cover_shim as cover;\n",
        "}\n"
    );
    ("kani_playback_shim.rs".to_string(), shim.to_string())
}

/// Emits a Stateright `impl stateright::Model` with module-level constants for
/// `proto.params`, real guards, Cartesian-product argument enumeration,
/// `rust_handler` calls, and `last_action` updates.
///
/// Any action missing `rust_guard` or `rust_handler` (or non-executable / empty
/// argument domain) is disclosed in `unchecked_clauses` and never claimed as
/// checked. Invariants are demoted to `unchecked_clauses` if zero actions are
/// lowered (`no_lowered_actions`), if any action is unlowered
/// (`partial_action_coverage`), or if `proto.state_bridge` lacks full field
/// observability (`partial_field_observability`, i.e. `ShadowWrapper`).
/// `proto.state_type` is validated and pinned in `protocol_spec_sha256`; the
/// emitted harness models `<Name>State` rather than binding directly to an
/// external Rust type.
pub fn emit_stateright_model(proto: &ProtocolSpec) -> Result<EmittedBundle, String> {
    validate_protocol_idents(proto)?;
    let digest = proto.protocol_spec_sha256();
    let mut checked = Vec::new();
    let mut unchecked = Vec::new();

    let mut lowered_actions = Vec::new();
    for a in &proto.actions {
        if a.clause_class > ClauseClass::FinitelyQuantified {
            unchecked.push((format!("action:{}", a.name), "non_executable_clause".to_string()));
            continue;
        }
        let has_empty_dom = a.args.iter().any(|arg| arg.finite_values.is_empty());
        match (&a.rust_guard, &a.rust_handler) {
            (Some(guard), Some(handler)) if !has_empty_dom => {
                checked.push(format!("action:{}", a.name));
                lowered_actions.push((a, guard.as_str(), handler.as_str()));
            }
            _ => {
                unchecked.push((format!("action:{}", a.name), "not_lowered".to_string()));
            }
        }
    }

    let mut always_props = String::new();
    let full_action_cov = !proto.actions.is_empty() && lowered_actions.len() == proto.actions.len();
    let full_obs = proto.state_bridge.full_field_observability();
    for inv in &proto.invariants {
        if lowered_actions.is_empty() {
            unchecked.push((format!("inv:{}", inv.name), "no_lowered_actions".to_string()));
        } else if !full_action_cov {
            unchecked.push((format!("inv:{}", inv.name), "partial_action_coverage".to_string()));
        } else if !full_obs {
            unchecked
                .push((format!("inv:{}", inv.name), "partial_field_observability".to_string()));
        } else if let Some(pred) = &inv.rust_predicate {
            checked.push(format!("inv:{}", inv.name));
            always_props.push_str(&format!(
                "                stateright::Property::always({}, |_, s: &Self::State| {pred}),\n",
                rust_quote(&inv.name)
            ));
        } else {
            unchecked.push((format!("inv:{}", inv.name), "not_lowered".to_string()));
        }
    }

    let mut param_consts = String::new();
    for (k, v) in &proto.params {
        param_consts.push_str(&format!(
            "    #[allow(non_upper_case_globals)]\n    pub const {k}: i64 = {v};\n"
        ));
    }

    let mut state_fields_code = String::new();
    let mut state_init_code = String::new();
    for f in &proto.state_fields {
        state_fields_code.push_str(&format!("        pub {}: {},\n", f.name, f.ty));
        state_init_code.push_str(&format!("                {}: {},\n", f.name, f.rust_init_expr));
    }

    let mut action_variants = String::new();
    let mut action_gen = String::new();
    let mut next_arms = String::new();
    let mut sometimes_props = String::new();
    for (a, guard, handler) in &lowered_actions {
        let arg_names: Vec<&str> = a.args.iter().map(|x| x.name.as_str()).collect();
        if a.args.is_empty() {
            action_variants.push_str(&format!("        {},\n", a.name));
            action_gen.push_str(&format!(
                "            if {guard} {{\n                actions.push({}Action::{});\n            }}\n",
                proto.name, a.name
            ));
            next_arms.push_str(&format!(
                concat!(
                    "                {proto}Action::{act} => {{\n",
                    "                    if !({guard}) {{ return ::core::option::Option::None; }}\n",
                    "                    let mut next = state.clone();\n",
                    "                    {handler}(&mut next);\n",
                    "                    next.last_action = ::core::option::Option::Some({act_lit});\n",
                    "                    ::core::option::Option::Some(next)\n",
                    "                }}\n"
                ),
                proto = proto.name,
                act = a.name,
                guard = guard,
                handler = handler,
                act_lit = rust_quote(&a.name),
            ));
        } else {
            let tys: Vec<&str> = a.args.iter().map(|x| x.rust_ty.as_str()).collect();
            action_variants.push_str(&format!("        {}({}),\n", a.name, tys.join(", ")));
            emit_cartesian_action_loops(&proto.name, &a.name, &a.args, guard, 0, &mut action_gen);
            next_arms.push_str(&format!(
                concat!(
                    "                {}Action::{}({args}) => {{\n",
                    "                    if !({guard}) {{ return ::core::option::Option::None; }}\n",
                    "                    let mut next = state.clone();\n",
                    "                    {handler}(&mut next, {args});\n",
                    "                    next.last_action = ::core::option::Option::Some({act_lit});\n",
                    "                    ::core::option::Option::Some(next)\n",
                    "                }}\n"
                ),
                proto.name,
                a.name,
                args = arg_names.join(", "),
                guard = guard,
                handler = handler,
                act_lit = rust_quote(&a.name),
            ));
        }
        sometimes_props.push_str(&format!(
            "                stateright::Property::sometimes({}, |_, s: &Self::State| s.last_action == ::core::option::Option::Some({})),\n",
            rust_quote(&format!("habited:{}", a.name)),
            rust_quote(&a.name)
        ));
    }

    let next_body = if lowered_actions.is_empty() {
        "            let _ = (state, action);\n            ::core::option::Option::None\n"
            .to_string()
    } else {
        format!("            match action {{\n{next_arms}            }}\n")
    };

    let mod_attr = match proto.state_bridge {
        StateBridgeMode::InCrateView => concat!(
            "// state_projection: in_crate_view\n",
            "#[cfg(all(test, anneal_model_view))]\n",
            "#[allow(missing_docs, unreachable_pub)]\n"
        ),
        StateBridgeMode::ModelViewTrait => "// state_projection: model_view_trait\n",
        StateBridgeMode::ShadowWrapper => {
            "// state_projection: shadow_wrapper (invariants demoted: partial_field_observability)\n"
        }
    };

    let mod_name = format!("{}_model", proto.name.to_lowercase());
    let code = format!(
        concat!(
            "// protocol_spec_sha256: {digest}\n",
            "{mod_attr}",
            "pub mod {mod_name} {{\n",
            "{param_consts}",
            "    #[derive(Clone, Debug, PartialEq, Eq, Hash)]\n",
            "    pub struct {name}State {{\n{fields}        pub last_action: ::core::option::Option<&'static str>,\n    }}\n",
            "    #[derive(Clone, Debug, PartialEq, Eq, Hash)]\n",
            "    pub enum {name}Action {{\n{variants}    }}\n",
            "    pub struct {name}Model;\n",
            "    impl stateright::Model for {name}Model {{\n",
            "        type State = {name}State;\n",
            "        type Action = {name}Action;\n",
            "        fn init_states(&self) -> Vec<Self::State> {{\n",
            "            vec![{name}State {{\n{init}                last_action: ::core::option::Option::None,\n            }}]\n",
            "        }}\n",
            "        fn actions(&self, state: &Self::State, actions: &mut Vec<Self::Action>) {{\n",
            "            let _ = (state, &mut *actions);\n",
            "{action_gen}",
            "        }}\n",
            "        fn next_state(&self, state: &Self::State, action: Self::Action) -> ::core::option::Option<Self::State> {{\n",
            "{next_body}",
            "        }}\n",
            "        fn properties(&self) -> Vec<stateright::Property<Self>> {{\n",
            "            vec![\n{always}{sometimes}            ]\n",
            "        }}\n",
            "    }}\n",
            "}}\n"
        ),
        digest = digest,
        mod_attr = mod_attr,
        mod_name = mod_name,
        param_consts = param_consts,
        name = proto.name,
        fields = state_fields_code,
        variants = action_variants,
        init = state_init_code,
        action_gen = action_gen,
        next_body = next_body,
        always = always_props,
        sometimes = sometimes_props,
    );

    Ok(EmittedBundle {
        spec_digest: digest,
        files: vec![(format!("{}_stateright.rs", proto.name.to_lowercase()), code)],
        checked_clauses: checked,
        assumed_clauses: Vec::new(),
        unchecked_clauses: unchecked,
    })
}

fn emit_cartesian_action_loops(
    proto_name: &str,
    action_name: &str,
    args: &[ActionArg],
    guard: &str,
    depth: usize,
    out: &mut String,
) {
    let indent = " ".repeat(12 + depth * 4);
    if depth == args.len() {
        let names: Vec<&str> = args.iter().map(|a| a.name.as_str()).collect();
        out.push_str(&format!("{indent}if {guard} {{\n"));
        out.push_str(&format!(
            "{indent}    actions.push({proto_name}Action::{action_name}({}));\n",
            names.join(", ")
        ));
        out.push_str(&format!("{indent}}}\n"));
        return;
    }
    let arg = &args[depth];
    let vals: Vec<String> = arg.finite_values.iter().map(|v| v.to_string()).collect();
    out.push_str(&format!(
        "{indent}for &{} in ({{ let __dom: &[{}] = &[{}]; __dom }}) {{\n",
        arg.name,
        arg.rust_ty,
        vals.join(", ")
    ));
    emit_cartesian_action_loops(proto_name, action_name, args, guard, depth + 1, out);
    out.push_str(&format!("{indent}}}\n"));
}

/// Emits TLA+/TLC artifacts: `<Name>.tla`, `<Name>.cfg`, and ONE isolated
/// `Next<Action>BugControl` operator + `<Name><Action>BugControl.cfg` per
/// mutated action so no mutant can mask another.
///
/// Emits `EXTENDS Integers, Sequences`, `CONSTANTS` + `.cfg` assignments for
/// `proto.params`, parenthesized guards/effects, and `_action` excluded via
/// `VIEW View`.
pub fn emit_tlc_module(proto: &ProtocolSpec) -> Result<EmittedBundle, String> {
    validate_protocol_idents(proto)?;
    if proto.actions.is_empty() {
        return Err("protocol must declare at least one action".to_string());
    }
    let digest = proto.protocol_spec_sha256();
    let mut checked = Vec::new();
    let mut unchecked = Vec::new();
    let mut emitted_actions = Vec::new();
    for a in &proto.actions {
        if a.clause_class > ClauseClass::FinitelyQuantified {
            unchecked.push((format!("action:{}", a.name), "non_executable_clause".to_string()));
            continue;
        }
        if a.args.iter().any(|arg| arg.finite_values.is_empty()) {
            return Err(format!(
                "action `{}` has an argument with an empty finite_values domain",
                a.name
            ));
        }
        checked.push(format!("action:{}", a.name));
        emitted_actions.push(a);
    }
    let full_action_cov = emitted_actions.len() == proto.actions.len();
    let full_obs = proto.state_bridge.full_field_observability();
    for inv in &proto.invariants {
        if emitted_actions.is_empty() {
            unchecked.push((format!("inv:{}", inv.name), "no_lowered_actions".to_string()));
        } else if !full_action_cov {
            unchecked.push((format!("inv:{}", inv.name), "partial_action_coverage".to_string()));
        } else if !full_obs {
            unchecked
                .push((format!("inv:{}", inv.name), "partial_field_observability".to_string()));
        } else {
            checked.push(format!("inv:{}", inv.name));
        }
    }

    let model_vars: Vec<&str> = proto.state_fields.iter().map(|f| f.name.as_str()).collect();
    let mut all_vars = model_vars.clone();
    all_vars.push("_action");

    let mut tla = String::new();
    tla.push_str(&format!("\\* protocol_spec_sha256: {digest}\n"));
    tla.push_str(&format!("---- MODULE {} ----\n", proto.name));
    tla.push_str("EXTENDS Integers, Sequences\n");
    if !proto.params.is_empty() {
        let const_names: Vec<&str> = proto.params.keys().map(|s| s.as_str()).collect();
        tla.push_str(&format!("CONSTANTS {}\n", const_names.join(", ")));
    }
    tla.push_str(&format!("VARIABLES {}\n\n", all_vars.join(", ")));
    tla.push_str(&format!("View == <<{}>>\n\n", model_vars.join(", ")));
    tla.push_str("Init ==\n");
    for f in &proto.state_fields {
        tla.push_str(&format!("  /\\ {} = ({})\n", f.name, f.init_expr));
    }
    tla.push_str("  /\\ _action = \"NONE\"\n\n");

    let mut next_disjuncts: Vec<String> = Vec::new();
    let mut per_mutant: Vec<(usize, String, String)> = Vec::new();
    for (emitted_idx, a) in emitted_actions.iter().enumerate() {
        let arg_names: Vec<&str> = a.args.iter().map(|x| x.name.as_str()).collect();
        let sig = if arg_names.is_empty() {
            a.name.clone()
        } else {
            format!("{}({})", a.name, arg_names.join(", "))
        };
        let args_tuple = if arg_names.is_empty() {
            "<<>>".to_string()
        } else {
            format!("<<{}>>", arg_names.join(", "))
        };
        tla.push_str(&format!(
            "{sig} ==\n  /\\ ({})\n  /\\ ({})\n  /\\ _action' = [name |-> \"{}\", args |-> {args_tuple}]\n\n",
            a.guard_tla, a.effect_tla, a.name
        ));

        let call = wrap_quantifiers(&a.args, &sig);
        next_disjuncts.push(call);

        if let Some(bug_eff) = &a.bug_effect_tla {
            let bug_sig = if arg_names.is_empty() {
                format!("{}BugControl", a.name)
            } else {
                format!("{}BugControl({})", a.name, arg_names.join(", "))
            };
            tla.push_str(&format!(
                "{bug_sig} ==\n  /\\ ({})\n  /\\ ({bug_eff})\n  /\\ _action' = [name |-> \"{}\", args |-> {args_tuple}]\n\n",
                a.guard_tla, a.name
            ));
            per_mutant.push((emitted_idx, a.name.clone(), wrap_quantifiers(&a.args, &bug_sig)));
        }
    }

    if next_disjuncts.is_empty() {
        tla.push_str("Next == FALSE\n\n");
    } else {
        tla.push_str(&format!("Next ==\n  \\/ {}\n\n", next_disjuncts.join("\n  \\/ ")));
    }
    for (mut_idx, act_name, bug_call) in &per_mutant {
        let mut disjuncts = next_disjuncts.clone();
        disjuncts[*mut_idx] = bug_call.clone();
        tla.push_str(&format!(
            "Next{act_name}BugControl ==\n  \\/ {}\n\n",
            disjuncts.join("\n  \\/ ")
        ));
    }
    for inv in &proto.invariants {
        tla.push_str(&format!("{} == {}\n", inv.name, inv.tla_body));
    }
    tla.push_str("====\n");

    let mut const_cfg = String::new();
    for (k, v) in &proto.params {
        const_cfg.push_str(&format!("CONSTANT {k} = {v}\n"));
    }
    let inv_lines: String =
        proto.invariants.iter().map(|inv| format!("INVARIANT {}\n", inv.name)).collect();
    let cfg = format!(
        "\\* protocol_spec_sha256: {digest}\n{const_cfg}INIT Init\nNEXT Next\nVIEW View\n{inv_lines}CHECK_DEADLOCK FALSE\n"
    );
    let mut files =
        vec![(format!("{}.tla", proto.name), tla), (format!("{}.cfg", proto.name), cfg)];
    for (_, act_name, _) in &per_mutant {
        let bug_cfg = format!(
            "\\* protocol_spec_sha256: {digest}\n\\* discrimination control for `{act_name}`: expected_exit_code = 12\n{const_cfg}INIT Init\nNEXT Next{act_name}BugControl\nVIEW View\n{inv_lines}CHECK_DEADLOCK FALSE\n"
        );
        files.push((format!("{}{act_name}BugControl.cfg", proto.name), bug_cfg));
    }

    Ok(EmittedBundle {
        spec_digest: digest,
        files,
        checked_clauses: checked,
        assumed_clauses: Vec::new(),
        unchecked_clauses: unchecked,
    })
}

fn wrap_quantifiers(args: &[ActionArg], call: &str) -> String {
    if args.is_empty() {
        return call.to_string();
    }
    let quants: Vec<String> = args
        .iter()
        .map(|arg| {
            let vals: Vec<String> = arg.finite_values.iter().map(|v| v.to_string()).collect();
            format!("\\E {} \\in {{{}}}", arg.name, vals.join(", "))
        })
        .collect();
    format!("({} : {call})", quants.join(" : "))
}
