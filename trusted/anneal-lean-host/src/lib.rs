// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ring-0 Lean 4 verification host, toolchain admission, sandboxing, NDJSON
//! structural comparator, and audited embedded resource bundle for **Anneal**.
//!
//! This crate isolates the shared Lean-side verification runtime from the
//! `cargo-anneal` CLI driver so that both `cargo-anneal` and `anneal-audit`
//! depend on a minimal Ring-0 host library without pulling CLI, setup, or
//! Ring-1 capture code into the auditor's dependency graph.

#[doc(hidden)]
pub mod bundle;
#[doc(hidden)]
pub mod core;
#[forbid(unsafe_code)]
pub mod ndjson_comparator;
#[doc(hidden)]
pub mod olean_cache;
#[doc(hidden)]
pub mod sandbox;
#[doc(hidden)]
pub mod stage;
#[doc(hidden)]
pub mod sys_util;
#[doc(hidden)]
pub mod target;
#[doc(hidden)]
pub mod theory_bundle;
#[doc(hidden)]
pub mod toolchain;
#[doc(hidden)]
pub mod trusted_bundle;

#[doc(hidden)]
pub const EMBEDDED_BUNDLE_SOURCES: &[(&str, &str)] = bundle::EMBEDDED_BUNDLE_SOURCES;
#[doc(hidden)]
pub const EMBEDDED_THEORY_BUNDLE_JSON: &str = bundle::EMBEDDED_THEORY_BUNDLE_JSON;

pub use core::Failure;
#[doc(hidden)]
pub use core::{
    IR_PARTS, ImportEdge, ModuleArtifacts, OLEAN_PARTS, PARTS, SPECIFICATION_MANIFEST_VERSION,
    is_clean_relative_path, is_lean_ident, is_sha256_hex, sha256_bytes,
    specification_manifest_sha256, topo_sort_modules,
};

pub use ndjson_comparator::{
    CanonicalClosureParity, ClosureEntry, NdjsonAuditVerdict, PINNED_INIT_PRIMITIVES,
    PINNED_SYSTEM_PLATFORM_DECLS, STANDARD_PERMITTED_AXIOMS, SkippedKernel,
    StructuralCompareRequest, StructuralCompareSummary,
};
pub use sandbox::{ActiveSandbox, SandboxMode};
pub use stage::{Checker, source_starts_with_module_keyword};
#[doc(hidden)]
pub use sys_util::{SafeFs, SysSanitizer, TempFileGuard};
#[doc(hidden)]
pub use target::{
    ModuleAdmission, PrefixOrigin, PreparedSessionObligation, TargetProgress, is_prefix_module,
};
pub use target::{TargetAuditRequest, TargetBindings, TargetModule, TargetRole};
#[doc(hidden)]
pub use toolchain::{
    AdmittedToolchain, CandidateFeature, FOUNDATION_AXIOMS, LOCKED_LEAN_RUNTIMES,
    LOCKED_LEAN_SHA256, LOCKED_LEAN_X86_64_LINUX_RUNTIME_LIBS, LOCKED_LEAN_X86_64_LINUX_SHA256,
    LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256, LockedLeanRuntime, NdjsonComparatorTools,
    ParallelDagPlan, PreflightHeader, PreflightResult, TOOLCHAIN, TrustTier,
    UNPINNED_FOUNDATION_MODULES, default_compile_workers, default_lean_search_bases_from_env,
    parse_trusted_tier_directive, read_regular_file_deref, read_regular_file_strict, regular,
    run_parallel_dag, sha256_file, sha256_file_deref, stage_regular_file,
    verify_sysroot_foundation_dir, verify_sysroot_runtime_libs_for_sha,
};
pub use toolchain::{Json, default_lean_path};
