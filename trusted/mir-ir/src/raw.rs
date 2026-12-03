// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Five-table lossless Stage-O bundle (`raw-mir-v1.json`) emitted by
//! compiler-coupled observers and consumed by compiler-independent Stage-L
//! lowering.

use std::collections::{BTreeMap, BTreeSet};

use anneal_core_verified::{JsonValue, parse_json};

use crate::{
    MAX_ALIGN_LOG2, MAX_ISIZE_BYTES, RAW_MIR_SCHEMA_VERSION, check_allowed_keys, expect_obj,
    is_sha40_hex, is_sha256_hex, is_valid_pkg_key, j_opt_str, j_str, j_str_vec, j_u32, j_u32_vec,
    j_u64, j_u64_vec, req_arr, req_bool, req_field, req_opt_str, req_str, req_str_vec, req_u32,
    req_u32_vec, req_u64, req_u64_vec,
};

fn is_valid_iso_date(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    for (idx, &ch) in b.iter().enumerate() {
        if idx != 4 && idx != 7 && !ch.is_ascii_digit() {
            return false;
        }
    }
    let Ok(year) = s[0..4].parse::<u32>() else {
        return false;
    };
    let Ok(month) = s[5..7].parse::<u32>() else {
        return false;
    };
    let Ok(day) = s[8..10].parse::<u32>() else {
        return false;
    };
    let is_leap = (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400);
    let max_day = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap {
                29
            } else {
                28
            }
        }
        _ => return false,
    };
    day >= 1 && day <= max_day
}

fn validate_rel_path(path: &str, ctx: &str) -> Result<(), String> {
    if path.is_empty() {
        return Err(format!("{ctx} must be non-empty"));
    }
    if path.starts_with('/') || path.ends_with('/') || path.contains('\\') || path.contains('\0') {
        return Err(format!("{ctx} must be a normalized POSIX relative path, got `{path}`"));
    }
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(format!("{ctx} contains invalid path segment `{seg}` in `{path}`"));
        }
    }
    Ok(())
}

/// Capture phase within a translation unit (`single`, `pre`, or `post`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CapturePhase {
    Single,
    Pre,
    Post,
}

impl CapturePhase {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Single => "single",
            Self::Pre => "pre",
            Self::Post => "post",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "single" => Ok(Self::Single),
            "pre" => Ok(Self::Pre),
            "post" => Ok(Self::Post),
            other => Err(format!("invalid capture phase `{other}`")),
        }
    }
}

/// Dynamic vs. static linkage mode of the Stage-O observer binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkageMode {
    DynamicDso,
    StaticExe,
}

impl LinkageMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DynamicDso => "DynamicDso",
            Self::StaticExe => "StaticExe",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "DynamicDso" => Ok(Self::DynamicDso),
            "StaticExe" => Ok(Self::StaticExe),
            other => Err(format!("invalid linkage mode `{other}`")),
        }
    }
}

/// Pre-expansion feature gate status recorded by Stage O.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeatureGateStatus {
    Enforced,
    Unverified,
}

impl FeatureGateStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Enforced => "enforced",
            Self::Unverified => "unverified",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "enforced" => Ok(Self::Enforced),
            "unverified" => Ok(Self::Unverified),
            other => Err(format!("invalid pre_expansion_feature_gate `{other}`")),
        }
    }
}

/// Runtime-checked compiler identity recorded by Stage O.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuiltAgainst {
    pub version: String,
    pub commit: String,
    pub commit_date: String,
    pub active_epoch: String,
    pub epoch_origin: String,
    pub active_caps: Vec<String>,
}

impl BuiltAgainst {
    pub fn validate(&self) -> Result<(), String> {
        if self.version.is_empty() {
            return Err("built_against.version must be non-empty".to_owned());
        }
        if !is_sha40_hex(&self.commit) {
            return Err(format!("built_against.commit must be 40-hex, got `{}`", self.commit));
        }
        if !is_valid_iso_date(&self.commit_date) {
            return Err(format!(
                "built_against.commit_date must be valid YYYY-MM-DD, got `{}`",
                self.commit_date
            ));
        }
        if self.active_epoch.is_empty() || self.epoch_origin.is_empty() {
            return Err("built_against epoch fields must be non-empty".to_owned());
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("active_caps".to_owned(), j_str_vec(&self.active_caps));
        m.insert("active_epoch".to_owned(), j_str(&self.active_epoch));
        m.insert("commit".to_owned(), j_str(&self.commit));
        m.insert("commit_date".to_owned(), j_str(&self.commit_date));
        m.insert("epoch_origin".to_owned(), j_str(&self.epoch_origin));
        m.insert("version".to_owned(), j_str(&self.version));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "built_against")?;
        check_allowed_keys(
            obj,
            &["active_caps", "active_epoch", "commit", "commit_date", "epoch_origin", "version"],
            "built_against",
        )?;
        let out = Self {
            version: req_str(obj, "version", "built_against")?.to_owned(),
            commit: req_str(obj, "commit", "built_against")?.to_owned(),
            commit_date: req_str(obj, "commit_date", "built_against")?.to_owned(),
            active_epoch: req_str(obj, "active_epoch", "built_against")?.to_owned(),
            epoch_origin: req_str(obj, "epoch_origin", "built_against")?.to_owned(),
            active_caps: req_str_vec(obj, "active_caps", "built_against")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Normalized source-file digest in Table 1 (`compiler_and_inputs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFileDigest {
    pub rel_path: String,
    pub fd_sha256: String,
}

impl SourceFileDigest {
    pub fn validate(&self) -> Result<(), String> {
        validate_rel_path(&self.rel_path, "source_file.rel_path")?;
        if !is_sha256_hex(&self.fd_sha256) {
            return Err(format!("source_file.fd_sha256: invalid SHA-256 `{}`", self.fd_sha256));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("fd_sha256".to_owned(), j_str(&self.fd_sha256));
        m.insert("rel_path".to_owned(), j_str(&self.rel_path));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "source_file")?;
        check_allowed_keys(obj, &["fd_sha256", "rel_path"], "source_file")?;
        let out = Self {
            rel_path: req_str(obj, "rel_path", "source_file")?.to_owned(),
            fd_sha256: req_str(obj, "fd_sha256", "source_file")?.to_owned(),
        };
        out.validate()?;
        Ok(out)
    }
}

/// Crate identity recorded for the subject crate or an external dependency.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrateIdentity {
    pub crate_name: String,
    pub pkg_key: String,
    pub self_svh: String,
    pub self_rmeta_sha256: Option<String>,
}

impl CrateIdentity {
    pub fn validate(&self) -> Result<(), String> {
        if self.crate_name.is_empty() {
            return Err("self_crate.crate_name must be non-empty".to_owned());
        }
        if !is_valid_pkg_key(&self.pkg_key) {
            return Err(format!("invalid pkg_key `{}`", self.pkg_key));
        }
        if self.self_svh.is_empty() {
            return Err("self_crate.self_svh must be non-empty".to_owned());
        }
        if let Some(ref h) = self.self_rmeta_sha256
            && !is_sha256_hex(h)
        {
            return Err(format!("invalid self_rmeta_sha256 `{h}`"));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("crate_name".to_owned(), j_str(&self.crate_name));
        m.insert("pkg_key".to_owned(), j_str(&self.pkg_key));
        m.insert("self_rmeta_sha256".to_owned(), j_opt_str(&self.self_rmeta_sha256));
        m.insert("self_svh".to_owned(), j_str(&self.self_svh));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "self_crate")?;
        check_allowed_keys(
            obj,
            &["crate_name", "pkg_key", "self_rmeta_sha256", "self_svh"],
            "self_crate",
        )?;
        let out = Self {
            crate_name: req_str(obj, "crate_name", "self_crate")?.to_owned(),
            pkg_key: req_str(obj, "pkg_key", "self_crate")?.to_owned(),
            self_svh: req_str(obj, "self_svh", "self_crate")?.to_owned(),
            self_rmeta_sha256: req_opt_str(obj, "self_rmeta_sha256", "self_crate")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// External `--extern` crate input observed during Stage O.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExternInput {
    pub crate_name: String,
    pub pkg_key: String,
    pub stable_crate_id: String,
    pub svh: String,
    pub rmeta_sha256: String,
}

impl ExternInput {
    pub fn validate(&self) -> Result<(), String> {
        if self.crate_name.is_empty() {
            return Err("extern_input.crate_name must be non-empty".to_owned());
        }
        if !is_valid_pkg_key(&self.pkg_key) {
            return Err(format!("extern_input: invalid pkg_key `{}`", self.pkg_key));
        }
        if self.stable_crate_id.is_empty() {
            return Err("extern_input.stable_crate_id must be non-empty".to_owned());
        }
        if self.svh.is_empty() {
            return Err("extern_input.svh must be non-empty".to_owned());
        }
        if !is_sha256_hex(&self.rmeta_sha256) {
            return Err(format!(
                "extern_input.rmeta_sha256: invalid SHA-256 `{}`",
                self.rmeta_sha256
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("crate_name".to_owned(), j_str(&self.crate_name));
        m.insert("pkg_key".to_owned(), j_str(&self.pkg_key));
        m.insert("rmeta_sha256".to_owned(), j_str(&self.rmeta_sha256));
        m.insert("stable_crate_id".to_owned(), j_str(&self.stable_crate_id));
        m.insert("svh".to_owned(), j_str(&self.svh));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "extern_input")?;
        check_allowed_keys(
            obj,
            &["crate_name", "pkg_key", "rmeta_sha256", "stable_crate_id", "svh"],
            "extern_input",
        )?;
        let out = Self {
            crate_name: req_str(obj, "crate_name", "extern_input")?.to_owned(),
            pkg_key: req_str(obj, "pkg_key", "extern_input")?.to_owned(),
            stable_crate_id: req_str(obj, "stable_crate_id", "extern_input")?.to_owned(),
            svh: req_str(obj, "svh", "extern_input")?.to_owned(),
            rmeta_sha256: req_str(obj, "rmeta_sha256", "extern_input")?.to_owned(),
        };
        out.validate()?;
        Ok(out)
    }
}

/// Proc-macro shared library observed in the Stage-O process closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcMacroDso {
    pub crate_name: String,
    pub fd_sha256: String,
}

impl ProcMacroDso {
    pub fn validate(&self) -> Result<(), String> {
        if self.crate_name.is_empty() {
            return Err("proc_macro_dso.crate_name must be non-empty".to_owned());
        }
        if !is_sha256_hex(&self.fd_sha256) {
            return Err(format!("proc_macro_dso.fd_sha256: invalid SHA-256 `{}`", self.fd_sha256));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("crate_name".to_owned(), j_str(&self.crate_name));
        m.insert("fd_sha256".to_owned(), j_str(&self.fd_sha256));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "proc_macro_dso")?;
        check_allowed_keys(obj, &["crate_name", "fd_sha256"], "proc_macro_dso")?;
        let out = Self {
            crate_name: req_str(obj, "crate_name", "proc_macro_dso")?.to_owned(),
            fd_sha256: req_str(obj, "fd_sha256", "proc_macro_dso")?.to_owned(),
        };
        out.validate()?;
        Ok(out)
    }
}

/// Table 1: compiler identity, sysroot, environment, and input digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompilerAndInputs {
    pub built_against: BuiltAgainst,
    pub linkage_mode: LinkageMode,
    pub driver_sysroot_sha256: String,
    pub static_driver_link_manifest_sha256: Option<String>,
    pub effective_cfg_sha256: String,
    pub phi_mir_sha256: String,
    pub allowed_features_sha256: String,
    pub declared_env_sha256: String,
    pub env_depinfo_sha256: String,
    pub post_expansion_ast_sha256: String,
    pub source_closure_sha256: String,
    pub source_files: Vec<SourceFileDigest>,
    pub self_crate: CrateIdentity,
    pub proc_macro_dso_closure: Vec<ProcMacroDso>,
    pub extern_inputs: Vec<ExternInput>,
    pub extern_inputs_sha256: String,
    pub pre_expansion_feature_gate: FeatureGateStatus,
}

impl CompilerAndInputs {
    pub fn validate(&self) -> Result<(), String> {
        self.built_against.validate()?;
        self.self_crate.validate()?;
        for (name, hex) in [
            ("driver_sysroot_sha256", &self.driver_sysroot_sha256),
            ("effective_cfg_sha256", &self.effective_cfg_sha256),
            ("phi_mir_sha256", &self.phi_mir_sha256),
            ("allowed_features_sha256", &self.allowed_features_sha256),
            ("declared_env_sha256", &self.declared_env_sha256),
            ("env_depinfo_sha256", &self.env_depinfo_sha256),
            ("post_expansion_ast_sha256", &self.post_expansion_ast_sha256),
            ("source_closure_sha256", &self.source_closure_sha256),
            ("extern_inputs_sha256", &self.extern_inputs_sha256),
        ] {
            if !is_sha256_hex(hex) {
                return Err(format!("compiler_and_inputs.{name}: invalid SHA-256 `{hex}`"));
            }
        }
        if let Some(ref h) = self.static_driver_link_manifest_sha256
            && !is_sha256_hex(h)
        {
            return Err(format!(
                "compiler_and_inputs.static_driver_link_manifest_sha256: invalid SHA-256 `{h}`"
            ));
        }
        if self.linkage_mode == LinkageMode::StaticExe
            && self.static_driver_link_manifest_sha256.is_none()
        {
            return Err("StaticExe linkage requires static_driver_link_manifest_sha256".to_owned());
        }
        let mut seen_paths = BTreeSet::new();
        for sf in &self.source_files {
            sf.validate()?;
            if !seen_paths.insert(sf.rel_path.as_str()) {
                return Err(format!("duplicate source_file rel_path `{}`", sf.rel_path));
            }
        }
        let mut seen_proc_macros = BTreeSet::new();
        for dso in &self.proc_macro_dso_closure {
            dso.validate()?;
            if !seen_proc_macros.insert(dso.crate_name.as_str()) {
                return Err(format!("duplicate proc_macro_dso crate_name `{}`", dso.crate_name));
            }
        }
        let mut seen_extern_names = BTreeSet::new();
        let mut seen_extern_keys = BTreeSet::new();
        for ext in &self.extern_inputs {
            ext.validate()?;
            if !seen_extern_names.insert(ext.crate_name.as_str()) {
                return Err(format!("duplicate extern_input crate_name `{}`", ext.crate_name));
            }
            if !seen_extern_keys.insert(ext.pkg_key.as_str()) {
                return Err(format!("duplicate extern_input pkg_key `{}`", ext.pkg_key));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("allowed_features_sha256".to_owned(), j_str(&self.allowed_features_sha256));
        m.insert("built_against".to_owned(), self.built_against.to_json());
        m.insert("declared_env_sha256".to_owned(), j_str(&self.declared_env_sha256));
        m.insert("driver_sysroot_sha256".to_owned(), j_str(&self.driver_sysroot_sha256));
        m.insert("effective_cfg_sha256".to_owned(), j_str(&self.effective_cfg_sha256));
        m.insert("env_depinfo_sha256".to_owned(), j_str(&self.env_depinfo_sha256));
        m.insert(
            "extern_inputs".to_owned(),
            JsonValue::Array(self.extern_inputs.iter().map(ExternInput::to_json).collect()),
        );
        m.insert("extern_inputs_sha256".to_owned(), j_str(&self.extern_inputs_sha256));
        m.insert("linkage_mode".to_owned(), j_str(self.linkage_mode.as_str()));
        m.insert("phi_mir_sha256".to_owned(), j_str(&self.phi_mir_sha256));
        m.insert("post_expansion_ast_sha256".to_owned(), j_str(&self.post_expansion_ast_sha256));
        m.insert(
            "pre_expansion_feature_gate".to_owned(),
            j_str(self.pre_expansion_feature_gate.as_str()),
        );
        m.insert(
            "proc_macro_dso_closure".to_owned(),
            JsonValue::Array(
                self.proc_macro_dso_closure.iter().map(ProcMacroDso::to_json).collect(),
            ),
        );
        m.insert("self_crate".to_owned(), self.self_crate.to_json());
        m.insert("source_closure_sha256".to_owned(), j_str(&self.source_closure_sha256));
        m.insert(
            "source_files".to_owned(),
            JsonValue::Array(self.source_files.iter().map(SourceFileDigest::to_json).collect()),
        );
        m.insert(
            "static_driver_link_manifest_sha256".to_owned(),
            j_opt_str(&self.static_driver_link_manifest_sha256),
        );
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "compiler_and_inputs")?;
        check_allowed_keys(
            obj,
            &[
                "allowed_features_sha256",
                "built_against",
                "declared_env_sha256",
                "driver_sysroot_sha256",
                "effective_cfg_sha256",
                "env_depinfo_sha256",
                "extern_inputs",
                "extern_inputs_sha256",
                "linkage_mode",
                "phi_mir_sha256",
                "post_expansion_ast_sha256",
                "pre_expansion_feature_gate",
                "proc_macro_dso_closure",
                "self_crate",
                "source_closure_sha256",
                "source_files",
                "static_driver_link_manifest_sha256",
            ],
            "compiler_and_inputs",
        )?;
        let source_files = req_arr(obj, "source_files", "compiler_and_inputs")?
            .iter()
            .map(SourceFileDigest::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let proc_macro_dso_closure = req_arr(obj, "proc_macro_dso_closure", "compiler_and_inputs")?
            .iter()
            .map(ProcMacroDso::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let extern_inputs = req_arr(obj, "extern_inputs", "compiler_and_inputs")?
            .iter()
            .map(ExternInput::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self {
            built_against: BuiltAgainst::from_json(req_field(
                obj,
                "built_against",
                "compiler_and_inputs",
            )?)?,
            linkage_mode: LinkageMode::parse(req_str(obj, "linkage_mode", "compiler_and_inputs")?)?,
            driver_sysroot_sha256: req_str(obj, "driver_sysroot_sha256", "compiler_and_inputs")?
                .to_owned(),
            static_driver_link_manifest_sha256: req_opt_str(
                obj,
                "static_driver_link_manifest_sha256",
                "compiler_and_inputs",
            )?,
            effective_cfg_sha256: req_str(obj, "effective_cfg_sha256", "compiler_and_inputs")?
                .to_owned(),
            phi_mir_sha256: req_str(obj, "phi_mir_sha256", "compiler_and_inputs")?.to_owned(),
            allowed_features_sha256: req_str(
                obj,
                "allowed_features_sha256",
                "compiler_and_inputs",
            )?
            .to_owned(),
            declared_env_sha256: req_str(obj, "declared_env_sha256", "compiler_and_inputs")?
                .to_owned(),
            env_depinfo_sha256: req_str(obj, "env_depinfo_sha256", "compiler_and_inputs")?
                .to_owned(),
            post_expansion_ast_sha256: req_str(
                obj,
                "post_expansion_ast_sha256",
                "compiler_and_inputs",
            )?
            .to_owned(),
            source_closure_sha256: req_str(obj, "source_closure_sha256", "compiler_and_inputs")?
                .to_owned(),
            source_files,
            self_crate: CrateIdentity::from_json(req_field(
                obj,
                "self_crate",
                "compiler_and_inputs",
            )?)?,
            proc_macro_dso_closure,
            extern_inputs,
            extern_inputs_sha256: req_str(obj, "extern_inputs_sha256", "compiler_and_inputs")?
                .to_owned(),
            pre_expansion_feature_gate: FeatureGateStatus::parse(req_str(
                obj,
                "pre_expansion_feature_gate",
                "compiler_and_inputs",
            )?)?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Logical source span decoupled from host filesystem prefixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogicalSpan {
    pub file: String,
    pub line_start: u32,
    pub col_start: u32,
    pub line_end: u32,
    pub col_end: u32,
}

impl LogicalSpan {
    pub fn validate(&self) -> Result<(), String> {
        validate_rel_path(&self.file, "span.file")?;
        if self.line_start > self.line_end {
            return Err(format!(
                "span.line_start ({}) must be <= span.line_end ({})",
                self.line_start, self.line_end
            ));
        }
        if self.line_start == self.line_end && self.col_start > self.col_end {
            return Err(format!(
                "span.col_start ({}) must be <= span.col_end ({}) on line {}",
                self.col_start, self.col_end, self.line_start
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("col_end".to_owned(), j_u32(self.col_end));
        m.insert("col_start".to_owned(), j_u32(self.col_start));
        m.insert("file".to_owned(), j_str(&self.file));
        m.insert("line_end".to_owned(), j_u32(self.line_end));
        m.insert("line_start".to_owned(), j_u32(self.line_start));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "span")?;
        check_allowed_keys(
            obj,
            &["col_end", "col_start", "file", "line_end", "line_start"],
            "span",
        )?;
        let out = Self {
            file: req_str(obj, "file", "span")?.to_owned(),
            line_start: req_u32(obj, "line_start", "span")?,
            col_start: req_u32(obj, "col_start", "span")?,
            line_end: req_u32(obj, "line_end", "span")?,
            col_end: req_u32(obj, "col_end", "span")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Table 2 entry: crate definition census (`LocalDefId`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefCensusEntry {
    pub local_def_id: u32,
    pub def_kind: String,
    pub rust_path: String,
    pub span: LogicalSpan,
    pub visibility: String,
    pub is_unsafe: bool,
    pub generics: Vec<String>,
    pub where_predicates: Vec<String>,
    pub repr_attrs: Vec<String>,
    pub codegen_fn_attrs: Vec<String>,
}

impl DefCensusEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("codegen_fn_attrs".to_owned(), j_str_vec(&self.codegen_fn_attrs));
        m.insert("def_kind".to_owned(), j_str(&self.def_kind));
        m.insert("generics".to_owned(), j_str_vec(&self.generics));
        m.insert("is_unsafe".to_owned(), JsonValue::Bool(self.is_unsafe));
        m.insert("local_def_id".to_owned(), j_u32(self.local_def_id));
        m.insert("repr_attrs".to_owned(), j_str_vec(&self.repr_attrs));
        m.insert("rust_path".to_owned(), j_str(&self.rust_path));
        m.insert("span".to_owned(), self.span.to_json());
        m.insert("visibility".to_owned(), j_str(&self.visibility));
        m.insert("where_predicates".to_owned(), j_str_vec(&self.where_predicates));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "crate_def_census")?;
        check_allowed_keys(
            obj,
            &[
                "codegen_fn_attrs",
                "def_kind",
                "generics",
                "is_unsafe",
                "local_def_id",
                "repr_attrs",
                "rust_path",
                "span",
                "visibility",
                "where_predicates",
            ],
            "crate_def_census",
        )?;
        Ok(Self {
            local_def_id: req_u32(obj, "local_def_id", "crate_def_census")?,
            def_kind: req_str(obj, "def_kind", "crate_def_census")?.to_owned(),
            rust_path: req_str(obj, "rust_path", "crate_def_census")?.to_owned(),
            span: LogicalSpan::from_json(req_field(obj, "span", "crate_def_census")?)?,
            visibility: req_str(obj, "visibility", "crate_def_census")?.to_owned(),
            is_unsafe: req_bool(obj, "is_unsafe", "crate_def_census")?,
            generics: req_str_vec(obj, "generics", "crate_def_census")?,
            where_predicates: req_str_vec(obj, "where_predicates", "crate_def_census")?,
            repr_attrs: req_str_vec(obj, "repr_attrs", "crate_def_census")?,
            codegen_fn_attrs: req_str_vec(obj, "codegen_fn_attrs", "crate_def_census")?,
        })
    }
}

fn max_isize_for_ptr_bytes(ptr_bytes: Option<u64>) -> Result<u64, String> {
    match ptr_bytes {
        None | Some(8) => Ok(MAX_ISIZE_BYTES),
        Some(4) => Ok((1u64 << 31) - 1),
        Some(other) => Err(format!("invalid target_ptr_bytes {other} (expected 4 or 8)")),
    }
}

/// Computed concrete layout for a monomorphic type in Table 3.
///
/// Enforces Rust's target size bound ([`MAX_ISIZE_BYTES`] on 64-bit, `2^31 - 1`
/// on 32-bit), maximum alignment ([`MAX_ALIGN_LOG2`], `rustc_abi::Align::MAX`),
/// alignment divisibility (`size % (1 << align_log2) == 0`), and field offset
/// bounds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComputedLayout {
    pub size: u64,
    pub align_log2: u32,
    pub field_offsets: Vec<u64>,
}

impl ComputedLayout {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_inner(None)
    }

    pub fn validate_with_ptr_bytes(&self, ptr_bytes: u64) -> Result<(), String> {
        if ptr_bytes != 4 && ptr_bytes != 8 {
            return Err(format!("invalid target_ptr_bytes {ptr_bytes} (expected 4 or 8)"));
        }
        self.validate_inner(Some(ptr_bytes))
    }

    fn validate_inner(&self, ptr_bytes: Option<u64>) -> Result<(), String> {
        let max_isize = max_isize_for_ptr_bytes(ptr_bytes)?;
        if self.size > max_isize {
            return Err(format!("layout size {} exceeds max_isize_bytes ({max_isize})", self.size));
        }
        if self.align_log2 > MAX_ALIGN_LOG2 {
            return Err(format!("layout align_log2 {} exceeds {MAX_ALIGN_LOG2}", self.align_log2));
        }
        let align = 1u64 << self.align_log2;
        if !self.size.is_multiple_of(align) {
            return Err(format!(
                "layout size {} is not a multiple of alignment {align} (2^{})",
                self.size, self.align_log2
            ));
        }
        for (i, &offset) in self.field_offsets.iter().enumerate() {
            if offset > self.size {
                return Err(format!(
                    "layout field_offsets[{i}] ({offset}) exceeds layout size {}",
                    self.size
                ));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("align_log2".to_owned(), j_u32(self.align_log2));
        m.insert("field_offsets".to_owned(), j_u64_vec(&self.field_offsets));
        m.insert("size".to_owned(), j_u64(self.size));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "computed_layout")?;
        check_allowed_keys(obj, &["align_log2", "field_offsets", "size"], "computed_layout")?;
        let out = Self {
            size: req_u64(obj, "size", "computed_layout")?,
            align_log2: req_u32(obj, "align_log2", "computed_layout")?,
            field_offsets: req_u64_vec(obj, "field_offsets", "computed_layout")?,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Layout status for a `RawTy` arena entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutStatus {
    TooGeneric,
    Computed(ComputedLayout),
}

impl LayoutStatus {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::TooGeneric => {
                m.insert("kind".to_owned(), j_str("too_generic"));
            }
            Self::Computed(layout) => {
                m.insert("kind".to_owned(), j_str("computed"));
                m.insert("layout".to_owned(), layout.to_json());
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "layout_status")?;
        match req_str(obj, "kind", "layout_status")? {
            "too_generic" => {
                check_allowed_keys(obj, &["kind"], "layout_status")?;
                Ok(Self::TooGeneric)
            }
            "computed" => {
                check_allowed_keys(obj, &["kind", "layout"], "layout_status")?;
                Ok(Self::Computed(ComputedLayout::from_json(req_field(
                    obj,
                    "layout",
                    "layout_status",
                )?)?))
            }
            other => Err(format!("invalid layout_status.kind `{other}`")),
        }
    }
}

/// Deduplicated type entry in Table 3 (`ty_and_layout_arena`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawTyEntry {
    pub ty_id: u32,
    pub kind: String,
    pub canonical_repr: String,
    pub layout: LayoutStatus,
}

impl RawTyEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("canonical_repr".to_owned(), j_str(&self.canonical_repr));
        m.insert("kind".to_owned(), j_str(&self.kind));
        m.insert("layout".to_owned(), self.layout.to_json());
        m.insert("ty_id".to_owned(), j_u32(self.ty_id));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "raw_ty_entry")?;
        check_allowed_keys(obj, &["canonical_repr", "kind", "layout", "ty_id"], "raw_ty_entry")?;
        Ok(Self {
            ty_id: req_u32(obj, "ty_id", "raw_ty_entry")?,
            kind: req_str(obj, "kind", "raw_ty_entry")?.to_owned(),
            canonical_repr: req_str(obj, "canonical_repr", "raw_ty_entry")?.to_owned(),
            layout: LayoutStatus::from_json(req_field(obj, "layout", "raw_ty_entry")?)?,
        })
    }
}

/// Calling convention recorded in `fn_abi_arena`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExternAbi {
    C,
    Rust,
}

impl ExternAbi {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::C => "C",
            Self::Rust => "Rust",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "C" => Ok(Self::C),
            "Rust" => Ok(Self::Rust),
            other => Err(format!("invalid extern_abi `{other}`")),
        }
    }
}

/// Function ABI descriptor in Table 3 (`fn_abi_arena`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnAbiEntry {
    pub def_path: String,
    pub abi: ExternAbi,
    pub c_variadic: bool,
    pub ret_class: String,
    pub arg_classes: Vec<String>,
    pub layout_digest_sha256: String,
}

impl FnAbiEntry {
    pub fn validate(&self) -> Result<(), String> {
        if self.def_path.is_empty() {
            return Err("fn_abi_entry.def_path must be non-empty".to_owned());
        }
        if !is_sha256_hex(&self.layout_digest_sha256) {
            return Err(format!(
                "fn_abi_entry.layout_digest_sha256: invalid SHA-256 `{}`",
                self.layout_digest_sha256
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("abi".to_owned(), j_str(self.abi.as_str()));
        m.insert("arg_classes".to_owned(), j_str_vec(&self.arg_classes));
        m.insert("c_variadic".to_owned(), JsonValue::Bool(self.c_variadic));
        m.insert("def_path".to_owned(), j_str(&self.def_path));
        m.insert("layout_digest_sha256".to_owned(), j_str(&self.layout_digest_sha256));
        m.insert("ret_class".to_owned(), j_str(&self.ret_class));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "fn_abi_entry")?;
        check_allowed_keys(
            obj,
            &["abi", "arg_classes", "c_variadic", "def_path", "layout_digest_sha256", "ret_class"],
            "fn_abi_entry",
        )?;
        let out = Self {
            def_path: req_str(obj, "def_path", "fn_abi_entry")?.to_owned(),
            abi: ExternAbi::parse(req_str(obj, "abi", "fn_abi_entry")?)?,
            c_variadic: req_bool(obj, "c_variadic", "fn_abi_entry")?,
            ret_class: req_str(obj, "ret_class", "fn_abi_entry")?.to_owned(),
            arg_classes: req_str_vec(obj, "arg_classes", "fn_abi_entry")?,
            layout_digest_sha256: req_str(obj, "layout_digest_sha256", "fn_abi_entry")?.to_owned(),
        };
        out.validate()?;
        Ok(out)
    }
}

/// Table 3: deduplicated type/layout arena and function ABI descriptors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TyAndLayoutArena {
    pub types: Vec<RawTyEntry>,
    pub fn_abis: Vec<FnAbiEntry>,
}

impl TyAndLayoutArena {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_inner(None)
    }

    pub fn validate_with_ptr_bytes(&self, ptr_bytes: u64) -> Result<(), String> {
        if ptr_bytes != 4 && ptr_bytes != 8 {
            return Err(format!("invalid target_ptr_bytes {ptr_bytes} (expected 4 or 8)"));
        }
        self.validate_inner(Some(ptr_bytes))
    }

    fn validate_inner(&self, ptr_bytes: Option<u64>) -> Result<(), String> {
        let mut seen_ids = BTreeSet::new();
        for entry in &self.types {
            if !seen_ids.insert(entry.ty_id) {
                return Err(format!("duplicate ty_id {} in ty_and_layout_arena", entry.ty_id));
            }
            if let LayoutStatus::Computed(ref l) = entry.layout {
                match ptr_bytes {
                    Some(pb) => l.validate_with_ptr_bytes(pb)?,
                    None => l.validate()?,
                }
            }
        }
        let mut seen_abis = BTreeSet::new();
        for abi in &self.fn_abis {
            abi.validate()?;
            if !seen_abis.insert(abi.def_path.as_str()) {
                return Err(format!("duplicate fn_abi_entry def_path `{}`", abi.def_path));
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert(
            "fn_abis".to_owned(),
            JsonValue::Array(self.fn_abis.iter().map(FnAbiEntry::to_json).collect()),
        );
        m.insert(
            "types".to_owned(),
            JsonValue::Array(self.types.iter().map(RawTyEntry::to_json).collect()),
        );
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "ty_and_layout_arena")?;
        check_allowed_keys(obj, &["fn_abis", "types"], "ty_and_layout_arena")?;
        let types = req_arr(obj, "types", "ty_and_layout_arena")?
            .iter()
            .map(RawTyEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let fn_abis = req_arr(obj, "fn_abis", "ty_and_layout_arena")?
            .iter()
            .map(FnAbiEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self { types, fn_abis };
        out.validate()?;
        Ok(out)
    }
}

/// Evaluation status for a body's `required_consts` entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstEvalStatus {
    TooGeneric,
    Evaluated { ty_id: u32, alloc_id: u64 },
    Unsupported(String),
}

impl ConstEvalStatus {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::TooGeneric => {
                m.insert("kind".to_owned(), j_str("too_generic"));
            }
            Self::Evaluated { ty_id, alloc_id } => {
                m.insert("alloc_id".to_owned(), j_u64(*alloc_id));
                m.insert("kind".to_owned(), j_str("evaluated"));
                m.insert("ty_id".to_owned(), j_u32(*ty_id));
            }
            Self::Unsupported(reason) => {
                m.insert("kind".to_owned(), j_str("unsupported"));
                m.insert("reason".to_owned(), j_str(reason));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "const_eval_status")?;
        match req_str(obj, "kind", "const_eval_status")? {
            "too_generic" => {
                check_allowed_keys(obj, &["kind"], "const_eval_status")?;
                Ok(Self::TooGeneric)
            }
            "evaluated" => {
                check_allowed_keys(obj, &["alloc_id", "kind", "ty_id"], "const_eval_status")?;
                Ok(Self::Evaluated {
                    ty_id: req_u32(obj, "ty_id", "const_eval_status")?,
                    alloc_id: req_u64(obj, "alloc_id", "const_eval_status")?,
                })
            }
            "unsupported" => {
                check_allowed_keys(obj, &["kind", "reason"], "const_eval_status")?;
                Ok(Self::Unsupported(req_str(obj, "reason", "const_eval_status")?.to_owned()))
            }
            other => Err(format!("invalid const_eval_status.kind `{other}`")),
        }
    }
}

/// Required constant record in Table 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RequiredConstEntry {
    pub owner_def_path: String,
    pub const_index: u32,
    pub status: ConstEvalStatus,
}

impl RequiredConstEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("const_index".to_owned(), j_u32(self.const_index));
        m.insert("owner_def_path".to_owned(), j_str(&self.owner_def_path));
        m.insert("status".to_owned(), self.status.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "required_const")?;
        check_allowed_keys(obj, &["const_index", "owner_def_path", "status"], "required_const")?;
        Ok(Self {
            owner_def_path: req_str(obj, "owner_def_path", "required_const")?.to_owned(),
            const_index: req_u32(obj, "const_index", "required_const")?,
            status: ConstEvalStatus::from_json(req_field(obj, "status", "required_const")?)?,
        })
    }
}

/// Provenance entry inside a global memory allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenanceReloc {
    pub byte_offset: u64,
    pub target_alloc_id: u64,
}

impl ProvenanceReloc {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("byte_offset".to_owned(), j_u64(self.byte_offset));
        m.insert("target_alloc_id".to_owned(), j_u64(self.target_alloc_id));
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "provenance_reloc")?;
        check_allowed_keys(obj, &["byte_offset", "target_alloc_id"], "provenance_reloc")?;
        Ok(Self {
            byte_offset: req_u64(obj, "byte_offset", "provenance_reloc")?,
            target_alloc_id: req_u64(obj, "target_alloc_id", "provenance_reloc")?,
        })
    }
}

/// Global allocation payload in Table 4 (`tcx.global_alloc(alloc_id)`).
///
/// The [`Self::Memory`] variant mirrors
/// `rustc_middle::mir::interpret::Allocation`
/// (`compiler/rustc_middle/src/mir/interpret/allocation.rs`, `rust-lang/rust`
/// `8144389c895da997dbdecaa635e41d6a50be6ffd`; cross-referenced in
/// `Trusted.MirModel.Allocation`):
///
/// > "pub struct Allocation<Prov: Provenance = CtfeProvenance, Extra = (),
/// > Bytes = Box<[u8]>> { bytes: Bytes, provenance: ProvenanceMap<Prov>,
/// > init_mask: InitMask, pub align: Align, pub mutability: Mutability, ... }"
///
/// `init_mask_hex` packs 1 bit per allocation byte (`byte_len.div_ceil(8)`
/// bytes), `align_log2` is bounded by [`MAX_ALIGN_LOG2`] (`29`), and each
/// provenance entry covers one target pointer span (`target_ptr_bytes`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GlobalAllocKind {
    Memory {
        bytes_hex: String,
        init_mask_hex: String,
        provenance: Vec<ProvenanceReloc>,
        align_log2: u32,
        mutable: bool,
    },
    Static(String),
    Function(String),
    VTable(String),
}

impl GlobalAllocKind {
    /// Validate allocation shape without pointer-width context (used by
    /// standalone `from_json`). Full bundle validation also calls
    /// [`Self::validate_with_ptr_bytes`] with the target pointer width.
    pub fn validate(&self) -> Result<(), String> {
        self.validate_inner(None)
    }

    /// Validate allocation shape and pointer-width provenance spans (`4` or
    /// `8` bytes): every relocation must fit within `byte_len`
    /// (`byte_offset + ptr_bytes <= byte_len`), and relocations must be
    /// strictly sorted, unique, and non-overlapping.
    pub fn validate_with_ptr_bytes(&self, ptr_bytes: u64) -> Result<(), String> {
        if ptr_bytes != 4 && ptr_bytes != 8 {
            return Err(format!("invalid target_ptr_bytes {ptr_bytes} (expected 4 or 8)"));
        }
        self.validate_inner(Some(ptr_bytes))
    }

    fn validate_inner(&self, ptr_bytes: Option<u64>) -> Result<(), String> {
        match self {
            Self::Memory { bytes_hex, init_mask_hex, provenance, align_log2, .. } => {
                if bytes_hex.len() % 2 != 0
                    || !bytes_hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                {
                    return Err(
                        "global_alloc_kind.bytes_hex must be even-length lowercase hex".to_owned()
                    );
                }
                if init_mask_hex.len() % 2 != 0
                    || !init_mask_hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                {
                    return Err(
                        "global_alloc_kind.init_mask_hex must be even-length lowercase hex"
                            .to_owned(),
                    );
                }
                let max_isize = max_isize_for_ptr_bytes(ptr_bytes)?;
                let byte_len = bytes_hex.len() / 2;
                if (byte_len as u64) > max_isize {
                    return Err(format!(
                        "global_alloc memory size {byte_len} exceeds max_isize_bytes ({max_isize})"
                    ));
                }
                let expected_mask_bytes = byte_len.div_ceil(8);
                let actual_mask_bytes = init_mask_hex.len() / 2;
                if actual_mask_bytes != expected_mask_bytes {
                    return Err(format!(
                        "global_alloc init_mask_hex has {actual_mask_bytes} bytes, expected {expected_mask_bytes} for {byte_len} memory bytes"
                    ));
                }
                let rem_bits = byte_len % 8;
                if rem_bits != 0 {
                    let last_byte =
                        u8::from_str_radix(&init_mask_hex[init_mask_hex.len() - 2..], 16)
                            .map_err(|_| "invalid hex in global_alloc init_mask_hex".to_owned())?;
                    let valid_mask = (1u8 << rem_bits) - 1;
                    if (last_byte & !valid_mask) != 0 {
                        return Err(format!(
                            "global_alloc init_mask_hex has nonzero unused high bits (0x{last_byte:02x}) for {byte_len} memory bytes"
                        ));
                    }
                }
                if *align_log2 > MAX_ALIGN_LOG2 {
                    return Err(format!(
                        "global_alloc align_log2 {align_log2} exceeds {MAX_ALIGN_LOG2}"
                    ));
                }
                let mut prev_end: Option<u64> = None;
                for reloc in provenance {
                    let span = ptr_bytes.unwrap_or(1);
                    let end = reloc
                        .byte_offset
                        .checked_add(span)
                        .ok_or_else(|| "provenance byte_offset overflow".to_owned())?;
                    if end > byte_len as u64 {
                        return Err(format!(
                            "provenance span [{}..{end}) out of bounds for {byte_len}-byte allocation",
                            reloc.byte_offset
                        ));
                    }
                    if let Some(pe) = prev_end
                        && reloc.byte_offset < pe
                    {
                        return Err(format!(
                            "provenance relocations must be strictly sorted, unique, and non-overlapping (offset {} overlaps previous end {pe})",
                            reloc.byte_offset
                        ));
                    }
                    prev_end = Some(end);
                }
            }
            Self::Static(path) | Self::Function(path) | Self::VTable(path) => {
                if path.is_empty() {
                    return Err("global_alloc_kind.def_path must be non-empty".to_owned());
                }
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Memory { bytes_hex, init_mask_hex, provenance, align_log2, mutable } => {
                m.insert("align_log2".to_owned(), j_u32(*align_log2));
                m.insert("bytes_hex".to_owned(), j_str(bytes_hex));
                m.insert("init_mask_hex".to_owned(), j_str(init_mask_hex));
                m.insert("kind".to_owned(), j_str("memory"));
                m.insert("mutable".to_owned(), JsonValue::Bool(*mutable));
                m.insert(
                    "provenance".to_owned(),
                    JsonValue::Array(provenance.iter().map(ProvenanceReloc::to_json).collect()),
                );
            }
            Self::Static(path) => {
                m.insert("def_path".to_owned(), j_str(path));
                m.insert("kind".to_owned(), j_str("static"));
            }
            Self::Function(path) => {
                m.insert("def_path".to_owned(), j_str(path));
                m.insert("kind".to_owned(), j_str("function"));
            }
            Self::VTable(path) => {
                m.insert("def_path".to_owned(), j_str(path));
                m.insert("kind".to_owned(), j_str("vtable"));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "global_alloc_kind")?;
        match req_str(obj, "kind", "global_alloc_kind")? {
            "memory" => {
                check_allowed_keys(
                    obj,
                    &["align_log2", "bytes_hex", "init_mask_hex", "kind", "mutable", "provenance"],
                    "global_alloc_kind",
                )?;
                let bytes_hex = req_str(obj, "bytes_hex", "global_alloc_kind")?.to_owned();
                let init_mask_hex = req_str(obj, "init_mask_hex", "global_alloc_kind")?.to_owned();
                if bytes_hex.len() % 2 != 0
                    || !bytes_hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                {
                    return Err(
                        "global_alloc_kind.bytes_hex must be even-length lowercase hex".to_owned()
                    );
                }
                if init_mask_hex.len() % 2 != 0
                    || !init_mask_hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                {
                    return Err(
                        "global_alloc_kind.init_mask_hex must be even-length lowercase hex"
                            .to_owned(),
                    );
                }
                let provenance = req_arr(obj, "provenance", "global_alloc_kind")?
                    .iter()
                    .map(ProvenanceReloc::from_json)
                    .collect::<Result<Vec<_>, _>>()?;
                let out = Self::Memory {
                    bytes_hex,
                    init_mask_hex,
                    provenance,
                    align_log2: req_u32(obj, "align_log2", "global_alloc_kind")?,
                    mutable: req_bool(obj, "mutable", "global_alloc_kind")?,
                };
                out.validate()?;
                Ok(out)
            }
            "static" => {
                check_allowed_keys(obj, &["def_path", "kind"], "global_alloc_kind")?;
                let out = Self::Static(req_str(obj, "def_path", "global_alloc_kind")?.to_owned());
                out.validate()?;
                Ok(out)
            }
            "function" => {
                check_allowed_keys(obj, &["def_path", "kind"], "global_alloc_kind")?;
                let out = Self::Function(req_str(obj, "def_path", "global_alloc_kind")?.to_owned());
                out.validate()?;
                Ok(out)
            }
            "vtable" => {
                check_allowed_keys(obj, &["def_path", "kind"], "global_alloc_kind")?;
                let out = Self::VTable(req_str(obj, "def_path", "global_alloc_kind")?.to_owned());
                out.validate()?;
                Ok(out)
            }
            other => Err(format!("invalid global_alloc_kind.kind `{other}`")),
        }
    }
}

/// Global allocation entry in Table 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalAllocEntry {
    pub alloc_id: u64,
    pub payload: GlobalAllocKind,
}

impl GlobalAllocEntry {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("alloc_id".to_owned(), j_u64(self.alloc_id));
        m.insert("payload".to_owned(), self.payload.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "global_alloc")?;
        check_allowed_keys(obj, &["alloc_id", "payload"], "global_alloc")?;
        Ok(Self {
            alloc_id: req_u64(obj, "alloc_id", "global_alloc")?,
            payload: GlobalAllocKind::from_json(req_field(obj, "payload", "global_alloc")?)?,
        })
    }
}

/// Table 4: evaluated constants and global allocations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstAndGlobalAllocArena {
    pub required_consts: Vec<RequiredConstEntry>,
    pub global_allocs: Vec<GlobalAllocEntry>,
}

impl ConstAndGlobalAllocArena {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_inner(None)
    }

    pub fn validate_with_ptr_bytes(&self, ptr_bytes: u64) -> Result<(), String> {
        if ptr_bytes != 4 && ptr_bytes != 8 {
            return Err(format!("invalid target_ptr_bytes {ptr_bytes} (expected 4 or 8)"));
        }
        self.validate_inner(Some(ptr_bytes))
    }

    fn validate_inner(&self, ptr_bytes: Option<u64>) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        for alloc in &self.global_allocs {
            match ptr_bytes {
                Some(pb) => alloc.payload.validate_with_ptr_bytes(pb)?,
                None => alloc.payload.validate()?,
            }
            if !seen.insert(alloc.alloc_id) {
                return Err(format!("duplicate alloc_id {} in global_allocs", alloc.alloc_id));
            }
        }
        for alloc in &self.global_allocs {
            if let GlobalAllocKind::Memory { provenance, .. } = &alloc.payload {
                for reloc in provenance {
                    if !seen.contains(&reloc.target_alloc_id) {
                        return Err(format!(
                            "global_alloc {} provenance references unknown target_alloc_id {}",
                            alloc.alloc_id, reloc.target_alloc_id
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert(
            "global_allocs".to_owned(),
            JsonValue::Array(self.global_allocs.iter().map(GlobalAllocEntry::to_json).collect()),
        );
        m.insert(
            "required_consts".to_owned(),
            JsonValue::Array(
                self.required_consts.iter().map(RequiredConstEntry::to_json).collect(),
            ),
        );
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "const_and_global_alloc_arena")?;
        check_allowed_keys(
            obj,
            &["global_allocs", "required_consts"],
            "const_and_global_alloc_arena",
        )?;
        let required_consts = req_arr(obj, "required_consts", "const_and_global_alloc_arena")?
            .iter()
            .map(RequiredConstEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let global_allocs = req_arr(obj, "global_allocs", "const_and_global_alloc_arena")?
            .iter()
            .map(GlobalAllocEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self { required_consts, global_allocs };
        out.validate()?;
        Ok(out)
    }
}

/// Stratum classification of a captured raw MIR body in Table 5.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MirStratum {
    Polymorphic,
    Monomorphized,
    Shim(String),
}

impl MirStratum {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        match self {
            Self::Polymorphic => {
                m.insert("kind".to_owned(), j_str("polymorphic"));
            }
            Self::Monomorphized => {
                m.insert("kind".to_owned(), j_str("monomorphized"));
            }
            Self::Shim(shim_kind) => {
                m.insert("kind".to_owned(), j_str("shim"));
                m.insert("shim_kind".to_owned(), j_str(shim_kind));
            }
        }
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "mir_stratum")?;
        match req_str(obj, "kind", "mir_stratum")? {
            "polymorphic" => {
                check_allowed_keys(obj, &["kind"], "mir_stratum")?;
                Ok(Self::Polymorphic)
            }
            "monomorphized" => {
                check_allowed_keys(obj, &["kind"], "mir_stratum")?;
                Ok(Self::Monomorphized)
            }
            "shim" => {
                check_allowed_keys(obj, &["kind", "shim_kind"], "mir_stratum")?;
                Ok(Self::Shim(req_str(obj, "shim_kind", "mir_stratum")?.to_owned()))
            }
            other => Err(format!("invalid mir_stratum.kind `{other}`")),
        }
    }
}

/// Raw MIR basic block in Table 5 (`mir_bodies`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawBasicBlock {
    pub statements: Vec<JsonValue>,
    pub terminator: JsonValue,
    pub is_cleanup: bool,
}

impl RawBasicBlock {
    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("is_cleanup".to_owned(), JsonValue::Bool(self.is_cleanup));
        m.insert("statements".to_owned(), JsonValue::Array(self.statements.clone()));
        m.insert("terminator".to_owned(), self.terminator.clone());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "raw_basic_block")?;
        check_allowed_keys(obj, &["is_cleanup", "statements", "terminator"], "raw_basic_block")?;
        Ok(Self {
            statements: req_arr(obj, "statements", "raw_basic_block")?.to_vec(),
            terminator: req_field(obj, "terminator", "raw_basic_block")?.clone(),
            is_cleanup: req_bool(obj, "is_cleanup", "raw_basic_block")?,
        })
    }
}

/// Table 5 entry: one raw MIR body (polymorphic, monomorphized, or shim).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMirBody {
    pub def_path: String,
    pub stratum: MirStratum,
    pub is_unsafe: bool,
    pub is_external: bool,
    pub arg_count: u32,
    pub local_ty_ids: Vec<u32>,
    pub blocks: Vec<RawBasicBlock>,
}

impl RawMirBody {
    pub fn validate(&self) -> Result<(), String> {
        if self.def_path.is_empty() {
            return Err("raw_mir_body.def_path must be non-empty".to_owned());
        }
        let min_locals = usize::try_from(self.arg_count)
            .ok()
            .and_then(|c| c.checked_add(1))
            .ok_or_else(|| "raw_mir_body.arg_count overflow".to_owned())?;
        if self.local_ty_ids.len() < min_locals {
            return Err(format!(
                "raw_mir_body `{}` has {} locals, fewer than return + {} args",
                self.def_path,
                self.local_ty_ids.len(),
                self.arg_count
            ));
        }
        if self.is_external && !self.blocks.is_empty() {
            return Err(format!(
                "external stub body `{}` must have empty basic blocks",
                self.def_path
            ));
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("arg_count".to_owned(), j_u32(self.arg_count));
        m.insert(
            "blocks".to_owned(),
            JsonValue::Array(self.blocks.iter().map(RawBasicBlock::to_json).collect()),
        );
        m.insert("def_path".to_owned(), j_str(&self.def_path));
        m.insert("is_external".to_owned(), JsonValue::Bool(self.is_external));
        m.insert("is_unsafe".to_owned(), JsonValue::Bool(self.is_unsafe));
        m.insert("local_ty_ids".to_owned(), j_u32_vec(&self.local_ty_ids));
        m.insert("stratum".to_owned(), self.stratum.to_json());
        JsonValue::Object(m)
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "raw_mir_body")?;
        check_allowed_keys(
            obj,
            &[
                "arg_count",
                "blocks",
                "def_path",
                "is_external",
                "is_unsafe",
                "local_ty_ids",
                "stratum",
            ],
            "raw_mir_body",
        )?;
        let blocks = req_arr(obj, "blocks", "raw_mir_body")?
            .iter()
            .map(RawBasicBlock::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self {
            def_path: req_str(obj, "def_path", "raw_mir_body")?.to_owned(),
            stratum: MirStratum::from_json(req_field(obj, "stratum", "raw_mir_body")?)?,
            is_unsafe: req_bool(obj, "is_unsafe", "raw_mir_body")?,
            is_external: req_bool(obj, "is_external", "raw_mir_body")?,
            arg_count: req_u32(obj, "arg_count", "raw_mir_body")?,
            local_ty_ids: req_u32_vec(obj, "local_ty_ids", "raw_mir_body")?,
            blocks,
        };
        out.validate()?;
        Ok(out)
    }
}

/// Complete Five-Table `RawMirBundle` (`raw-mir-v1.json`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawMirBundle {
    pub schema_version: u64,
    pub tu: String,
    pub phase: CapturePhase,
    pub target_ptr_bytes: u64,
    pub compiler_and_inputs: CompilerAndInputs,
    pub crate_def_census: Vec<DefCensusEntry>,
    pub ty_and_layout_arena: TyAndLayoutArena,
    pub const_and_global_alloc_arena: ConstAndGlobalAllocArena,
    pub mir_bodies: Vec<RawMirBody>,
}

impl RawMirBundle {
    pub fn validate(&self) -> Result<(), String> {
        if self.schema_version != RAW_MIR_SCHEMA_VERSION {
            return Err(format!(
                "unsupported raw-mir schema_version {} (expected {RAW_MIR_SCHEMA_VERSION})",
                self.schema_version
            ));
        }
        if self.tu.is_empty() {
            return Err("raw_mir_bundle.tu must be non-empty".to_owned());
        }
        if self.target_ptr_bytes != 4 && self.target_ptr_bytes != 8 {
            return Err(format!(
                "raw_mir_bundle.target_ptr_bytes must be 4 or 8, got {}",
                self.target_ptr_bytes
            ));
        }
        self.compiler_and_inputs.validate()?;
        self.ty_and_layout_arena.validate_with_ptr_bytes(self.target_ptr_bytes)?;
        self.const_and_global_alloc_arena.validate_with_ptr_bytes(self.target_ptr_bytes)?;

        let known_source_files: BTreeSet<&str> =
            self.compiler_and_inputs.source_files.iter().map(|sf| sf.rel_path.as_str()).collect();
        let mut seen_defs = BTreeSet::new();
        let mut known_def_paths = BTreeSet::new();
        for def in &self.crate_def_census {
            def.span.validate()?;
            if !known_source_files.contains(def.span.file.as_str()) {
                return Err(format!(
                    "crate_def_census `{}` span.file `{}` is not listed in compiler_and_inputs.source_files",
                    def.rust_path, def.span.file
                ));
            }
            if !seen_defs.insert(def.local_def_id) {
                return Err(format!(
                    "duplicate local_def_id {} in crate_def_census",
                    def.local_def_id
                ));
            }
            known_def_paths.insert(def.rust_path.as_str());
        }
        let known_tys: BTreeSet<u32> =
            self.ty_and_layout_arena.types.iter().map(|t| t.ty_id).collect();
        let known_allocs: BTreeSet<u64> =
            self.const_and_global_alloc_arena.global_allocs.iter().map(|a| a.alloc_id).collect();
        let mut seen_bodies = BTreeSet::new();
        for body in &self.mir_bodies {
            body.validate()?;
            if !seen_bodies.insert(body.def_path.as_str()) {
                return Err(format!("duplicate mir_body def_path `{}`", body.def_path));
            }
            known_def_paths.insert(body.def_path.as_str());
            for &ty_id in &body.local_ty_ids {
                if !known_tys.contains(&ty_id) {
                    return Err(format!(
                        "mir_body `{}` references unknown ty_id {ty_id}",
                        body.def_path
                    ));
                }
            }
        }
        for rc in &self.const_and_global_alloc_arena.required_consts {
            if !known_def_paths.contains(rc.owner_def_path.as_str()) {
                return Err(format!(
                    "required_const references unknown owner_def_path `{}`",
                    rc.owner_def_path
                ));
            }
            if let ConstEvalStatus::Evaluated { ty_id, alloc_id } = rc.status {
                if !known_tys.contains(&ty_id) {
                    return Err(format!(
                        "required_const `{}` references unknown ty_id {ty_id}",
                        rc.owner_def_path
                    ));
                }
                if !known_allocs.contains(&alloc_id) {
                    return Err(format!(
                        "required_const `{}` references unknown alloc_id {alloc_id}",
                        rc.owner_def_path
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        m.insert("compiler_and_inputs".to_owned(), self.compiler_and_inputs.to_json());
        m.insert(
            "const_and_global_alloc_arena".to_owned(),
            self.const_and_global_alloc_arena.to_json(),
        );
        m.insert(
            "crate_def_census".to_owned(),
            JsonValue::Array(self.crate_def_census.iter().map(DefCensusEntry::to_json).collect()),
        );
        m.insert(
            "mir_bodies".to_owned(),
            JsonValue::Array(self.mir_bodies.iter().map(RawMirBody::to_json).collect()),
        );
        m.insert("phase".to_owned(), j_str(self.phase.as_str()));
        m.insert("schema_version".to_owned(), j_u64(self.schema_version));
        m.insert("target_ptr_bytes".to_owned(), j_u64(self.target_ptr_bytes));
        m.insert("tu".to_owned(), j_str(&self.tu));
        m.insert("ty_and_layout_arena".to_owned(), self.ty_and_layout_arena.to_json());
        JsonValue::Object(m)
    }

    pub fn to_canonical_json(&self) -> String {
        self.to_json().to_canonical_json()
    }

    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        let obj = expect_obj(v, "raw_mir_bundle")?;
        check_allowed_keys(
            obj,
            &[
                "compiler_and_inputs",
                "const_and_global_alloc_arena",
                "crate_def_census",
                "mir_bodies",
                "phase",
                "schema_version",
                "target_ptr_bytes",
                "tu",
                "ty_and_layout_arena",
            ],
            "raw_mir_bundle",
        )?;
        let crate_def_census = req_arr(obj, "crate_def_census", "raw_mir_bundle")?
            .iter()
            .map(DefCensusEntry::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let mir_bodies = req_arr(obj, "mir_bodies", "raw_mir_bundle")?
            .iter()
            .map(RawMirBody::from_json)
            .collect::<Result<Vec<_>, _>>()?;
        let out = Self {
            schema_version: req_u64(obj, "schema_version", "raw_mir_bundle")?,
            tu: req_str(obj, "tu", "raw_mir_bundle")?.to_owned(),
            phase: CapturePhase::parse(req_str(obj, "phase", "raw_mir_bundle")?)?,
            target_ptr_bytes: req_u64(obj, "target_ptr_bytes", "raw_mir_bundle")?,
            compiler_and_inputs: CompilerAndInputs::from_json(req_field(
                obj,
                "compiler_and_inputs",
                "raw_mir_bundle",
            )?)?,
            crate_def_census,
            ty_and_layout_arena: TyAndLayoutArena::from_json(req_field(
                obj,
                "ty_and_layout_arena",
                "raw_mir_bundle",
            )?)?,
            const_and_global_alloc_arena: ConstAndGlobalAllocArena::from_json(req_field(
                obj,
                "const_and_global_alloc_arena",
                "raw_mir_bundle",
            )?)?,
            mir_bodies,
        };
        out.validate()?;
        Ok(out)
    }

    pub fn from_json_str(input: &str) -> Result<Self, String> {
        let val = parse_json(input)?;
        Self::from_json(&val)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_sha(ch: char) -> String {
        std::iter::repeat_n(ch, 64).collect()
    }

    fn sample_bundle() -> RawMirBundle {
        RawMirBundle {
            schema_version: RAW_MIR_SCHEMA_VERSION,
            tu: "main".to_owned(),
            phase: CapturePhase::Single,
            target_ptr_bytes: 8,
            compiler_and_inputs: CompilerAndInputs {
                built_against: BuiltAgainst {
                    version: "1.98.0-nightly (f8a08b688 2026-05-30)".to_owned(),
                    commit: "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1".to_owned(),
                    commit_date: "2026-05-30".to_owned(),
                    active_epoch: "epoch-2026-05".to_owned(),
                    epoch_origin: "pinned-reference".to_owned(),
                    active_caps: vec![],
                },
                linkage_mode: LinkageMode::DynamicDso,
                driver_sysroot_sha256: sample_sha('a'),
                static_driver_link_manifest_sha256: None,
                effective_cfg_sha256: sample_sha('b'),
                phi_mir_sha256: sample_sha('c'),
                allowed_features_sha256: sample_sha('d'),
                declared_env_sha256: sample_sha('e'),
                env_depinfo_sha256: sample_sha('f'),
                post_expansion_ast_sha256: sample_sha('0'),
                source_closure_sha256: sample_sha('1'),
                source_files: vec![SourceFileDigest {
                    rel_path: "src/lib.rs".to_owned(),
                    fd_sha256: sample_sha('2'),
                }],
                self_crate: CrateIdentity {
                    crate_name: "demo".to_owned(),
                    pkg_key: "C_demo_0_1_0".to_owned(),
                    self_svh: "0123456789abcdef".to_owned(),
                    self_rmeta_sha256: Some(sample_sha('3')),
                },
                proc_macro_dso_closure: vec![],
                extern_inputs: vec![ExternInput {
                    crate_name: "core".to_owned(),
                    pkg_key: "C_core_0_0_0".to_owned(),
                    stable_crate_id: "deadbeef".to_owned(),
                    svh: "fedcba9876543210".to_owned(),
                    rmeta_sha256: sample_sha('4'),
                }],
                extern_inputs_sha256: sample_sha('5'),
                pre_expansion_feature_gate: FeatureGateStatus::Enforced,
            },
            crate_def_census: vec![DefCensusEntry {
                local_def_id: 1,
                def_kind: "Fn".to_owned(),
                rust_path: "demo::add".to_owned(),
                span: LogicalSpan {
                    file: "src/lib.rs".to_owned(),
                    line_start: 1,
                    col_start: 1,
                    line_end: 3,
                    col_end: 2,
                },
                visibility: "pub".to_owned(),
                is_unsafe: false,
                generics: vec![],
                where_predicates: vec![],
                repr_attrs: vec![],
                codegen_fn_attrs: vec![],
            }],
            ty_and_layout_arena: TyAndLayoutArena {
                types: vec![RawTyEntry {
                    ty_id: 0,
                    kind: "Uint(U32)".to_owned(),
                    canonical_repr: "u32".to_owned(),
                    layout: LayoutStatus::Computed(ComputedLayout {
                        size: 4,
                        align_log2: 2,
                        field_offsets: vec![],
                    }),
                }],
                fn_abis: vec![FnAbiEntry {
                    def_path: "demo::add".to_owned(),
                    abi: ExternAbi::Rust,
                    c_variadic: false,
                    ret_class: "u32".to_owned(),
                    arg_classes: vec!["u32".to_owned(), "u32".to_owned()],
                    layout_digest_sha256: sample_sha('6'),
                }],
            },
            const_and_global_alloc_arena: ConstAndGlobalAllocArena {
                required_consts: vec![RequiredConstEntry {
                    owner_def_path: "demo::add".to_owned(),
                    const_index: 0,
                    status: ConstEvalStatus::Evaluated { ty_id: 0, alloc_id: 7 },
                }],
                global_allocs: vec![GlobalAllocEntry {
                    alloc_id: 7,
                    payload: GlobalAllocKind::Memory {
                        bytes_hex: "01000000".to_owned(),
                        init_mask_hex: "0f".to_owned(),
                        provenance: vec![],
                        align_log2: 2,
                        mutable: false,
                    },
                }],
            },
            mir_bodies: vec![RawMirBody {
                def_path: "demo::add".to_owned(),
                stratum: MirStratum::Monomorphized,
                is_unsafe: false,
                is_external: false,
                arg_count: 2,
                local_ty_ids: vec![0, 0, 0],
                blocks: vec![RawBasicBlock {
                    statements: vec![],
                    terminator: JsonValue::Str("return".to_owned()),
                    is_cleanup: false,
                }],
            }],
        }
    }

    #[test]
    fn raw_mir_bundle_canonical_round_trip() {
        let bundle = sample_bundle();
        let canonical = bundle.to_canonical_json();
        let parsed = RawMirBundle::from_json_str(&canonical).unwrap();
        assert_eq!(parsed, bundle);
        assert_eq!(parsed.to_canonical_json(), canonical);
    }

    #[test]
    fn raw_mir_bundle_rejects_oversized_layout_and_static_exe_without_manifest() {
        let mut oversized = sample_bundle();
        oversized.ty_and_layout_arena.types[0].layout = LayoutStatus::Computed(ComputedLayout {
            size: MAX_ISIZE_BYTES + 1,
            align_log2: 0,
            field_offsets: vec![],
        });
        let err = RawMirBundle::from_json(&oversized.to_json()).unwrap_err();
        assert!(err.contains("max_isize_bytes"), "unexpected error: {err}");

        let mut static_no_manifest = sample_bundle();
        static_no_manifest.compiler_and_inputs.linkage_mode = LinkageMode::StaticExe;
        let err = RawMirBundle::from_json(&static_no_manifest.to_json()).unwrap_err();
        assert!(err.contains("static_driver_link_manifest_sha256"), "unexpected error: {err}");
    }

    #[test]
    fn raw_mir_bundle_rejects_unknown_ty_id_and_duplicate_def_path() {
        let mut bad_ty = sample_bundle();
        bad_ty.mir_bodies[0].local_ty_ids.push(99);
        let err = RawMirBundle::from_json(&bad_ty.to_json()).unwrap_err();
        assert!(err.contains("unknown ty_id 99"), "unexpected error: {err}");

        let mut dup_body = sample_bundle();
        let clone = dup_body.mir_bodies[0].clone();
        dup_body.mir_bodies.push(clone);
        let err = RawMirBundle::from_json(&dup_body.to_json()).unwrap_err();
        assert!(err.contains("duplicate mir_body def_path"), "unexpected error: {err}");
    }

    #[test]
    fn raw_mir_bundle_rejects_broken_cross_refs_and_bounds() {
        // Out-of-bounds field offset.
        let mut bad_offset = sample_bundle();
        bad_offset.ty_and_layout_arena.types[0].layout = LayoutStatus::Computed(ComputedLayout {
            size: 4,
            align_log2: 2,
            field_offsets: vec![5],
        });
        assert!(
            RawMirBundle::from_json(&bad_offset.to_json())
                .unwrap_err()
                .contains("exceeds layout size")
        );

        // Mismatched init_mask_hex byte count.
        let mut bad_mask = sample_bundle();
        bad_mask.const_and_global_alloc_arena.global_allocs[0].payload = GlobalAllocKind::Memory {
            bytes_hex: "01000000".to_owned(),
            init_mask_hex: "0f0f".to_owned(),
            provenance: vec![],
            align_log2: 2,
            mutable: false,
        };
        assert!(
            RawMirBundle::from_json(&bad_mask.to_json()).unwrap_err().contains("init_mask_hex")
        );

        // Nonzero unused high bits in trailing init_mask_hex byte.
        let mut bad_mask_bits = sample_bundle();
        bad_mask_bits.const_and_global_alloc_arena.global_allocs[0].payload =
            GlobalAllocKind::Memory {
                bytes_hex: "01000000".to_owned(),
                init_mask_hex: "1f".to_owned(),
                provenance: vec![],
                align_log2: 2,
                mutable: false,
            };
        assert!(
            RawMirBundle::from_json(&bad_mask_bits.to_json())
                .unwrap_err()
                .contains("nonzero unused high bits")
        );

        // Provenance byte_offset out of bounds.
        let mut bad_prov_off = sample_bundle();
        bad_prov_off.const_and_global_alloc_arena.global_allocs[0].payload =
            GlobalAllocKind::Memory {
                bytes_hex: "01000000".to_owned(),
                init_mask_hex: "0f".to_owned(),
                provenance: vec![ProvenanceReloc { byte_offset: 4, target_alloc_id: 7 }],
                align_log2: 2,
                mutable: false,
            };
        assert!(
            RawMirBundle::from_json(&bad_prov_off.to_json()).unwrap_err().contains("out of bounds")
        );

        // Provenance target_alloc_id missing from global_allocs (with valid
        // 8-byte span inside an 8-byte allocation).
        let mut bad_prov_target = sample_bundle();
        bad_prov_target.const_and_global_alloc_arena.global_allocs[0].payload =
            GlobalAllocKind::Memory {
                bytes_hex: "0100000000000000".to_owned(),
                init_mask_hex: "ff".to_owned(),
                provenance: vec![ProvenanceReloc { byte_offset: 0, target_alloc_id: 999 }],
                align_log2: 3,
                mutable: false,
            };
        assert!(
            RawMirBundle::from_json(&bad_prov_target.to_json())
                .unwrap_err()
                .contains("unknown target_alloc_id")
        );

        // Provenance pointer span exceeds allocation size (offset 4 + 8 > 8).
        let mut bad_prov_span = sample_bundle();
        bad_prov_span.const_and_global_alloc_arena.global_allocs[0].payload =
            GlobalAllocKind::Memory {
                bytes_hex: "0100000000000000".to_owned(),
                init_mask_hex: "ff".to_owned(),
                provenance: vec![ProvenanceReloc { byte_offset: 4, target_alloc_id: 7 }],
                align_log2: 3,
                mutable: false,
            };
        assert!(bad_prov_span.validate().unwrap_err().contains("out of bounds"));

        // Overlapping / unsorted provenance relocations (offsets 0 and 4 with
        // 8-byte pointers).
        let mut bad_prov_overlap = sample_bundle();
        bad_prov_overlap.const_and_global_alloc_arena.global_allocs[0].payload =
            GlobalAllocKind::Memory {
                bytes_hex: "00".repeat(16),
                init_mask_hex: "ffff".to_owned(),
                provenance: vec![
                    ProvenanceReloc { byte_offset: 0, target_alloc_id: 7 },
                    ProvenanceReloc { byte_offset: 4, target_alloc_id: 7 },
                ],
                align_log2: 3,
                mutable: false,
            };
        assert!(bad_prov_overlap.validate().unwrap_err().contains("non-overlapping"));

        // ComputedLayout size not a multiple of alignment (size 6, align 4).
        let mut bad_layout_rem = sample_bundle();
        bad_layout_rem.ty_and_layout_arena.types[0].layout =
            LayoutStatus::Computed(ComputedLayout {
                size: 6,
                align_log2: 2,
                field_offsets: vec![],
            });
        assert!(bad_layout_rem.validate().unwrap_err().contains("not a multiple of alignment"));

        // Unbounded memory alloc align_log2.
        let mut bad_align = sample_bundle();
        bad_align.const_and_global_alloc_arena.global_allocs[0].payload = GlobalAllocKind::Memory {
            bytes_hex: "01000000".to_owned(),
            init_mask_hex: "0f".to_owned(),
            provenance: vec![],
            align_log2: 30,
            mutable: false,
        };
        assert!(RawMirBundle::from_json(&bad_align.to_json()).unwrap_err().contains("align_log2"));

        // RequiredConst pointing to unknown owner_def_path / ty_id / alloc_id.
        let mut bad_owner = sample_bundle();
        bad_owner.const_and_global_alloc_arena.required_consts[0].owner_def_path =
            "demo::missing".to_owned();
        assert!(
            RawMirBundle::from_json(&bad_owner.to_json())
                .unwrap_err()
                .contains("unknown owner_def_path")
        );

        let mut bad_rc_ty = sample_bundle();
        bad_rc_ty.const_and_global_alloc_arena.required_consts[0].status =
            ConstEvalStatus::Evaluated { ty_id: 42, alloc_id: 7 };
        assert!(
            RawMirBundle::from_json(&bad_rc_ty.to_json()).unwrap_err().contains("unknown ty_id")
        );

        let mut bad_rc_alloc = sample_bundle();
        bad_rc_alloc.const_and_global_alloc_arena.required_consts[0].status =
            ConstEvalStatus::Evaluated { ty_id: 0, alloc_id: 42 };
        assert!(
            RawMirBundle::from_json(&bad_rc_alloc.to_json())
                .unwrap_err()
                .contains("unknown alloc_id")
        );
    }

    #[test]
    fn raw_mir_bundle_validate_matches_from_json_round_trip() {
        let valid = sample_bundle();
        assert!(valid.validate().is_ok());
        assert!(RawMirBundle::from_json(&valid.to_json()).is_ok());

        let mut invalid_cases: Vec<(&str, RawMirBundle)> = Vec::new();

        let mut bad_ext_sha = sample_bundle();
        bad_ext_sha.compiler_and_inputs.extern_inputs[0].rmeta_sha256 = "not-a-sha".to_owned();
        invalid_cases.push(("extern_input.rmeta_sha256", bad_ext_sha));

        let mut bad_ext_key = sample_bundle();
        bad_ext_key.compiler_and_inputs.extern_inputs[0].pkg_key = "bad_key".to_owned();
        invalid_cases.push(("extern_input.pkg_key", bad_ext_key));

        let mut dup_ext_name = sample_bundle();
        let mut ext2 = dup_ext_name.compiler_and_inputs.extern_inputs[0].clone();
        ext2.pkg_key = "C_core_0_0_1".to_owned();
        dup_ext_name.compiler_and_inputs.extern_inputs.push(ext2);
        invalid_cases.push(("dup extern crate_name", dup_ext_name));

        let mut dup_ext_key = sample_bundle();
        let mut ext3 = dup_ext_key.compiler_and_inputs.extern_inputs[0].clone();
        ext3.crate_name = "alloc".to_owned();
        dup_ext_key.compiler_and_inputs.extern_inputs.push(ext3);
        invalid_cases.push(("dup extern pkg_key", dup_ext_key));

        let mut bad_sf_sha = sample_bundle();
        bad_sf_sha.compiler_and_inputs.source_files[0].fd_sha256 = "xyz".to_owned();
        invalid_cases.push(("source_file.fd_sha256", bad_sf_sha));

        let mut abs_sf = sample_bundle();
        abs_sf.compiler_and_inputs.source_files[0].rel_path = "/etc/passwd".to_owned();
        invalid_cases.push(("source_file absolute rel_path", abs_sf));

        let mut parent_sf = sample_bundle();
        parent_sf.compiler_and_inputs.source_files[0].rel_path = "src/../lib.rs".to_owned();
        invalid_cases.push(("source_file parent rel_path", parent_sf));

        let mut dup_sf = sample_bundle();
        let sf2 = dup_sf.compiler_and_inputs.source_files[0].clone();
        dup_sf.compiler_and_inputs.source_files.push(sf2);
        invalid_cases.push(("dup source_file rel_path", dup_sf));

        let mut bad_dso_sha = sample_bundle();
        bad_dso_sha
            .compiler_and_inputs
            .proc_macro_dso_closure
            .push(ProcMacroDso { crate_name: "pm".to_owned(), fd_sha256: "bad".to_owned() });
        invalid_cases.push(("proc_macro_dso.fd_sha256", bad_dso_sha));

        let mut bad_abi_sha = sample_bundle();
        bad_abi_sha.ty_and_layout_arena.fn_abis[0].layout_digest_sha256 = "bad".to_owned();
        invalid_cases.push(("fn_abi_entry.layout_digest_sha256", bad_abi_sha));

        let mut bad_date = sample_bundle();
        bad_date.compiler_and_inputs.built_against.commit_date = "2026-02-30".to_owned();
        invalid_cases.push(("built_against.commit_date calendar", bad_date));

        let mut bad_ptr_bytes = sample_bundle();
        bad_ptr_bytes.target_ptr_bytes = 16;
        invalid_cases.push(("target_ptr_bytes", bad_ptr_bytes));

        let mut abs_span_file = sample_bundle();
        abs_span_file.crate_def_census[0].span.file = "/home/user/src/lib.rs".to_owned();
        invalid_cases.push(("span.file absolute path", abs_span_file));

        let mut parent_span_file = sample_bundle();
        parent_span_file.crate_def_census[0].span.file = "../src/lib.rs".to_owned();
        invalid_cases.push(("span.file parent traversal", parent_span_file));

        let mut inverted_span_lines = sample_bundle();
        inverted_span_lines.crate_def_census[0].span.line_start = 10;
        inverted_span_lines.crate_def_census[0].span.line_end = 5;
        invalid_cases.push(("span inverted lines", inverted_span_lines));

        let mut inverted_span_cols = sample_bundle();
        inverted_span_cols.crate_def_census[0].span.line_start = 4;
        inverted_span_cols.crate_def_census[0].span.line_end = 4;
        inverted_span_cols.crate_def_census[0].span.col_start = 20;
        inverted_span_cols.crate_def_census[0].span.col_end = 10;
        invalid_cases.push(("span inverted columns on same line", inverted_span_cols));

        let mut unknown_span_file = sample_bundle();
        unknown_span_file.crate_def_census[0].span.file = "src/other.rs".to_owned();
        invalid_cases.push(("span.file missing from source_files", unknown_span_file));

        for (label, case) in invalid_cases {
            let v_res = case.validate();
            let p_res = RawMirBundle::from_json(&case.to_json());
            assert!(v_res.is_err(), "{label}: expected validate() to fail");
            assert!(p_res.is_err(), "{label}: expected from_json(to_json()) to fail");
            assert_eq!(v_res.is_ok(), p_res.is_ok(), "{label}: validate/from_json mismatch");
        }
    }

    #[test]
    fn logical_span_validate_and_from_json_reject_bad_paths_and_inverted_bounds() {
        for bad_path in
            ["", "/home/user/src/lib.rs", "../src/lib.rs", "src/./lib.rs", "src\\lib.rs", "a\0b"]
        {
            let span = LogicalSpan {
                file: bad_path.to_owned(),
                line_start: 1,
                col_start: 1,
                line_end: 2,
                col_end: 1,
            };
            assert!(
                span.validate().is_err(),
                "expected LogicalSpan::validate to reject `{bad_path:?}`"
            );
            assert!(
                LogicalSpan::from_json(&span.to_json()).is_err(),
                "expected LogicalSpan::from_json to reject `{bad_path:?}`"
            );
        }
        let inv_lines = LogicalSpan {
            file: "src/lib.rs".to_owned(),
            line_start: 5,
            col_start: 1,
            line_end: 4,
            col_end: 1,
        };
        assert!(inv_lines.validate().is_err());
        assert!(LogicalSpan::from_json(&inv_lines.to_json()).is_err());

        let inv_cols = LogicalSpan {
            file: "src/lib.rs".to_owned(),
            line_start: 5,
            col_start: 9,
            line_end: 5,
            col_end: 3,
        };
        assert!(inv_cols.validate().is_err());
        assert!(LogicalSpan::from_json(&inv_cols.to_json()).is_err());
    }

    #[test]
    fn raw_mir_bundle_enforces_32_bit_max_isize_on_layouts_and_global_allocs() {
        let mut p32_big_layout = sample_bundle();
        p32_big_layout.target_ptr_bytes = 4;
        p32_big_layout.ty_and_layout_arena.types[0].layout =
            LayoutStatus::Computed(ComputedLayout {
                size: 1u64 << 31,
                align_log2: 2,
                field_offsets: vec![],
            });
        let err = p32_big_layout.validate().unwrap_err();
        assert!(err.contains("max_isize_bytes"), "unexpected error: {err}");
        let json_err = RawMirBundle::from_json(&p32_big_layout.to_json()).unwrap_err();
        assert!(json_err.contains("max_isize_bytes"), "{json_err}");

        assert!(max_isize_for_ptr_bytes(Some(4)).unwrap() == (1u64 << 31) - 1);
        assert!(max_isize_for_ptr_bytes(Some(8)).unwrap() == MAX_ISIZE_BYTES);
        // ComputedLayout and max_isize_for_ptr_bytes share the 2^31 - 1 bound
        // checked by GlobalAllocKind (tested here without a 4 GiB hex string).
        assert!(
            ComputedLayout { size: (1u64 << 31) - 1, align_log2: 0, field_offsets: vec![] }
                .validate_with_ptr_bytes(4)
                .is_ok()
        );
        assert!(
            ComputedLayout { size: 1u64 << 31, align_log2: 0, field_offsets: vec![] }
                .validate_with_ptr_bytes(4)
                .is_err()
        );
    }
}
