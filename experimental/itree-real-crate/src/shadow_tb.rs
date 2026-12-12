// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! External zero-TCB `ShadowTb` bridge driving
//! `Anneal.MiriTreeBorrows.{Model,Retag}`
//! via `lean/ShadowTbRunner.lean`.

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use crate::{
    ingest::child_timeout,
    json_mini::{OwnedTempDir, run_command_with_timeout},
    tb_recorder::{ShadowTbScope, TbEvent, encode_tb_trace_jsonl, validate_tb_trace_for_shadow_tb},
};

/// Planted negative-control switch strictly for sanity tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowMutant {
    None,
    RawNewTag,
    DropProtector,
    SkipFreezeCheck,
}

impl ShadowMutant {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::RawNewTag => "raw_new_tag",
            Self::DropProtector => "drop_protector",
            Self::SkipFreezeCheck => "skip_freeze_check",
        }
    }
}

/// Result returned by external `ShadowTbRunner.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShadowTbVerdict {
    Ok { raw_output: String },
    Ub { reason: String },
    Unsupported { reason: String },
    ToolError { detail: String },
}

/// Toolchain coordinates used to invoke Lean `v4.35.0` shadow replay.
#[derive(Clone, Debug)]
pub struct LeanShadowEnv {
    pub lean_bin: PathBuf,
    pub lean_stdlib: PathBuf,
    pub prebuilt_olean_dir: PathBuf,
    pub anneal_root: PathBuf,
    pub runner_lean: PathBuf,
}

impl LeanShadowEnv {
    /// Discover the local Lean 4 (`v4.35.0`) binary, stdlib, prebuilt `.olean`
    /// directory (`ANNEAL_SHADOW_TB_OLEAN_DIR` or default cache), and runner
    /// file.
    pub fn discover(slug_dir: &Path, anneal_root: &Path, olean_dir: &Path) -> Result<Self, String> {
        let lean_bin = if let Ok(p) = env::var("ANNEAL_LEAN_BIN") {
            PathBuf::from(p)
        } else {
            let home = env::var("HOME").map_err(|_| "HOME not set".to_string())?;
            PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
        };
        if !lean_bin.is_file() {
            return Err(format!("Lean binary not found: {}", lean_bin.display()));
        }
        let lean_stdlib = lean_bin
            .parent()
            .and_then(Path::parent)
            .map(|p| p.join("lib/lean"))
            .ok_or_else(|| "cannot resolve lean lib dir".to_string())?;
        if !lean_stdlib.is_dir() {
            return Err(format!("Lean stdlib not found: {}", lean_stdlib.display()));
        }
        let runner_lean = slug_dir.join("lean/ShadowTbRunner.lean");
        if !runner_lean.is_file() {
            return Err(format!("missing runner file: {}", runner_lean.display()));
        }
        Ok(Self {
            lean_bin,
            lean_stdlib,
            prebuilt_olean_dir: olean_dir.to_path_buf(),
            anneal_root: anneal_root.to_path_buf(),
            runner_lean,
        })
    }

    fn lean_path_str(&self) -> Result<String, String> {
        let joined = env::join_paths([&self.prebuilt_olean_dir, &self.lean_stdlib])
            .map_err(|e| format!("join LEAN_PATH: {e}"))?;
        Ok(joined.to_string_lossy().into_owned())
    }

    fn run_lean_command(
        &self,
        args: &[&std::ffi::OsStr],
        cwd: &Path,
    ) -> Result<(i32, String, String), String> {
        let lean_path = self.lean_path_str()?;
        let in_scope = env::var("ANNEAL_LEAN_RUN_IN_SCOPE").is_ok_and(|v| v == "1");
        let wrapper = env::var("HOME")
            .ok()
            .map(|h| PathBuf::from(h).join(".local/bin/anneal-lean-run"))
            .filter(|p| p.is_file());
        let mut cmd = if !in_scope && let Some(ref w) = wrapper {
            let mut c = Command::new(w);
            c.arg("--mode").arg("file").arg("--").arg(&self.lean_bin);
            c
        } else {
            Command::new(&self.lean_bin)
        };
        cmd.current_dir(cwd)
            .env("LEAN_PATH", &lean_path)
            .env("PATH", env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()));
        if let Some(lib_dir) =
            self.lean_bin.parent().and_then(Path::parent).map(|p| p.join("lib/lean"))
            && lib_dir.is_dir()
        {
            cmd.env("LD_LIBRARY_PATH", lib_dir);
        }
        for a in args {
            cmd.arg(a);
        }
        let (code, stdout, stderr, timed_out) = run_command_with_timeout(&mut cmd, child_timeout())
            .map_err(|e| format!("spawn lean: {e}"))?;
        if timed_out {
            return Err(format!("ShadowTbRunner timed out: stdout={stdout} stderr={stderr}"));
        }
        let rc = code.unwrap_or(1);
        Ok((rc, stdout, stderr))
    }

    /// Evaluate a typed event stream through `ShadowTbRunner.lean`.
    pub fn replay_events(
        &self,
        events: &[TbEvent],
        scope: ShadowTbScope,
        mutant: ShadowMutant,
    ) -> ShadowTbVerdict {
        if mutant == ShadowMutant::None {
            if let Err(reason) = validate_tb_trace_for_shadow_tb(events) {
                return ShadowTbVerdict::Unsupported { reason: reason.to_string() };
            }
            if matches!(
                scope,
                ShadowTbScope::UnsupportedMixedFreezeMap | ShadowTbScope::UnsupportedMultiRoot
            ) {
                return ShadowTbVerdict::Unsupported { reason: scope.as_str().to_string() };
            }
        }
        let jsonl = encode_tb_trace_jsonl(events);
        self.replay_jsonl(&jsonl, mutant)
    }

    /// Evaluate a raw `TbTrace.v1` JSONL stream (e.g., emitted by `anneal_rt`).
    pub fn replay_jsonl(&self, jsonl: &str, mutant: ShadowMutant) -> ShadowTbVerdict {
        if jsonl.trim().is_empty() {
            return ShadowTbVerdict::ToolError { detail: "empty TbTrace.v1 stream".to_string() };
        }
        let Ok(tmp) = OwnedTempDir::new("anneal-shadow-tb") else {
            return ShadowTbVerdict::ToolError { detail: "failed to create TempDir".to_string() };
        };
        let trace_path = tmp.path().join("trace.jsonl");
        if let Err(e) = fs::write(&trace_path, jsonl) {
            return ShadowTbVerdict::ToolError { detail: format!("write trace: {e}") };
        }
        let res = self.run_lean_command(
            &[
                std::ffi::OsStr::new("-j1"),
                std::ffi::OsStr::new("-M2048"),
                std::ffi::OsStr::new("-t0"),
                std::ffi::OsStr::new("--run"),
                self.runner_lean.as_os_str(),
                trace_path.as_os_str(),
                std::ffi::OsStr::new("--mutant"),
                std::ffi::OsStr::new(mutant.as_str()),
            ],
            tmp.path(),
        );
        let (rc, stdout, stderr) = match res {
            Ok(v) => v,
            Err(detail) => return ShadowTbVerdict::ToolError { detail },
        };
        if rc != 0 {
            return ShadowTbVerdict::ToolError {
                detail: format!("ShadowTbRunner exit {rc}: stdout={stdout} stderr={stderr}"),
            };
        }
        let trimmed = stdout.trim();
        if trimmed == "OK" {
            ShadowTbVerdict::Ok { raw_output: trimmed.to_string() }
        } else if let Some(reason) = trimmed.strip_prefix("UB:") {
            ShadowTbVerdict::Ub { reason: reason.to_string() }
        } else if let Some(reason) = trimmed.strip_prefix("UNSUPPORTED:") {
            ShadowTbVerdict::Unsupported { reason: reason.to_string() }
        } else if trimmed.starts_with("TRACE_ERR:")
            || trimmed.starts_with("BAD_TRACE:")
            || trimmed.starts_with("ERR:")
        {
            ShadowTbVerdict::ToolError { detail: trimmed.to_string() }
        } else {
            ShadowTbVerdict::ToolError {
                detail: format!("unexpected ShadowTbRunner output: {trimmed:?} stderr={stderr:?}"),
            }
        }
    }
}
