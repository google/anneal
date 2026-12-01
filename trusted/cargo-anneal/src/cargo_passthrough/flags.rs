// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Curated Cargo passthrough verb parser and `--anneal-*` flag namespace.

use std::{ffi::OsString, path::PathBuf};

use crate::{core::Failure, output::VerifyFormat};

/// Curated Cargo subcommands admitted by Phase 2 passthrough.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CuratedVerb {
    Check,
    Build,
    Test,
    Clippy,
}

impl CuratedVerb {
    pub fn as_cargo_subcommand(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Build => "build",
            Self::Test => "test",
            Self::Clippy => "clippy",
        }
    }
}

/// Extracted `--anneal-*` options (strictly parsed before `--`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AnnealPassthroughFlags {
    pub config: Option<PathBuf>,
    pub request: Option<PathBuf>,
    pub proof_dir: Option<PathBuf>,
    pub refresh_cargo: bool,
    pub allow_build_script: bool,
    pub no_cache: bool,
    pub keep_going: bool,
    pub fast_check: bool,
    pub format: Option<VerifyFormat>,
    pub capture: Option<PathBuf>,
    pub sysroot: Option<PathBuf>,
    pub lean: Option<PathBuf>,
    pub prebuilt_dir: Option<PathBuf>,
    pub olean_cache_dir: Option<PathBuf>,
    pub allow_unstable_features: Vec<String>,
}

/// Parsed top-level Cargo passthrough command (`cargo anneal <verb> ...`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassthroughCommand {
    pub verb: CuratedVerb,
    pub anneal: AnnealPassthroughFlags,
    pub manifest_path: Option<PathBuf>,
    pub caller_requests_json: bool,
    pub cargo_args_before_sep: Vec<OsString>,
    pub trailing_args_after_sep: Vec<OsString>,
}

const ANNEAL_NATIVE_CMDS: &[&str] = &["setup", "init", "skill", "verify", "inspect", "shard-plan"];
const REJECTED_CARGO_VERBS: &[&str] = &[
    "doc", "miri", "publish", "package", "run", "r", "bench", "fix", "nextest", "install",
    "update", "clean", "add", "remove", "rustc",
];

/// Parse top-level argv into a curated Cargo passthrough command when
/// targeted. Returns `Ok(None)` so native `cargo-anneal` commands continue
/// through clap unchanged.
pub fn parse_passthrough_argv(args: &[OsString]) -> Result<Option<PassthroughCommand>, Failure> {
    if args.len() < 2 {
        return Ok(None);
    }
    let mut idx = 1usize;
    if args[idx].to_str() == Some("anneal") {
        idx += 1;
    }
    let Some(raw_sub) = args.get(idx).and_then(|s| s.to_str()) else {
        return Ok(None);
    };
    if raw_sub.starts_with('-') || ANNEAL_NATIVE_CMDS.contains(&raw_sub) {
        return Ok(None);
    }

    let verb = match raw_sub {
        "check" | "c" => CuratedVerb::Check,
        "build" | "b" => CuratedVerb::Build,
        "test" | "t" => CuratedVerb::Test,
        "clippy" => CuratedVerb::Clippy,
        other if REJECTED_CARGO_VERBS.contains(&other) => {
            return Err(Failure::operational(
                "cli",
                format!(
                    "`cargo anneal {other}` is not in the curated passthrough allowlist \
                     (supported: `check`, `build`, `test`, `clippy`); invoke `cargo {other}` \
                     directly or use `cargo anneal verify cargo`"
                ),
            ));
        }
        _ => return Ok(None),
    };

    let rest = &args[idx + 1..];
    let split_pos = rest.iter().position(|a| a.to_str() == Some("--"));
    let (pre_sep, post_sep) = match split_pos {
        Some(pos) => (&rest[..pos], rest[pos + 1..].to_vec()),
        None => (rest, Vec::new()),
    };

    let mut anneal = AnnealPassthroughFlags::default();
    let mut cargo_args_before_sep = Vec::new();
    let mut manifest_path = None;
    let mut caller_requests_json = false;

    let mut i = 0usize;
    while i < pre_sep.len() {
        let arg = &pre_sep[i];
        let Some(text) = arg.to_str() else {
            cargo_args_before_sep.push(arg.clone());
            i += 1;
            continue;
        };
        if text == "--anneal-refresh-cargo" {
            anneal.refresh_cargo = true;
            i += 1;
        } else if text == "--anneal-allow-build-script" {
            anneal.allow_build_script = true;
            i += 1;
        } else if text == "--anneal-no-cache" {
            anneal.no_cache = true;
            i += 1;
        } else if text == "--anneal-keep-going" {
            anneal.keep_going = true;
            i += 1;
        } else if text == "--anneal-fast-check" {
            anneal.fast_check = true;
            i += 1;
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-config")? {
            anneal.config = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-request")? {
            anneal.request = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-proof-dir")? {
            anneal.proof_dir = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-format")? {
            let s = val.to_str().ok_or_else(|| {
                Failure::operational("cli", "--anneal-format must be valid UTF-8")
            })?;
            anneal.format = Some(parse_format(s)?);
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-capture")? {
            anneal.capture = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-sysroot")? {
            anneal.sysroot = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-lean")? {
            anneal.lean = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-prebuilt-dir")? {
            anneal.prebuilt_dir = Some(PathBuf::from(val));
        } else if let Some(val) = take_anneal_opt(pre_sep, &mut i, "--anneal-olean-cache-dir")? {
            anneal.olean_cache_dir = Some(PathBuf::from(val));
        } else if let Some(val) =
            take_anneal_opt(pre_sep, &mut i, "--anneal-allow-unstable-feature")?
        {
            let s = val.to_str().ok_or_else(|| {
                Failure::operational("cli", "--anneal-allow-unstable-feature must be UTF-8")
            })?;
            anneal
                .allow_unstable_features
                .extend(s.split(',').filter(|x| !x.is_empty()).map(ToOwned::to_owned));
        } else if text.starts_with("--anneal-") {
            return Err(Failure::operational(
                "cli",
                format!("unknown Anneal passthrough flag `{text}`"),
            ));
        } else {
            if text == "--manifest-path" {
                if let Some(next) = pre_sep.get(i + 1) {
                    manifest_path = Some(PathBuf::from(next));
                }
            } else if let Some(val) = text.strip_prefix("--manifest-path=") {
                manifest_path = Some(PathBuf::from(val));
            } else if text == "--message-format" {
                if let Some(next) = pre_sep.get(i + 1).and_then(|v| v.to_str())
                    && next.starts_with("json")
                {
                    caller_requests_json = true;
                }
            } else if let Some(val) = text.strip_prefix("--message-format=")
                && val.starts_with("json")
            {
                caller_requests_json = true;
            }
            cargo_args_before_sep.push(arg.clone());
            i += 1;
        }
    }

    if anneal.request.is_some() && anneal.proof_dir.is_some() {
        return Err(Failure::operational(
            "cli",
            "`--anneal-request` cannot be combined with `--anneal-proof-dir`",
        ));
    }

    Ok(Some(PassthroughCommand {
        verb,
        anneal,
        manifest_path,
        caller_requests_json,
        cargo_args_before_sep,
        trailing_args_after_sep: post_sep,
    }))
}

fn take_anneal_opt(
    args: &[OsString],
    idx: &mut usize,
    flag: &str,
) -> Result<Option<OsString>, Failure> {
    let Some(cur) = args[*idx].to_str() else {
        return Ok(None);
    };
    if cur == flag {
        let next = args.get(*idx + 1).ok_or_else(|| {
            Failure::operational("cli", format!("flag `{flag}` requires a value"))
        })?;
        *idx += 2;
        return Ok(Some(next.clone()));
    }
    if let Some(rest) = cur.strip_prefix(flag).and_then(|s| s.strip_prefix('=')) {
        *idx += 1;
        return Ok(Some(OsString::from(rest)));
    }
    Ok(None)
}

fn parse_format(raw: &str) -> Result<VerifyFormat, Failure> {
    match raw {
        "human" => Ok(VerifyFormat::Human),
        "json" => Ok(VerifyFormat::Json),
        "auto" => Ok(VerifyFormat::Auto),
        other => Err(Failure::operational(
            "cli",
            format!("invalid `--anneal-format` `{other}`; expected `human`, `json`, or `auto`"),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn os(items: &[&str]) -> Vec<OsString> {
        items.iter().map(OsString::from).collect()
    }

    #[test]
    fn parses_curated_verbs_and_anneal_namespace_before_separator() {
        let parsed = parse_passthrough_argv(&os(&[
            "cargo-anneal",
            "anneal",
            "test",
            "--anneal-keep-going",
            "--anneal-format=json",
            "-p",
            "demo",
            "--message-format=json",
            "--",
            "--anneal-unknown-after-sep",
            "--nocapture",
        ]))
        .unwrap()
        .unwrap();

        assert_eq!(parsed.verb, CuratedVerb::Test);
        assert!(parsed.anneal.keep_going);
        assert_eq!(parsed.anneal.format, Some(VerifyFormat::Json));
        assert!(parsed.caller_requests_json);
        assert_eq!(parsed.cargo_args_before_sep, os(&["-p", "demo", "--message-format=json"]));
        assert_eq!(
            parsed.trailing_args_after_sep,
            os(&["--anneal-unknown-after-sep", "--nocapture"])
        );
    }

    #[test]
    fn rejects_non_allowlisted_verbs_and_unknown_anneal_flags() {
        for bad in ["doc", "miri", "publish", "run", "bench", "fix", "nextest"] {
            assert!(parse_passthrough_argv(&os(&["cargo-anneal", bad])).is_err());
        }
        assert!(parse_passthrough_argv(&os(&["cargo-anneal", "check", "--anneal-bogus"])).is_err());
        assert!(
            parse_passthrough_argv(&os(&["cargo-anneal", "verify", "--help"])).unwrap().is_none()
        );
    }
}
