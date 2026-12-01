// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI entrypoint for `cargo-anneal`.

#[cfg(feature = "setup")]
use crate::setup;
use crate::{init, inspect, verify};

/// Package version of `cargo-anneal` for CLI version output and external test
/// assertions.
#[doc(hidden)]
pub const PKG_VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(feature = "setup")]
use std::path::PathBuf;
use std::{env, ffi::OsString, process::ExitCode};

use clap::{CommandFactory, Parser, Subcommand, ValueEnum, error::ErrorKind};

use crate::output::{ColorChoice, OutputSession, VerifyFormat, finish_with_writers};

#[derive(Parser)]
#[command(
    name = "cargo-anneal",
    bin_name = "cargo anneal",
    version,
    about = "Formally verify Rust programs in Lean 4",
    after_help = "Also accepts direct invocation as cargo-anneal <COMMAND>."
)]
struct Cli {
    /// Control ANSI color output on human-formatted streams.
    #[arg(
        long,
        global = true,
        value_enum,
        default_value_t = ColorChoice::Auto,
        value_name = "WHEN"
    )]
    color: ColorChoice,
    /// Reduce human output to verdicts and mandatory security caveats.
    #[arg(short = 'q', long, global = true, conflicts_with = "verbose")]
    quiet: bool,
    /// Show expanded details (untruncated lists, timing, and phase progress;
    /// `inspect` keeps 12-char digests unless `--full-digests` is passed).
    #[arg(short = 'v', long, global = true, conflicts_with = "quiet")]
    verbose: bool,
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Install or reuse the versioned Anneal toolchain archive.
    ///
    /// Without `--local-archive`, reuses an existing cached installation for
    /// this version or installs the pinned remote archive. With
    /// `--local-archive`, replaces any existing cached installation for this
    /// version while coordinating with concurrent `verify` runs via the cache
    /// lock. Pass `--clear-old` to remove older cached toolchain directories
    /// without prompting; on an interactive terminal without `--clear-old`,
    /// prompts before removing them.
    #[cfg(feature = "setup")]
    Setup {
        /// Install a local archive, replacing any existing cached version.
        #[arg(long, value_name = "path")]
        local_archive: Option<PathBuf>,
        /// Remove older cached toolchain directories without prompting.
        #[arg(long)]
        clear_old: bool,
    },
    /// Scaffold starter Spec.lean and Proof.lean proof files.
    Init(init::InitArgs),
    /// Print the bundled agent skill or a named companion skill.
    Skill {
        /// Skill to print, or `list` to list the bundled skills.
        #[arg(value_enum)]
        topic: Option<SkillTopic>,
        /// Print a complete Rust, request, and Lean example.
        #[arg(long, conflicts_with = "topic")]
        example: bool,
    },
    /// Capture a configured compilation and check its authored source proof.
    #[command(after_help = "Run `cargo anneal skill` to print the bundled agent skill.")]
    Verify(Box<verify::VerifyArgs>),
    /// Offline inspection and comparison of Receipt Schema v3 JSON envelopes.
    Inspect(Box<inspect::InspectArgs>),
    /// Compute, write, or check a static-DAG `anneal-shards.json` plan.
    ShardPlan(Box<verify::ShardPlanArgs>),
}

/// Names a `cargo anneal skill` topic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum SkillTopic {
    /// List the bundled skills.
    List,
    /// Run Anneal verification with `cargo anneal`.
    CargoAnneal,
    /// Author and audit Anneal specifications.
    SpecAuthoring,
    /// Scale Anneal Lean proofs.
    ProofScaling,
}

/// Lists each bundled skill topic with its contents.
///
/// The companion skills are checked-in copies of `anneal/skills/*/SKILL.md`
/// so that a packaged `.crate` builds without files outside the package; a
/// unit test keeps the copies byte-identical in repository checkouts.
const SKILLS: &[(SkillTopic, &str, &str)] = &[
    (SkillTopic::CargoAnneal, "cargo-anneal", include_str!("../skills/cargo-anneal/SKILL.md")),
    (
        SkillTopic::SpecAuthoring,
        "spec-authoring",
        include_str!("../assets/skills/spec-authoring/SKILL.md"),
    ),
    (
        SkillTopic::ProofScaling,
        "proof-scaling",
        include_str!("../assets/skills/proof-scaling/SKILL.md"),
    ),
];

fn skill_output(topic: Option<SkillTopic>, example: bool) -> String {
    if example {
        return scalar_example();
    }
    match topic.unwrap_or(SkillTopic::CargoAnneal) {
        SkillTopic::List => {
            let mut out =
                String::from("Bundled skills (print one with `cargo anneal skill <TOPIC>`):\n");
            for (_, name, contents) in SKILLS {
                let about = skill_summary(contents);
                out.push_str(&format!("  {name:<16}{about}\n"));
            }
            out
        }
        topic => SKILLS
            .iter()
            .find(|(t, _, _)| *t == topic)
            .map(|(_, _, contents)| (*contents).to_owned())
            .expect("every printable topic is bundled"),
    }
}

/// Return the skill's title (its first `# ` heading), or an empty string.
fn skill_summary(contents: &str) -> &str {
    contents.lines().find_map(|line| line.strip_prefix("# ")).unwrap_or("").trim()
}

enum Action {
    Print { output: String, color: ColorChoice, quiet: bool, verbose: bool },
    Verify { args: Box<verify::VerifyArgs>, color: ColorChoice, quiet: bool, verbose: bool },
    Inspect { args: Box<inspect::InspectArgs>, color: ColorChoice, quiet: bool, verbose: bool },
    ShardPlan(Box<verify::ShardPlanArgs>),
}

#[derive(Debug)]
enum Failure {
    Arguments(clap::Error),
    Operation { error: String, color: ColorChoice },
}

fn parse(mut args: Vec<OsString>) -> Result<Cli, clap::Error> {
    // Cargo passes its subcommand name as the first argument. Both invocation
    // routes use the same parser after removing that one Cargo-owned argument.
    if args.get(1).is_some_and(|arg| arg == "anneal") {
        args.remove(1);
    }
    let cli = Cli::try_parse_from(args)?;
    match cli.command {
        Some(Command::Verify(ref verify_args)) => verify_args.validate(Cli::command())?,
        Some(Command::Inspect(ref inspect_args)) => inspect_args.validate(Cli::command())?,
        Some(Command::ShardPlan(ref shard_args)) => shard_args.validate(Cli::command())?,
        _ => {}
    }
    Ok(cli)
}

fn scalar_example() -> String {
    format!(
        "# Verify that `zero()` always returns 0\n\n\
         Save these four files together in a scratch directory. Run \
         `cargo anneal verify --request request.json` there after toolchain setup.\n\n\
         ## `lib.rs`\n\n```rust\n{rust}```\n\n\
         ## `request.json`\n\n```json\n{request}```\n\n\
         ## `Spec.lean`\n\n```lean\n{spec}```\n\n\
         ## `Proof.lean`\n\n```lean\n{proof}```\n",
        rust = include_str!("../assets/scalar/lib.rs"),
        request = include_str!("../assets/scalar/request.json"),
        spec = include_str!("../assets/scalar/Spec.lean"),
        proof = include_str!("../assets/scalar/Proof.lean"),
    )
}

#[cfg(feature = "setup")]
fn dispatch(
    cli: Cli,
    install: impl FnOnce(Option<PathBuf>, bool, bool) -> Result<PathBuf, String>,
) -> Result<Action, Failure> {
    let Cli { color, quiet, verbose, command } = cli;
    match command {
        None => Ok(Action::Print {
            output: format!("{}\n", Cli::command().render_help()),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Setup { local_archive, clear_old }) => {
            let root = install(local_archive, clear_old, quiet)
                .map_err(|error| Failure::Operation { error, color })?;
            Ok(Action::Print {
                output: format!("Installed Anneal toolchain at {}\n", root.display()),
                color,
                quiet,
                verbose,
            })
        }
        Some(Command::Init(args)) => init::run(args)
            .map(|output| Action::Print { output, color, quiet, verbose })
            .map_err(|error| Failure::Operation { error, color }),
        Some(Command::Skill { topic, example }) => {
            Ok(Action::Print { output: skill_output(topic, example), color, quiet, verbose })
        }
        Some(Command::Verify(args)) => Ok(Action::Verify { args, color, quiet, verbose }),
        Some(Command::Inspect(args)) => Ok(Action::Inspect { args, color, quiet, verbose }),
        Some(Command::ShardPlan(args)) => Ok(Action::ShardPlan(args)),
    }
}

#[cfg(not(feature = "setup"))]
fn dispatch(cli: Cli) -> Result<Action, Failure> {
    let Cli { color, quiet, verbose, command } = cli;
    match command {
        None => Ok(Action::Print {
            output: format!("{}\n", Cli::command().render_help()),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Init(args)) => init::run(args)
            .map(|output| Action::Print { output, color, quiet, verbose })
            .map_err(|error| Failure::Operation { error, color }),
        Some(Command::Skill { topic, example }) => {
            Ok(Action::Print { output: skill_output(topic, example), color, quiet, verbose })
        }
        Some(Command::Verify(args)) => Ok(Action::Verify { args, color, quiet, verbose }),
        Some(Command::Inspect(args)) => Ok(Action::Inspect { args, color, quiet, verbose }),
        Some(Command::ShardPlan(args)) => Ok(Action::ShardPlan(args)),
    }
}

fn parse_action(args: Vec<OsString>) -> Result<Result<Cli, Action>, Failure> {
    match parse(args) {
        Ok(cli) => Ok(Ok(cli)),
        Err(error)
            if matches!(error.kind(), ErrorKind::DisplayHelp | ErrorKind::DisplayVersion) =>
        {
            Ok(Err(Action::Print {
                output: error.to_string(),
                color: ColorChoice::Auto,
                quiet: false,
                verbose: false,
            }))
        }
        Err(error) => Err(Failure::Arguments(error)),
    }
}

#[cfg(feature = "setup")]
fn run(
    args: Vec<OsString>,
    install: impl FnOnce(Option<PathBuf>, bool, bool) -> Result<PathBuf, String>,
) -> Result<Action, Failure> {
    match parse_action(args)? {
        Ok(cli) => dispatch(cli, install),
        Err(action) => Ok(action),
    }
}

#[cfg(not(feature = "setup"))]
fn run(args: Vec<OsString>) -> Result<Action, Failure> {
    match parse_action(args)? {
        Ok(cli) => dispatch(cli),
        Err(action) => Ok(action),
    }
}

pub fn main() -> ExitCode {
    #[cfg(feature = "setup")]
    let outcome = run(env::args_os().collect(), setup::install_with_quiet);
    #[cfg(not(feature = "setup"))]
    let outcome = run(env::args_os().collect());

    match outcome {
        Ok(Action::Print { output, color, quiet, verbose }) => {
            let (mut session, _) = OutputSession::live(color, quiet, verbose, VerifyFormat::Human);
            finish_with_writers(&mut session, output.as_bytes(), 0)
        }
        Ok(Action::Verify { args, color, quiet, verbose }) => {
            verify::main(*args, color, quiet, verbose)
        }
        Ok(Action::Inspect { args, color, quiet, verbose }) => {
            inspect::main(*args, color, quiet, verbose)
        }
        Ok(Action::ShardPlan(args)) => verify::main_shard_plan(*args),
        Err(Failure::Arguments(error)) => {
            let (mut session, _) =
                OutputSession::live(ColorChoice::Auto, false, false, VerifyFormat::Human);
            session.write_clap_error(&error);
            ExitCode::from(2)
        }
        Err(Failure::Operation { error, color }) => {
            let (mut session, _) = OutputSession::live(color, false, false, VerifyFormat::Human);
            let _ = session.write_stderr_error(&error);
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    fn args(values: &[&str]) -> Vec<OsString> {
        values.iter().map(OsString::from).collect()
    }

    #[cfg(feature = "setup")]
    fn must_not_install(_: Option<PathBuf>, _: bool, _: bool) -> Result<PathBuf, String> {
        panic!("argument handling must not install a toolchain")
    }

    fn run_without_install(args: Vec<OsString>) -> Result<Action, Failure> {
        #[cfg(feature = "setup")]
        {
            run(args, must_not_install)
        }
        #[cfg(not(feature = "setup"))]
        {
            run(args)
        }
    }

    fn output(action: Action) -> String {
        match action {
            Action::Print { output, .. } => output,
            Action::Verify { .. } | Action::Inspect { .. } | Action::ShardPlan(_) => {
                panic!("expected printable output")
            }
        }
    }

    #[test]
    fn help_and_version_do_not_install() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            for suffix in [
                &[][..],
                &["help"],
                &["-h"],
                &["--help"],
                #[cfg(feature = "setup")]
                &["setup", "-h"],
                #[cfg(feature = "setup")]
                &["setup", "--help"],
                #[cfg(feature = "setup")]
                &["help", "setup"],
                &["verify", "-h"],
                &["verify", "--help"],
                &["help", "verify"],
                &["inspect", "-h"],
                &["inspect", "--help"],
                &["help", "inspect"],
                &["shard-plan", "-h"],
                &["shard-plan", "--help"],
                &["help", "shard-plan"],
            ] {
                let output = output(
                    run_without_install(args(&[prefix, suffix].concat()))
                        .expect("help must succeed"),
                );
                assert!(output.contains("Usage:"), "{output}");
                if suffix == ["verify", "--help"] {
                    assert!(output.contains("--max-inspector-output-bytes"), "{output}");
                    assert!(output.contains("--child-timeout-secs"), "{output}");
                }
                if suffix == ["inspect", "--help"] {
                    assert!(output.contains("--max-receipt-bytes"), "{output}");
                }
                if suffix.is_empty() {
                    #[cfg(feature = "setup")]
                    assert!(output.contains("setup"), "{output}");
                    #[cfg(not(feature = "setup"))]
                    assert!(!output.contains("setup"), "{output}");
                    assert!(output.contains("verify"), "{output}");
                    assert!(output.contains("inspect"), "{output}");
                    assert!(output.contains("shard-plan"), "{output}");
                }
            }
            for suffix in ["-V", "--version"] {
                let output = output(
                    run_without_install(args(&[prefix, &[suffix]].concat()))
                        .expect("version must succeed"),
                );
                assert_eq!(output, format!("cargo-anneal {}\n", env!("CARGO_PKG_VERSION")));
            }
        }
    }

    #[test]
    fn malformed_arguments_are_argument_failures() {
        for suffix in [
            &["unknown"][..],
            &["--unknown"],
            #[cfg(not(feature = "setup"))]
            &["setup"],
            #[cfg(feature = "setup")]
            &["setup", "--unknown"],
            #[cfg(feature = "setup")]
            &["setup", "--local-archive"],
            #[cfg(feature = "setup")]
            &["setup", "--local-archive", "--unknown"],
            &["verify"],
            &["verify", "--request"],
            &["verify", "--request", "request.json", "--unknown"],
            &["verify", "--request", "request.json", "--manifest-path", "Cargo.toml"],
            &[
                "verify",
                "--request",
                "request.json",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--proof-dir",
                "proof",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "--proof-dir",
                "proof",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &["verify", "--request", "request.json", "--select", "subject::function"],
            &["verify", "--request", "request.json", "--features", "std"],
            &["verify", "--request", "request.json", "--all-features"],
            &["verify", "--request", "request.json", "--no-default-features"],
            &[
                "verify",
                "--features",
                "std",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &["verify", "--request", "request.json", "--export-lean-lib"],
            &["verify", "--request", "request.json", "--overwrite-artifacts"],
            &["verify", "--request", "request.json", "--capture", "cap"],
            &["verify", "--request", "request.json", "--sysroot", "sys"],
            &["verify", "--request", "request.json", "--allow-unpinned-lean"],
            &["verify", "--request", "request.json", "--lean-memory-mb", "0"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "0"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "1073741825"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "-1"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "abc"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "0"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "86401"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "abc"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "0"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "1073741825"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "-1"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "abc"],
            &[
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--env",
                "MISSING_EQUALS",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--env",
                "CARGO_PKG_VERSION=0.1.0",
                "--env",
                "CARGO_PKG_VERSION=0.2.0",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
        ] {
            let failure = run_without_install(args(&[&["cargo-anneal"], suffix].concat()))
                .err()
                .expect("malformed arguments must fail");
            let error = match failure {
                Failure::Arguments(error) => error,
                other => panic!("expected an argument failure, got {other:?}"),
            };
            assert_eq!(error.exit_code(), 2);
            assert!(error.to_string().contains("error:"));
        }
    }

    #[cfg(feature = "setup")]
    #[test]
    fn setup_dispatch_preserves_archive_and_operation_result() {
        for archive in [None, Some(PathBuf::from("local archive.tar.zst"))] {
            for clear_old in [false, true] {
                let mut input = args(&["cargo-anneal", "setup"]);
                if let Some(path) = &archive {
                    input.push("--local-archive".into());
                    input.push(path.as_os_str().into());
                }
                if clear_old {
                    input.push("--clear-old".into());
                }
                let output = output(
                    run(input.clone(), |actual_archive, actual_clear_old, actual_quiet| {
                        assert_eq!(actual_archive, archive);
                        assert_eq!(actual_clear_old, clear_old);
                        assert!(!actual_quiet);
                        Ok(PathBuf::from("installed toolchain"))
                    })
                    .expect("setup must return the operation's success"),
                );
                assert_eq!(output, "Installed Anneal toolchain at installed toolchain\n");

                let failure = run(input, |_, _, _| Err("archive unavailable".into()))
                    .err()
                    .expect("setup must return the operation's failure");
                assert!(matches!(
                    failure,
                    Failure::Operation { error: message, .. } if message == "archive unavailable"
                ));
            }
        }
    }

    #[test]
    fn verify_dispatch_preserves_both_invocation_routes() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            #[cfg(feature = "setup")]
            let cases: &[&[&str]] = &[
                &["verify", "--request", "request.json"],
                &[
                    "verify",
                    "--manifest-path",
                    "Cargo.toml",
                    "--proof-dir",
                    "proof",
                    "--no-default-features",
                    "--features",
                    "std,i128",
                    "--select",
                    "subject::function",
                ],
                &[
                    "verify",
                    "--lean",
                    "lean",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                ],
                &[
                    "verify",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                    "--lean",
                    "lean",
                    "--allow-unpinned-lean",
                    "--artifacts",
                    "out",
                    "--export-lean-lib",
                    "--overwrite-artifacts",
                    "--lean-memory-mb",
                    "4096",
                    "--max-inspector-output-bytes",
                    "268435456",
                ],
            ];
            #[cfg(not(feature = "setup"))]
            let cases: &[&[&str]] = &[
                &[
                    "verify",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--lean",
                    "lean",
                    "--request",
                    "request.json",
                ],
                &[
                    "verify",
                    "--manifest-path",
                    "Cargo.toml",
                    "--proof-dir",
                    "proof",
                    "--select",
                    "subject::function",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--lean",
                    "lean",
                ],
                &[
                    "verify",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                    "--lean",
                    "lean",
                ],
            ];
            for suffix in cases {
                let action = run_without_install(args(&[prefix, suffix].concat()))
                    .expect("verify arguments must parse and dispatch");
                assert!(matches!(action, Action::Verify { .. }));
            }
        }

        // Global `--color`, `-q`/`--quiet`, `-v`/`--verbose`, `--format`, and
        // `--receipt-out` parse cleanly before and after subcommands, while
        // `-q -v` and invalid enum values fail argument parsing.
        let valid_action = run_without_install(args(&[
            "cargo-anneal",
            "--color",
            "always",
            "-v",
            "verify",
            "--format",
            "json",
            "--receipt-out",
            "out/receipt.json",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
            "--request",
            "request.json",
        ]))
        .expect("global output flags must parse");
        assert!(matches!(
            valid_action,
            Action::Verify { color: ColorChoice::Always, quiet: false, verbose: true, .. }
        ));

        for bad in [
            &["cargo-anneal", "-q", "-v", "skill"][..],
            &["cargo-anneal", "--color", "bogus", "skill"],
            &[
                "cargo-anneal",
                "verify",
                "--format",
                "yaml",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
                "--request",
                "request.json",
            ],
        ] {
            assert!(
                matches!(run_without_install(args(bad)), Err(Failure::Arguments(_))),
                "{bad:?} must fail argument parsing"
            );
        }
    }

    #[test]
    fn skill_topics_print_bundled_skills_and_preserve_defaults() {
        let print = |suffix: &[&str]| {
            output(
                run_without_install(args(&[&["cargo-anneal", "skill"], suffix].concat()))
                    .expect("skill must print"),
            )
        };
        let cargo_anneal = include_str!("../skills/cargo-anneal/SKILL.md");
        assert_eq!(print(&[]), cargo_anneal);
        assert_eq!(print(&["cargo-anneal"]), cargo_anneal);
        assert_eq!(print(&["--example"]), scalar_example());
        assert_eq!(
            print(&["spec-authoring"]),
            include_str!("../assets/skills/spec-authoring/SKILL.md")
        );
        assert_eq!(
            print(&["proof-scaling"]),
            include_str!("../assets/skills/proof-scaling/SKILL.md")
        );
        assert!(cargo_anneal.contains("cargo anneal skill spec-authoring"));
        assert!(cargo_anneal.contains("cargo anneal skill proof-scaling"));

        let list = print(&["list"]);
        for name in ["cargo-anneal", "spec-authoring", "proof-scaling"] {
            assert!(list.lines().any(|l| l.trim_start().starts_with(name)), "{list}");
        }
        assert!(list.contains("Author and audit Anneal specifications"), "{list}");

        for bad in [&["unknown"][..], &["list", "--example"], &["spec-authoring", "--example"]] {
            let Err(Failure::Arguments(error)) =
                run_without_install(args(&[&["cargo-anneal", "skill"], bad].concat()))
            else {
                panic!("`skill {bad:?}` must be an argument failure");
            };
            assert_eq!(error.exit_code(), 2);
        }
    }

    /// Keeps the packaged companion skill copies identical to their canonical
    /// sources whenever the repository checkout is available.
    #[test]
    fn bundled_companion_skills_match_repository_sources() {
        let skills = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../skills");
        if !skills.join("README.md").is_file() {
            // A standalone unpacked `.crate` has no repository checkout.
            return;
        }
        for (_, name, contents) in &SKILLS[1..] {
            let canonical = std::fs::read_to_string(skills.join(name).join("SKILL.md")).unwrap();
            assert!(
                canonical == *contents,
                "trusted/cargo-anneal/assets/skills/{name}/SKILL.md is stale; copy \
                 anneal/skills/{name}/SKILL.md over it"
            );
        }
    }

    #[cfg(all(unix, feature = "setup"))]
    #[test]
    fn archive_paths_do_not_require_utf8() {
        use std::os::unix::ffi::OsStringExt as _;

        let path = OsString::from_vec(b"archive-\xff.tar.zst".to_vec());
        let cli = parse(vec![
            "cargo-anneal".into(),
            "setup".into(),
            "--local-archive".into(),
            path.clone(),
        ])
        .expect("OS-native archive path must parse");
        assert!(matches!(
            cli.command,
            Some(Command::Setup { local_archive: Some(actual), clear_old: false })
                if actual.as_os_str() == path
        ));
    }
    #[test]
    fn inspect_dispatch_and_validation_work() {
        for route in [vec!["cargo-anneal", "inspect"], vec!["cargo-anneal", "anneal", "inspect"]] {
            let mut argv = route;
            argv.push("receipt.json");
            let action = run_without_install(args(&argv)).expect("parse inspect");
            assert!(matches!(
                action,
                Action::Inspect { ref args, .. }
                    if args.receipt.as_deref() == Some(std::path::Path::new("receipt.json"))
                        && args.max_receipt_bytes
                            == crate::core::inspect::DEFAULT_MAX_RECEIPT_JSON_BYTES as u64
            ));
        }

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--max-receipt-bytes",
                "268435456",
            ])),
            Ok(Action::Inspect { ref args, .. }) if args.max_receipt_bytes == 268_435_456
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "--diff",
                "a.json",
                "b.json",
                "--max-receipt-bytes",
                "1073741824",
            ])),
            Ok(Action::Inspect { ref args, .. }) if args.max_receipt_bytes == 1_073_741_824
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--color",
                "always",
                "-v",
            ])),
            Ok(Action::Inspect { color: ColorChoice::Always, quiet: false, verbose: true, .. })
        ));
        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "--color",
                "never",
                "-q",
                "inspect",
                "receipt.json",
            ])),
            Ok(Action::Inspect { color: ColorChoice::Never, quiet: true, verbose: false, .. })
        ));

        assert!(matches!(
            run_without_install(args(&["cargo-anneal", "inspect", "--diff", "-", "-"])),
            Err(Failure::Arguments(_))
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "--diff",
                "a.json",
                "b.json",
                "--check",
            ])),
            Err(Failure::Arguments(_))
        ));
    }

    #[test]
    fn shard_plan_dispatch_and_validation() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            #[cfg(feature = "setup")]
            let ok_cases: &[&[&str]] = &[
                &["shard-plan", "--request", "request.json", "--write", "anneal-shards.json"],
                &["shard-plan", "--manifest-path", "Cargo.toml", "--check", "anneal-shards.json"],
            ];
            #[cfg(not(feature = "setup"))]
            let ok_cases: &[&[&str]] = &[
                &[
                    "shard-plan",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--request",
                    "request.json",
                    "--write",
                    "anneal-shards.json",
                ],
                &[
                    "shard-plan",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--manifest-path",
                    "Cargo.toml",
                    "--check",
                    "anneal-shards.json",
                ],
            ];
            for suffix in ok_cases {
                let action = run_without_install(args(&[prefix, suffix].concat()))
                    .expect("shard-plan arguments must parse and dispatch");
                assert!(matches!(action, Action::ShardPlan(_)));
            }
        }
        assert!(run_without_install(args(&["cargo-anneal", "shard-plan"])).is_err());
        assert!(
            run_without_install(args(&[
                "cargo-anneal",
                "shard-plan",
                "--request",
                "request.json",
                "--write",
                "a.json",
                "--check",
                "b.json",
            ]))
            .is_err()
        );
    }

    fn help_without_setup_override(cmd_name: &str, arg_id: &str) -> Option<&'static str> {
        match (cmd_name, arg_id) {
            ("verify", "capture") => Some(
                "Capture driver; required when built without the `setup` \
                 feature. The receipt records its SHA-256, which no lock pins.",
            ),
            ("verify", "lean") => Some(
                "Lean executable; required when built without the `setup` \
                 feature. Its SHA-256 must match the foundation lock, which \
                 does not cover the shared libraries it loads.",
            ),
            ("verify", "sysroot") => Some(
                "Compiler sysroot; required when built without the `setup` \
                 feature. Capture checks its reported rustc commit but does \
                 not hash it.",
            ),
            ("shard-plan", "capture") => {
                Some("Capture driver; required when built without the `setup` feature.")
            }
            ("shard-plan", "sysroot") => {
                Some("Compiler sysroot; required when built without the `setup` feature.")
            }
            _ => None,
        }
    }

    fn cli_arg_schema(cmd_name: &str, arg: &clap::Arg) -> serde_json::Value {
        let mut obj = serde_json::Map::new();
        let arg_id = arg.get_id().as_str();
        obj.insert("id".into(), serde_json::Value::String(arg_id.to_owned()));
        if let Some(long) = arg.get_long() {
            obj.insert("long".into(), serde_json::Value::String(long.to_owned()));
        }
        if let Some(short) = arg.get_short() {
            obj.insert("short".into(), serde_json::Value::String(short.to_string()));
        }
        if arg.is_positional() {
            obj.insert("positional".into(), serde_json::Value::Bool(true));
        }
        if arg.is_global_set() {
            obj.insert("global".into(), serde_json::Value::Bool(true));
        }
        if arg.is_required_set() {
            obj.insert("required".into(), serde_json::Value::Bool(true));
        }
        if let Some(names) = arg.get_value_names() {
            let values: Vec<serde_json::Value> =
                names.iter().map(|n| serde_json::Value::String(n.as_str().to_owned())).collect();
            if !values.is_empty() {
                obj.insert("value_names".into(), serde_json::Value::Array(values));
            }
        }
        let defaults: Vec<serde_json::Value> = arg
            .get_default_values()
            .iter()
            .map(|v| serde_json::Value::String(v.to_string_lossy().into_owned()))
            .collect();
        if !defaults.is_empty() {
            obj.insert("default_values".into(), serde_json::Value::Array(defaults));
        }
        let possible: Vec<serde_json::Value> = arg
            .get_possible_values()
            .into_iter()
            .filter(|v| !v.is_hide_set())
            .map(|v| serde_json::Value::String(v.get_name().to_owned()))
            .collect();
        if !possible.is_empty() {
            obj.insert("possible_values".into(), serde_json::Value::Array(possible));
        }
        if let Some(help) = arg.get_help() {
            obj.insert("help".into(), serde_json::Value::String(help.to_string()));
        }
        if cfg!(feature = "setup") {
            if let Some(alt_help) = help_without_setup_override(cmd_name, arg_id) {
                obj.insert(
                    "help_without_setup".into(),
                    serde_json::Value::String(alt_help.to_owned()),
                );
            }
        }
        serde_json::Value::Object(obj)
    }

    fn cli_command_schema(cmd: &clap::Command, is_root: bool) -> serde_json::Value {
        let mut obj = serde_json::Map::new();
        let name = cmd.get_name().to_owned();
        obj.insert("name".into(), serde_json::Value::String(name.clone()));
        if is_root {
            if let Some(bin_name) = cmd.get_bin_name() {
                obj.insert("bin_name".into(), serde_json::Value::String(bin_name.to_owned()));
            }
        }
        if !is_root && name == "setup" {
            obj.insert("feature".into(), serde_json::Value::String("setup".into()));
        }
        if let Some(about) = cmd.get_about() {
            obj.insert("about".into(), serde_json::Value::String(about.to_string()));
        }
        let mut args_list: Vec<(String, serde_json::Value)> = cmd
            .get_arguments()
            .filter(|a| {
                let id = a.get_id().as_str();
                id != "help" && id != "version" && !a.is_hide_set()
            })
            .map(|a| (a.get_id().as_str().to_owned(), cli_arg_schema(&name, a)))
            .collect();
        args_list.sort_by(|a, b| a.0.cmp(&b.0));
        obj.insert(
            "arguments".into(),
            serde_json::Value::Array(args_list.into_iter().map(|(_, v)| v).collect()),
        );
        let mut subs: Vec<(String, serde_json::Value)> = cmd
            .get_subcommands()
            .filter(|s| s.get_name() != "help" && !s.is_hide_set())
            .map(|s| (s.get_name().to_owned(), cli_command_schema(s, false)))
            .collect();
        subs.sort_by(|a, b| a.0.cmp(&b.0));
        if !subs.is_empty() {
            obj.insert(
                "subcommands".into(),
                serde_json::Value::Array(subs.into_iter().map(|(_, v)| v).collect()),
            );
        }
        serde_json::Value::Object(obj)
    }

    fn build_cli_schema() -> serde_json::Value {
        let mut root = match cli_command_schema(&Cli::command(), true) {
            serde_json::Value::Object(map) => map,
            _ => unreachable!("command schema is an object"),
        };
        root.insert("schema_version".into(), serde_json::Value::from(1));
        root.insert(
            "exit_codes".into(),
            serde_json::json!([
                {
                    "code": 0,
                    "meaning": "Verified (or command succeeded)."
                },
                {
                    "code": 1,
                    "meaning": "Verification failure (proof failed, unsupported construct, or audit rejection)."
                },
                {
                    "code": 2,
                    "meaning": "Operational, argument, or tool error."
                },
                {
                    "code": 3,
                    "meaning": "--fast-check elaboration passed without kernel replay (not kernel-verified)."
                }
            ]),
        );
        serde_json::Value::Object(root)
    }

    fn filter_schema_for_active_features(
        value: &serde_json::Value,
        active: &[&str],
    ) -> serde_json::Value {
        let has_setup = active.contains(&"setup");
        match value {
            serde_json::Value::Object(map) => {
                let mut out = serde_json::Map::new();
                for (k, v) in map {
                    if k == "help_without_setup" {
                        if has_setup {
                            out.insert(k.clone(), v.clone());
                        }
                        continue;
                    }
                    if k == "help" && !has_setup {
                        if let Some(alt) = map.get("help_without_setup") {
                            out.insert(k.clone(), alt.clone());
                            continue;
                        }
                    }
                    if k == "subcommands" {
                        if let serde_json::Value::Array(items) = v {
                            let filtered: Vec<serde_json::Value> = items
                                .iter()
                                .filter(|item| match item.get("feature").and_then(|f| f.as_str()) {
                                    None => true,
                                    Some(feat) => active.contains(&feat),
                                })
                                .map(|item| filter_schema_for_active_features(item, active))
                                .collect();
                            out.insert(k.clone(), serde_json::Value::Array(filtered));
                            continue;
                        }
                    }
                    out.insert(k.clone(), filter_schema_for_active_features(v, active));
                }
                serde_json::Value::Object(out)
            }
            serde_json::Value::Array(items) => serde_json::Value::Array(
                items.iter().map(|i| filter_schema_for_active_features(i, active)).collect(),
            ),
            other => other.clone(),
        }
    }

    #[test]
    fn cli_schema_matches_checked_in() {
        let schema_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("assets/cli-schema.json");
        let actual = build_cli_schema();
        if env::var_os("ANNEAL_BLESS_CLI_SCHEMA").is_some() {
            assert!(
                cfg!(feature = "setup"),
                "re-run ANNEAL_BLESS_CLI_SCHEMA=1 with default features (including `setup`)"
            );
            let rendered = format!("{}\n", serde_json::to_string_pretty(&actual).unwrap());
            std::fs::write(&schema_path, rendered).unwrap();
            return;
        }
        let raw = std::fs::read_to_string(&schema_path).unwrap_or_else(|e| {
            panic!(
                "missing {}: {e}; run `ANNEAL_BLESS_CLI_SCHEMA=1 cargo test -p cargo-anneal \
                 --lib cli::tests::cli_schema_matches_checked_in`",
                schema_path.display()
            )
        });
        let checked_in: serde_json::Value = serde_json::from_str(&raw).unwrap_or_else(|e| {
            panic!("invalid JSON in {}: {e}", schema_path.display())
        });
        let active: &[&str] = if cfg!(feature = "setup") { &["setup"] } else { &[] };
        let expected = filter_schema_for_active_features(&checked_in, active);
        assert_eq!(
            actual,
            expected,
            "trusted/cargo-anneal/assets/cli-schema.json is out of date; regenerate with \
             `ANNEAL_BLESS_CLI_SCHEMA=1 cargo test -p cargo-anneal --lib \
             cli::tests::cli_schema_matches_checked_in`"
        );
    }
}
