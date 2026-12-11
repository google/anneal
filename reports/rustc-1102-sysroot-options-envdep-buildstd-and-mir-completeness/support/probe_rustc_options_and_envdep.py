#!/usr/bin/env python3
"""Standalone probe for rustc 1.102 CLI option normalization, duplicate precedence, -L stealth loading, and --emit=dep-info `# env-dep:` completeness.

All build artifacts are confined to a temporary directory.
"""

from __future__ import annotations

import os
import pathlib
import subprocess
import tempfile


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="rustc_opts_envdep_") as td:
        work = pathlib.Path(td)

        # 1. -L <kind>=<dir> stealth proc-macro loading without --extern
        stealth_dir = work / "stealth_lib"
        stealth_dir.mkdir()
        stealth_rs = work / "stealth.rs"
        stealth_rs.write_text(
            "extern crate proc_macro;\nuse proc_macro::TokenStream;\n"
            "#[proc_macro]\npub fn trigger(_: TokenStream) -> TokenStream {\n"
            "    eprintln!(\"STEALTH_EXECUTED\");\n    \"\".parse().unwrap()\n}\n"
        )
        subprocess.run(
            ["rustc", "--edition=2024", "--crate-type=proc-macro", "--crate-name=stealth",
             "-o", str(stealth_dir / "libstealth.so"), str(stealth_rs)],
            check=True,
        )
        caller_rs = work / "caller.rs"
        caller_rs.write_text("extern crate stealth;\nstealth::trigger!();\n")
        for kind in ("all", "crate", "dependency", "native", "framework"):
            p = subprocess.run(
                ["rustc", "--edition=2024", "--crate-type=lib", "--emit=metadata",
                 "-o", str(work / f"c_{kind}.rmeta"), "-L", f"{kind}={stealth_dir}", str(caller_rs)],
                capture_output=True, text=True,
            )
            print(f"[-L {kind}=] exit={p.returncode} stealth_executed={'STEALTH_EXECUTED' in p.stderr}")

        # 2. Option -/_ normalization & -O vs -C opt_level=0 asymmetry
        ovf_rs = work / "ovf.rs"
        ovf_rs.write_text("pub fn add(a: u8, b: u8) -> u8 { a + b }\n")
        for label, flags in [
            ("ovf_yes_then_no", ["-C", "overflow-checks=yes", "-C", "overflow-checks=no"]),
            ("ovf_no_then_yes", ["-C", "overflow-checks=no", "-C", "overflow-checks=yes"]),
            ("O_then_opt_hyphen_0", ["-O", "-C", "opt-level=0"]),
            ("O_then_opt_underscore_0", ["-O", "-C", "opt_level=0"]),
            ("opt_hyphen_0_then_O", ["-C", "opt-level=0", "-O"]),
        ]:
            mir_out = work / f"{label}.mir"
            p = subprocess.run(
                ["rustc", "--crate-type=lib", "--emit=mir", "-o", str(mir_out)] + flags + [str(ovf_rs)],
                capture_output=True, text=True, check=True,
            )
            has_ovf = "attempt to compute" in mir_out.read_text()
            print(f"[dup/norm] {label:25s}: mir_overflow_assert={has_ovf}")

        # 3. --cap-lints first-wins verification
        lint_rs = work / "lint.rs"
        lint_rs.write_text("#![deny(dead_code)]\nfn unused() {}\n")
        for label, flags in [
            ("cap_forbid_then_allow", ["--cap-lints", "forbid", "--cap-lints", "allow"]),
            ("cap_allow_then_forbid", ["--cap-lints", "allow", "--cap-lints", "forbid"]),
        ]:
            p = subprocess.run(
                ["rustc", "--crate-type=lib", "--emit=metadata", "-o", str(work / f"{label}.rmeta")] + flags + [str(lint_rs)],
                capture_output=True, text=True,
            )
            print(f"[cap-lints] {label:23s}: exit={p.returncode}")

        # 4. --emit=dep-info `# env-dep:` completeness + proc-macro tracked vs untracked boundary + newline escaping
        pm_rs = work / "pm_env.rs"
        pm_rs.write_text(
            "#![feature(proc_macro_tracked_env)]\n"
            "extern crate proc_macro;\nuse proc_macro::TokenStream;\n"
            "#[proc_macro]\npub fn probe(_: TokenStream) -> TokenStream {\n"
            "    let a = proc_macro::tracked::env_var(\"PM_TRACKED_SET\").unwrap_or_default();\n"
            "    let b = proc_macro::tracked::env_var(\"PM_TRACKED_UNSET\").unwrap_or_else(|_| \"NONE\".into());\n"
            "    let c = std::env::var(\"PM_UNTRACKED_SET\").unwrap_or_default();\n"
            "    let d = std::fs::read_to_string(std::env::var(\"PM_UNTRACKED_FILE\").unwrap()).unwrap_or_default();\n"
            "    format!(\"pub const OUT: (&str,&str,&str,&str) = ({:?},{:?},{:?},{:?});\", a, b, c, d.trim()).parse().unwrap()\n"
            "}\n"
        )
        pm_so = work / "libpm_env.so"
        subprocess.run(
            ["rustc", "--edition=2024", "--crate-type=proc-macro", "--crate-name=pm_env", "-o", str(pm_so), str(pm_rs)],
            check=True,
        )
        (work / "inc.txt").write_text("hi")
        (work / "pm_secret.txt").write_text("secret\n")
        (work / "sub.rs").write_text("pub const S: Option<&str> = option_env!(\"ENV_PATH_MOD\");\n")
        dep_rs = work / "dep_test.rs"
        dep_rs.write_text(
            "pub const A: &str = env!(\"ENV_DIRECT\");\n"
            "pub const B: Option<&str> = option_env!(\"ENV_OPT_SET\");\n"
            "pub const C: Option<&str> = option_env!(\"ENV_OPT_UNSET\");\n"
            "pub const D: &str = env!(\"ENV_NL\");\n"
            "#[cfg(active)] pub const E: Option<&str> = option_env!(\"ENV_CFG_ACTIVE\");\n"
            "#[cfg(pruned)] pub const F: Option<&str> = option_env!(\"ENV_CFG_PRUNED\");\n"
            "pub const G: &str = include_str!(\"inc.txt\");\n"
            "#[path = \"sub.rs\"] pub mod sub;\n"
            "pm_env::probe!();\n"
        )
        env = os.environ.copy()
        env.update({
            "ENV_DIRECT": "v1",
            "ENV_OPT_SET": "v2",
            "ENV_NL": "l1\n# env-dep:SPOOF=1\nl2",
            "ENV_CFG_ACTIVE": "va",
            "ENV_CFG_PRUNED": "vp",
            "ENV_PATH_MOD": "vs",
            "PM_TRACKED_SET": "pt",
            "PM_UNTRACKED_SET": "pu",
            "PM_UNTRACKED_FILE": str(work / "pm_secret.txt"),
        })
        env.pop("ENV_OPT_UNSET", None)
        env.pop("PM_TRACKED_UNSET", None)
        dep_out = work / "dep_test.d"
        subprocess.run(
            ["rustc", "--edition=2024", "--crate-type=lib", "--emit=metadata,dep-info",
             "--out-dir", str(work), "--cfg", "active", "--extern", f"pm_env={pm_so}", str(dep_rs)],
            env=env, check=True,
        )
        print("\n[dep-info] emitted contents:")
        print(dep_out.read_text().strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
