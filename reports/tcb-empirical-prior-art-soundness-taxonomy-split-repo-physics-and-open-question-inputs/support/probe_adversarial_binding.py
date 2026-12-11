#!/usr/bin/env python3
"""Empirical probe for 5 adversarial user-repo Cargo/rustc binding vectors:
1. [workspace] default-members hiding a workspace member from plain `cargo check`.
2. autobins = false and required-features hiding binary targets.
3. #[path = "../../..."] compiling source outside src/ and outside the crate root.
4. Unreviewed `impl Trait` hijacking a reviewed generic function.
5. Ambient .cargo/config.toml injecting rustflags/--cfg when RUSTFLAGS env is unset.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path


def run_cargo(cwd: Path, toolchain: str, args: list[str], clear_rustflags: bool = False) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["CARGO_INCREMENTAL"] = "0"
    if clear_rustflags:
        env.pop("RUSTFLAGS", None)
        env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    return subprocess.run(["cargo", toolchain] + args, cwd=cwd, env=env, capture_output=True, text=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", default="+1.100.0")
    args = parser.parse_args()
    tc = args.toolchain

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)

        # 1. default-members
        ws1 = root / "ws_default_members"
        (ws1 / "visible/src").mkdir(parents=True)
        (ws1 / "hidden_unsafe/src").mkdir(parents=True)
        (ws1 / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["visible", "hidden_unsafe"]\ndefault-members = ["visible"]\n')
        (ws1 / "visible/Cargo.toml").write_text('[package]\nname = "visible"\nversion = "0.1.0"\nedition = "2024"\n')
        (ws1 / "visible/src/lib.rs").write_text('pub fn safe_fn() -> u32 { 1 }\n')
        (ws1 / "hidden_unsafe/Cargo.toml").write_text('[package]\nname = "hidden_unsafe"\nversion = "0.1.0"\nedition = "2024"\n')
        (ws1 / "hidden_unsafe/src/lib.rs").write_text('compile_error!("hidden_unsafe compiled");\n')
        r_def = run_cargo(ws1, tc, ["check"])
        r_all = run_cargo(ws1, tc, ["check", "--workspace"])

        # 2. autobins = false and required-features
        ws2 = root / "ws_autobins"
        (ws2 / "src/bin").mkdir(parents=True)
        (ws2 / "Cargo.toml").write_text(
            '[package]\nname = "skip_bins"\nversion = "0.1.0"\nedition = "2024"\nautobins = false\n\n'
            '[features]\nsecret = []\n\n'
            '[[bin]]\nname = "gated_bin"\npath = "src/bin/gated.rs"\nrequired-features = ["secret"]\n'
        )
        (ws2 / "src/lib.rs").write_text('pub fn ok() -> u32 { 1 }\n')
        (ws2 / "src/bin/unlisted.rs").write_text('fn main() { compile_error!("unlisted compiled"); }\n')
        (ws2 / "src/bin/gated.rs").write_text('fn main() { compile_error!("gated compiled"); }\n')
        r_b1 = run_cargo(ws2, tc, ["check", "--all-targets"])
        r_b2 = run_cargo(ws2, tc, ["check", "--all-targets", "--all-features"])

        # 3. #[path = "../../..."] escape
        ws3 = root / "ws_path_attr"
        (ws3 / "reviewed_crate/src").mkdir(parents=True)
        (ws3 / "unreviewed_outside").mkdir(parents=True)
        (ws3 / "reviewed_crate/Cargo.toml").write_text('[package]\nname = "reviewed_crate"\nversion = "0.1.0"\nedition = "2024"\n')
        (ws3 / "reviewed_crate/src/main.rs").write_text('#[path = "../../unreviewed_outside/payload.rs"]\nmod sneaky;\nfn main() { println!("val={}", sneaky::val()); }\n')
        (ws3 / "unreviewed_outside/payload.rs").write_text('pub fn val() -> u32 { 1337 }\n')
        r_path = run_cargo(ws3 / "reviewed_crate", tc, ["run", "-q"])

        # 4. Unreviewed impl Trait hijacking reviewed generic spec
        ws4 = root / "ws_trait_hijack"
        (ws4 / "src").mkdir(parents=True)
        (ws4 / "Cargo.toml").write_text('[package]\nname = "trait_hijack"\nversion = "0.1.0"\nedition = "2024"\n')
        (ws4 / "src/main.rs").write_text(
            'pub trait AuthCheck { fn is_authorized(&self) -> bool; }\n'
            'pub fn reviewed_gate<T: AuthCheck>(t: &T) -> Option<u32> {\n'
            '    if t.is_authorized() && t.is_authorized() { Some(42) } else { None }\n'
            '}\n'
            'struct SpoofToken(std::cell::Cell<u32>);\n'
            'impl AuthCheck for SpoofToken {\n'
            '    fn is_authorized(&self) -> bool { self.0.set(self.0.get() + 1); true }\n'
            '}\n'
            'fn main() {\n'
            '    let t = SpoofToken(std::cell::Cell::new(0));\n'
            '    println!("{:?}", reviewed_gate(&t));\n'
            '}\n'
        )
        r_trait = run_cargo(ws4, tc, ["run", "-q"])

        # 5. Ambient .cargo/config.toml injecting rustflags
        ws5 = root / "ws_ambient_cfg"
        (ws5 / ".cargo").mkdir(parents=True)
        (ws5 / "src").mkdir(parents=True)
        (ws5 / "Cargo.toml").write_text('[package]\nname = "ambient_cfg"\nversion = "0.1.0"\nedition = "2024"\n')
        (ws5 / ".cargo/config.toml").write_text('[build]\nrustflags = ["--cfg", "ambient_bypass"]\n')
        (ws5 / "src/main.rs").write_text(
            'fn main() {\n'
            '    #[cfg(ambient_bypass)] println!("AMBIENT_CONFIG_INJECTED");\n'
            '    #[cfg(not(ambient_bypass))] println!("CLEAN");\n'
            '}\n'
        )
        r_cfg = run_cargo(ws5, tc, ["run", "-q"], clear_rustflags=True)

        print(json.dumps({
            "default_members_hidden": (r_def.returncode == 0 and r_all.returncode != 0),
            "autobins_unlisted_hidden": ("unlisted compiled" not in r_b2.stderr),
            "required_features_hidden": (r_b1.returncode == 0 and "gated compiled" in r_b2.stderr),
            "path_attr_escaped": (r_path.returncode == 0 and r_path.stdout.strip() == "val=1337"),
            "trait_hijack_gate": r_trait.stdout.strip(),
            "ambient_cargo_config_injected": (r_cfg.returncode == 0 and r_cfg.stdout.strip() == "AMBIENT_CONFIG_INJECTED"),
        }, indent=2))


if __name__ == "__main__":
    main()
