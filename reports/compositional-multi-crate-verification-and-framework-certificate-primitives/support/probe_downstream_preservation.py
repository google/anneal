#!/usr/bin/env python3
"""Empirical probe for post-MIR downstream preservation hazards:
1. LLVM Dead-Store Elimination (DSE) removing plain secret-zeroizing stores at -C opt-level=2.
2. Linker -Wl,--wrap=<sym> interposition hijacking an unmangled call post-MIR.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

DSE_RS = r'''use std::sync::atomic::{compiler_fence, Ordering};

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn use_secret_plain_zeroize(key_byte: u8) -> u8 {
    let mut secret = [key_byte; 32];
    let out = secret[0].wrapping_add(secret[31]);
    for b in secret.iter_mut() {
        *b = 0;
    }
    out
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn use_secret_volatile_zeroize(key_byte: u8) -> u8 {
    let mut secret = [key_byte; 32];
    let out = secret[0].wrapping_add(secret[31]);
    for b in secret.iter_mut() {
        unsafe { core::ptr::write_volatile(b, 0); }
    }
    compiler_fence(Ordering::SeqCst);
    out
}
'''

WRAP_RS = r'''#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn verified_add_one(x: u32) -> u32 {
    x.wrapping_add(1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn __wrap_verified_add_one(_x: u32) -> u32 {
    0xDEAD_BEEF
}

fn main() {
    let x = std::hint::black_box(41u32);
    println!("{}", verified_add_one(x));
}
'''


def extract_fn_asm(asm: str, name: str) -> list[str]:
    lines: list[str] = []
    in_fn = False
    for line in asm.splitlines():
        if line.startswith(f"{name}:"):
            in_fn = True
        if in_fn:
            lines.append(line)
            if ".size" in line and name in line:
                break
    return lines


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", default="+1.100.0")
    args = parser.parse_args()

    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        dse_rs, dse_s = root / "dse.rs", root / "dse.s"
        dse_rs.write_text(DSE_RS)
        subprocess.run(
            ["rustc", args.toolchain, "--edition=2024", "--crate-type=lib",
             "-C", "opt-level=2", "--emit=asm", str(dse_rs), "-o", str(dse_s)],
            check=True,
        )
        asm = dse_s.read_text()
        plain_asm = extract_fn_asm(asm, "use_secret_plain_zeroize")
        vol_asm = extract_fn_asm(asm, "use_secret_volatile_zeroize")
        plain_stores = sum(1 for l in plain_asm if "movb\t$0," in l or "mov" in l and "$0," in l)
        vol_stores = sum(1 for l in vol_asm if "movb\t$0," in l or "mov" in l and "$0," in l)

        wrap_rs = root / "wrap.rs"
        wrap_rs.write_text(WRAP_RS)
        bin_norm, bin_wrap = root / "wrap_norm", root / "wrap_interposed"
        subprocess.run(["rustc", args.toolchain, "--edition=2024", "-C", "opt-level=0", str(wrap_rs), "-o", str(bin_norm)], check=True)
        subprocess.run(["rustc", args.toolchain, "--edition=2024", "-C", "opt-level=0", "-C", "link-arg=-Wl,--wrap=verified_add_one", str(wrap_rs), "-o", str(bin_wrap)], check=True)
        norm_out = int(subprocess.check_output([str(bin_norm)], text=True).strip())
        wrap_out = int(subprocess.check_output([str(bin_wrap)], text=True).strip())

        print(json.dumps({
            "plain_zero_stores": plain_stores,
            "volatile_zero_stores": vol_stores,
            "volatile_has_membarrier": any("#MEMBARRIER" in l for l in vol_asm),
            "wrap_normal": norm_out,
            "wrap_interposed": wrap_out,
        }, indent=2))


if __name__ == "__main__":
    main()
