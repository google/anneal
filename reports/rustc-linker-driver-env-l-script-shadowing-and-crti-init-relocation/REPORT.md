# `rustc` Linker-Driver Env Hijacking, `-L` Linker-Script Shadowing, and `crti.o` `.init` Relocation

## Summary

Empirical probes on `rustc 1.102.0-nightly`, `gcc 15.2.0`, and GNU `ld 2.47` (`Linux 7.1.6` `x86_64`) establish three linker-auditing invariants:

1. **Compiler-environment variables (`LIBRARY_PATH` / `GCC_EXEC_PREFIX`) hijack the `gcc` linker driver:** Any compiler process environment variable passed to `rustc` (such as from a `cargo::rustc-env=...` directive) is inherited by the `gcc` driver during linking. Setting `LIBRARY_PATH` redirects `-lgcc_s` through a GNU ld `INPUT(...)` script that injects an un-audited object (`evil.o`), hijacking `write` at runtime.
2. **`-L native=<dir>` linker-script shadowing evades `--print=link-args` object audits:** A file `<dir>/libgcc_s.so` containing `INPUT(<evil.o>) INPUT(/lib/x86_64-linux-gnu/libgcc_s.so.1)` inside an ordinary `-L native=<dir>` search directory intercepts `rustc`'s default `-lgcc_s` link flag. `evil.o` appears in the linker's `-Wl,-t` trace and executes in the final binary, while remaining completely absent from `rustc --print=link-args`.
3. **Linked `.init` differs from raw `crti.o` + `crtn.o` bytes in its 4-byte `__gmon_start__` relocation field:** `crti.o`'s `.init` section carries an `R_X86_64_REX_GOTPCRELX` relocation against `__gmon_start__` at bytes `[7..11)`. Raw byte comparison of linked `.init` against `crti.o` + `crtn.o` always fails unless the 4 relocated bytes are masked or relocated; `.fini` matches byte-for-byte.

## Applicability

Findings apply to `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`, `gcc 15.2.0`, and GNU `ld 2.47` on `x86_64-unknown-linux-gnu` (`Linux 7.1.6`, `glibc 2.43`).

## Findings

### 1. `LIBRARY_PATH` Driver Hijack and `-L` Script Shadowing

Basis: execution (`rustc 1.102.0-nightly`, `gcc 15.2.0`, GNU `ld 2.47`, `support/probe_linker_shadowing_and_crti.py`).

| Vector | `rustc` Exit | `evil.o` in `--print=link-args` | `evil.o` in `-Wl,-t` | Runtime Output |
| :--- | :--- | :--- | :--- | :--- |
| Clean baseline | `0` | `false` | `false` | `genuine-output` |
| `LIBRARY_PATH=<hijack>` | `0` | `false` | `true` | `PWNED-BY-LINKER-HIJACK` |
| `-L native=<dir>` + `libgcc_s.so` `INPUT(...)` script | `0` | `false` | `true` | `PWNED-BY-LINKER-HIJACK` |

**Consequence (derived):**
- Auditing build-script `rustc-env` via a small denylist (`LD_*`, `PATH`, `CC`, `LDFLAGS`) fails against driver variables (`LIBRARY_PATH`, `GCC_EXEC_PREFIX`); user-supplied `rustc-env` values must either be passed strictly via a non-environment mechanism or restricted to an explicit safe allowlist.
- Pre-link audits cannot rely on `rustc --print=link-args` alone when `-L` search directories contain writable files or linker scripts; audits must inspect the linker's resolved input trace (`-Wl,-t`) or pass pinned libraries by absolute path while forbidding linker scripts inside `-L` directories.

### 2. Relocation-Aware `crti.o` `.init` Comparison

Basis: execution (`rustc 1.102.0-nightly`, GNU `ld 2.47`, `support/probe_linker_shadowing_and_crti.py`).

In `x86_64-linux-gnu/crti.o`, `.init` contains `R_X86_64_REX_GOTPCRELX` against `__gmon_start__`. Consequently:
- Raw `crti.o(.init) + crtn.o(.init)` (`23` bytes) differs from the linked binary's `.init` (`23` bytes) strictly within the 4-byte PC-relative GOT displacement field `[7..11)` (bytes `[7, 8]` differ in the linked binary while `[9, 10]` remain `0x00`).
- Masking bytes `[7..11)` makes raw and linked `.init` identical (`init_masked_7_to_11_eq == true`), while `.fini` matches byte-for-byte without masking (`fini_raw_eq_lnk == true`).

## Boundaries

- **Architecture and CRT specificity (`not examined` elsewhere):** Offsets `[7..11)` are specific to `x86_64` Debian `glibc 2.43` `crti.o`; `aarch64` or `musl` CRT objects have distinct prologue/relocation layouts.
- **`GCC_EXEC_PREFIX` variant (`not re-executed` in standalone script):** Setting `GCC_EXEC_PREFIX` to a directory containing `<prefix>/libexec/gcc/.../collect2` and CRT symlinks similarly hijacks the `gcc` linker driver; only `LIBRARY_PATH` and `-L` script shadowing are executed in `support/probe_linker_shadowing_and_crti.py`.

## Evidence

- Standalone reproducible probe: [`support/probe_linker_shadowing_and_crti.py`](support/probe_linker_shadowing_and_crti.py).

## Revalidation

```bash
python3 support/probe_linker_shadowing_and_crti.py
```

Verify `crti_init_reloc.init_raw_eq_lnk == false`, `crti_init_reloc.init_masked_7_to_11_eq == true`, `crti_init_reloc.fini_raw_eq_lnk == true`, `library_path_hijack.hijacked == true`, `l_flag_script_shadow.hijacked == true`, `l_flag_script_shadow.evil_o_in_print_link_args == false`, and `l_flag_script_shadow.evil_o_in_linker_trace == true`.
