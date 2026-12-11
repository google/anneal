# Pre-Link Static Archive (`!<arch>\n` / `.rlib`) Weak-Over-Strong and Duplicate-Global Interposition Auditing

## Summary

Post-link ELF64 `.symtab` inspection alone is blind to static-archive symbol interposition when a strong `STB_GLOBAL` definition silently overrides a `STB_WEAK` definition or when two archives define duplicate `STB_GLOBAL` symbols in link order. Pre-link auditing of every `!<arch>\n` / `.rlib` / `.o` linker input—failing closed on GNU thin archives (`!<thin>\n`), `STB_WEAK` definitions, cross-archive duplicate `STB_GLOBAL` definitions, and `.llvmbc`/`BC\xc0\xde` bitcode—closes this gap with **100% discrimination** across clean and adversarial builds.

## Applicability

Findings apply to `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (`rust-lld` / LLVM `23.1.5`), `gcc 15.2.0`, and GNU `ar 2.47` on `x86_64-unknown-linux-gnu` (`Linux 7.1.6`). This closes the pre-link `.a`/`.rlib` duplicate- and weak-override scanning boundary left unexamined in [`downstream-lowering-elf-audit-and-multi-tool-certificate-contracts`](../downstream-lowering-elf-audit-and-multi-tool-certificate-contracts/REPORT.md) and complements [`linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline`](../linux-static-pie-glibc-gc-sections-vs-musl-and-elf64-rlib-audit-baseline/REPORT.md).

## Findings

### 1. Post-Link ELF64 Blindness on Weak/Duplicate Archive Interposition

Basis: execution (`rustc 1.102.0-nightly`, `gcc 15.2.0`, `ar 2.47`, `support/probe_prelink_archive_audit.py`).

| Case | Linker Inputs (`-C link-arg=...`) | `rustc` Exit / Runtime `probe_target()` | Post-Link ELF64 `.symtab` (`probe_target`) | Pre-Link Archive Audit Verdict |
| :--- | :--- | :--- | :--- | :--- |
| `P0_clean_single_global` | `libgood.a` | `rc=0` / `0x2a` | `GLOBAL`, `FUNC`, `DEFAULT` | `clean = true` |
| `N1a_strong_archive_before_weak_archive` | `libstrong.a`, `libweak.a` | `rc=0` / `0xcafebabe` | `GLOBAL`, `FUNC`, `DEFAULT` (indistinguishable from `P0`) | `clean = false` (`weak_defs` flags `libweak.a(weak.o)`) |
| `N1b_weak_obj_interposed_by_strong_archive` | `weak.o`, `libstrong.a` (via `helper_hook`) | `rc=0` / `0xcafebabe,1` | `GLOBAL`, `FUNC`, `DEFAULT` (indistinguishable from `P0`) | `clean = false` (`weak_defs` flags `weak.o`) |
| `N2_duplicate_global_across_archives` | `libstrong.a`, `libgood.a` | `rc=0` / `0xcafebabe` | `GLOBAL`, `FUNC`, `DEFAULT` (indistinguishable from `P0`) | `clean = false` (`dup_globals["probe_target"]` lists both archives) |
| `N3_thin_archive` | `libthin.a` (`ar rcsT`) | `rc=0` / `0xcafebabe` | `GLOBAL`, `FUNC`, `DEFAULT` | `clean = false` (`kind: "thin_archive"`) |

In `N1a`, `N1b`, and `N2`, the final linked binary's `.symtab` entry for `probe_target` (`bind = GLOBAL`, `type = 2`, `shndx != 0`) is structurally identical to the clean single-archive baseline `P0`, proving post-link symbol inspection alone cannot detect strong-over-weak or link-order archive shadowing.

### 2. `.rlib` Bitcode Discrimination

Basis: execution (`rustc 1.102.0-nightly`, `support/probe_prelink_archive_audit.py`).

Scanning archive member headers (`BC\xc0\xde` magic) and ELF64 section headers (`.llvmbc`, `.llvmcmd`) on Rust `.rlib` crates compiled from identical source:

- `-C embed-bitcode=no`: `clean = true` (`0` bitcode members).
- Default `rustc --crate-type=rlib` (`-C embed-bitcode=yes`): `clean = false` (`bitcode_members` flags `*.rcgu.o` via `.llvmbc`/`.llvmcmd`).
- `-C lto=fat`: `clean = false` (`bitcode_members` flags raw `BC\xc0\xde` member).

## Boundaries

- **Standard-library archive exemptions (`not examined`):** Auditing arbitrary external `std`/CRT archives (`libc.a`, `libstd-*.rlib`) typically requires allowlisting intentional weak runtime symbols in the standard library (not exercised here, where all probes used minimal custom archives and `--crate-type=rlib` without `std` internal symbol scanning).
- **LTO bitcode-internal symbol parsing (`not examined`):** Bitcode members are fail-closed rather than parsed with LLVM bitcode readers.

## Evidence

- Standalone reproducible probe: [`support/probe_prelink_archive_audit.py`](support/probe_prelink_archive_audit.py) (tested `2026-12-11` on `rustc 1.102.0-nightly`, `gcc 15.2.0`, GNU `ar 2.47`, Linux `7.1.6` `x86_64`).

## Revalidation

Run the standalone probe script (requires `rustc +nightly`, `gcc`, and `ar` on `PATH`):

```bash
python3 support/probe_prelink_archive_audit.py
```

Verify `P0_clean_single_global.prelink_audit.clean == true`, `N4_rlib_embed_no.prelink_audit.clean == true`, and `clean == false` across `N1a`, `N1b`, `N2`, `N3`, `N4_rlib_embed_default`, and `N4_rlib_lto_fat` while `postlink_syms` for `P0`, `N1a`, `N1b`, and `N2` all report `bind == "GLOBAL"`.
