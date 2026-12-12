# `rustc 1.102` `-Z mir-preserve-ub` / `ForceInline` Post-Cleanup Drift and Out-of-Process Proc-Macro Descriptor Traps

## Summary

Four empirical traps on `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (`x86_64-unknown-linux-gnu`, `Linux 7.1.6`) govern MIR-to-codegen fidelity and out-of-process proc-macro proxy construction:

1. **`-Z mir-preserve-ub` does NOT imply `-Z mir-opt-level=0`, despite `rustc -Z help`:** At `-C opt-level=3`, running `-Z mir-preserve-ub` alone still runs `GVN`, `SimplifyLocals`, `CopyProp`, `LowerSliceLenCalls`, `Inline`, and `SimplifyLocals-final` *after* `Runtime(PostCleanup)` (mutating local counts and `StorageLive` statements between verified MIR and codegen MIR, and shifting `zerocopy@491825b` release `.text` from `768,494 B` to `768,478 B`).
2. **`ForceInline` still mutates codegen MIR after `Runtime(PostCleanup)` even when `-Z mir-opt-level=0` is set explicitly:** Setting both `-Z mir-preserve-ub` and `-Z mir-opt-level=0` keeps codegen MIR equal to `PostCleanup` MIR across **`4,487/4,487`** bodies of `google/zerocopy@491825b`, leaving three required post-cleanup passes (`AddCallGuards`, `ForceInline`, `RemoveUnneededDrops`). However, a dependency crate can mark a callee `#[rustc_force_inline]`, causing `ForceInline` to inline new scopes, locals, and statements into the caller *after* `Runtime(PostCleanup)`. Additionally, compiler-synthesized tuple-struct/variant constructors have no `Runtime(PostCleanup)` dump (`opt_only_bodies`).
3. **`__rustc_proc_macro_decls_*` carries no macro names or derive helper attributes; `rustdoc` JSON diverges under `cfg(doc)`:** In `rustc 1.102`, `__rustc_proc_macro_decls_*` is `&[proc_macro::bridge::client::Client]` (15 `Client::expand1` entries in `zerocopy-derive`); macro kinds, names, and `attributes(...)` helper lists exist only in the compressed `.rustc` metadata. Passing `--emit=metadata` `.rmeta` as a proc-macro triggers a `rustc` ICE (`rc=101`), while extracting descriptors from source via `rustdoc --output-format json` evaluates under `cfg(doc)` and diverges from the compiled `.so` on `cfg(doc)`/`cfg(not(doc))` items.
4. **Linux `AF_UNIX` `SOCK_SEQPACKET` `EMSGSIZE` on large token streams:** Sending a single `1 MiB` payload over `SOCK_SEQPACKET` fails with `EMSGSIZE`; chunking into `<= 32 KiB` length-prefixed frames transfers `1 MiB` and `8 MiB` payloads cleanly with zero `EMSGSIZE`.

## Applicability

These findings apply to `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (`LLVM 23.1.5`, `x86_64-unknown-linux-gnu`), `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd`, and Linux `7.1.6` (`AF_UNIX` `SOCK_SEQPACKET`).

- MIR pass comparisons used `-Z dump-mir=all` and compared `runtime-post-cleanup` dumps against final codegen MIR dumps under `-C opt-level=3`, both with `-Z mir-preserve-ub` alone and with `-Z mir-preserve-ub -Z mir-opt-level=0`.
- Proc-macro descriptor and proxy probes compiled real `--crate-type=proc-macro` crates against a clean 0-`ET_DYN` `rust-std` sysroot and tested real `zerocopy-derive` expansion and adversarial `cfg(doc)` crates.

## Findings

### 1. `-Z mir-preserve-ub` vs. `-Z mir-opt-level=0` and Post-Cleanup `ForceInline`

Basis: execution (`rustc -Z dump-mir`, `objdump`/section sizes on `google/zerocopy@491825b`, adversarial cross-crate `#[rustc_force_inline]` probe).

- **Help text vs. actual pass pipeline:** Although `rustc -Z help` states that `-Z mir-preserve-ub` implies `-Z mir-opt-level=0`, compiling at `-C opt-level=3 -Z mir-preserve-ub` without an explicit `-Z mir-opt-level=0` still executes `LowerSliceLenCalls`, `GVN`, `CopyProp`, `Inline`, `SimplifyLocals`, and `SimplifyLocals-final` after `Runtime(PostCleanup)` (in a test body, reducing `5` locals and `4` `StorageLive` statements down to `2` locals and `1` `StorageLive`). On `google/zerocopy@491825b`, the release lib-test binary's `.text` section differs (`768,494 B` vs. `768,478 B`) across baseline vs. `-Z mir-preserve-ub`.
- **Explicit `-Z mir-preserve-ub -Z mir-opt-level=0` behavior:** Setting both flags disables all optional optimization passes after `Runtime(PostCleanup)`. Across all **`4,487/4,487`** `Runtime(PostCleanup)` bodies in `google/zerocopy@491825b`, zero bodies change between `PostCleanup` and codegen MIR.
- **Three required post-cleanup passes still run at `-Z mir-opt-level=0`:**
  1. `AddCallGuards(CriticalCallEdges)` — already applied pre-cleanup (`2-2-001`), idempotent (`0` `zerocopy` bodies changed).
  2. `RemoveUnneededDrops` — rewrites drops of types without drop glue to `goto` (`0` `zerocopy` bodies changed).
  3. **`ForceInline`** — unconditionally inlines callees annotated with `#[rustc_force_inline]` into the caller *after* `Runtime(PostCleanup)`. Because an upstream dependency crate can apply `#[rustc_force_inline]` to an exported helper, a caller's codegen MIR receives new scopes, locals, and statements not present in its `Runtime(PostCleanup)` MIR (`victim_codegen_equals_postcleanup = false`).
- **Compiler-synthesized `opt_only_bodies`:** Tuple-struct and enum-variant constructors generated directly by the compiler emit codegen MIR without any `Runtime(PostCleanup)` dump, creating a blind spot for verifiers that hook only `Runtime(PostCleanup)`.

### 2. Out-of-Process Proc-Macro Proxy: `__rustc_proc_macro_decls_*`, `.rmeta` ICE, `rustdoc` `cfg(doc)` Divergence, and `SOCK_SEQPACKET` Framing

Basis: execution (`rustc -Z unpretty=expanded`, `--emit=metadata`, `rustdoc --output-format json`, compiled `--crate-type=proc-macro` proxy `.so`, Linux `AF_UNIX` `SOCK_SEQPACKET` socketpair).

- **Symbol table contains function pointers only:** `-Z unpretty=expanded` on `zerocopy-derive` shows `__rustc_proc_macro_decls_*` has type `&[proc_macro::bridge::client::Client]` (15 `Client::expand1` entries). It does not expose macro kinds, names, or `attributes(...)` helper lists (such as `attributes(zerocopy)`), which live solely in the compressed `.rustc` metadata section.
- **`.rmeta` ICE and loadable proxy floor:** Passing an `--emit=metadata` `.rmeta` artifact to `--extern` as a proc-macro triggers a `rustc 1.102` ICE (`rc=101`). A real compiled `--crate-type=proc-macro` proxy `.so` built against a 0-`ET_DYN` clean `rust-std` sysroot declaring all 15 `zerocopy-derive` macros with `attributes(zerocopy)` has size **`~370.5 KiB`** and compiles downstream `#[zerocopy(crate = "::zerocopy")]` consumers without ICE while keeping untrusted `.init_array` constructors isolated inside confined worker processes.
- **`rustdoc --output-format json` `cfg(doc)` divergence trap:** Extracting proc-macro descriptors by running `rustdoc --output-format json` on crate source evaluates `#[cfg(doc)]` / `#[cfg(not(doc))]` differently from normal compilation. On a test crate declaring `#[cfg(not(doc))]` real helpers/bang macros and a `#[cfg(doc)]` helper attribute:
  - `A_real_helper`: real `.so` accepts, `rustdoc`-derived proxy rejects (`cannot find attribute 'real'`).
  - `B_doc_only_helper`: real `.so` rejects, `rustdoc`-derived proxy accepts.
  - `C_hidden_bang`: real `.so` accepts, `rustdoc`-derived proxy rejects (`E0433: cannot find 'hidden'`).
  Descriptor extraction for a zero-fork proxy must therefore decode the compiled proc-macro artifact's own `.rustc` metadata (inside a confined worker) or cross-check against the compiled `.so` and reject `cfg(doc)`-gated proc-macro items.
- **`AF_UNIX` `SOCK_SEQPACKET` `EMSGSIZE` ceiling:** On Linux `7.1.6`, sending a single unchunked `1 MiB` message over `SOCK_SEQPACKET` fails with `EMSGSIZE`. Framing messages into `<= 32 KiB` length-prefixed chunks `(msg_id: u32, seq: u32, total_len: u32, flags: u8, payload)` transfers `1 MiB` and `8 MiB` payloads cleanly with zero `EMSGSIZE` errors.

### 3. `cargo:rustc-check-cfg` Ubiquity in Real `build.rs` Closures

Basis: execution (offline `cargo` build of `google/zerocopy@491825b`).

A fail-closed `build.rs` directive parser that omits `cargo:rustc-check-cfg` / `cargo::rustc-check-cfg` rejects unmodified `google/zerocopy@491825b`, whose own `build.rs` emits `33` `cargo:rustc-check-cfg` lines (with `8` of `12` build scripts in its dependency closure emitting `rustc-check-cfg`). Any complete directive allowlist covering `build.rs` outputs must include `rustc-check-cfg` alongside `rustc-cfg`, `rustc-env`, `rustc-flags`, `rustc-link-lib`, `rustc-link-search`, `rustc-link-arg*`, and `rustc-cdylib-link-arg` / `rustc-link-arg-cdylib`.

## Boundaries

- **Not examined:** Mono-time shims (drop glue, vtable/`FnOnce`/clone shims, which are never dumped by `-Z dump-mir`), full `proc_macro::bridge` wire-level RPC replay (string-level proxy stand-ins were used for token transfer), and non-Linux platforms (`macOS`, `Windows`, `aarch64`).
- **Known not to apply:** `ForceInline` requires `#![feature(rustc_attrs)]` (`#[rustc_force_inline]`), which is unstable and unavailable on stable Rust without nightly features or `RUSTC_BOOTSTRAP`; rejecting `#![feature(rustc_attrs)]` in the crate closure or comparing codegen MIR against `PostCleanup` MIR closes the post-cleanup rewrite gap.

## Evidence

- `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` (`LLVM 23.1.5`) executed on `Linux 7.1.6-1rodete1-amd64` (`x86_64-unknown-linux-gnu`) on `2026-12-12`.
- `google/zerocopy@491825bcdbd10e1357c10658819c148da26a9cdd` (`4,487` `Runtime(PostCleanup)` bodies audited via `-Z dump-mir`; `15` `zerocopy-derive` macros inspected; `33` `cargo:rustc-check-cfg` lines observed across `build.rs`).
- Adversarial cross-crate `#[rustc_force_inline]` probe confirming `passes_changing_victim_after_postcleanup = {"ForceInline": 1}` and `victim_codegen_equals_postcleanup = false` under `-Z mir-preserve-ub -Z mir-opt-level=0`.
- Adversarial `cfg(doc)` proc-macro crate confirming 3/3 acceptance divergences (`A_real_helper`, `B_doc_only_helper`, `C_hidden_bang`) between `rustdoc --output-format json` descriptors and the real compiled `.so`.
- Real Linux `SOCK_SEQPACKET` socketpair probe confirming `EMSGSIZE` on unchunked `1 MiB` sends and lossless transfer of `1 MiB` and `8 MiB` payloads under `32 KiB` chunked framing.

## Revalidation

1. **MIR pass check:** Compile a two-crate test (dependency with `#![feature(rustc_attrs)] #[rustc_force_inline] pub fn helper(...)`, caller `pub fn victim(...)`) using `rustc -C opt-level=3 -Z mir-preserve-ub -Z mir-opt-level=0 -Z dump-mir=all` and diff `victim.*.runtime-post-cleanup.after.mir` against `victim.*.after.mir` (final codegen MIR); repeat without `-Z mir-opt-level=0` to check whether `-Z mir-preserve-ub` still runs `GVN`/`CopyProp`/`SimplifyLocals`.
2. **Proc-macro `cfg(doc)` check:** Run `rustdoc --output-format json -Z unstable-options` vs. `rustc --crate-type=proc-macro` on a crate with `#[cfg(doc)]` and `#[cfg(not(doc))]` derive helper attributes and compare accepted consumer programs.
3. **`SOCK_SEQPACKET` check:** Create an `AF_UNIX` `SOCK_SEQPACKET` `socketpair` in Python/Rust and `send` a `1 MiB` buffer unchunked (`EMSGSIZE`) vs. `32 KiB`-chunked (`0` errors).
