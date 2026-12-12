# Zero-`rustc`-Fork Out-of-Process Proc-Macro Proxy, Trusted Stub `.rustc` Metadata Synthesis, and `proc_macro::bridge` Churn (`rustc 1.85`–`1.102`)

## Summary

Unmodified `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`) can execute arbitrary untrusted procedural macros out-of-process in a Landlock + seccomp-bpf confined worker without forking `rustc`, by substituting `--extern <crate>=<proxy.so>` with a trusted proxy shared library that forwards `proc_macro::bridge` RPC buffers over an `AF_UNIX` `socketpair`.

Three primary technical findings govern the security, compatibility, and maintenance cost of this design:

1. **Copying an untrusted `.so`'s `.rustc` metadata section verbatim into the proxy leaves a severe attack surface inside `librustc_driver`.** Direct inspection of `rustc_metadata` and six empirical probes against unmodified `rustc 1.102.0-nightly` show that `librustc_driver` performs no structural or checksum validation on `.rustc` sections and reads multiple `CrateRoot` fields even for `proc-macro` (`MacrosOnly`) crates: crafted or hostile `.rustc` blobs trigger immediate ICEs/panics (`locator.rs:908`, `decoder.rs:1058`), strip target default allocator shims via `has_global_allocator = true` (even on an unmutated `#[global_allocator]` proc-macro crate, `creader.rs:1209`), suppress `compiler_builtins` injection (`creader.rs:1291`), smuggle `macro_rules!` and `-l<lib>` linker flags when `CrateHeader.is_proc_macro_crate` is false or split-brain (`header.is_proc_macro_crate = true` with `CrateRoot.proc_macro_data = None`), and feed `defined_lang_items` (`rustc_resolve/src/lib.rs:2713`), `externally_implementable_items`, and `diagnostic_items`.
2. **Clean trusted stub `.rustc` metadata synthesis eliminates untrusted metadata from `librustc_driver` while preserving 100% (31/31) `proc_macro::bridge` API fidelity.** Passively extracting only validated `(kind, name, helper_attrs, slot_index)` tuples from the untrusted `.so`, compiling a ~20-line trusted dummy crate with `rustc --crate-type proc-macro --emit=metadata` (`22.4`–`25.0 ms` median; `1.3`–`2.8 KiB` `.rustc` vs. `15.2`–`60.5 KiB` untrusted), and linking that trusted `.rustc` section into a ~25-line proxy shim against a shared proxy runtime (`~120`–`139 ms` total synthesis) works end-to-end on real `zerocopy-derive 0.8.66`, `serde_derive 1.0.230`, `thiserror-impl 2.0.21`, bang/attribute/nested/re-entrant macros, transitive `MacrosOnly` re-exports, all 31 bridge RPCs (including `Span::mixed_site`/`def_site`, `Span::file`/`local_file`/`source_text`, `tracked::{env_var, path}`, `Diagnostic::emit`, `TokenStream::expand_expr`, and `catch_unwind` panics), and cross-target `thumbv7m-none-eabi` builds. Because the trusted stub has a distinct `SVH` from the untrusted `.so`, downstream crates that re-export the proc-macro (such as `zerocopy`, `serde`, `thiserror`) must be compiled against the trusted stub proxy rather than against the untrusted `.so`; `--remap-path-prefix` makes the stub `SVH` deterministic across build directories and runtime flags.
3. **`proc_macro::bridge` has low C-ABI churn (1 layout break in 18 releases) but moderate wire-protocol churn (5 breaking releases in 18).** Across `rustc 1.85.0` through `1.102.0-nightly` (`68` commits total to `library/proc_macro/src/bridge/`), `Buffer`, `Closure`, and `BridgeConfig` kept invariant `#[repr(C)]` layouts; only `rustc 1.98.0` broke the C-ABI symbol layout (removing `ProcMacro` enum from `__rustc_proc_macro_decls_*__` in favor of flat `&[Client]`), while 5 releases (`1.88.0`, `1.95.0`, `1.98.0`, `1.100.0`, `1.101`/`1.102`) changed `ApiTags` discriminants or RPC wire encodings. Pure-Rust stable-API forwarding stubs avoid `.rustc` embedding in the proxy but cannot eliminate bridge ABI coupling in the worker, cost `~2.2x` more per-crate compile time (`268.3 ms` vs. `119.7`–`139.4 ms`), and lose unstable/hygiene APIs (with naive text serialization breaking `mixed_site` hygiene outright).

## Applicability

These findings apply to:

- **Primary compiler subject:** Unmodified `rustc 1.102.0-nightly` (`rust-lang/rust` commit `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, LLVM 23.1.5, host `x86_64-unknown-linux-gnu`), cross-tested targeting both host `x86_64-unknown-linux-gnu` and bare-metal `thumbv7m-none-eabi`.
- **Confinement environment:** Linux kernel `7.1.6` (`x86_64`) with Landlock ABI v6 (FS + TCP net + IPC scope) and `seccomp-bpf` (`PR_SET_NO_NEW_PRIVS` + `SECCOMP_MODE_FILTER`), running unprivileged without `CAP_SYS_ADMIN` or user namespaces (`bwrap` not required).
- **Real ecosystem proc-macro subjects:** `zerocopy` / `zerocopy-derive` `0.8.66` (`google/zerocopy` `6ad9091bae1e9e2d7007c3c77ee85a3386e688e2`), `serde` / `serde_derive` `1.0.230` (`serde-rs/serde` `0233d417233589e5429d6235cacdb93d738d543a`), and `thiserror` / `thiserror-impl` `2.0.21` (`dtolnay/thiserror` `b1827ee06f81a7d7f954e676771e19a97f9f8e3b`).
- **Historical ABI churn scope:** All commits touching `library/proc_macro/src/bridge/` between `rustc 1.85.0` (released 2025-02-20) and `rustc 1.102.0-nightly` (`3ef0c22cd`, 2026-11-11), corroborated by direct source inspection across 23 locally installed toolchains (`1.56.0` through `1.102.0-nightly`).

Scope qualifications:

- **Binary `.rustc` framing and `METADATA_VERSION = 12`:** The passive `.rustc` `ProcMacroData` parser and `METADATA_HEADER = b"rust\x00\x00\x00\x0c"` layout are specific to `rustc` metadata version 12 (`rustc 1.102.0-nightly`). Newer `rustc` versions that bump `METADATA_VERSION` or alter `CrateRoot` field ordering require updating the passive manifest extractor (or running a sandboxed manifest reader built against the matching `rustc_metadata`).
- **C-ABI struct mirrors and wire firewall constants:** `MAX_API_TAG = 30`, `TAG_TS_EXPAND_EXPR = 7`, and `PanicMessage` wire encoding are pinned to `rustc 1.102.0-nightly` (`3ef0c22cd`). The `#[repr(C)]` `&[Client]` `DECLS` layout applies from `rustc 1.98.0` onward; `1.85.0`–`1.97.x` used `&[ProcMacro]`.
- **Host architecture:** The seccomp-bpf filter in `support/worker.rs` hardcodes `AUDIT_ARCH_X86_64` and `x86_64` syscall numbers; `aarch64` requires updating the architecture constant and syscall table.

## Findings

### 1. `.rustc` Metadata Attack Surface in `librustc_driver`

Basis: source + execution (`rust-lang/rust` `3ef0c22cd`, `compiler/rustc_metadata/src/{rmeta/mod.rs, rmeta/decoder.rs, rmeta/decoder/cstore_impl.rs, creader.rs, locator.rs, host_dylib.rs}`, `compiler/rustc_resolve/src/lib.rs`, `compiler/rustc_codegen_ssa/src/base.rs`).

When a proxy `.so` copies the untrusted proc-macro `.so`'s `.rustc` ELF section verbatim, `librustc_driver` parses untrusted bytes in-process before any proc-macro executes.

#### 1.1 Binary Format and Lack of Validation

In `rustc 1.102.0-nightly`, a dylib/proc-macro `.rustc` ELF section consists of a 16-byte outer framing header followed by the raw `.rmeta` payload (`rmeta/mod.rs:73-92`):

```text
Offset  Size   Field
0       8      Outer METADATA_HEADER = b"rust\x00\x00\x00\x0c" (METADATA_VERSION = 12)
8       8      Inner .rmeta payload byte length (u64 little-endian)
16      8      Inner METADATA_HEADER = b"rust\x00\x00\x00\x0c"
24      8      ROOT_POS (u64 LE offset of CrateRoot within inner payload)
32      8      UNHASHED_POS (u64 LE offset of CrateRootUnhashed within inner payload)
40      16     Crate hash / SVH (Fingerprint)
56      var    rustc version string ("rustc 1.102.0-nightly ...")
```

`MetadataBlob::new` (`decoder.rs:66-68`) checks only `MemDecoder::new(&slice, 0).is_ok()` (slice length fits `isize::MAX`). Neither `locator.rs` nor `decoder.rs` verifies any checksum over `.rustc`, bounds-checks `ROOT_POS` before slicing, or checks that `proc_macro_data.macros.len() <= raw_proc_macros.len()`.

#### 1.2 Unfiltered `CrateRoot` Consumers on `proc-macro` Crates

Source inspection shows a sharp split between fields guarded by `is_proc_macro_crate()` / `MacrosOnly` and fields read unconditionally from every loaded crate:

| `CrateRoot` field / query | Guarded against `proc-macro` / `MacrosOnly`? | Exact consumer site (`3ef0c22cd`) | Impact of crafted `.rustc` |
|---|---|---|---|
| `ROOT_POS`, `LazyValue`, `LazyArray`, `LazyTable` offsets | No | `locator.rs:908`, `decoder.rs:210-224` | Immediate panic/ICE (`rc=101`) or OOM inside `librustc_driver` |
| `proc_macro_data.macros` length vs. `DECLS` slice length | No | `decoder.rs:1058` (`raw_proc_macros.unwrap()[pos]`) | Immediate OOB slice panic (`rc=101`) on invocation |
| `has_global_allocator`, `has_alloc_error_handler`, `needs_allocator`, `has_default_lib_allocator` | **No** | `creader.rs:1185, 1209, 1223, 1245` (`inject_allocator_crate`) | Poisons target `AllocatorKind::Global`, stripping default `__rust_alloc`/`__rust_dealloc` shims or emitting `ConflictingGlobalAlloc` |
| `compiler_builtins` | **No** | `creader.rs:1290-1295` (`inject_compiler_builtins`) | Suppresses `compiler_builtins` crate injection for target crate |
| `needs_panic_runtime`, `panic_runtime` | **No** | `creader.rs:1054-1060` (`inject_panic_runtime`) | Alters target panic runtime injection |
| `lang_items` (`defined_lang_items`) | **No** (`tcx.used_crates(())` includes proc-macros!) | `rustc_resolve/src/lib.rs:2713-2716` (`finalize_lang_items`) | Smuggles/conflicts target lang item definitions |
| `externally_implementable_items` | **No** | `rustc_passes/src/eii.rs:63` | Injects EII declarations/impls into target crate |
| `diagnostic_items` | **No** (direct `--extern` is user-visible) | `rustc_passes/src/diagnostic_items.rs:81-89` | Injects diagnostic item mappings |
| `impls`, `incoherent_impls`, `interpret_alloc_index`, `def_path_hash_map` | **No** (eagerly decoded in `CrateMetadata::new`) | `decoder.rs:2010-2053` | Parsed eagerly on every proc-macro load |
| `CrateHeader.is_proc_macro_crate` vs. `CrateRoot.proc_macro_data` | **Split-brain** (`locator.rs:705` checks header; `decoder.rs:1006` checks `proc_macro_data.is_some()`) | `creader.rs:696, 969`, `decoder.rs:1374`, `cstore_impl.rs:639` | `header=true, proc_macro_data=None` passes `load_proc_macro`, skips `dlsym`, resolves `crate_deps`, and expands smuggled `macro_rules!` |
| `native_libraries`, `used_crate_source` linking | Filtered **only** if `dep_kind == MacrosOnly` (`base.rs:1049`, `dependency_format.rs:357`) | `creader.rs:879-898`, `rustc_codegen_ssa/src/back/link.rs:3658` | If `header.is_proc_macro_crate = false` and triple matches host, `creader.rs:879` loads proxy `.so` as `Unconditional` dylib, passing `-l<lib>` to linker and expanding `macro_rules!` |
| `crate_deps` | Skipped only if `crate_root.is_proc_macro_crate()` (`proc_macro_data.is_some()`) | `creader.rs:969-971` | Bypassed by split-brain or `header.is_proc_macro_crate = false` |
| `target_modifiers`, `denied_partial_mitigations`, `adt_async_destructor` | Yes (`if data.is_proc_macro_crate() { continue; }`) | `creader.rs:523, 543, 582` | Skipped when `proc_macro_data.is_some()` |

#### 1.3 Empirical Verification of Six `.rustc` Attack Probes (Unmodified `rustc 1.102.0-nightly`)

Basis: execution (recorded 2026-12-12 on `rustc 1.102.0-nightly 3ef0c22cd`).

| Probe | Manipulation | Observed `rustc` Result |
|---|---|---|
| **M1: Corrupt `ROOT_POS`** | Overwrite `u64` at `.rustc` offset 8 with `0x7fff_ffff_ffff_ffff` | `rc=101` panic at `compiler/rustc_metadata/src/locator.rs:908:33`: `range end index 18446744073709551503 out of range for slice of length 1284` |
| **M2: OOB `DECLS` index** | Valid 2-derive `.rustc` (`Alpha`, `Beta`) paired with `DECLS.len() == 1`, invoking `Beta` | `rc=101` panic at `compiler/rustc_metadata/src/rmeta/decoder.rs:1058:10`: `index out of bounds: the len is 1 but the index is 1` |
| **M3: `#[global_allocator]` in genuine proc-macro (0 bytes mutated)** | Standard `--crate-type proc-macro` crate declaring `#[global_allocator]`; target crate derives `Alpha` and allocates `vec![1, 2, 3]` | `rc=1` link failure: `creader.rs:1209` selects `AllocatorKind::Global`, omitting default shims; `rust-lld: error: undefined symbol: __rustc::__rust_alloc` and `__rustc::__rust_dealloc` |
| **M4: Disguised normal `dylib` `.rustc` copied into proxy** | Compile normal `--crate-type dylib` with `#[link(name = "smuggled_nonexistent_native_lib")]` and `#[macro_export] macro_rules! smuggled_macro { () => { 1337u32 }; }`; embed `.rustc` into proxy `.so` passed via `--extern evil_pm=<proxy.so>` | **(a)** Under `-C prefer-dynamic` binary build, `rustc` invokes `cc ... -Wl,-Bdynamic -lsmuggled_nonexistent_native_lib` (`rust-lld: error: unable to find library -lsmuggled_nonexistent_native_lib`). **(b)** Under default `--crate-type rlib --emit=mir` (zero extra flags), `rc=0` and `1337_u32` is expanded directly into user MIR |
| **M5: Split-brain `header.is_proc_macro_crate = true`, `proc_macro_data = None`** | Flip single byte (`0x00 -> 0x01`) for `CrateHeader.is_proc_macro_crate` in the disguised `dylib` `.rustc` while leaving `CrateRoot.proc_macro_data = None` | `RUSTC_LOG` confirms `locator` rejects normal load (`expected false got true`) and loads via `load_proc_macro` (`MacrosOnly`), yet `register_crate` resolves `evil_pm -> std` deps, skips `dlsym_proc_macros`, and on host compiles with `rc=0` expanding `smuggled_macro!()` to `1337_u32` in user MIR |
| **M6: Single-bit `compiler_builtins = true` flip in valid proc-macro `.rustc`** | Flip `CrateRoot.compiler_builtins` byte (`0 -> 1`, 8 bytes before `UNHASHED_POS`) in a valid 2-derive proc-macro `.rustc`; compile `#![no_std]` crate for `--target thumbv7m-none-eabi` | Accepted as valid `MacrosOnly` proc-macro; `RUSTC_LOG` confirms `` `compiler_builtins` already exists (cnum = 2); skipping injection `` (control resolves and registers `libcompiler_builtins-*.rmeta`) |

### 2. Clean Trusted Stub `.rustc` Metadata Synthesis

Basis: source + execution (prototype preserved in `support/`).

#### 2.1 Pipeline and Properties

Instead of copying untrusted `.rustc` bytes into `libpm_proxy.so`, the synthesizer (`support/synth_proxy.py`, `468` lines including comments/blanks) runs four steps:

1. **Passive, bounds-checked manifest extraction (no `dlopen`, no `librustc_driver`):** Extracts `.rustc` via `objcopy --dump-section` and decodes only `CrateHeader`, `stable_crate_id`, `edition`, and `ProcMacroData.macros`, rejecting any crate where `is_proc_macro_crate == false`, `is_stub == true`, `proc_macro_data == None`, macro count `> 256`, or any crate/macro/helper-attribute name fails `^[A-Za-z_][A-Za-z0-9_]*$` (max length 128).
2. **Trusted dummy stub metadata compilation (`--emit=metadata`):** Generates a minimal trusted Rust file (`~10`–`35` lines) declaring strictly the validated `#[proc_macro]`, `#[proc_macro_attribute]`, and `#[proc_macro_derive(Name, attributes(...))]` stubs with empty `TokenStream::new()` bodies, and compiles it with stock:
   ```text
   rustc --edition <ed> --crate-type proc-macro --crate-name <crate> \
     --remap-path-prefix=<out_dir>=/pm-stub --emit=metadata=trusted_stub.rmeta trusted_stub.rs
   ```
   Empirical binary comparison confirms that the raw `.rmeta` bytes emitted by `--emit=metadata` are bit-for-bit identical to the inner payload `.rustc[16..]` emitted by `--emit=link`, except for the 16-byte `SVH` at offset `24..40` (which hashes `--emit` flags). Prepending `b"rust\x00\x00\x00\x0c" || (rmeta.len() as u64).to_le_bytes()` produces a valid, minimal, 100% trusted `.rustc` section with zero codegen or linker invocation.
3. **Trusted `stable_crate_id` and slot mapping:** Reads the trusted stub's `stable_crate_id` from `trusted_stub.rmeta` to form `__rustc_proc_macro_decls_<trusted_scid>__`, and maps each trusted stub slot index `i` to the corresponding untrusted slot index `untrusted_idx` by `(kind, name)`.
4. **Thin proxy `cdylib` shim linked against precompiled `libpm_proxy_core.rlib`:** Compiles a ~25-line generated `proxy_shim.rs` (`#[used(linker)] #[unsafe(link_section = ".rustc")]` embedding `trusted.rustc.bin`, plus `DECLS` array of `Client { run: proxy_run::<UNTRUSTED_IDX> }`) against precompiled `libpm_proxy_core.rlib` (`317` lines).

#### 2.2 Measured Synthesis Latency and Metadata Size Reduction

Basis: execution (single run per crate on `x86_64` Linux, `rustc 1.102.0-nightly 3ef0c22cd`; 5-run median for `--emit=metadata` alone on a 5-derive stub was `22.6 ms` vs. `86.1 ms` for `--emit=link`).

| Real Proc-Macro Crate | Exported Macros | Untrusted `.rustc` | Trusted Stub `.rustc` | Shrinkage | Extract (`ms`) | Stub `--emit=metadata` (`ms`) | Shim `cdylib` (`ms`) | Total Synthesis (`ms`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `zerocopy_derive 0.8.66` | 15 (14 derive + 1 bang) | `36,649 B` | `2,769 B` | `13.2x` | `18.2` | `25.0` | `68.2` | `139.4` |
| `serde_derive 1.0.230` | 2 derives (`serde`) | `60,465 B` | `1,353 B` | `44.7x` | `17.4` | `22.7` | `62.8` | `119.7` |
| `thiserror_impl 2.0.21` | 1 derive (4 helper attrs) | `15,245 B` | `1,294 B` | `11.8x` | `15.5` | `22.4` | `63.9` | `119.8` |

#### 2.3 `SVH` / `CrateDisambiguator` / Transitive Re-Export Coupling

Basis: source (`creader.rs:856-859, 988-1015`) + execution.

- **Direct `--extern <pm>=<proxy.so>`:** `locator.hash` is `None`; any valid `SVH` is accepted.
- **Transitive re-export (`user -> zerocopy -> zerocopy_derive`):** When `zerocopy` (`libzerocopy.rlib`) is compiled, `rustc` records `zerocopy_derive`'s exact 128-bit `SVH` in `libzerocopy.rlib`'s `crate_deps`.
  - If `libzerocopy.rlib` was compiled against the **untrusted** `libzerocopy_derive.so`, supplying only the trusted-stub proxy (different `SVH`) fails with `error[E0463]: can't find crate for zerocopy` (`rc=1`), whereas the raw-`.rustc`-copy proxy preserves the untrusted `SVH` and succeeds (`rc=0`).
  - If the build pipeline synthesizes the trusted-stub proxy **first** (e.g., inside a `RUSTC_WRAPPER` immediately after building each `proc-macro` crate) and compiles `zerocopy`, `serde`, and `thiserror` against their trusted-stub proxies, downstream crates resolve the transitive `MacrosOnly` dependency via `-L dependency=<proxy_dir>` with `rc=0` (and with `proxy_so` named `lib<crate_name>.so`, no extra `--extern` override is needed).
- **Deterministic stub `SVH` via `--remap-path-prefix`:** Without `--remap-path-prefix`, compiling identical `trusted_stub.rs` from two directories (`px_zc_stub/` vs. `px_zc_persist/`) produced different `SVH`s (`E0463` when swapping proxies). Passing `--remap-path-prefix=<out_dir>=/pm-stub` made the stub `SVH` identical across both directories and runtime configurations (`persistent=false` vs. `persistent=true`), so `libzerocopy.rlib` compiled against one seamlessly loaded the other.

### 3. Ecosystem Stress Test, Confinement Verification, and Overhead Measurements

Basis: execution (`support/worker.rs`, `support/proxy_core.rs`, `support/synth_proxy.py` on unmodified `rustc 1.102.0-nightly 3ef0c22cd`).

#### 3.1 Worker Confinement Architecture (`support/worker.rs`, 486 lines)

`anneal-pm-worker` self-confines strictly **before** calling `dlopen(untrusted_so, RTLD_NOW)` so hostile `.init_array` constructors execute inside the sandbox:

- **Landlock (ABI auto-probed up to v6):** Handles all FS access rights (`EXECUTE`, `WRITE_FILE`, `READ_FILE`, `READ_DIR`, `REMOVE_*`, `MAKE_*`, `REFER`, `TRUNCATE`, `IOCTL_DEV`), TCP network rights (`BIND_TCP`, `CONNECT_TCP` with 0 allowed ports), and IPC scopes (`ABSTRACT_UNIX_SOCKET`, `SIGNAL`). Allows strictly read-only + execute (`READ_FILE | EXECUTE`, plus `READ_DIR` on directories) on the exact untrusted `.so` path and its `ldd`-resolved shared-library directories (`/lib`, `/lib64`, `/usr/lib`, `/usr/lib/x86_64-linux-gnu`). Zero write access anywhere.
- **seccomp-bpf (`PR_SET_NO_NEW_PRIVS` + `SECCOMP_MODE_FILTER`):** Verifies `AUDIT_ARCH_X86_64` (`SECCOMP_RET_KILL_PROCESS` on mismatch) and denies (`EPERM`) 27 syscalls: `socket`, `connect`, `accept`, `accept4`, `sendto`, `recvfrom`, `sendmsg`, `recvmsg`, `bind`, `listen`, `socketpair`, `clone`, `clone3`, `fork`, `vfork`, `execve`, `execveat`, `ptrace`, `process_vm_readv`, `process_vm_writev`, `mount`, `umount2`, `unshare`, `setns`, `memfd_create`, `bpf`, and `io_uring_setup`.
  - **Implementation note:** Rust's `std::os::unix::net::UnixStream` issues `SYS_recvfrom`/`SYS_sendto` for `Read`/`Write`; wrapping inherited socketpair fd 3 in `std::fs::File::from_raw_fd(3)` uses plain `SYS_read`/`SYS_write`, allowing `sendto`/`recvfrom` to remain blocked.
- **Wire firewall (`support/proxy_core.rs`):** Enforces a 16 MiB frame cap, `ApiTags <= 30`, `1 << 20` RPC call cap, per-invocation wall-clock timeout, optional `ApiTags::ts_expand_expr` policy block, `cmd.env_clear()` with prefix allowlist, and fail-closed `PanicMessage` synthesis on premature EOF or non-zero worker exit.

#### 3.2 Full Ecosystem & API Stress Matrix Results

All tests used trusted-stub proxies (`--mode trusted-stub`, zero untrusted `.rustc` bytes in `librustc_driver`) and passed end-to-end (compiled binaries executed and asserted expected runtime output):

| Test Case | Scope Exercised | Result |
|---|---|---|
| **(a) `zerocopy-derive 0.8.66`** | `FromBytes`, `IntoBytes`, `KnownLayout`, `Immutable`, `TryFromBytes` on `#[repr(C)]` struct and `#[repr(u8)]` enum; `#[zerocopy(crate = "crate::my_zc")]` helper attr; transitive re-export via `zerocopy 0.8.66` | **PASS** (`ZC_OK`; 12 derives, 3,929 bridge RPCs) |
| **(b1) `serde_derive 1.0.230`** | `Serialize`, `Deserialize` with `#[serde(rename_all = "camelCase", deny_unknown_fields, default, skip_serializing_if = "Option::is_none", tag = "kind")]` on struct & enum; re-exported via `serde 1.0.230` | **PASS** (`SERDE_OK`; 4 derives, 1,251 bridge RPCs) |
| **(b2) `thiserror-impl 2.0.21`** | `#[derive(Error)]` with `#[error("...")]`, `#[from]`, `#[source]`; re-exported via `thiserror 2.0.21` | **PASS** (`THISERROR_OK`; 1 derive, 268 bridge RPCs) |
| **(c) Bang, attribute, nested, transitive `MacrosOnly`** | `bang_add!`, `#[attr_tag(hello_world)]`, `outer_nested!` emitting `bang_add!`, `app -> mid.rlib -> api_pm.so` transitive re-export | **PASS** (`API_ALL_OK`) |
| **(d1) `Span` & hygiene APIs** | `call_site`, `def_site`, `mixed_site` (local `let x = 999` did not shadow caller `x = 1234`), `resolved_at`, `located_at`, `file()`, `local_file()`, `source_text()` (`"marker_token"`), `line()` (`19`), `column()` (`61`), `byte_range()` (`len=12`), `start().join(end())` (`true`), `Literal::subspan(0..2)` (`true`) | **PASS** (100% exact fidelity; note `Span::source_file()` was removed in Rust `1.88.0` and replaced by `Span::file()` / `Span::local_file()`) |
| **(d2) `tracked::{env_var, path}`** | Allowed env var (`TEST_TRACKED_ALLOWED=YES_42`) returned and emitted to `--emit=dep-info` `.d`; unallowed env var (`SECRET_UNALLOWED_VAR`) stripped to `Err(NotPresent)`; `tracked::path("/tmp/tracked_dummy_asset.txt")` emitted to `.d` | **PASS** (`TRACKED_OK`, both present in `.d`) |
| **(d3) `TokenStream::expand_expr()`** | (1) `concat!` & `stringify!` expanded; (2) **same-crate re-entrant** `expand_expr_test!(bang_lit!())` spawned a nested confined worker and returned `"999u32"`; (3) `--deny-expand-expr` wire policy cleanly rejected with `blocked ApiTags::ts_expand_expr by policy` (`rc=1`) | **PASS** (note: `rustc`'s `expand_expr` natively succeeds only on expressions expanding to literals) |
| **(d4) `Diagnostic::emit()`** | `Diagnostic::spanned(..., Level::Warning, ...).note(...).help(...).emit()` | **PASS** (warning + note + help rendered with exact call-site span) |
| **(d5) Panic propagation (`catch_unwind`)** | Macro `panic!("intentional_oop_panic_payload_777")` | **PASS** (`rc=1` clean compiler error displaying exact payload; zero ICE) |
| **(d6) Landlock + seccomp escape probe** | Inside proc-macro: read `/proc/self/maps`, write `/tmp/...`, read `/etc/passwd`, TCP connect `127.0.0.1:22`, spawn `/bin/true` | **PASS** (`driver_mapped=false`, all 4 escape attempts returned `PermissionDenied`) |
| **(e) Cross-target `thumbv7m-none-eabi`** | Compiled `zerocopy 0.8.66` (`#![no_std]`) and ARM Cortex-M3 user crate (`65,846 B` `.rlib`) using host `x86_64` trusted-stub proxies for both `zerocopy_derive` and `api_pm` | **PASS** (`rc=0`) |

#### 3.3 Cold Wall-Time Overhead and RPC Bottleneck Analysis

Basis: execution (5-run medians of full `rustc` compile+link invocations on `x86_64` Linux).

| Workload | Macro Calls | Sync Bridge RPCs | Direct In-Process (`ms`) | One-Shot OOP (`ms`) | One-Shot Overhead | Persistent OOP (`ms`) | Persistent Overhead |
|---|---:|---:|---:|---:|---:|---:|---:|
| `thiserror-impl 2.0.21` (`Error`) | 1 | 268 | `91.9` | `97.9` | `+6.0 ms` (`+6.6%`) | — | — |
| `serde_derive 1.0.230` (`Serialize`/`Deserialize`) | 4 | 1,251 | `109.5` | `142.5` | `+33.0 ms` (`+30.2%`, `+8.3 ms/call`) | — | — |
| `zerocopy-derive 0.8.66` (3 types, 12 derives) | 12 | 3,929 | `128.2` | `257.9` | `+129.7 ms` (`+101.1%`, `+10.8 ms/call`) | — | — |
| `zerocopy-derive 0.8.66` stress (10 structs, 40 derives) | 40 | ~13,000 | `312.8` | `936.6` | `+623.8 ms` (`+199.4%`, `+15.59 ms/call`) | `785.2` | `+472.4 ms` (`+151.0%`, `+11.81 ms/call`) |

**Key derived bottleneck:** Comparing one-shot (`+15.59 ms/call`) against persistent-worker (`+11.81 ms/call`) on the 40-derive workload isolates the two cost components:
- Process spawn + Landlock + seccomp + `dlopen` accounts for **`~3.78 ms/call` (~24% of OOP overhead)**.
- Fine-grained synchronous `proc_macro::bridge` RPC round-trips over `AF_UNIX` (`50`–`1,900` RPCs per derive; e.g., `FromBytes` on `Packet` issued `1,900` RPCs) account for **`~11.81 ms/call` (~76% of OOP overhead)**.

Note on `tracked::env_var` and `tracked::path` under sandboxing: In `library/proc_macro/src/lib.rs:1925-1930`, `tracked::env_var(k)` calls `std::env::var(k)` **inside the client (worker)** and then sends `ApiTags::track_env_var(k, val)` over the bridge. Consequently, env vars cleared by `cmd.env_clear()` return `Err(VarError::NotPresent)` unless explicitly allowlisted, while `tracked::path(p)` only sends an RPC to record `p` in `.d` dep-info (actual filesystem reads of `p` still require explicit Landlock read-only allowlisting).

### 4. Architecture Comparison: Raw `.rustc` Copy vs. Trusted Stub Synthesis vs. Stable-API Stub

Basis: source (`library/proc_macro/src/lib.rs` and `bridge/mod.rs` at `3ef0c22cd`) + execution.

| Dimension | Design 1: Raw `.rustc` Copy + Raw `BridgeConfig` Proxy | Design 2: Trusted Stub `.rustc` Synthesis + Raw `BridgeConfig` Proxy | Design 3a: Pure-Rust Stable-API Stub (Text `TokenStream`) | Design 3b: Pure-Rust Stable-API Stub (`TokenTree` + `Span` Table RPC) |
|---|---|---|---|---|
| **Untrusted bytes in `rustc_metadata`** | Entire `.rustc` (`15`–`60 KiB`); vulnerable to M1–M6 | **0 bytes** (`1.3`–`2.8 KiB` stock `rustc`-synthesized `.rustc`) | **0 bytes** | **0 bytes** |
| **Per-crate synthesis latency** | `~90 ms` (no stub compile) | `120`–`139 ms` (`22`–`25 ms` `--emit=metadata` + `63`–`68 ms` thin `cdylib`) | `268.3 ms` (full `--crate-type proc-macro -O` compile) | `>= 270 ms` + custom RPC server |
| **Transitive prebuilt `rlib` `SVH` compatibility** | Matches untrusted `SVH` | Requires building re-exporting `rlib`s against the stub (deterministic `SVH` with `--remap-path-prefix`) | Requires building re-exporting `rlib`s against the stub | Requires building re-exporting `rlib`s against the stub |
| **`proc_macro::bridge` API coverage (31 methods)** | **31 / 31** (100%) | **31 / 31** (100%) | Broken for hygiene & all `Span` metadata (empirical probe: `let x = 999` shadowed caller's `x = 1234` -> returned `999`) | **20 / 31** on stable Rust; cannot implement 11 unstable/internal RPCs (`track_env_var`, `track_path`, `emit_diagnostic`, `ts_expand_expr`, `span_parent`, `span_source`, `span_byte_range`, `span_join`, `span_subspan`, `span_save_span`, `span_recover_proc_macro_span`), `Span::def_site()`, `IdentKind::ForcedKeyword`, or exact `Span::Debug` |
| **Worker still coupled to `proc_macro::bridge` ABI?** | Yes | Yes | **Yes** (unless worker uses `rustc_proc_macro` / `rust-analyzer-proc-macro-srv`) | **Yes** (worker must still drive untrusted `.so`'s `Client::run(BridgeConfig)`) |
| **Proxy uses `#![feature(used_with_arg)]`?** | Yes | Yes | No (100% stable Rust) | No (stable) / Yes (for nightly features) |

**Exact stability audit of all 31 `with_api!` methods in `rustc 1.102.0-nightly` (`3ef0c22cd`):**
- **Stable public `proc_macro` backing (20/31):** `literal_from_str`, `ts_drop`, `ts_clone`, `ts_is_empty`, `ts_from_str`, `ts_to_string`, `ts_from_token_tree`, `ts_concat_trees`, `ts_concat_streams`, `ts_into_trees`, `span_debug`, `span_start` (`1.88`), `span_end` (`1.88`), `span_line` (`1.88`), `span_column` (`1.88`), `span_file` (`1.88`), `span_local_file` (`1.88`), `span_resolved_at` (`1.45`), `span_source_text` (`1.66`), `symbol_normalize_and_validate_ident`. (Plus `ExpnGlobals`: `call_site` stable `1.29`, `mixed_site` stable `1.45`; `def_site` unstable `proc_macro_def_site`.)
- **Unstable / internal-only (11/31):** `track_env_var` (`proc_macro_tracked_env`), `track_path` (`proc_macro_tracked_path`), `emit_diagnostic` (`proc_macro_diagnostic`), `ts_expand_expr` (`proc_macro_expand`), `span_parent`, `span_source`, `span_byte_range`, `span_join`, `span_subspan` (all `proc_macro_span`), `span_save_span`, `span_recover_proc_macro_span` (`proc_macro_internals`).

### 5. `proc_macro::bridge` ABI Stability and Churn (`rustc 1.85.0`–`1.102.0-nightly`)

Basis: source (`rust-lang/rust` commit history for `library/proc_macro/src/bridge/` from tag `1.84.0` through `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, cross-checked against 23 locally installed toolchains).

Between `rustc 1.85.0` and `1.102.0-nightly` (18 release trains, ~23 months), **68 commits** touched `library/proc_macro/src/bridge/`. Churn clustered heavily into two upstream modernization waves (`1.95.0` and `1.98.0`) preparing the bridge for `-Z wasm-proc-macros`.

#### 5.1 Release-by-Release Churn Breakdown

| Release | Commits | `with_api!` Methods | C-ABI Layout Break? | Wire / `ApiTags` Break? | Notable Commits |
|---|---:|---:|---|---|---|
| `1.85.0` | 2 | 37 | No | No | `b805f30542`, `1f82b45b6a` (non-ABI cleanups) |
| `1.86.0` | 2 | 37 | No | No | `e37daf0c86`, `bf5e634b68` (`MaybeUninit`, `unreachable_pub`) |
| `1.87.0` | 3 | 37 | No | No | `80a7eb1c09`, `988eb19970`, `61e24e630d` (`wasm_c_abi` lint) |
| `1.88.0` | 3 | **33** | No | **Yes** | `6788ce76c9`, `3962069982`: removed `SourceFile` handle & RPCs, added `Span::{file, local_file}` (`37 -> 33` methods, shifted `ApiTags`) |
| `1.89.0` | 2 | 33 | No | No | `779dd35649`, `3e944fa391` (legacy wasm ABI removal) |
| `1.90.0` | 2 | 33 | No | No | `6d1e93d8cd`, `73d3adc67b` (`$crate` in `Ident` symbol handling) |
| `1.91.0` | 0 | 33 | No | No | — |
| `1.92.0` | 8 | 33 | No | No | `9bb4081fb0`, `d7773f6b1c`, `7aa52ea97a`, `6a12470210` (internal `Decode` trait refactors) |
| `1.93.0` | 0 | 33 | No | No | — |
| `1.94.0` | 1 | 33 | No | No | `01c23c67be` (cleanups) |
| `1.95.0` | 26 | **32** | No | **Yes** | `8a119c3145`, `2f44019470`, `f8d05b6c85` (merged `FreeFunctions` into `Server`, flattened `ApiTags`, `33 -> 32`); `749d62b262` (removed `Closure` phantom generics; layout unchanged); `f1c80f5988`, `66cccfde99` (`{TokenStream, Literal}::from_str` return `Result<_, String>`) |
| `1.96.0` | 0 | 32 | No | No | — |
| `1.97.0` | 2 | 32 | No | No | `ff6191588a`, `f4780504cd` (`PanicMessage::into_string`) |
| `1.98.0` | 14 | 32 | **Yes** | **Yes** | `67c4850000`, `7edb1c086b`: **removed `ProcMacro` enum** from ABI (`&[ProcMacro]` -> `&[Client]`, untyped `Client`); `bde798a604`, `936f0ce84a`: platform-independent LE integer encoding (`usize` as `u64` LE); `32615f248a` (`TokenStream` `Option` encoding); `d31c7316c6` (server-side handle counters); `acac5b3036` (`Buffer` method cleanup; 5-field C layout unchanged) |
| `1.99.0` | 0 | 32 | No | No | — |
| `1.100.0` | 2 | **31** | No | **Yes** | `e4d8f07417` (16-bit targets); `fadc7c6a3d`: removed `--env-set` / `env_var` RPC (`32 -> 31`, shifted `ApiTags` by -1) |
| `1.101` / `1.102-nightly` | 1 | 31 | No | **Yes** | `abcef06337`: replaced `Ident::is_raw: bool` with `IdentKind { Normal, Raw, ForcedKeyword }` (`k#`) on wire |

#### 5.2 Maintenance Cost Summary for Architecture Selection

- **Opaque raw-bridge proxy (`Buffer` + `Closure` + `BridgeConfig` + `Client` + minimal wire firewall):**
  - `Buffer` (5 fields: `data`, `len`, `capacity`, `reserve`, `drop`), `Closure` (2 fields: `call`, `env`), and `BridgeConfig` (3 non-ZST fields: `input`, `dispatch`, `force_show_panics`) had **zero `#[repr(C)]` layout breaks** across all 18 releases (`1.85`–`1.102`).
  - Only **1 release (`1.98.0`)** broke the `__rustc_proc_macro_decls_*__` C-ABI layout (and simplified it to flat `&[Client]`).
  - A minimal wire firewall checking `MAX_API_TAG`, `TAG_TS_EXPAND_EXPR`, and `err_buffer` `PanicMessage` encoding required touching ~3 constants across **4 releases** (`1.88.0`, `1.95.0`, `1.98.0`, `1.100.0`). An unpinned passive `.rustc` `ProcMacroData` parser additionally tracks `METADATA_VERSION` / `CrateRoot` layout changes.
- **Contrast with `-Z wasm-proc-macros`:** Notice that the `1.95.0` and `1.98.0` waves (40 of the 68 commits = `58.8%`) were upstream's own investment toward `-Z wasm-proc-macros` (already referenced in `creader.rs:791`). Until `-Z wasm-proc-macros` is stabilized and adopted by ecosystem crates, trusted-stub `.rustc` synthesis + raw `BridgeConfig` OOP proxying provides a small (`~1,270` total lines including comments/blanks; ~25 lines of C-ABI mirrors), zero-`rustc`-fork bridge with 100% API fidelity on pinned toolchains.

## Boundaries

- **Linux-only confinement (known not to apply to macOS / Windows):** `support/worker.rs` uses Linux Landlock (ABI v1–v6) and `x86_64` seccomp-bpf. Non-Linux hosts require platform-specific sandboxes (e.g., Seatbelt / AppContainer) and matching dynamic loader rules.
- **Untrusted `.so` shared-library dependencies (not examined beyond standard `libc`/`libgcc_s`):** Real proc-macro crates tested (`zerocopy-derive`, `serde_derive`, `thiserror-impl`) linked only `libc.so.6`, `libgcc_s.so.1`, and `ld-linux-x86-64.so.2`. Proc-macros that dynamically link non-standard native `.so` libraries or invoke `std::thread::spawn` (blocked by seccomp `clone`/`clone3`) would fail under the prototype's strict default policy unless those directories or `clone` flags are explicitly permitted.
- **Unexamined `proc_macro` corner cases (not examined):**
  - Proc-macros that intentionally read files from `CARGO_MANIFEST_DIR` on disk (e.g., `sqlx`, `include_dir`) require explicit read-only Landlock rules for the workspace source tree; the prototype denies all workspace reads by default.
  - Proc-macros using `#[unstable]` stability attributes on `ProcMacroData` (`has_stab != 0`, used only inside `rustc`/stdlib crates) are rejected fail-closed by `support/synth_proxy.py` rather than decoded.
  - Persistent worker shutdown cleanup (`T_SHUTDOWN` in `atexit` / `.fini_array`): in `--persistent` mode, the worker terminates via EOF on fd 3 when `rustc` exits rather than waiting for an explicit `.fini_array` exit check before compilation finishes; one-shot mode enforces worker exit code `0` before returning each macro's output buffer.
- **Stronger conclusions not established:**
  - Passing `support/synth_proxy.py`'s passive `.rustc` parser does not formally verify `objcopy` itself; in high-assurance deployments, both `objcopy` and passive manifest extraction should run inside a confined subprocess (or replace `objcopy` with a pure-Rust ELF section reader inside a sandbox).
  - The prototype's wire firewall checks frame size, `ApiTags` range, and `ts_expand_expr` policy, but does not deep-validate inner RPC payload lengths (e.g., a malicious worker crafting a valid `ApiTags::ts_concat_trees` frame with a bogus `Vec` length `2^40` to trigger server-side `Vec::with_capacity` OOM inside `librustc_driver`). Closing wire-level OOM/handle-forgery attacks requires either a wire payload validator in `proxy_core.rs` or upstream server-side defensive decoding.
  - Benchmarking did not test `-Z wasm-proc-macros` head-to-head because `wasm32` proc-macro execution requires rebuilding ecosystem proc-macros for wasm and enabling the unstable compiler flag.

## Evidence

### Source References

- `rust-lang/rust` @ `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`:
  - `library/proc_macro/src/bridge/mod.rs` (`with_api!`, lines 33–82; `BridgeConfig`, lines 120–129; `IdentKind`, lines 396–400; `ExpnGlobals`, lines 462–466)
  - `library/proc_macro/src/bridge/buffer.rs` (`Buffer`, lines 7–14)
  - `library/proc_macro/src/bridge/closure.rs` (`Closure`, lines 7–15)
  - `library/proc_macro/src/bridge/client.rs` (`Client`, lines 219–223; `run_client`, lines 245–279)
  - `library/proc_macro/src/bridge/server.rs` (`HandleStore`, lines 15–30; `Dispatcher::dispatch`, lines 100–128)
  - `library/proc_macro/src/lib.rs` (stability attributes on `TokenStream`, `Span`, `tracked::{env_var, path}`, lines 310–333, 634–780, 1906–1940)
  - `compiler/rustc_metadata/src/rmeta/mod.rs` (`METADATA_VERSION = 12`, `METADATA_HEADER`, `ProcMacroData`, `ProcMacroKind`, `CrateHeader`, `CrateRoot`, lines 73–93, 219–335)
  - `compiler/rustc_metadata/src/rmeta/decoder.rs` (`MetadataBlob::new`, lines 66–68; `LazyDecoder`, lines 210–224; `CrateRoot::is_proc_macro_crate`, lines 1006–1008; `raw_proc_macro`, lines 1045–1059; `get_module_children`, lines 1372–1399; `CrateMetadata::new`, lines 2010–2054)
  - `compiler/rustc_metadata/src/rmeta/decoder/cstore_impl.rs` (`used_crates`, lines 605–614; `load_macro_untracked`, lines 634–650)
  - `compiler/rustc_metadata/src/creader.rs` (`register_crate`, lines 646–728; `maybe_resolve_crate`, lines 842–924; `resolve_crate_deps`, lines 969–971; `inject_panic_runtime`, lines 1054–1060; `inject_allocator_crate`, lines 1185–1259; `inject_compiler_builtins`, lines 1290–1295)
  - `compiler/rustc_metadata/src/locator.rs` (`header.is_proc_macro_crate != self.is_proc_macro`, lines 704–711; `get_proc_macros`, lines 986–1008)
  - `compiler/rustc_metadata/src/host_dylib.rs` (`dlsym_proc_macros`, lines 126–147)
  - `compiler/rustc_resolve/src/lib.rs` (`finalize_lang_items`, lines 2711–2719)
  - `compiler/rustc_codegen_ssa/src/base.rs` (`CrateInfo::new` `used_crates` filter, lines 1043–1056)
  - `compiler/rustc_passes/src/eii.rs` (line 63) and `compiler/rustc_passes/src/diagnostic_items.rs` (lines 81–89)
- `rust-lang/rust` commit history (`library/proc_macro/src/bridge/`, 2024-12-13 through 2026-09-27, 68 commits across releases `1.85.0`–`1.102.0-nightly`): key SHAs `6788ce76c9f6`, `396206998278`, `8a119c3145f3`, `2f4401947065`, `f8d05b6c855f`, `749d62b26225`, `f1c80f598826`, `66cccfde9907`, `bde798a604db`, `936f0ce84abb`, `32615f248aab`, `d31c7316c65c`, `67c485000093`, `7edb1c086b5a`, `acac5b30365c`, `fadc7c6a3dcf`, `abcef063378f`.

### Preserved Support Material

All measurements were executed on 2026-12-12 on `x86_64-unknown-linux-gnu` (Linux `7.1.6`) with unmodified `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`). Runnable source code of the trusted-stub OOP proxy prototype is preserved in `support/`:

- `support/worker.rs`: Zero-dependency Landlock + seccomp-bpf confined OOP worker (`486` lines).
- `support/proxy_core.rs`: Trusted proxy core runtime (`317` lines).
- `support/synth_proxy.py`: Passive `.rustc` `ProcMacroData` manifest extractor + trusted stub `.rustc` synthesizer (`468` lines).
- `support/README.md`: Minimal build and reproduction commands.

## Revalidation

To revalidate against a newer `rustc` revision:

1. **Check `proc_macro::bridge` C-ABI and wire compatibility (~10 seconds):** Diff `library/proc_macro/src/bridge/{mod.rs, buffer.rs, closure.rs, client.rs, rpc.rs}` in the target toolchain's `rust-src` against commit `3ef0c22cd`. Verify:
   - `Buffer`, `Closure`, `BridgeConfig`, `Client` `#[repr(C)]` field lists,
   - The method count and `ts_expand_expr` index inside `with_api!` (`MAX_API_TAG`, `TAG_TS_EXPAND_EXPR`),
   - `PanicMessage` wire encoding in `panic_message.rs` / `rpc.rs`.
2. **Check `.rustc` metadata format and `creader` guards (~1 minute):**
   - Check `METADATA_VERSION` and `CrateRoot` / `ProcMacroData` fields in `compiler/rustc_metadata/src/rmeta/mod.rs`.
   - Re-run the zero-mutation `#[global_allocator]` proc-macro probe (M3): compile a 10-line `--crate-type proc-macro` crate with `#[global_allocator]` and compile a `fn main() { let _ = vec![1]; }` binary deriving its macro; if linking succeeds, upstream fixed `creader.rs:1209`.
3. **End-to-end proxy smoke test (~5 seconds):** Follow `support/README.md` with `RUSTC=<new_rustc>` against any proc-macro crate (such as `zerocopy-derive`) to confirm passive extraction, `--emit=metadata` trusted stub synthesis, Landlock + seccomp confinement, and macro expansion all succeed.
