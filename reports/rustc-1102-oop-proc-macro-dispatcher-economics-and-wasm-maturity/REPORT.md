# Out-of-Process Proc-Macro Dispatcher Protocol, Security Bounds, Upstream Churn Economics, and Wasm Maturity in `rustc 1.102`

## Summary

- **Moving `proc_macro::bridge::server::Dispatcher` out-of-process over `socketpair(AF_UNIX)` works cleanly with `rustc`'s existing opaque-handle RPC for `zerocopy-derive` and `serde_derive`, but exposes five non-obvious protocol edge cases:**
  - **Opaque `HandleStore` vs. `rust-analyzer`'s bidirectional `SubRequest` split:** Unlike `rust-analyzer`'s `proc-macro-srv` (which runs a separate `Server` inside the child and must tunnel `FilePath`, `LocalFilePath`, `SpanJoin`, `SpanParent`, `SpanSource`, `SourceText`, `LineColumn`, and `ByteRange` back to the host via `postcard` `SubRequest`s), keeping `Dispatcher<Rustc>` inside parent `rustc` preserves exact `Span`, `SourceMap`, `SyntaxContext` (`def_site`/`mixed_site`/`call_site`), `$crate`, `Span::join()`, and `span_recover_proc_macro_span()` semantics with zero `SourceFile` serialization. However, `Span::local_file()` still returns host filesystem paths that fail with `EACCES` if a jailed child tries to open them directly.
  - **Client-side `tracked::env_var` and `CARGO_*` mismatch:** `proc_macro::tracked::env_var` (`library/proc_macro/src/lib.rs:1925-1929`) calls `std::env::var(key)` **inside the child process** before sending `track_env_var(key, value)` over RPC; scrubbing the child's environment without mirroring allowlisted `CARGO_*` variables silently breaks or falsifies `sess.env_depinfo` (`proc_macro_server.rs:509-519` blindly trusts client-reported `(var, value)` and `path`).
  - **Lossy panic transport & child-crash EOF:** `PanicMessage` (`panic_message.rs:7-70`) collapses arbitrary `Box<dyn Any + Send>` payloads to `StaticStr` / `String` / `Unknown` (dropping structured panic types), `client.rs:236` aborts on `!info.can_unwind()`, and child `SIGSEGV`/OOM/`panic=abort` produces socket EOF rather than a serialized `PanicMessage`.
  - **Nested expansion reentrance deadlock:** `ts_expand_expr` (`proc_macro_server.rs:620-676`) synchronously re-enters macro expansion inside `Dispatcher::dispatch`; a single-threaded OOP worker deadlocks if a nested expansion routes back to the same blocked socket.
- **Unmodified `Dispatcher::dispatch` is NOT safe against an adversarial OOP child process — and OS sandboxing alone cannot stop token-level attacks:**
  - **Four protocol-level attacks against parent `rustc` in stock `bridge/server.rs` + `bridge/rpc.rs` + `proc_macro_server.rs`:**
    1. **Parent crash outside `catch_unwind`:** `ApiTags::decode(&mut reader, &mut ())` (`server.rs:104`) executes *before* `panic::catch_unwind` (`server.rs:119`); a malformed tag byte or empty frame panics parent `rustc` directly.
    2. **Unbounded allocation OOM:** `Vec::decode` (`rpc.rs:252-253`) calls `Vec::with_capacity(len)` directly on an untrusted wire `usize`, allowing an 8-byte frame to abort parent `rustc` via OOM; `ts_clone` + `ts_concat_streams` also allow an O(30)-RPC exponential token bomb ($2^{30}$ tokens).
    3. **Forged `ErrorGuaranteed` unsoundness:** `LitKind::ErrWithGuar` (`proc_macro_server.rs:93-101`) mints `ErrorGuaranteed::unchecked_error_guaranteed()` with zero diagnostic emitted, letting a malicious child violate `rustc`'s error-tracking invariant over the wire.
    4. **Parent-context filesystem and environment exfiltration via `ApiTags::ts_expand_expr`:** `Dispatcher::dispatch` performs **no feature-gate check** on `ApiTags::ts_expand_expr`, and `proc_macro_server.rs:620-676` eagerly expands arbitrary expressions inside parent `rustc` — converting `include_bytes!("/path")` (`ast::ExprKind::IncludedBytes`, lines 655-659), `include_str!(...)`, and `env!(...)` into literal tokens returned directly to the jailed child, completely bypassing child-side Landlock and `env -i` confinement unless `ts_expand_expr` is gated or disabled.
  - **Residual token-level surface:** Even with a hardened RPC decoder and a Landlock/seccomp-jailed child, a proc-macro can emit valid Rust tokens containing `#[path = "..."]`, `include_bytes!`, `include_str!`, `#[unsafe(link_section = ".init_array")]`, `#[unsafe(no_mangle)]`, `#[unsafe(export_name = "...")]`, `core::arch::global_asm!`, or arbitrary `unsafe` blocks, which parent `rustc` subsequently parses and compiles.
- **12-month upstream churn on the 4-file OOP seam is significantly lower than `rustc_public` or `rustc_middle::mir`, but carrying an out-of-tree `rustc` fork incurs heavy bootstrap/distribution cost — while upstream `-Z wasm-proc-macros` remains unimplemented as of `rustc 1.102`:**
  - Across `2025-11-11`..`2026-11-11` (`rust-lang/rust@3ef0c22cd`), the 4 OOP-seam files combined had **103 unique commits** (`bridge/server.rs`: `19`, `rustc_expand/src/proc_macro.rs`: `13`, `rustc_expand/src/proc_macro_server.rs`: `27`, `rustc_metadata/src/creader.rs`: `53`, of which only **`14`** touched proc-macro/`CStore`/`CrateMetadata` code; `host_dylib.rs`: `3` since extraction on `2026-06-10`), versus **`160` commits (`115` distinct days)** in `compiler/rustc_public` and **`234` commits (`126` distinct days)** in `compiler/rustc_middle/src/mir`. Most OOP-seam commits were concentrated in 2–3 refactoring waves (Jan–Feb 2026 bridge cleanup, Jun 2026 untyped `Client` + `host_dylib` extraction, Aug 2026 `-Z wasm-proc-macros` plumbing), implying roughly **1 non-trivial rebase conflict every 2–4 months** on monthly nightly bumps.
  - Official `rust-lang/rustc-dev-guide` and `rust-lang/rust` CI (`jobs.yml`, `bootstrap.example.toml`) document `>= 8 GB` RAM and `>= 30 GB` disk (`30–60+ min` local stage-1 build with `llvm.download-ci-llvm = true`), whereas full reproducible stage-2 distribution (`dist-x86_64-linux`) runs on 16–32 vCPU EC2 runners and requires either trusting upstream CI LLVM binaries or building LLVM + stage-1 + stage-2 from source.
  - **Upstream `-Z wasm-proc-macros` maturity (`2026-12-11`):** MCP 1017 (`rust-lang/compiler-team#1017`, approved/closed `2026-09-10`; tracking issue `rust-lang/rust#160389`, labeled `S-tracking-unimplemented`) has merged only 3 flag/locator plumbing PRs (`#160854`, `#160975`, `#160981`). Both competing Wasm execution PRs — `#157590` (`wasmtime` + `wasm32-wasip2` + WIT) and `#157709` (`wasmi` + `wasm32-wasip1`) — remain open and `S-waiting-on-author` due to `wasi-sdk` bootstrap cycles, WIT ABI duplication (`Span: Copy` resource leaks), and host-architecture support constraints.

## Applicability

This report extends [`tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility`](../tcb-floor-rust-lld-crt-inline-sha1dc-and-oop-procmacro-feasibility/REPORT.md) (§3), which established that stock `rustc 1.102.0-nightly (3ef0c22cd)` hardcodes in-process `dlopen()` (`host_dylib::dlsym_proc_macros`) with zero `rustc_private` interception hooks and identified the ~80–150 LOC 4-file OOP patch seam. This report deepens that analysis without duplicating the hook-exhaustion matrix, focusing on:

1. Exact RPC semantics, edge cases, and security boundaries of `library/proc_macro/src/bridge/` and `compiler/rustc_expand/src/proc_macro_server.rs` in `rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1` (cross-checked byte-for-byte against local `rustc 1.102.0-nightly` `rust-src`), contrasted with `rust-lang/rust-analyzer@271bcc0ad9d89541511fbd9288e8a613b53bafc5` (`crates/proc-macro-srv` and `crates/proc-macro-api`).
2. Real-world procedural-macro API requirements observed directly in `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy-derive 0.8.66`) and `serde-rs/serde@0233d417233589e5429d6235cacdb93d738d543a` (`serde_derive`).
3. Trailing 12-month (`2025-11-11` to `2026-11-11`) commit churn in `rust-lang/rust`, bootstrap rebuild resource requirements (`rust-lang/rustc-dev-guide@00d8eb91ab16098af51f0c2aa38e6d0cd065e4d5` and `rust-lang/rust` CI), and upstream `-Z wasm-proc-macros` status as of `2026-12-11`.

## Findings

### 1. `rustc 1.102` Bridge Architecture vs. `rust-analyzer` `proc-macro-srv`

Basis: source (`rust-lang/rust@3ef0c22cd:library/proc_macro/src/bridge/{mod,server,client,handle,rpc,symbol,panic_message}.rs`, `compiler/rustc_expand/src/{proc_macro,proc_macro_server}.rs`; `rust-lang/rust-analyzer@271bcc0ad9d8:crates/proc-macro-srv/src/{lib,server_impl/rust_analyzer_span}.rs`, `crates/proc-macro-api/src/bidirectional_protocol/msg.rs`).

Two structurally different out-of-process designs exist in the Rust ecosystem:

| Dimension | `rustc` Native Bridge (`Dispatcher<Rustc>` in Parent, Child Loads `.so`) | `rust-analyzer` `proc-macro-srv` (`RaSpanServer` in Child, Host Talks `FlatTree` + `SubRequest`) |
|---|---|---|
| **Where `bridge::server::Server` executes** | **Parent `rustc`** (`Dispatcher<Rustc>::dispatch` at `bridge/server.rs:100-128`), holding `HandleStore` (`OwnedStore<TokenStream>`, `InternedStore<Span>`) and direct `&mut ExtCtxt`. | **Child `proc-macro-srv`** (`RaSpanServer` at `rust_analyzer_span.rs:34-288`), linked against `rustc_proc_macro` + `rustc_metadata` (`#![feature(rustc_private)]`). |
| **Wire protocol** | Length-prefixed binary `Buffer` frames carrying `ApiTags` (`u8`) + little-endian primitives + `NonZero<u32>` handles + raw UTF-8 strings (`bridge/rpc.rs:15-259`). | `postcard`-encoded `BidirectionalMessage::{Request, Response, SubRequest, SubResponse}` (`bidirectional_protocol/msg.rs:18-203`) with serialized `FlatTree` + `span_data_table: Vec<u32>`. |
| **Source-map / `Span` queries (`file`, `local_file`, `join`, `source_text`, `line`, `column`)** | Handled directly in parent `rustc` over `Handle`s (`proc_macro_server.rs:718-869`); zero `SourceFile` serialization across the wire. | Child must issue synchronous `SubRequest` callbacks (`FilePath`, `LocalFilePath`, `SourceText`, `LineColumn`, `ByteRange`, `SpanSource`, `SpanParent`, `SpanJoin`) back to host (`msg.rs:19-68`). |
| **Quoted spans (`span_save_span` / `span_recover_proc_macro_span`)** | Full fidelity via `resolver.get_proc_macro_quoted_span(krate, id)` (`proc_macro_server.rs:858-869`). | Stubbed (`0` / `self.call_site`, `rust_analyzer_span.rs:152-163`: `FIXME, quote is incompatible with third-party tools`). |
| **Eager expansion (`ts_expand_expr`) & diagnostics (`emit_diagnostic`)** | Full `ExtCtxt` eager expansion (`proc_macro_server.rs:620-676`) and structured `Diag` emission (`proc_macro_server.rs:581-589`). | `emit_diagnostic` is a no-op (`rust_analyzer_span.rs:77-79`); `ts_expand_expr` returns `Ok(self_.clone())` unexpanded (`104-111`). |
| **Env & CWD management** | In stock in-process `rustc`, child inherits compiler process env/cwd directly; an OOP worker must inject per-crate `CARGO_*` env and cwd at spawn or per-invocation. | `proc-macro-srv` acquires a global `static ENV_LOCK: Mutex<()>` (`lib.rs:320-389`) and mutates/rolls back process env + `current_dir` via `unsafe { env::set_var }` around each `thread::scope` (serializing expansions per worker process). |

**Architectural takeaway (derived):** For `rustc` itself, proxying `BridgeConfig.dispatch` over `socketpair(AF_UNIX)` while keeping `Dispatcher<Rustc>` in parent `rustc` is strictly higher-fidelity and simpler than `rust-analyzer`'s `FlatTree` + `SubRequest` split — it preserves 100% of `Span`, hygiene, `emit_diagnostic`, and `recover_proc_macro_span` fidelity without duplicating `TokenStream` or `SourceMap` types — **provided** the parent hardens `Dispatcher::dispatch` against untrusted wire frames (§3).

---

### 2. Non-Obvious RPC Edge Cases for `zerocopy-derive` and `serde_derive`

Basis: source (`google/zerocopy@d633d6be:zerocopy-derive/src/{lib,util,repr,derive/project,derive/try_from_bytes,output_tests/mod}.rs`; `serde-rs/serde@0233d417:serde_derive/src/{lib,internals/ctxt,internals/attr,internals/respan}.rs`; `rust-lang/rust@3ef0c22cd:library/proc_macro/src/{lib.rs,bridge/{client,server,symbol,panic_message}.rs}`, `compiler/rustc_expand/src/proc_macro_server.rs`).

Direct inspection of `zerocopy-derive 0.8.66` (55 `.rs` files) and `serde_derive` confirms the exact `proc_macro` surface exercised by production derive macros and surfaces six subtle OOP RPC edge cases:

#### 2.1 `Span`, `SourceFile`, `Span::join()`, Hygiene (`def_site`/`mixed_site`/`call_site`), and `$crate`

| API / Mechanism | Observed Usage in `zerocopy-derive` & `serde_derive` | Exact `rustc 1.102` Bridge Behavior & OOP Edge Case |
|---|---|---|
| **`ExpnGlobals` (`def_site`, `call_site`, `mixed_site`)** | `zerocopy-derive`: `Span::call_site()` across all derives, `Span::mixed_site()` in `util.rs:216`, `derive/project.rs:170`, `derive/try_from_bytes.rs:27,137` for hygienic generated bindings, and `Span::def_site()` in `lib.rs:161,206` (under nightly test cfg `proc_macro_def_site`). `serde_derive`: `Span::call_site()` (`lib.rs:102`, `internals/attr.rs:1042,1211,1228`) + token respanning (`internals/respan.rs`). | Sent once in the initial `input` buffer as `ExpnGlobals<Handle>` (`server.rs:266-270`, `client.rs:258`), cached in client TLS `Bridge.globals` (`client.rs:90-102`) with zero per-call RPC. All hygiene (`SyntaxContext`) stays opaque in parent `rustc`'s `InternedStore<Span>`. |
| **`Span::join()`** | `zerocopy-derive/src/repr.rs:410`: `found.span.join(new.span).unwrap_or(new.span)` merges diagnostic spans across duplicate/conflicting `#[repr(...)]` attributes. | `proc_macro_server.rs:779-788` checks `self_loc.file.stable_id == other_loc.file.stable_id` in parent `SourceMap` and returns `Some(first.to(second))` or `None`. Works transparently over `Dispatcher<Rustc>` (unlike `rust-analyzer`, which requires a `SubRequest::SpanJoin` fallback when `ast_id` anchors differ, `rust_analyzer_span.rs:199-201`). |
| **`Span::file()` & `Span::local_file()` (formerly `SourceFile::path()`)** | Not called by `zerocopy-derive` or `serde_derive` during normal derive expansion, but stabilized in Rust 1.88 (`library/proc_macro/src/lib.rs:712-725`) and used by schema/SQL/asset proc-macros. | `span_file` (`proc_macro_server.rs:726-733`) returns the `--remap-path-prefix` virtual name; `span_local_file` (`735-743`) returns the **unremapped host filesystem path** (`into_local_path()`, panicking on non-UTF-8 paths). Under an OOP Landlock/mount-namespace sandbox, `span_local_file()` succeeds over RPC but leaks host paths that either do not exist or return `EACCES` if the child passes them to `std::fs::read`. |
| **`$crate` resolution** | Used by macro-generating derives and `quote!`. | Client-side `Symbol::new_ident` (`bridge/symbol.rs:36,81`) explicitly allowlists `string == "$crate"` as a valid non-raw identifier without an RPC round-trip; its resolution depends strictly on the `Span` hygiene handle (`def_site` vs `mixed_site` vs `call_site`) attached to the emitted `Ident`, which parent `rustc` evaluates identically via `HandleStore`. |
| **Client-side `Symbol` interner lifecycle** | All `Ident` / `Literal` construction in `proc-macro2` / `quote` / `syn`. | `bridge/symbol.rs:121-191` keeps a thread-local `INTERNER` whose `sym_base` increments on `Symbol::invalidate_all()` at entry and exit of every `run_client` (`client.rs:255,277`). Reusing a single worker thread across thousands of macro calls without leaking is safe for `Symbol` (the arena is replaced), **but** `sym_base` saturates at `u32::MAX` (`symbol.rs:184`, panicking in `checked_add` on overflow), and `rust-analyzer` notes (`proc-macro-srv/src/lib.rs:157-159`) that proc-macros themselves accumulate crate-local `thread_local!` caches unless spawned on fresh threads or recycled workers. |
| **Per-handle lifetime & `ts_drop` chatter** | Every `TokenStream` created/dropped by `proc-macro2` / `syn` / `quote`. | `client::TokenStream::drop` (`client.rs:21-25`) issues a synchronous `Methods::ts_drop` RPC per dropped stream. Over `socketpair(AF_UNIX)` (~3–10 µs/RTT), unbatched `ts_drop` calls add substantial syscall overhead; an OOP transport can safely batch/queue asynchronous `ts_drop` notifications (since `ts_drop` returns `()`) or drain them on the next non-drop RPC, though stock `client.rs` sends them synchronously. |

#### 2.2 `proc_macro::tracked::{env_var, path}` and `CARGO_MANIFEST_DIR`

- **`tracked::env_var` reads the child's OS environment, not parent `rustc`'s:** In `library/proc_macro/src/lib.rs:1925-1929`, `proc_macro::tracked::env_var(key)` executes:
  ```rust
  let value = env::var(key);
  BridgeMethods::track_env_var(key, value.as_deref().ok());
  value
  ```
  Parent `rustc`'s `track_env_var` (`proc_macro_server.rs:509-515`) does **not** look up `var` in parent's environment — it records whatever `(var, value)` tuple the client sends straight into `sess.env_depinfo`.
- **Two OOP failure modes (derived):**
  1. If the OOP worker is spawned under `env -i` without mirroring Cargo's build-time environment (`CARGO_MANIFEST_DIR`, `CARGO_PKG_VERSION*`, `CARGO_CRATE_NAME`, `CARGO_CFG_*`, `OUT_DIR`), any proc-macro calling `std::env::var("CARGO_MANIFEST_DIR")` or `tracked::env_var(...)` fails at runtime (note: `zerocopy-derive` uses `env!("CARGO_MANIFEST_DIR")` only in `#[cfg(test)]` `output_tests/mod.rs:84-88`, and `serde_derive` uses compile-time `env!("CARGO_PKG_VERSION_PATCH")` at `lib.rs:101`, so neither reads runtime `CARGO_MANIFEST_DIR` during normal expansion, whereas macros such as `sqlx`, `include_dir`, and `askama` do).
  2. Conversely, a compromised child can report a **forged** `(var, value)` or omit calling `tracked::path` altogether (`proc_macro_server.rs:517-519` only inserts voluntarily reported paths into `sess.file_depinfo`), poisoning incremental `.d` dependency files unless filesystem/env visibility is enforced by OS confinement (Landlock + explicit env allowlist) rather than voluntary callbacks.
- **Per-crate env isolation across pooled workers:** Because `std::env::set_var` is process-global and UB-prone in multithreaded Rust (requiring `unsafe` + a global `ENV_LOCK` mutex in `rust-analyzer`, `proc-macro-srv/src/lib.rs:320-362`), an OOP runner that isolates per-crate environments cleanly should spawn **one worker process per `rustc` invocation (or per `(dylib, env)` pair)** rather than mutating env vars in a shared multithreaded worker.

#### 2.3 Panic Payloads (`catch_unwind`) Across the RPC Bridge

- **Normal unwind path (`client.rs:251-273`, `panic_message.rs:7-70`):** `run_client` wraps the macro closure in `panic::catch_unwind` and converts `Box<dyn Any + Send>` into `PanicMessage::{StaticStr(&'static str), String(String), Unknown}` — serialized as `Option<String>` on the wire. Standard `panic!("...")` payloads from `zerocopy-derive` (`util.rs`, `derive/try_from_bytes.rs`) and `serde_derive` (`internals/ctxt.rs:64`: `panic!("forgot to check for errors")`) round-trip losslessly as `Some(String)` into `diagnostics::ProcMacro{,Derive,CustomAttribute}Panicked` (`rustc_expand/src/proc_macro.rs:50-56,79-86,184-191`). Non-string panic payloads become `PanicMessage::Unknown` (`None`).
- **`force_show_panics` & non-unwinding panics (`client.rs:225-241`):** `maybe_install_panic_hook` installs a global `Once` panic hook inside the child that suppresses stderr backtraces unless `force_show_panics` (`-Z proc-macro-backtrace`) is set or `!info.can_unwind()`. Note that if a worker process is reused across invocations with differing `force_show_panics` values, the `Once` closure permanently captures the **first** invocation's `force_show_panics` boolean (`client.rs:229-240`).
- **Hard crashes (`SIGSEGV`, `SIGABRT`, `panic=abort`, OOM, `seccomp` `SIGSYS`):** These bypass `catch_unwind` completely and terminate the child process, closing the `socketpair` (EOF). The parent OOP transport must translate unexpected EOF / non-zero `waitpid` status into a structured compiler diagnostic (`ProcMacroPanicked` with signal/exit info) rather than panicking `rustc` via `.expect("server died...")` or `.unwrap()` (as `MessagePipe` does in `server.rs:200,214,241`).
- **Server-side panic propagation (`server.rs:112-125`, `client.rs:128-132`):** If a server method inside `Dispatcher::dispatch` panics, `server.rs:119-124` catches it and returns `Err(PanicMessage)` to the client, which calls `panic::resume_unwind(e.into())` (`client.rs:132`). Notice that `server.rs:116` skips `catch_unwind` if `thread::panicking()` is already true (a legacy same-`std` workaround); in an OOP parent, `thread::panicking()` is false on the server loop, so server panics inside `call_method` are caught — except those occurring **outside** `call_method` (§3.1).

---

### 3. Security Bounds: What an OOP Proc-Macro Can Still Attack in Parent `rustc`

Basis: source (`rust-lang/rust@3ef0c22cd:library/proc_macro/src/bridge/{server.rs:100-128, rpc.rs:78-259, handle.rs:31-68}`, `compiler/rustc_expand/src/proc_macro_server.rs:93-105,367,433,620-676,862-869`) + derived.

Moving a proc-macro `.so` into a Landlock/seccomp-jailed child over `socketpair(AF_UNIX)` eliminates in-process memory corruption and ELF `.init_array` RCE inside `rustc`'s address space, **but leaves two major attack classes unless explicitly mitigated**:

#### 3.1 Protocol-Level Attacks Against Unhardened `Dispatcher::dispatch` (Parent `rustc` Compromise / DoS / Sandbox Escape)

| Attack Vector | Exact Vulnerable Code in `rustc 1.102 (3ef0c22cd)` | Impact Against Parent `rustc` | Required OOP Hardening |
|---|---|---|---|
| **1. Sandbox escape via `ApiTags::ts_expand_expr`** | `bridge/server.rs:104-125` + `proc_macro_server.rs:620-676` (`ast::ExprKind::IncludedBytes` at lines `655-659`, `ExprKind::Lit` at `646-654`). | **Critical:** `Dispatcher::dispatch` performs **zero feature-gate check** on `ApiTags::ts_expand_expr`. A jailed child can send `ts_from_str("include_bytes!(\"/etc/passwd\")")` or `ts_from_str("env!(\"SECRET\")")` followed by `ts_expand_expr`, causing **parent `rustc`** to read the file/env in parent's privilege context and return the bytes over the socket! | Reject `ApiTags::ts_expand_expr` by default (allowlist only when `-Z proc-macro-expand` / crate `#![feature(proc_macro_expand)]` is active) **and** confine parent `rustc` itself to workspace-only read access. |
| **2. Instant OOM abort via forged `Vec`/`str` length** | `bridge/rpc.rs:252-253` (`let len = usize::decode(r, s); let mut vec = Vec::with_capacity(len);`) and `rpc.rs:218-221` (`&r[..len]`). | **High (DoS / crash):** An 8-byte wire payload specifying `len = 1 << 50` triggers an immediate abort in Rust's global allocator (`handle_alloc_error`), killing parent `rustc` even inside `catch_unwind`. | Enforce frame size caps on the socket reader and validate `len <= r.len()` before allocating in a fallible OOP decoder. |
| **3. Uncaught parent ICE outside `catch_unwind`** | `bridge/server.rs:104` (`ApiTags::decode(&mut reader, &mut ())` runs **before** `catch_unwind` at `119`); `rpc.rs:84,112,170,185,221` (slice OOB, `unreachable!()`, `unwrap()`). | **High (DoS):** Sending an empty frame or invalid `ApiTags` byte `>= 30` panics parent `rustc` uncaught; forged `Handle` (`0` or unallocated `u32`) panics `OwnedStore::take`/`index` (`handle.rs:39,46`). | Replace panicking `Decode` with `Result<_, WireError>` checked before `server.$method`, and return a fatal expansion error + kill child on any protocol violation. |
| **4. Forged `ErrorGuaranteed` via `LitKind::ErrWithGuar`** | `proc_macro_server.rs:93-102` (`LitKind::ErrWithGuar => ErrorGuaranteed::unchecked_error_guaranteed()`). | **Medium (compiler soundness / ICE):** Child sends a `Literal` with `LitKind::ErrWithGuar` without emitting any diagnostic, violating `rustc`'s `ErrorGuaranteed` invariant (can trigger delayed-bug ICEs or bypass error checks). | Reject `LitKind::ErrWithGuar` on client->server decode unless parent `rustc` previously emitted it to the client. |
| **5. Exponential token-stream & handle exhaustion bomb** | `proc_macro_server.rs:595-597` (`ts_clone`), `699-709` (`ts_concat_streams`), `handle.rs:31-35` (`AtomicU32` counter). | **Medium (DoS):** 30 small RPCs executing `s = ts_concat_streams(Some(s.clone()), vec![s])` build $2^{30}$ tokens in parent RAM; flooding `Span` handles overflows `AtomicU32` (`handle.rs:33`). | Enforce per-expansion token-count, byte-size, handle-count, and RPC-count budgets inside the OOP server loop. |
| **6. Nested `ts_expand_expr` reentrance deadlock** | `bridge/server.rs:147-169` (`ALREADY_RUNNING_SAME_THREAD`) + `proc_macro_server.rs:635-639`. | **Medium (hang):** If `ts_expand_expr` invokes another proc-macro while the worker socket is blocked waiting for a reply, a single-threaded worker deadlocks. | Use one worker/socket per concurrent expansion (or reject nested `ts_expand_expr`). |

#### 3.2 Token-Level Attacks That Survive Any OOP Proc-Macro Sandbox

Because a proc-macro's legitimate output is an arbitrary `TokenStream` parsed directly into `rustc`'s AST (`rustc_expand/src/proc_macro.rs:127-148`), **no OS-level proc-macro sandbox (OOP `socketpair`, Landlock, seccomp, or Wasm) can prevent a malicious macro from emitting valid Rust source tokens that attack parent `rustc` or downstream binaries**:

- **Compile-time file disclosure via emitted macros/attributes:** Emitting `include_bytes!("/etc/passwd")`, `include_str!(...)`, or `#[path = "/path/to/file.rs"] mod m;` instructs **parent `rustc`** to read those paths during expansion/parsing (mitigated only by confining parent `rustc` itself with Landlock/mount-namespace read-only workspace rules).
- **Binary/linker code execution via unsafe attributes:** Emitting `#[unsafe(link_section = ".init_array")]`, `#[unsafe(no_mangle)]`, `#[unsafe(export_name = "...")]`, `#[link(name = "...")]`, `core::arch::global_asm!`, or arbitrary `unsafe { ... }` blocks injects malicious code into the compiled artifact (mitigated only by `#![forbid(unsafe_code)]`, downstream MIR/AST auditing, or formal verification of the post-expansion crate).
- **Compiler resource exhaustion:** Emitting deeply nested generics, recursive trait bounds, or massive `const` arrays can cause exponential type-checking / LLVM compile times in parent `rustc` (mitigated by parent compiler `RLIMIT_AS`/timeout quotas).

---

### 4. 12-Month Upstream Git Churn (`2025-11-11`..`2026-11-11`), Rebuild Economics, and `-Z wasm-proc-macros` Maturity

#### 4.1 12-Month Churn Comparison: 4-File OOP Seam vs. `rustc_public` vs. `rustc_middle::mir`

Basis: source / Git history (`gh api` on `rust-lang/rust` pinned at `3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, `since=2025-11-11T00:00:00Z`, `until=2026-11-11T23:59:59Z`).

| `rust-lang/rust` Path | Total Commits (12 mo) | Non-Merge Commits | Distinct Commit Days | Breaking / Seam-Touching vs. Mechanical Breakdown |
|---|---:|---:|---:|---|
| **`library/proc_macro/src/bridge/server.rs`** | **`19`** | `19` | `8` | Clustered in **3 bursts**: Jan–Feb 2026 (`16` commits: `with_api!` / `DispatcherTrait` removal / `MessagePipe` cleanup), May–Jun 2026 (`2` breaking commits: `d31c7316c65c` server-side handle counters + `67c485000093` untyped `Client`), Jun 12 (`1` mechanical import cleanup). **0 commits** in the last 5 months (`2026-06-13`..`2026-11-11`). |
| **`compiler/rustc_expand/src/proc_macro.rs`** | **`13`** | `13` | `9` | `4` seam-relevant commits (`8fa2f693bb56` incremental derive caching `2026-01-16`, `f601b29825f8` strategy inline `2026-02-13`, `67c485000093` untyped `Client` `2026-06-09`, `297c72a614ad` crate-dep cleanup `2026-09-05`); `9` mechanical (`diagnostics.rs` rename, rustfmt, clippy, profiling helper). |
| **`compiler/rustc_expand/src/proc_macro_server.rs`** | **`27`** | `24` | `22` | `6` protocol/server-trait changes (`2f4401947065`/`8a119c3145f3`/`bf1c3f6a14d4` Jan 2026 `Server` merge, `2199d07e2bff` `depinfo` move, `aceae2d1161f` `IdentKind`, `abcef063378f` `k#` forced keywords); `21` internal parser/diag/import refactors. (Notably, an OOP `socketpair` proxy over `Dispatcher::dispatch` does **not** need to patch `proc_macro_server.rs` unless adding wire hardening.) |
| **`compiler/rustc_metadata/src/creader.rs`** | **`53`** | `45` | `33` | Only **`14` of `53`** commits touched proc-macro/`CStore`/`CrateMetadata` code (notably `7edb1c086b5a` remove `ProcMacro` enum, `f80c17e5d3f4` extract `host_dylib.rs`, `b192a6ccba29` `-Z wasm-proc-macros` locator plumbing, `b588ef3b37d1` `cstore` crate split); `39` touched unrelated target-modifier/partial-mitigation/import code. |
| *Context: `compiler/rustc_metadata/src/host_dylib.rs`* | *`3`* | *`3`* | *`3`* | *Created `2026-06-10` (`f80c17e5d3f4`), only 2 tiny follow-ups since.* |
| *Context: `compiler/rustc_interface/src/{interface,passes}.rs`* | *`46` / `150`* | — | — | *High file churn (`passes.rs` touches every compiler pass), though `Config` struct fields (`interface.rs:318-375`) and `CStore::new` (`passes.rs:970-971`) are isolated 3–5 line insertion points.* |
| **Combined 4-File OOP Seam (unique commits)** | **`103`** | **`91`** | — | **~10–15 genuinely breaking seam changes over 12 months** (concentrated in 4 upstream PR waves). |
| **Comparator: `compiler/rustc_public`** | **`160`** | **`112`** | **`115`** | `1.55×` total commits / `3.5×`–`14×` more frequent active days than individual OOP-seam files (`4–26` commits every single month). |
| **Comparator: `compiler/rustc_middle/src/mir`** | **`234`** | **`165`** | **`126`** | `2.27×` total commits (`6–33` commits every month); continuous MIR representation churn. |

**Rebase cadence estimate (derived):** A ~100–150 LOC out-of-tree OOP proc-macro patch anchored on `bridge/server.rs`, `creader.rs`, `rustc_expand/src/proc_macro.rs`, and `rustc_interface/{interface,passes}.rs` experiences **lower API churn than `rustc_public` or `rustc_middle::mir`**, requiring roughly **1 trivial context rebase per monthly nightly bump and 1 substantive semantic adaptation every 2–4 months** (whenever upstream refactors `proc_macro::bridge::server`, `CStore`, or `-Z wasm-proc-macros`).

#### 4.2 Stage-1 / Stage-2 `rustc` Rebuild Resource Requirements & Reproducibility Cost

Basis: documentation (`rust-lang/rustc-dev-guide@00d8eb91:src/building/{prerequisites,how-to-build-and-run,bootstrapping/what-bootstrapping-does}.md`) + source (`rust-lang/rust@3ef0c22cd:{bootstrap.example.toml,src/ci/github-actions/jobs.yml}`).

While the **rebase** cost of a 4-file OOP patch is modest, **building, verifying, and distributing a patched `rustc` toolchain** dominates maintenance economics:

| Build Mode | Official Resource & Config Baseline (`rustc-dev-guide` / `jobs.yml` / `bootstrap.example.toml`) | Reproducibility & TCB Implications |
|---|---|---|
| **Stage-1 compiler + stage-1 `std` (`llvm.download-ci-llvm = true`)** | `prerequisites.md:18-40`: minimum **`>= 8 GB` RAM**, **`>= 30 GB` free disk**, **`30–60+ min`** on a moderately powerful workstation. Builds `stage0`->`stage1` `rustc` + `stage1` `std` (`how-to-build-and-run.md:218-223`), reusing upstream prebuilt CI LLVM (`bootstrap.example.toml:75`). | Fast iteration, **but** `stage1/bin/rustc` is compiled by the precompiled `stage0` beta compiler and links upstream binary CI `libLLVM.so` (cannot be independently rebuilt from source without building LLVM). |
| **Stage-2 self-hosted compiler (`--stage 2`, `build.full-bootstrap = false` default)** | Compiles `rustc` a second time using `stage1` `rustc` (`what-bootstrapping-does.md:236-249`, reusing `stage1` host `std` when not cross-compiling). Setting `build.full-bootstrap = true` (`bootstrap.example.toml:407`) forces full `stage2` library rebuilds. | Required for ABI/feature parity with release `rustc` and for building `rustc_private` tools against the patched compiler's own ABI. |
| **Full from-source reproducible release (`dist-x86_64-linux`, `llvm.download-ci-llvm = false`)** | Upstream `jobs.yml:46-100,175-321` provisions **`16`- to `32`-vCPU EC2 runners** (`*job-linux-x86-16c-ec2`, `*job-linux-x86-32c-ec2`) for `dist-x86_64-linux` / `dist-x86_64-linux-quick` (building LLVM from source + stage-1 + stage-2 + PGO/LTO). Requires `rust.remap-debuginfo = true` (`bootstrap.example.toml:868`) and pinned stage0/C++ toolchain to avoid host-path leaks in debuginfo. | Eliminates upstream binary LLVM trust, **but** shifts every nightly bump from a zero-build `rustup` tarball download to a multi-hour CI build + artifact-signing pipeline — making an out-of-tree `rustc` fork expensive unless justified by immediate threat-model requirements that cannot wait for upstream `-Z wasm-proc-macros`. |

#### 4.3 Upstream `-Z wasm-proc-macros` Maturity Status (`rustc 1.102`, Observed `2026-12-11`)

Basis: source (`rust-lang/rust@3ef0c22cd:compiler/rustc_metadata/src/{creader.rs:696-709,791-798, locator.rs:363-369}`) + upstream governance/PR records (`rust-lang/compiler-team#1017`, `rust-lang/rust#160389`, `#160854`, `#160975`, `#160981`, `#157590`, `#157709`).

- **Governance status:** MCP 1017 (*"Wasm proc macro support"*, `rust-lang/compiler-team#1017`, closed/approved `2026-09-10`) targets replacing `-Z dual-proc-macros` and enabling sounder proc-macro caching (`-Z cache-proc-macros`) via Wasm execution. Its tracking issue `rust-lang/rust#160389` (opened `2026-08-02`) remains **`open`** and labeled **`S-tracking-unimplemented`** with `0` progress comments through `2026-12-11`.
- **Merged plumbing (in `rustc 1.102.0-nightly 3ef0c22cd`):** Only 3 incremental plumbing PRs have landed:
  1. `#160854` (merged `2026-08-12`): added `-Z wasm-proc-macros` CLI option.
  2. `#160975` (merged `2026-08-13`): removed `target` argument from `get_proc_macros`.
  3. `#160981` (merged `2026-08-21`): partially supported building and locating `wasm32-wasip2` proc-macro artifacts in `locator.rs`/`creader.rs` — **still unconditionally falling through to `host_dylib::dlsym_proc_macros` (`dlopen`) at `creader.rs:706`**.
  *(Plus preparatory PRs `#157711` extracting `host_dylib.rs` and `#158242` fixing wasm crate metadata linking, both merged `2026-06-22`.)*
- **Competing unmerged runtime PRs (both `open`, `S-waiting-on-author`):**
  1. **`rust-lang/rust#157590`** (*"Implement support for proc macros on `wasm32-wasip2`"*, opened `2026-06-08`, last updated `2026-08-10`): uses `wasmtime` + `wasm32-wasip2` Component Model + WIT. Blocked on: (a) `wasi-sdk` sysroot download / compiletest strategy, (b) duplicating the entire `proc_macro` ABI into WIT (causing `Span: Copy` resource leaks unless lowered to `u32` handles like the existing bridge), and (c) pinning an old `wasmtime` due to `cc` dependency constraints.
  2. **`rust-lang/rust#157709`** (*"Implement wasm proc-macros using `wasmi`"*, opened `2026-06-10`, last updated `2026-09-16`): uses pure-Rust `wasmi` interpreter + `wasm32-wasip1` (or `wasm32-unknown-unknown` to avoid the `wasi-sdk` <-> `rustc` bootstrap cycle) and avoids WIT duplication while supporting every host architecture `rustc` targets, with a planned future migration to `wasmtime`.
- **Operational conclusion (derived):** As of `2026-12-11`, `-Z wasm-proc-macros` is **early-stage and non-functional** in nightly `rustc`; neither the Wasm engine (`wasmi` vs. `wasmtime`), WASI target (`wasip1` vs. `wasip2` vs. `unknown-unknown`), nor `wasi-sdk` bootstrap story is settled. Systems requiring immediate proc-macro OS isolation cannot rely on `-Z wasm-proc-macros` today.

## Boundaries

- **Live patched-`rustc` execution and `socketpair` latency benchmark (`not examined`):** All OOP protocol edge cases, wire-protocol vulnerabilities, and rebase cadence estimates are derived from primary source inspection of `rust-lang/rust@3ef0c22cd`, `rust-lang/rust-analyzer@271bcc0ad9d8`, `zerocopy-derive`, and `serde_derive`; an actual patched `rustc` binary was not compiled or benchmarked end-to-end.
- **Third-party proc-macro crates beyond `zerocopy-derive` and `serde_derive` (`not examined` directly):** Crates that intentionally perform build-time filesystem or network I/O (`sqlx`, `include_dir`, `prost-build`, `askama`) require explicit read-only Landlock path allowlists or brokered RPCs beyond the minimal env/cwd contract needed by pure token-transforming derives like `zerocopy-derive` and `serde_derive`.
- **Upstream `rust-lang/rust` commits after `2026-11-11` (`not examined` except MCP 1017 issue/PR states checked `2026-12-11`):** Churn statistics strictly measure the 12-month window `2025-11-11T00:00:00Z`..`2026-11-11T23:59:59Z` anchored at `3ef0c22cd`.
- **Non-Linux OS sandboxing (`known not to apply` to Landlock/seccomp specifics):** Protocol-level hardening (§3.1) and token-level limits (§3.2) apply on all host OSes, while Landlock/seccomp-bpf confinement mechanics are Linux-specific.

## Evidence

All source inspections, Git history queries, and issue/PR checks were acquired on `2026-12-11`:

1. **`rust-lang/rust@3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`** (`source`; `library/proc_macro/src/bridge/server.rs` verified byte-for-byte identical at `10,509 B` against local `rustc 1.102.0-nightly` `rust-src`):
   - `library/proc_macro/src/bridge/mod.rs:33-82,119-145,459-470` (`with_api!`, `BridgeConfig`, `ExpnGlobals`).
   - `library/proc_macro/src/bridge/server.rs:15-64,90-223,253-314` (`HandleStore`, `Dispatcher::dispatch`, `ApiTags::decode` outside `catch_unwind`, `ALREADY_RUNNING_SAME_THREAD`, `MessagePipe`).
   - `library/proc_macro/src/bridge/client.rs:21-25,90-102,113-138,225-279` (`Drop` -> `ts_drop`, `maybe_install_panic_hook` `Once`, `run_client` `Symbol::invalidate_all`).
   - `library/proc_macro/src/bridge/rpc.rs:78-87,164-187,215-259` (panicking `Decode`, unbounded `Vec::with_capacity(len)`).
   - `library/proc_macro/src/bridge/handle.rs:15-69` (`OwnedStore::alloc`/`take`/`index`, `InternedStore`).
   - `library/proc_macro/src/bridge/panic_message.rs:7-71` (`PanicMessage` lossy coercion).
   - `library/proc_macro/src/bridge/symbol.rs:34-83,121-191` (`$crate` fast-path, `INTERNER`, `sym_base` saturation).
   - `library/proc_macro/src/lib.rs:325-329,636-751,1912-1938` (`expand_expr`, `Span` stability/methods, client-side `tracked::{env_var, path}`).
   - `compiler/rustc_expand/src/proc_macro.rs:16-205`, `compiler/rustc_expand/src/proc_macro_server.rs:93-105,367,433,509-519,581-589,620-676,718-869`.
   - `compiler/rustc_metadata/src/{creader.rs,host_dylib.rs,locator.rs}`; `bootstrap.example.toml:28,75,407,636,868`; `src/ci/github-actions/jobs.yml:12-100,175-321`.
   - 12-month GitHub Commits API queries (`since=2025-11-11T00:00:00Z&until=2026-11-11T23:59:59Z`) and GitHub Issues/PRs `#160389`, `#160854`, `#160975`, `#160981`, `#157590`, `#157709`, `#157711`, `#158242`, plus `rust-lang/compiler-team#1017`.
2. **`rust-lang/rust-analyzer@271bcc0ad9d89541511fbd9288e8a613b53bafc5`** (`source`):
   - `crates/proc-macro-srv/src/lib.rs:98-109,150-209,310-389` (`ProcMacroClientInterface`, `EXPANDER_STACK_SIZE`, `ENV_LOCK`/`EnvChange`).
   - `crates/proc-macro-srv/src/server_impl/rust_analyzer_span.rs:34-288` (`RaSpanServer`, stubbed `emit_diagnostic`/`ts_expand_expr`/`span_recover_proc_macro_span`).
   - `crates/proc-macro-api/src/bidirectional_protocol/msg.rs:18-203` (`SubRequest`/`SubResponse`, `postcard`).
3. **`google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`** (`source`): `zerocopy-derive/src/{lib.rs:34,90,161,206, util.rs:184,216,228, repr.rs:407-410, derive/project.rs:170,250, derive/try_from_bytes.rs:27,137, output_tests/mod.rs:84-88}`.
4. **`serde-rs/serde@0233d417233589e5429d6235cacdb93d738d543a`** (`source`): `serde_derive/src/{lib.rs:101-125, internals/ctxt.rs:64, internals/attr.rs:1042,1211,1228, internals/respan.rs}`.
5. **`rust-lang/rustc-dev-guide@00d8eb91ab16098af51f0c2aa38e6d0cd065e4d5`** (`documentation`): `src/building/{prerequisites.md:18-50, how-to-build-and-run.md:15-240, bootstrapping/what-bootstrapping-does.md:145-269,400-431}`.
6. **Preserved revalidation script:** [`support/audit_rustc_oop_bridge_and_churn.py`](support/audit_rustc_oop_bridge_and_churn.py).

## Revalidation

Run the packaged script offline against local `rust-src` (or pass `--live` to re-verify remote `rust-lang/rust` wire-protocol hazards, 12-month churn counts, and MCP 1017 PR states; optionally pass `--rev <new_sha>` on newer nightlies):

```bash
python3 -B reports/rustc-1102-oop-proc-macro-dispatcher-economics-and-wasm-maturity/support/audit_rustc_oop_bridge_and_churn.py
python3 -B reports/rustc-1102-oop-proc-macro-dispatcher-economics-and-wasm-maturity/support/audit_rustc_oop_bridge_and_churn.py --live
```

Expected: exits `0`, confirms all wire-protocol hazard anchors (`ApiTags::decode` outside `catch_unwind`, `Vec::with_capacity(len)`, `ErrorGuaranteed::unchecked_error_guaranteed()`, `ast::ExprKind::IncludedBytes` in `ts_expand_expr`, client-side `env::var` in `tracked::env_var`), prints the exact 12-month commit counts, and reports live states of `#160389`, `#157590`, and `#157709`.
