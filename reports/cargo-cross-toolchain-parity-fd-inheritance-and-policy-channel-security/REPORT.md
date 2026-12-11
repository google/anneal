# Cross-Toolchain Nightly-Capture vs. Stable-Shipping Parity on `zerocopy`, Linux FD Inheritance Through Cargo, and Tamper-Proof Wrapper Channels

## Summary

1. **Comparing nightly `rustc 1.102.0-nightly` against stable `rustc 1.100.0` exposes structural parity boundaries that `RUSTC_BOOTSTRAP=-1` cannot erase—and `RUSTC_BOOTSTRAP=-1` breaks real `google/zerocopy` builds in two distinct ways:**
   - **On unmodified `google/zerocopy@d633d6be` (`--features __internal_use_only_features_that_work_on_stable`), `zerocopy/build.rs` emits identical `cargo:rustc-cfg` sets (`[]`, `33` `check-cfg` lines, `0` `OUT_DIR` files) on `1.102.0-nightly` and `1.100.0` solely because `zerocopy`'s highest version threshold is `1.100.0` (`no-zerocopy-allocator-api-1-100-0 = "1.100.0"`), whereas `1.99.1` diverges (`cargo:rustc-cfg=no_zerocopy_allocator_api_1_100_0`) and any crate with a gate in `(1.100, 1.102]` diverges even under `RUSTC_BOOTSTRAP=-1`.**
   - **Inside `zerocopy`'s own dependency graph, `proc-macro2/build.rs` diverges between `1.102.0-nightly` (`proc_macro_span` + `wrap_proc_macro`) and `1.100.0` (`wrap_proc_macro` only), and `RUSTC_BOOTSTRAP=-1` breaks `zerocopy` under both `cargo 1.102.0-nightly` (`rc=101`, rejecting Cargo's own `-Z embed-metadata=no` on `unicode-ident`) and `cargo 1.100.0 + RUSTC=nightly-1.102` (`rc=101`, `proc-macro2` sees `1.102.0-nightly` in `rustc --version`, emits `cargo:rustc-cfg=proc_macro_span`, and hits `E0554` on `#![feature(proc_macro_span)]`).**
   - **`rustversion` and `autocfg` parse `rustc --version` (`rustc 1.102.0-nightly`), which `RUSTC_BOOTSTRAP=-1` does not alter:** Under `cargo 1.100.0 + RUSTC=nightly-1.102 + RUSTC_BOOTSTRAP=-1`, `autocfg::probe_raw("#![feature(...)]")` flips from `true` to `false`, yet `rustversion::nightly` stays `true`, `rustversion::stable` stays `false`, `rustversion::since(1.101)` stays `true`, and `autocfg::probe_rustc_version(1, 101)` stays `true` (all inverted relative to `stable 1.100.0`).
   - **Stock stable `1.100.0` ships no `rustc-dev` (`librustc_driver*` absent from sysroot):** `RUSTC_BOOTSTRAP=1 rustc +1.100.0` fails with `E0463: can't find crate for rustc_driver`, precluding `#![feature(rustc_private)]` MIR capture directly on stock stable toolchains.
   - **`#[repr(Rust)]` layouts coincide by default between `1.102.0-nightly` and `1.100.0` across all `8` tested real `zerocopy` and synthetic types, yet remain non-ABI-guaranteed** (`-Z randomize-layout -Z layout-seed=12345` shifts `MixedRust` from `16 B` to `32 B`, `NestedRust` from `24 B` to `40 B`, and `NicheEnum` from `8 B` to `12 B`), while `rustc --print=cfg` exposes `ub_checks` and `overflow_checks` only on nightly (`dev`) and omits both on stable and under `RUSTC_BOOTSTRAP=-1`.
   - **Verification-environment fingerprinting is trivial unless both wrapper env vars and toolchain identity are hidden:** Inspecting `option_env!("RUSTC_WRAPPER")`, `build.rs` `env::var_os("RUSTC_WRAPPER")`, or `rustc --version` containing `"nightly"` cleanly bifurcates compiled behavior between verified and unwrapped stable-shipping builds.
2. **Cargo (`1.100.0` and `1.102.0-nightly`) preserves all inherited non-`O_CLOEXEC` file descriptors (`fd >= 3`) and parent environment variables into `RUSTC_WRAPPER`, `build.rs`, AND `rustc` (including `proc-macro`s), allowing untrusted `build.rs` and `proc-macro` code to forge verdicts over inherited `socketpair`s:**
   - Across both `cargo 1.100.0` and `cargo 1.102.0-nightly`, `build.rs` and `proc-macro` both read `PROBE_SECRET` and an inherited sealed `memfd`, fail with **`EPERM` (`errno 1`)** when attempting to write to the sealed `memfd` (`F_SEAL_SEAL|F_SEAL_SHRINK|F_SEAL_GROW|F_SEAL_WRITE`), and **succeed in writing `FORGED_FROM_BUILD_RS` / `FORGED_FROM_PROC_MACRO` directly into an inherited `socketpair(AF_UNIX)`**, arriving at the parent indistinguishable from `LEGIT_FROM_WRAPPER`.
   - Comparing mitigations: (a) **sealed `memfd` (`EPERM`) and `bwrap --ro-bind` (`EROFS`)** make parent -> wrapper policy strictly tamper-proof even though `build.rs` can read it (hence policy channels must never carry secrets); (b) **`AF_UNIX` `SO_PEERCRED` + `/proc/<pid>/exe`** (with kernel `SO_PEERPIDFD` supported on Linux `7.1.6`) rejects `build.rs` (`build_script_build`) and out-of-process `rustc` (`rustc`), **but is bypassed when an in-process `rustc_private` driver loads a `proc-macro` `.so` in the same PID (`exe_basename="inproc_driver"`, `accepted: true`)**; (c) **Hybrid Two-Phase separation** excludes all verdict FDs and secrets from Phase 1 (Cargo + `build.rs` see `NO_FD`/`UNSET`) and opens a private `socketpair` only for Phase 2 direct replay (closing and scrubbing `VERDICT_FD` before execing `rustc` when out-of-process, yielding `phase2_socketpair_received == ["LEGIT_FROM_WRAPPER"]`).

## Applicability

- **Observed toolchains and host (`2026-12-11`, Linux `x86_64`, `x86_64-unknown-linux-gnu`, kernel `7.1.6`, `bubblewrap 0.12.0`):**
  - Nightly: `rustc 1.102.0-nightly` (`739adecd444342128b4ef32cbbd8352856cb1651`, `LLVM 23.1.6`, with `rustc-dev`) + `cargo 1.102.0-nightly` (`ae8f06eb41b8c4a534d0f280f1b9d287f45ead73`).
  - Stable: `rustc 1.100.0` (`0ef1bc386059596dada8fb65b50425aab2ea637a`, `LLVM 23.1.5`) + `cargo 1.100.0` (`3acc79c0c841844675bc53a605922dbfc441e750`).
  - Boundary-control stable: `rustc 1.99.1` (`58cf8f9c35b355199727627d07ae34a4e2846d67`, `LLVM 23.1.1`) for testing below `zerocopy`'s `1.100.0` build-script gate.
  - Real crate workload: unmodified `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47` (`zerocopy 0.8.66`, offline vendored dependencies including `proc-macro2`, `autocfg`, and `rustversion`).
- **Version-shared vs. version-specific behavior:**
  - Identical across `cargo 1.100.0` and `cargo 1.102.0-nightly`: non-`O_CLOEXEC` FD inheritance into `RUSTC_WRAPPER`, `build.rs`, and `rustc`/`proc-macro`; sealed `memfd` `EPERM` write rejection; inherited `socketpair` forgery by `build.rs` and `proc-macro`.
  - Toolchain-specific: `cargo 1.102.0-nightly` emits `-Z embed-metadata=no` on host library builds (causing `RUSTC_BOOTSTRAP=-1` to fail immediately on `unicode-ident`), whereas `cargo 1.100.0` does not emit `-Z embed-metadata=no`; `rustc 1.102.0-nightly` exposes `ub_checks` and `overflow_checks` in `--print=cfg` (`dev`), whereas `rustc 1.100.0` and `rustc 1.102.0-nightly` with `RUSTC_BOOTSTRAP=-1` omit both.

## Findings

### 1. Cross-Toolchain Parity Census on Real `google/zerocopy`

Basis: execution (`support/probe_cross_toolchain_parity_and_fd_channels.py`, `google/zerocopy@d633d6be`).

#### A. `zerocopy/build.rs`, `proc-macro2/build.rs`, and `RUSTC_BOOTSTRAP=-1` Double Failure

| Configuration | `cargo check` `rc` | `zerocopy/build.rs` `rustc-cfg` | `zerocopy` `OUT_DIR` Files | `proc-macro2/build.rs` `rustc-cfg` | Failure / Mechanism |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `cargo 1.102-nightly` + `rustc 1.102-nightly` (`--features ...stable`) | `0` | `[]` (`33` `check-cfg`) | `[]` | `proc_macro_span`, `wrap_proc_macro` | Succeeds; `proc-macro2` enables nightly `proc_macro_span` |
| `cargo 1.102-nightly` + `rustc 1.102-nightly` + `RUSTC_BOOTSTRAP=-1` | **`101`** | *(did not run)* | `[]` | *(did not run)* | **`error: the option 'Z' is only accepted on the nightly compiler`** on `unicode-ident` (Cargo `1.102` injects `-Z embed-metadata=no` on host libs) |
| `cargo 1.100.0` + `RUSTC=nightly-1.102` + `RUSTC_BOOTSTRAP=-1` (`--features ...stable`) | **`101`** | `[]` (`33` `check-cfg`) | `[]` | `proc_macro_span`, `wrap_proc_macro` | **`error[E0554]: #![feature] may not be used on the nightly release channel`** in `proc-macro2/src/lib.rs:90` (`proc-macro2/build.rs` parsed `1.102.0-nightly` from `rustc --version` and enabled `proc_macro_span`, which `RUSTC_BOOTSTRAP=-1` then rejects) |
| `cargo 1.100.0` + `RUSTC=nightly-1.102` + `RUSTC_BOOTSTRAP=-1` (`--no-default-features`) | `0` | `[]` (`33` `check-cfg`) | `[]` | *(not built)* | Succeeds when `proc-macro2` is excluded |
| `cargo 1.100.0` + `rustc 1.100.0` (`--features ...stable`) | `0` | `[]` (`33` `check-cfg`) | `[]` | `wrap_proc_macro` only | Succeeds; `proc_macro_span` absent |
| `cargo 1.99.1` + `rustc 1.99.1` (`--features ...stable`) | `0` | **`no_zerocopy_allocator_api_1_100_0`** (`33` `check-cfg`) | `[]` | `wrap_proc_macro` only | Diverges from `1.100.0`/`1.102.0-nightly` because `1.99.1 < 1.100.0` |

**Exact conditions for `build.rs` parity vs. divergence:**
- `zerocopy/build.rs` parses `rustc --version` (`major.minor.patch`) and emits `cargo:rustc-cfg=<name>` whenever `rustc_version < threshold` from `[package.metadata.build-rs]`. On `google/zerocopy@d633d6be`, the highest threshold is `no-zerocopy-allocator-api-1-100-0 = "1.100.0"`, so `1.100.0` and `1.102.0-nightly` happen to produce the same empty `rustc-cfg` set for `zerocopy` itself (`[]`), while **any** crate whose version gate falls in `(shipping_minor, capture_minor]` (demonstrated with a `1.101.0` gate: `no_api_1_101=false` on `1.102.0-nightly` both with and without `RUSTC_BOOTSTRAP=-1`, vs. `no_api_1_101=true` on `1.100.0`) or any dependency checking channel/minor version (`proc-macro2`, `rustversion`, `autocfg`) diverges unconditionally.

#### B. `autocfg`, `rustversion`, `rustc --print=cfg`, and `#[repr(Rust)]` Layouts

- **Vendored `autocfg` & `rustversion` (from `zerocopy/vendor/`):**

| Toolchain Configuration | `cargo build` `rc` | `rustversion::nightly` | `rustversion::stable` | `rustversion::since(1.101)` | `autocfg::probe_rustc_version(1,101)` | `autocfg::probe_raw("#![feature(...)]")` |
| :--- | ---: | :--- | :--- | :--- | :--- | :--- |
| `nightly 1.102.0` default | `0` | `nightly` (`true`) | `false` | `true` | `true` | `true` |
| `cargo 1.102-nightly` + `RUSTC_BOOTSTRAP=-1` | **`101`** | *(failed on `-Z`)* | — | — | — | — |
| `cargo 1.100.0` + `RUSTC=nightly-1.102` + `RUSTC_BOOTSTRAP=-1` | `0` | **`nightly` (`true`)** | **`false`** | **`true`** | **`true`** | `false` |
| `stable 1.100.0` | `0` | `not_nightly` (`false`) | `true` | `false` | `false` | `false` |

- **`ub_checks` / `overflow_checks` / `debug_assertions` (`rustc --print=cfg`):**
  - `nightly 1.102.0` `dev` (`-C debug-assertions=on -C overflow-checks=on`): `["debug_assertions", "overflow_checks", "ub_checks"]`; `release` (`-C opt-level=3 -C debug-assertions=off -C overflow-checks=off`): `[]`.
  - `nightly 1.102.0` + `RUSTC_BOOTSTRAP=-1` and `stable 1.100.0`: `["debug_assertions"]` in `dev`, `[]` in `release` (`cfg(ub_checks)` and `cfg(overflow_checks)` are unstable `E0658` on stable and hidden by `RUSTC_BOOTSTRAP=-1`, even when compiler-internal overflow/UB checks remain governed by `-C`).
- **`#[repr(Rust)]` layout census (`size_of`, `align_of`, `offset_of!`):**
  - Across `nightly 1.102.0` and `stable 1.100.0` (default layout algorithm), all `8` tested types matched identically: `MixedRust { a: u8, b: u64, c: u16, d: bool, e: u32 }` (`sz=16, al=8, off=[14,0,12,15,8]`), `NestedRust { flag: bool, inner: MixedRust, tail: u8 }` (`sz=24, al=8, off=[17,0,16]`), `NicheEnum` (`sz=8, al=4`), `zerocopy::Unalign<u64>` (`sz=8, al=1`), `zerocopy::Ref<&[u8], MixedRust>` (`sz=24, al=8`), `zerocopy::SizeError<&[u8], u64>` (`sz=16, al=8`), `zerocopy::CastError<&[u8], u64>` (`sz=24, al=8`), and `zerocopy::ValidityError<&[u8], bool>` (`sz=16, al=8`).
  - Passing `-Z randomize-layout -Z layout-seed=12345` on `nightly 1.102.0` changed `MixedRust` to `sz=32, al=8, off=[8,16,0,24,4]`, `NestedRust` to `sz=40, al=8, off=[32,0,33]`, and `NicheEnum` to `sz=12, al=4` (while `zerocopy` wrappers with `#[repr(transparent)]` / pointer-sized fields stayed unchanged), empirically confirming that `#[repr(Rust)]` layout parity between two compiler revisions is coincidental rather than an ABI contract.

#### C. Verification-Environment Fingerprinting and Absence of `rustc-dev` on Stock Stable

- **Fingerprinting / `#[cfg]` bifurcation:** A crate inspecting `option_env!("RUSTC_WRAPPER")`, `build.rs` `env::var_os("RUSTC_WRAPPER")`, and `rustc --version` containing `"nightly"` produced:
  - `nightly_with_wrapper`: `branch=VERIFIED_BRANCH|opt_wrap=true|cfg_wrap=true|cfg_nightly=true`
  - `nightly_boot_neg1_no_wrapper`: `branch=VERIFIED_BRANCH|opt_wrap=false|cfg_wrap=false|cfg_nightly=true`
  - `stable_with_wrapper`: `branch=VERIFIED_BRANCH|opt_wrap=true|cfg_wrap=true|cfg_nightly=false`
  - `stable_unwrapped_shipping`: `branch=SHIPPED_BRANCH|opt_wrap=false|cfg_wrap=false|cfg_nightly=false`
- **Stock stable `1.100.0` lacks `rustc-dev`:** Inspecting `<sysroot>/lib/rustlib/x86_64-unknown-linux-gnu/lib/` finds `0` `librustc_driver*` files in `1.100.0` (versus `3` in `1.102.0-nightly`: `librustc_driver-*.rmeta`, `librustc_driver-*.so`, `librustc_driver_impl-*.rmeta`). Compiling `#![feature(rustc_private)] extern crate rustc_driver;` with `RUSTC_BOOTSTRAP=1 rustc +1.100.0` fails (`rc=1`, `error[E0463]: can't find crate for rustc_driver`), whereas `rustc +nightly-2026-11-25` succeeds (`rc=0`).

### 2. Linux FD Inheritance and Verdict Forgery Through Cargo (`1.100.0` and `1.102.0-nightly`)

Basis: execution (`support/probe_cross_toolchain_parity_and_fd_channels.py`).

When a parent process creates (a) a sealed `memfd_create("policy_memfd", MFD_ALLOW_SEALING)` sealed with `F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE` (`O_CLOEXEC` cleared), (b) an anonymous `socketpair(AF_UNIX, SOCK_STREAM)` (`O_CLOEXEC` cleared on child end), and (c) `PROBE_SECRET=xyz_secret_token`, then spawns `cargo check` with `RUSTC_WRAPPER`, `build.rs`, and a `proc-macro`:

| Cargo Version & Wrapper Mode | `build.rs` Observations | `proc-macro` Observations | Lines Received by Parent on `socketpair` |
| :--- | :--- | :--- | :--- |
| `cargo 1.100.0` (wrapper keeps `VERDICT_FD`) | Reads `PROBE_SECRET`, reads `POLICY_FD`, write to sealed `memfd` fails **`ERRNO:1` (`EPERM`)**, **writes `FORGED_FROM_BUILD_RS`** | Reads `PROBE_SECRET`, reads `POLICY_FD`, write to sealed `memfd` fails **`ERRNO:1` (`EPERM`)**, **writes `FORGED_FROM_PROC_MACRO`** | `["FORGED_FROM_BUILD_RS", "LEGIT_FROM_WRAPPER", "FORGED_FROM_PROC_MACRO"]` |
| `cargo 1.100.0` (wrapper closes `VERDICT_FD` before `exec(rustc)`) | Same as above (**still writes `FORGED_FROM_BUILD_RS`**) | `VERDICT_FD` write fails **`ERRNO:9` (`EBADF`)** | `["FORGED_FROM_BUILD_RS", "LEGIT_FROM_WRAPPER"]` |
| `cargo 1.102.0-nightly` (wrapper keeps `VERDICT_FD`) | Identical to `1.100.0` | Identical to `1.100.0` | `["FORGED_FROM_BUILD_RS", "LEGIT_FROM_WRAPPER", "FORGED_FROM_PROC_MACRO"]` |
| `cargo 1.102.0-nightly` (wrapper closes `VERDICT_FD` before `exec(rustc)`) | Identical to `1.100.0` | `VERDICT_FD` write fails **`ERRNO:9` (`EBADF`)** | `["FORGED_FROM_BUILD_RS", "LEGIT_FROM_WRAPPER"]` |

Cargo does **not** close inherited non-`O_CLOEXEC` file descriptors (`fd >= 3`) when spawning `build.rs`, `RUSTC_WRAPPER`, or `rustc`. Consequently, passing a writable verdict FD or shared secret to Cargo allows any untrusted `build.rs` (and any `proc-macro` if the wrapper does not close the FD or runs `rustc_driver` in-process) to inject arbitrary forged verdicts directly into the parent's receiver.

### 3. Tamper-Proof Channel Mitigation Comparison

Basis: execution (`support/probe_cross_toolchain_parity_and_fd_channels.py`, Linux kernel `7.1.6`, `bwrap 0.12.0`).

| Mitigation Mechanism | Direction | Blocks `build.rs` Tampering? | Blocks Out-of-Process `proc-macro`? | Blocks In-Process `rustc_driver` `proc-macro`? | Observed Kernel / Runtime Behavior & Caveats |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Sealed `memfd` (`F_SEAL_SEAL\|WRITE\|SHRINK\|GROW`)** | Parent -> wrapper (policy) | **Yes (`ERRNO:1` `EPERM`)** | **Yes (`EPERM`)** | **Yes (`EPERM`)** | Readable by `build.rs` and `proc-macro` (integrity only, no confidentiality; never place secrets or signing keys in policy). |
| **`bwrap --ro-bind` policy file** | Parent -> wrapper (policy) | **Yes (`ERRNO:30` `EROFS`)** | **Yes (`EROFS`)** | **Yes (`EROFS`)** | Same integrity-only model without relying on FD inheritance; readable inside sandbox. |
| **`AF_UNIX` `SO_PEERCRED` + `/proc/<pid>/exe`** (kernel `SO_PEERPIDFD` supported: `true`) | Wrapper -> parent (verdict) | **Yes** (`exe_basename="build_script_build"`, `accepted=false`) | **Yes** (`exe_basename="rustc"`, `accepted=false`) | **No** (`FORGED_FROM_PROC_MACRO` shares PID and `exe_basename="inproc_driver"`, **`accepted=true`**) | Fails against in-process `rustc_private` drivers because `rustc_expand` `dlopen`s proc-macros in the driver's own OS PID; also vulnerable if untrusted `build.rs` directly `exec`s the wrapper binary with crafted args, and subject to PID-reuse TOCTOU unless `SO_PEERPIDFD` (`Linux >= 6.5`) pins the peer process. |
| **Hybrid Two-Phase separation** (Phase 1 Cargo gets zero FDs/secrets; Phase 2 direct replay gets private `socketpair` + wrapper closes & scrubs `VERDICT_FD`) | Both | **Yes** (`build.rs` never runs in Phase 2; Phase 1 log: `NO_FD`/`UNSET`) | **Yes** (`phase2_socketpair_received == ["LEGIT_FROM_WRAPPER"]`, `proc-macro` sees `NO_FD`) | **No** if Phase 2 runs `rustc_driver` in-process with the same `proc-macro` `.so` | Completely eliminates Cargo and `build.rs` from the Phase 2 TCB; isolating untrusted proc-macros from an in-process `rustc_private` verifier requires a separate trust boundary (e.g., sandboxing or separating proc-macro execution from verdict emission). |

Note on FD number reuse: if an out-of-process wrapper calls `close(verdict_fd)` without also removing `VERDICT_FD` from the child environment, `rustc` may open a new file on the freed descriptor number, causing a malicious `proc-macro` to write to that unrelated FD; closing the FD **and** unsetting `VERDICT_FD` before `exec` prevents both forgery and FD-reuse corruption.

## Boundaries

- **Not examined:**
  - Non-Linux operating systems (`macOS` `F_NOCACHE`/sandbox, Windows handle inheritance / `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`).
  - `SO_PEERPIDFD` (`pidfd` -> `/proc/self/fdinfo/<pidfd>` or `pidfd_send_signal` liveness check) full race-free server protocol beyond verifying kernel `getsockopt(SO_PEERPIDFD)` support (`true` on Linux `7.1.6`).
  - Full `zerocopy` `simd-nightly` / `float-nightly` features (which intentionally require nightly and do not compile on stable `1.100.0`).
  - Custom-built stable `rustc` toolchains compiled from source with `rustc-dev` enabled (only stock rustup-distributed `1.100.0` was tested).
- **Known not to apply:**
  - Setting `RUSTC_BOOTSTRAP=-1` on `cargo 1.102.0-nightly` cannot run real `zerocopy` or any crate with host library dependencies because `cargo 1.102.0-nightly` passes `-Z embed-metadata=no` to `rustc`; even pairing `cargo 1.100.0` with `RUSTC=nightly-1.102` and `RUSTC_BOOTSTRAP=-1` fails on `proc-macro2` (`E0554`).
  - `SO_PEERCRED` + `/proc/<pid>/exe` cannot distinguish an in-process `rustc_private` driver from a `proc-macro` `.so` loaded into that same process.
- **Unknown:**
  - Whether future `proc-macro2` releases will probe `#![feature(proc_macro_span)]` compilation rather than `rustc --version` before emitting `cargo:rustc-cfg=proc_macro_span` under `RUSTC_BOOTSTRAP=-1`.

## Evidence

- Parameterized standalone probe script preserved in `support/`:
  - [`support/probe_cross_toolchain_parity_and_fd_channels.py`](support/probe_cross_toolchain_parity_and_fd_channels.py): reproduces all cross-toolchain parity checks on unmodified `google/zerocopy`, `RUSTC_BOOTSTRAP=-1` failures, `rustc --print=cfg`, `#[repr(Rust)]` layout comparisons + `-Z randomize-layout`, vendored `autocfg`/`rustversion`, `1.101.0` threshold divergence, verification fingerprinting, stock stable `rustc-dev` absence (`E0463`), Cargo FD inheritance (`memfd_create` + `socketpair`) on `1.100.0` and `1.102.0-nightly`, and all three mitigation comparisons (`bwrap --ro-bind`, `SO_PEERCRED` out-of-process vs. in-process `rustc_driver`, and Hybrid Two-Phase).
- All measurements acquired on `2026-12-11` on Linux `x86_64` (`kernel 7.1.6`, `bubblewrap 0.12.0`) against `rustc 1.102.0-nightly` (`739adecd4`), `cargo 1.102.0-nightly` (`ae8f06eb4`), `rustc 1.100.0` (`0ef1bc386`), `cargo 1.100.0` (`3acc79c0c`), `rustc 1.99.1` (`58cf8f9c3`), and `google/zerocopy@d633d6be90c9699564b24e856b1d51b4bcbe8f47`.

## Revalidation

Run on any Linux `x86_64` host with `bwrap`, `rustc-dev`-enabled nightly, stable `1.100.0`, optional `1.99.1`, and an optional offline `google/zerocopy` checkout:

```bash
python3 -B reports/cargo-cross-toolchain-parity-fd-inheritance-and-policy-channel-security/support/probe_cross_toolchain_parity_and_fd_channels.py \
  --nightly-bin /path/to/nightly/bin \
  --stable-bin /path/to/1.100.0/bin \
  --old-stable-bin /path/to/1.99.1/bin \
  --zerocopy-dir /path/to/zerocopy
```

Exits `0` when all assertions pass, confirming `stable 1.100.0` `E0463` on `rustc_driver`, `1.101.0` version-threshold divergence under `RUSTC_BOOTSTRAP=-1`, fingerprinting bifurcation, `build.rs` and `proc-macro` `socketpair` forgery across both `1.100.0` and `1.102.0-nightly`, `SO_PEERCRED` rejection of `build.rs` alongside in-process `rustc_driver` `proc-macro` bypass, and clean Phase 2 Hybrid delivery.
