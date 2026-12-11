# Cargo Links/Paths/Metabuild, Lean `binderInfo`/Scoped Instances, PID-Namespace `/proc`, and ELF Entry Traps

## Summary

Empirical probes on `cargo 1.102.0-nightly`, `rustc 1.102.0-nightly` + bundled `rust-lld` (`LLD 23.1.5`), Lean `v4.35.0` + `leanexport 3.1.0` + `con-ron`, and Linux `7.1.6` establish ten boundary pitfalls relevant to isolated Rust/Lean build and verification gates:

1. **Cargo `[target.<triple>.<links>] rustc-env` and legacy `paths = [...]`:** Even when workspace `[env]` is allowlisted or banned, Cargo `1.102` applies `[target.<triple>.<links>] rustc-env` (and build-script `cargo::rustc-env=`) to the `RUSTC_WRAPPER` process itself, enabling `LD_PRELOAD` pre-main code execution inside dynamically linked wrappers; legacy `.cargo/config.toml` `paths = [...]` silently overrides `Cargo.lock`-pinned dependencies.
2. **Cargo `metabuild` `--unit-graph` `src_path: null` and `rust-lld -B`:** Cargo `--unit-graph` emits `target.src_path: null` for `metabuild_<pkg>` custom-build units (`cargo-features = ["metabuild"]`), defeating wrappers keyed on non-null `src_path`; invoking `rust-lld` directly via `-C linker-flavor=gnu-lld -C link-arg=-B<dir>` fails with `unknown argument '-B...'`.
3. **Lean `v4.35.0` scoped instances, `open ... renaming`, and `deriving` auxiliaries:** Plain `open BitVec.Signed` activates `Init` scoped `LE`/`LT` signed instances (`(255 : BitVec 8) <= 1 := by decide` elaborates and passes `con-ron` even when `open scoped` is forbidden); `open Nat renaming pred -> succ` shadows imported symbols without declaring any new constant; `deriving Repr`/`DecidableEq` generate auxiliaries (`<ns>.inst*.repr`/`.decEq`) whose leaf names collide with top-level `Init` constants.
4. **`leanexport 3.1.0` `binderInfo` hash-consing loss and `con-ron` gaps:** `leanexport 3.1.0` hashes `Expr.forallE` nodes ignoring `binderInfo`, so an earlier benign explicit binder `(inst : Add α)` causes later `instImplicit` `[Add α]` binders with the same name and type to export as `"binderInfo": "default"`, defeating NDJSON `instImplicit` audits; `con-ron --verified` declines `deriving Ord` exports (`unsupported Nat.div/mod environment [at def Nat.land]`) and exits `0` on metadata-only empty NDJSON streams.
5. **Linux `CLONE_NEWPID` with host `/proc` and ELF64 pre-main entry vectors:** Running `lean` inside `CLONE_NEWUSER | CLONE_NEWPID` while sharing host `/proc` (no mount namespace remounting `/proc`) aborts with `error: failed to locate application` because `/proc/<getpid()>/exe` at `getpid() == 1` resolves to host `init`. On ELF64 binaries, `--wrap=__libc_start_main` executes pre-`main` code cleanly with zero `.init_array` additions.

## Applicability

- **Cargo & `rustc`:** Applies to `cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)` and `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)` on `x86_64-unknown-linux-gnu` with bundled `LLD 23.1.5`.
- **Lean & External Checkers:** Applies to `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `lean4export 3.1.0`, and the bundled `con-ron` binary (`sha256:60f4ca9f...`).
- **Linux Kernel & ELF64:** Observed on `Linux 7.1.6-1rodete1-amd64` (`x86_64`) with unprivileged user/PID namespaces enabled.

## Findings

### 1. Cargo Config and `--unit-graph` Surfaces (`cargo 1.102`)

- **`[target.<triple>.<links>] rustc-env` wrapper injection:** *(evidence: execution)* A crate declaring `links = "foo"` paired with `[target.x86_64-unknown-linux-gnu.foo] rustc-env = { ANNEAL_PROBE_LINKS_ENV = "injected" }` in `.cargo/config.toml` causes `cargo check --offline` (`rc=0`) to inject that environment variable into the `RUSTC_WRAPPER` process itself (`wrapper_saw_env: true`). If `LD_PRELOAD` is injected and `RUSTC_WRAPPER` is dynamically linked, the preloaded constructor executes before the wrapper's `main()` environment scrub.
- **Legacy `paths = [...]` dependency substitution:** *(evidence: execution)* Adding `paths = ["shadow_dep"]` to `.cargo/config.toml` causes `cargo check --offline` to compile `shadow_dep` instead of the manifest-declared `orig_dep` (`rc=101`, hitting `shadow_dep`'s `compile_error!("shadowed")`).
- **`metabuild` `src_path: null` in `--unit-graph`:** *(evidence: execution)* For a crate enabling `cargo-features = ["metabuild"]` and `metabuild = ["mbdep"]`, `cargo check --offline -Z unstable-options --unit-graph` emits two `custom-build` units (`name: "metabuild-mbuser"`), both with `"src_path": null`. Wrappers matching custom-build invocations by non-null `target.src_path` or `build_script_*` filename prefix miss `metabuild-*` units completely.
- **`rust-lld` rejects `-C link-arg=-B`:** *(evidence: execution)* Invoking `rustc -Z unstable-options -C linker=<rust-lld> -C linker-flavor=gnu-lld -C link-arg=-B<dir>` fails (`rc=1`) with `rust-lld: error: unknown argument '-B...'`. Supply CRT object/library directories directly (`-L`, explicit CRT object paths, or driver-side flags compatible with `gnu-lld`) rather than GCC's `-B` prefix.

### 2. Lean `v4.35.0`, `leanexport 3.1.0`, and `con-ron` Surfaces

- **Plain `open BitVec.Signed` scoped instances:** *(evidence: execution)* Under bare `Init`, `theorem looks_false : (255 : BitVec 8) <= 1 := by decide` fails elaboration (`rc=1`), whereas prepending plain `open BitVec.Signed` (without `scoped`) succeeds (`compile_rc=0`, `conron_rc=0`). Syntactic gates banning only `open scoped` fail to block scoped instance activation.
- **`open ... renaming` shadowing without declarations:** *(evidence: execution)* `open Nat renaming pred -> succ` elaborates `theorem looks_false : succ 5 = 4 := rfl` (`compile_rc=0`, `conron_rc=0`) while introducing zero new constants into the exported environment, bypassing declaration-level shadow checks.
- **`leanexport 3.1.0` `binderInfo` hash-consing loss:** *(evidence: execution)* Exporting both `def poison {α : Type u_1} (inst : Add α) : HAdd α α α := ⟨fun a _ => a⟩` and `theorem uses_letI : letI : Add Nat := ⟨Nat.sub⟩; (5 : Nat) + 2 = 3 := rfl` emits `"forallE"` for `inst` with `"binderInfo": "default"` instead of `"instImplicit"`, because `leanexport`'s `Expr` table deduplicates structurally modulo `binderInfo` (`Expr.eqv`). Auditors checking `binderInfo == "instImplicit"` on NDJSON miss poisoned or colliding implicit-instance binders.
- **`con-ron` `deriving Ord` rejection and empty-stream `rc=0`:** *(evidence: execution)* Exporting `structure P where x : Nat` with `deriving Ord` (`instOrdP`) succeeds (`export_rc=0`), but `con-ron --verified --jobs=1` exits `2` (`con-ron: declined: unsupported Nat.div/mod environment [at def Nat.land, fold position 325]`). Conversely, passing an NDJSON file containing only the `meta` header line to `con-ron --verified` exits `0`.

### 3. Linux `CLONE_NEWPID` Without Mount-NS `/proc` and ELF64 Entry Redirection

- **`CLONE_NEWPID` with host `/proc` aborts `lean`:** *(evidence: execution)* Running `unshare -U -r -p -f lean --version` (PID namespace without `--mount-proc` / mount namespace) fails (`rc=1`) with `error: failed to locate application`, because `lean` queries `/proc/<getpid()>/exe` while `getpid() == 1` resolves to host PID 1 (`init`).
- **ELF64 `--wrap=__libc_start_main` pre-main execution:** *(evidence: execution)* Compiling stable Rust with `-C link-arg=-Wl,--wrap=__libc_start_main` executes `__wrap___libc_start_main` (`stdout`: `["pre-main-wrap", "main"]`) before `main()` without modifying `.init`, `.fini`, `.init_array`, `.preinit_array`, `PT_INTERP`, or `R_X86_64_IRELATIVE`.

## Boundaries

- **Not examined:** `aarch64` Linux linker/`rust-lld` behavior for `-B` and `--wrap`; newer `lean4export` revisions beyond `3.1.0`; whether `con-ron` upstream `f8771bc9` modifies `Nat.land` handling vs. the `v4.35.0`-bundled `con-ron` binary.
- **Known not to apply:** `CLONE_NEWPID` `/proc` failure disappears when a mount namespace mounts a fresh `/proc` (`--mount-proc`); `rustc-env` wrapper pre-main `LD_PRELOAD` execution is blocked if `RUSTC_WRAPPER` itself is statically linked without `PT_INTERP` (`+crt-static`).

## Evidence

All findings were directly executed and observed on `Linux 7.1.6-1rodete1-amd64` (`x86_64`) on `2026-12-11` via the standalone script [`support/revalidate.py`](support/revalidate.py) over real `cargo 1.102.0-nightly (c07ac2c4d 2026-11-06)`, `rustc 1.102.0-nightly (3ef0c22cd 2026-11-11)`, bundled `rust-lld` (`LLD 23.1.5`), `leanprover/lean4:v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `lean4export 3.1.0`, `con-ron` (`sha256:60f4ca9f...`), and `unshare` (`exit 0`, clean JSON report).

## Revalidation

Re-run the self-contained revalidation suite from the corpus root:

```bash
python3 -B reports/cargo-links-env-metabuild-lean-binderinfo-scoped-instances-and-elf-entry-traps/support/revalidate.py
```

Expected key fields: `with_open_compile_rc == 0` vs `without_open_compile_rc == 1`, `open_nat_renaming.conron_rc == 0`, `inst_forallE_binderInfos == ["default"]`, `conron_deriving_ord.conron_rc == 2`, `conron_empty_stream.rc == 0`, `clone_newpid_host_proc.rc == 1`, `custom_build_targets[*].src_path == null`, `rust_lld_rejects_B.unknown_B == true`, `links_rustc_env_reaches_wrapper.wrapper_saw_env == true`, `legacy_paths_overrides_dep.shadow_triggered == true`, and `elf_wrap_libc_start_main.stdout == ["pre-main-wrap", "main"]`.
