# Trusted-Stub Out-of-Process Proc-Macro Proxy Prototype

Self-contained prototype for `rustc 1.102.0-nightly` (`3ef0c22cdb86ac42dc6b8f0f1ec36857daa6f2a1`, Linux `x86_64`) demonstrating zero-`rustc`-fork out-of-process proc-macro execution with Landlock + seccomp-bpf confinement and trusted stub `.rustc` metadata synthesis.

## Files

- `worker.rs`: Zero-dependency `anneal-pm-worker` binary. Self-confines with Landlock (FS + TCP net + IPC scope, ABI auto-probed v1–v6) and seccomp-bpf strictly before calling `dlopen()`, then drives the untrusted `.so`'s `Client::run` over an inherited `AF_UNIX` `socketpair` on fd 3.
- `proxy_core.rs`: Precompiled trusted runtime (`libpm_proxy_core.rlib`) implementing the `#[repr(C)]` `proc_macro::bridge` mirrors, wire firewall, env allowlist, and one-shot / persistent worker lifecycle.
- `synth_proxy.py`: Bounds-checked passive `.rustc` `ProcMacroData` manifest extractor + trusted stub `.rustc` synthesizer (`--mode trusted-stub` or `--mode raw-meta`).

## Quickstart

```bash
export RUSTC=rustc  # pinned rustc 1.102.0-nightly (3ef0c22cd)
mkdir -p /tmp/pm-demo

# 1. Build the confined worker and shared proxy runtime once:
"$RUSTC" --edition 2021 -O worker.rs -o /tmp/pm-demo/anneal-pm-worker
"$RUSTC" --edition 2021 -O --crate-type rlib --crate-name pm_proxy_core \
  proxy_core.rs -o /tmp/pm-demo/libpm_proxy_core.rlib

# 2. Synthesize a trusted-stub proxy for an untrusted proc-macro .so:
python3 synth_proxy.py \
  --untrusted-so /tmp/pm-demo/libmy_pm.so \
  --worker-bin /tmp/pm-demo/anneal-pm-worker \
  --proxy-core-rlib /tmp/pm-demo/libpm_proxy_core.rlib \
  --out-dir /tmp/pm-demo/proxy_out \
  --mode trusted-stub

# 3. Compile any downstream crate against the trusted-stub proxy (untrusted .so never loaded by rustc):
"$RUSTC" --edition 2021 /tmp/pm-demo/user.rs \
  --extern my_pm=/tmp/pm-demo/proxy_out/libmy_pm.so \
  -o /tmp/pm-demo/user_bin
```

Add `--persistent` to `synth_proxy.py` to reuse a single confined worker across invocations in the same crate, or `--deny-expand-expr` to fail closed on `ApiTags::ts_expand_expr`.
