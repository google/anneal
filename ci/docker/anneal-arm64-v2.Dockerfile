# syntax=docker/dockerfile:1
# Orthogonal zstd-OCI environment: `anneal-arm64` (aarch64)
# Provides stable Rust 1.100.0 + clippy, bwrap, and build-essential for ARM64
# sandbox clippy, unit, and escape verification.

ARG UBUNTU_24_04_DIGEST=sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

FROM --platform=linux/arm64 ubuntu:24.04@${UBUNTU_24_04_DIGEST}

ARG DEBIAN_FRONTEND=noninteractive
ARG RUSTUP_VERSION=1.28.2
ARG RUSTUP_INIT_SHA256=e3853c5a252fca15252d07cb23a1bdd9377a8c6f3efa01531109281ae47f841c

ENV RUSTUP_HOME=/opt/rustup \
    CARGO_HOME=/opt/cargo \
    LANG=C.UTF-8 \
    LC_ALL=C.UTF-8 \
    PATH="/opt/cargo/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && apt-get install -y --no-install-recommends \
      bubblewrap \
      build-essential \
      ca-certificates \
      curl \
      git \
      libssl-dev \
      pkg-config \
      python3 \
      tar \
      zstd \
    && rm -rf /var/lib/apt/lists/*

COPY ci/pins/rust-stable.toml /tmp/rust-stable.toml

RUN set -eux; \
    RUST_STABLE="$(python3 -I -B -c 'import tomllib; print(tomllib.load(open("/tmp/rust-stable.toml", "rb"))["stable"])')"; \
    curl -fsSL "https://static.rust-lang.org/rustup/archive/${RUSTUP_VERSION}/aarch64-unknown-linux-gnu/rustup-init" \
      -o /tmp/rustup-init; \
    printf '%s  %s\n' "${RUSTUP_INIT_SHA256}" /tmp/rustup-init | sha256sum -c -; \
    chmod 0755 /tmp/rustup-init; \
    /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain "${RUST_STABLE}"; \
    rustup component add --toolchain "${RUST_STABLE}" clippy; \
    rustc --version | grep -F "${RUST_STABLE}"; \
    cargo clippy --version; \
    bwrap --version; \
    chmod -R a+rX /opt/rustup /opt/cargo; \
    rm -rf /tmp/rustup-init /tmp/rust-stable.toml /opt/cargo/registry /opt/cargo/git

WORKDIR /work
