# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Lightweight Lean + Python + site-validation image for `anneal-guard-mutation`
# and `anneal-ci-tests`. Omits the Rust nightly sysroot, vendored Cargo crates,
# Starnix sources, and `zerocopy` dogfood checkout to cut OCI pull latency.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/usr/local/bin:/nix/var/nix/profiles/default/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    NIX_CONFIG="experimental-features = nix-command flakes"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    xz-utils \
    zstd \
    jq \
    git \
    ripgrep \
    bubblewrap \
    python3 \
    build-essential \
    patchelf \
    zlib1g \
    && rm -rf /var/lib/apt/lists/*

RUN mkdir -p /tmp/dl && \
    curl -fsSL --retry 3 -o /tmp/dl/nix.tar.xz \
      "https://releases.nixos.org/nix/nix-2.26.3/nix-2.26.3-x86_64-linux.tar.xz" && \
    echo "d378a057253fb98f05c3e7c431c1852cca6afae3376f5853a9fcb7ae423a05ad  /tmp/dl/nix.tar.xz" | sha256sum --check --strict - && \
    mkdir -p /tmp/dl/nix-unpack && \
    tar -xJf /tmp/dl/nix.tar.xz -C /tmp/dl/nix-unpack --strip-components=1 && \
    mkdir -p /etc/nix && \
    mkdir -m 0755 -p /nix && \
    printf 'sandbox = false\nexperimental-features = nix-command flakes\nbuild-users-group =\n' > /etc/nix/nix.conf && \
    USER=root HOME=/root /tmp/dl/nix-unpack/install --no-daemon --no-modify-profile && \
    ln -snf "$(readlink -f /root/.nix-profile)" /nix/var/nix/profiles/default && \
    curl -fsSL --retry 3 -o /usr/local/bin/action-validator \
      "https://github.com/mpalmer/action-validator/releases/download/v0.8.0/action-validator_linux_amd64" && \
    echo "d1d9b787b897c6f8ef9e2f42c2553ce5d0a242aae3bca998d2c67dc69348b128  /usr/local/bin/action-validator" | sha256sum --check --strict - && \
    chmod 0755 /usr/local/bin/action-validator && \
    curl -fsSL --retry 3 -o /usr/local/bin/yq \
      "https://github.com/mikefarah/yq/releases/download/v4.44.1/yq_linux_amd64" && \
    echo "6dc2d0cd4e0caca5aeffd0d784a48263591080e4a0895abe69f3a76eb50d1ba3  /usr/local/bin/yq" | sha256sum --check --strict - && \
    chmod 0755 /usr/local/bin/yq && \
    curl -fsSL --retry 3 -o /tmp/dl/zola.tar.gz \
      "https://github.com/getzola/zola/releases/download/v0.23.6/zola-v0.23.6-x86_64-unknown-linux-gnu.tar.gz" && \
    echo "8f5132b3522412d04e395e0b25f6d68613ad272a873e54a2b3ebf664873024a4  /tmp/dl/zola.tar.gz" | sha256sum --check --strict - && \
    tar -xzf /tmp/dl/zola.tar.gz -C /usr/local/bin zola && \
    chmod 0755 /usr/local/bin/zola && \
    rm -rf /tmp/dl

COPY flake.nix /tmp/anneal-seed/anneal/flake.nix
COPY flake.lock /tmp/anneal-seed/anneal/flake.lock
COPY trusted/lean/lean-toolchain /tmp/anneal-seed/anneal/trusted/lean/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/anneal-seed/anneal/trusted/lean/foundation-lock.json

RUN mkdir -p /opt/anneal-nix && \
    export HOME=/root && \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#lean-toolchain" \
      > /tmp/lean-out && \
    ln -snf "$(cat /tmp/lean-out)" /opt/anneal-nix/lean-toolchain && \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#release-check-python" \
      > /tmp/py-out && \
    ln -snf "$(cat /tmp/py-out)" /opt/anneal-nix/release-check-python && \
    rm -rf /tmp/anneal-seed /tmp/*-out /root/.cache && \
    chmod -R a+rX /nix /opt/anneal-nix
