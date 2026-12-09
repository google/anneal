# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Multi-stage lightweight Lean + Python + site-validation image for
# `anneal-structure-lint`, `anneal-ci-tests`, and `anneal-guard-mutation`.
#
# Stage 1 (`builder`) uses pinned Nix (`flake.nix` + `flake.lock`) to realize
# and hash-verify `lean-toolchain` (against `trusted/lean/foundation-lock.json`),
# copies the trimmed Lean runtime and shared runtime libraries into
# `/opt/anneal-nix`, and downloads pinned `action-validator`, `yq`, and `zola`.
#
# Stage 2 copies only `/opt/anneal-nix` and the pinned CLI tools onto the pinned
# Ubuntu 24.04 base with `python3-yaml` and `bubblewrap`, dropping `/nix` (and
# its build-time store closure) and `release-check-python` to cut OCI pull
# latency.

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a AS builder

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/usr/local/bin:/nix/var/nix/profiles/default/bin:/usr/sbin:/usr/bin:/sbin:/bin" \
    NIX_CONFIG="experimental-features = nix-command flakes"

RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    ca-certificates \
    curl \
    python3 \
    xz-utils \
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

RUN mkdir -p /opt/anneal-nix/lean-toolchain /opt/anneal-nix/runtime-libs && \
    export HOME=/root && \
    nix build --no-link --print-out-paths \
      "path:/tmp/anneal-seed/anneal#lean-toolchain" \
      > /tmp/lean-out && \
    ZLIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.zlib.outPath')" && \
    GCC_LIB_PATH="$(nix eval --raw --impure --expr '(builtins.getFlake "path:/tmp/anneal-seed/anneal").inputs.nixpkgs.legacyPackages.x86_64-linux.stdenv.cc.cc.lib.outPath')" && \
    nix build --no-link "$ZLIB_PATH" "$GCC_LIB_PATH" && \
    cp -L "$ZLIB_PATH/lib/libz.so.1" /opt/anneal-nix/runtime-libs/libz.so.1 && \
    cp -L "$GCC_LIB_PATH/lib/libgcc_s.so.1" /opt/anneal-nix/runtime-libs/libgcc_s.so.1 && \
    cp -a "$(cat /tmp/lean-out)/." /opt/anneal-nix/lean-toolchain/ && \
    chmod -R u+w /opt/anneal-nix/lean-toolchain && \
    rm -rf \
      /opt/anneal-nix/lean-toolchain/include \
      /opt/anneal-nix/lean-toolchain/bin/lake \
      /opt/anneal-nix/lean-toolchain/bin/leanchecker* \
      /opt/anneal-nix/lean-toolchain/bin/clang* \
      /opt/anneal-nix/lean-toolchain/bin/ld.lld \
      /opt/anneal-nix/lean-toolchain/bin/lld* \
      /opt/anneal-nix/lean-toolchain/bin/llvm-* \
      /opt/anneal-nix/lean-toolchain/bin/leanc \
      /opt/anneal-nix/lean-toolchain/bin/leanir \
      /opt/anneal-nix/lean-toolchain/bin/leantar \
      /opt/anneal-nix/lean-toolchain/bin/cadical \
      /opt/anneal-nix/lean-toolchain/bin/leanmake \
      /opt/anneal-nix/lean-toolchain/lib/clang \
      /opt/anneal-nix/lean-toolchain/lib/libLLVM* \
      /opt/anneal-nix/lean-toolchain/lib/libclang* \
      /opt/anneal-nix/lean-toolchain/lib/*.a \
      /opt/anneal-nix/lean-toolchain/lib/lean/*.a \
      /opt/anneal-nix/lean-toolchain/lib/lean/Init.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Std.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lean.ilean \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lake \
      /opt/anneal-nix/lean-toolchain/lib/lean/Lake.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LakeMain.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanIR \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanIR.* \
      /opt/anneal-nix/lean-toolchain/lib/lean/LeanChecker* \
      /opt/anneal-nix/lean-toolchain/lib/lean/Leanc* \
      /opt/anneal-nix/lean-toolchain/src/lean/lake \
      /opt/anneal-nix/lean-toolchain/src/lean/Lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Lean.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Std.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanChecker.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanExport \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanExport.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/LeanIR.lean \
      /opt/anneal-nix/lean-toolchain/src/lean/Leanc.lean && \
    find /opt/anneal-nix/lean-toolchain/lib/lean/Lean -name '*.ilean' -delete && \
    rm -rf /tmp/anneal-seed /tmp/*-out /root/.cache && \
    chmod -R a+rX /opt/anneal-nix

FROM docker.io/library/ubuntu:24.04@sha256:9a04f13b3f80ef056361e30868593b1cfd2279fe19e4081cb93a90bf56819d6a

SHELL ["/bin/bash", "-euo", "pipefail", "-c"]

ENV PATH="/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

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
    python3-yaml \
    build-essential \
    patchelf \
    zlib1g \
    && rm -rf /var/lib/apt/lists/* \
    && python3 -m compileall -f -q --invalidation-mode=checked-hash /usr/lib/python3.12 /usr/lib/python3

COPY --from=builder /usr/local/bin/action-validator /usr/local/bin/action-validator
COPY --from=builder /usr/local/bin/yq /usr/local/bin/yq
COPY --from=builder /usr/local/bin/zola /usr/local/bin/zola
COPY --from=builder /opt/anneal-nix /opt/anneal-nix

RUN python3 -c "import yaml" && \
    bwrap --version >/dev/null && \
    action-validator --version >/dev/null && \
    yq --version >/dev/null && \
    zola --version >/dev/null && \
    /opt/anneal-nix/lean-toolchain/bin/lean --version >/dev/null && \
    test -f /opt/anneal-nix/runtime-libs/libz.so.1 && \
    test -f /opt/anneal-nix/runtime-libs/libgcc_s.so.1 && \
    test ! -e /nix
