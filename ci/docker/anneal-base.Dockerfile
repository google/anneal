# syntax=docker/dockerfile:1
# Orthogonal zstd-OCI environment: `anneal-base` (x86_64)
# Provides stable Rust 1.100.0 (clippy, rust-src, wasm32-unknown-unknown),
# formatting nightly rustfmt (from ci/pins/rustfmt-nightly.toml),
# verified Lean v4.35.0 (per-file foundation-lock.json verified, /nix stripped),
# bwrap, ripgrep (rg), patchelf, zlib1g, zola 0.23.6, action-validator 0.8.0,
# zizmor 1.23.1, shellcheck 0.10.0, yq 4.44.1, jq, and Python >= 3.10 with PyYAML.

ARG UBUNTU_24_04_DIGEST=sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

FROM ubuntu:24.04@${UBUNTU_24_04_DIGEST} AS nix-lean-stage

ARG DEBIAN_FRONTEND=noninteractive

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl git xz-utils zstd python3 \
    && rm -rf /var/lib/apt/lists/*

COPY trusted/lean/lean-toolchain /tmp/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/foundation-lock.json

# Realize Lean v4.35.0 toolchain and verify `bin/lean` + ALL 306 module entries
# declared in `trusted/lean/foundation-lock.json` by SHA-256 before discarding `/nix`.
RUN <<'EOF'
set -eux
LEAN_SPEC="$(tr -d '[:space:]' < /tmp/lean-toolchain)"
LEAN_VER="${LEAN_SPEC##*:}"
test "${LEAN_VER}" = "v4.35.0"
mkdir -p /opt/anneal-lean
curl -fsSL "https://github.com/leanprover/lean4/releases/download/${LEAN_VER}/lean-${LEAN_VER#v}-linux.tar.zst" \
  -o /tmp/lean.tar.zst
tar --zstd -xf /tmp/lean.tar.zst -C /opt/anneal-lean --strip-components=1
/opt/anneal-lean/bin/lean --version | grep -F "4.35.0"
python3 -I -B - <<'PY'
import hashlib, json, pathlib, subprocess
lock = json.loads(pathlib.Path("/tmp/foundation-lock.json").read_text(encoding="utf-8"))
root = pathlib.Path("/opt/anneal-lean")
ver_line = subprocess.check_output([str(root / "bin/lean"), "--version"], text=True).strip()
dists = lock.get("distributions", {})
assert ver_line in dists, f"lean version not in foundation-lock.json distributions: {ver_line!r}"
lean_sha = hashlib.sha256((root / "bin/lean").read_bytes()).hexdigest()
assert lean_sha == dists[ver_line], f"bin/lean SHA-256 mismatch: {lean_sha} != {dists[ver_line]}"
modules = lock.get("modules", {})
assert modules, "foundation-lock.json must declare non-empty modules"
for mod, info in modules.items():
    rel = mod.replace(".", "/")
    for ext, expected in info.get("parts", {}).items():
        p = root / "lib/lean" / f"{rel}.{ext}"
        assert p.is_file(), f"missing foundation-lock part: {p}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {p}: {actual} != {expected}"
    if "sourceSha256" in info:
        src_p = root / "src/lean" / f"{rel}.lean"
        assert src_p.is_file(), f"missing foundation-lock source: {src_p}"
        actual = hashlib.sha256(src_p.read_bytes()).hexdigest()
        assert actual == info["sourceSha256"], f"SHA-256 mismatch for {src_p}"
PY
chmod -R a+rX /opt/anneal-lean
rm -rf /tmp/lean.tar.zst /tmp/lean-toolchain /tmp/foundation-lock.json /nix
EOF

FROM ubuntu:24.04@${UBUNTU_24_04_DIGEST}

ARG DEBIAN_FRONTEND=noninteractive
ARG RUSTUP_VERSION=1.28.2
ARG RUSTUP_INIT_SHA256=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c
ARG ZOLA_VERSION=0.23.6
ARG ZOLA_SHA256=8f5132b3522412d04e395e0b25f6d68613ad272a873e54a2b3ebf664873024a4
ARG SHELLCHECK_VERSION=0.10.0
ARG SHELLCHECK_SHA256=6c881ab0698e4e6ea235245f22832860544f17ba386442fe7e9d629f8cbedf87
ARG YQ_VERSION=v4.44.1
ARG YQ_SHA256=6dc2d0cd4e0caca5aeffd0d784a48263591080e4a0895abe69f3a76eb50d1ba3
ARG ACTION_VALIDATOR_VERSION=0.8.0
ARG ACTION_VALIDATOR_SHA256=d1d9b787b897c6f8ef9e2f42c2553ce5d0a242aae3bca998d2c67dc69348b128
ARG ZIZMOR_VERSION=1.23.1
ARG ZIZMOR_SHA256=67a8df0a14352dd81882e14876653d097b99b0f4f6b6fe798edc0320cff27aff

ENV RUSTUP_HOME=/opt/rustup \
    CARGO_HOME=/opt/cargo \
    LANG=C.UTF-8 \
    LC_ALL=C.UTF-8 \
    PATH="/opt/anneal-lean/bin:/opt/cargo/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && apt-get install -y --no-install-recommends \
      bubblewrap \
      build-essential \
      ca-certificates \
      curl \
      git \
      jq \
      libssl-dev \
      patchelf \
      pkg-config \
      python3 \
      python3-yaml \
      ripgrep \
      tar \
      xz-utils \
      zlib1g \
      zstd \
    && ln -sf "$(basename "$(readlink -f /usr/bin/cc)")" /usr/bin/cc \
    && rm -rf /var/lib/apt/lists/*

COPY --from=nix-lean-stage /opt/anneal-lean /opt/anneal-lean
COPY ci/pins/rust-stable.toml /tmp/rust-stable.toml
COPY ci/pins/rustfmt-nightly.toml /tmp/rustfmt-nightly.toml

# Install SHA-256-verified rustup, pinned stable Rust (1.100.0 + clippy, rust-src,
# wasm32-unknown-unknown), and formatting nightly rustfmt solely inside anneal-base.
RUN set -eux; \
    RUST_STABLE="$(python3 -I -B -c 'import tomllib; print(tomllib.load(open("/tmp/rust-stable.toml", "rb"))["stable"])')"; \
    RUSTFMT_NIGHTLY="$(python3 -I -B -c 'import tomllib; print(tomllib.load(open("/tmp/rustfmt-nightly.toml", "rb"))["nightly"])')"; \
    curl -fsSL "https://static.rust-lang.org/rustup/archive/${RUSTUP_VERSION}/x86_64-unknown-linux-gnu/rustup-init" \
      -o /tmp/rustup-init; \
    printf '%s  %s\n' "${RUSTUP_INIT_SHA256}" /tmp/rustup-init | sha256sum -c -; \
    chmod 0755 /tmp/rustup-init; \
    /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain "${RUST_STABLE}"; \
    rustup component add --toolchain "${RUST_STABLE}" clippy rust-src; \
    rustup target add --toolchain "${RUST_STABLE}" wasm32-unknown-unknown; \
    rustup toolchain install "${RUSTFMT_NIGHTLY}" --profile minimal --component rustfmt; \
    curl -fsSL "https://github.com/mpalmer/action-validator/releases/download/v${ACTION_VALIDATOR_VERSION}/action-validator_linux_amd64" \
      -o /usr/local/bin/action-validator; \
    printf '%s  %s\n' "${ACTION_VALIDATOR_SHA256}" /usr/local/bin/action-validator | sha256sum -c -; \
    chmod 0755 /usr/local/bin/action-validator; \
    curl -fsSL "https://github.com/zizmorcore/zizmor/releases/download/v${ZIZMOR_VERSION}/zizmor-x86_64-unknown-linux-gnu.tar.gz" \
      -o /tmp/zizmor.tar.gz; \
    printf '%s  %s\n' "${ZIZMOR_SHA256}" /tmp/zizmor.tar.gz | sha256sum -c -; \
    tar -xzf /tmp/zizmor.tar.gz -C /usr/local/bin ./zizmor; \
    chmod 0755 /usr/local/bin/zizmor; \
    chmod -R a+rX /opt/anneal-lean /opt/rustup /opt/cargo; \
    rm -rf /tmp/rustup-init /tmp/zizmor.tar.gz /tmp/rust-stable.toml /tmp/rustfmt-nightly.toml /opt/cargo/registry /opt/cargo/git

# Install SHA-256-verified zola 0.23.6, shellcheck 0.10.0, and yq v4.44.1 binaries.
RUN set -eux; \
    curl -fsSL "https://github.com/getzola/zola/releases/download/v${ZOLA_VERSION}/zola-v${ZOLA_VERSION}-x86_64-unknown-linux-gnu.tar.gz" \
      -o /tmp/zola.tar.gz; \
    printf '%s  %s\n' "${ZOLA_SHA256}" /tmp/zola.tar.gz | sha256sum -c -; \
    tar -xzf /tmp/zola.tar.gz -C /usr/local/bin zola; \
    curl -fsSL "https://github.com/koalaman/shellcheck/releases/download/v${SHELLCHECK_VERSION}/shellcheck-v${SHELLCHECK_VERSION}.linux.x86_64.tar.xz" \
      -o /tmp/shellcheck.tar.xz; \
    printf '%s  %s\n' "${SHELLCHECK_SHA256}" /tmp/shellcheck.tar.xz | sha256sum -c -; \
    tar -xJf /tmp/shellcheck.tar.xz -C /usr/local/bin --strip-components=1 "shellcheck-v${SHELLCHECK_VERSION}/shellcheck"; \
    curl -fsSL "https://github.com/mikefarah/yq/releases/download/${YQ_VERSION}/yq_linux_amd64" \
      -o /usr/local/bin/yq; \
    printf '%s  %s\n' "${YQ_SHA256}" /usr/local/bin/yq | sha256sum -c -; \
    chmod 0755 /usr/local/bin/zola /usr/local/bin/shellcheck /usr/local/bin/yq; \
    rm -f /tmp/zola.tar.gz /tmp/shellcheck.tar.xz; \
    test ! -e /nix; \
    bwrap --version && rg --version && patchelf --version && zola --version && \
      action-validator --version && zizmor --version && shellcheck --version && \
      yq --version && jq --version && python3 -I -B -c "import yaml"

WORKDIR /work
