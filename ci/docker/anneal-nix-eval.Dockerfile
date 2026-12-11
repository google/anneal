# syntax=docker/dockerfile:1
# Orthogonal zstd-OCI environment: `anneal-nix-eval` (x86_64)
# Provides Nix 2.26.3 with pre-warmed `/nix` store and `/opt/nix-cache` seeded with
# all flake-referenced inputs for offline `nix eval` inside an unprivileged userns.

ARG UBUNTU_24_04_DIGEST=sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

FROM ubuntu:24.04@${UBUNTU_24_04_DIGEST}

ARG DEBIAN_FRONTEND=noninteractive
ARG NIX_VERSION=2.26.3
ARG NIX_INSTALLER_SHA256=""

ENV LANG=C.UTF-8 \
    LC_ALL=C.UTF-8 \
    XDG_CACHE_HOME=/opt/nix-cache \
    PATH="/nix/var/nix/profiles/default/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && apt-get install -y --no-install-recommends \
      bubblewrap \
      ca-certificates \
      curl \
      git \
      python3 \
      tar \
      xz-utils \
      zstd \
    && rm -rf /var/lib/apt/lists/*

# Install single-user Nix 2.26.3 as non-root `ubuntu` user with SHA-256 verification.
RUN <<'EOF'
set -eux
mkdir -p /nix /etc/nix /opt/nix-cache /nix/var/nix/profiles
printf 'experimental-features = nix-command flakes\nsandbox = false\nbuild-users-group =\nuse-xdg-base-directories = true\n' > /etc/nix/nix.conf
curl -fsSL "https://releases.nixos.org/nix/nix-${NIX_VERSION}/install" -o /tmp/install-nix.sh
curl -fsSL "https://releases.nixos.org/nix/nix-${NIX_VERSION}/install.sha256" -o /tmp/install-nix.sha256
UPSTREAM_SHA="$(awk '{print $1}' /tmp/install-nix.sha256)"
test "${#UPSTREAM_SHA}" -eq 64
if [ -n "${NIX_INSTALLER_SHA256}" ]; then test "${UPSTREAM_SHA}" = "${NIX_INSTALLER_SHA256}"; fi
printf '%s  %s\n' "${UPSTREAM_SHA}" /tmp/install-nix.sh | sha256sum -c -
chown -R ubuntu:ubuntu /nix /opt/nix-cache
su -s /bin/bash ubuntu -c 'HOME=/home/ubuntu USER=ubuntu XDG_CACHE_HOME=/opt/nix-cache sh /tmp/install-nix.sh --no-daemon --yes'
rm -f /tmp/install-nix.sh /tmp/install-nix.sha256
if [ ! -x /nix/var/nix/profiles/default/bin/nix ]; then
  NIX_BIN="$(find /nix/store -maxdepth 3 -path "/nix/store/*-nix-${NIX_VERSION}/bin/nix" | head -n 1)"
  test -x "${NIX_BIN}"
  ln -sfn "$(dirname "$(dirname "${NIX_BIN}")")" /nix/var/nix/profiles/default
fi
/nix/var/nix/profiles/default/bin/nix --version | grep -F "${NIX_VERSION}"
EOF

# Seed flake metadata + lockfile and pre-warm `/nix/store` + `/opt/nix-cache` with all flake inputs
# (then immediately prove offline `--offline --read-only` evaluation succeeds).
COPY flake.nix flake.lock /tmp/flake-warmup/
COPY trusted/lean/lean-toolchain /tmp/flake-warmup/trusted/lean/lean-toolchain
RUN <<'EOF'
set -eux
chown -R ubuntu:ubuntu /tmp/flake-warmup /nix /opt/nix-cache
su -s /bin/bash ubuntu -c '
  set -eux
  export HOME=/home/ubuntu USER=ubuntu XDG_CACHE_HOME=/opt/nix-cache
  export PATH="/nix/var/nix/profiles/default/bin:/usr/local/bin:/usr/bin:/bin"
  cd /tmp/flake-warmup
  nix flake metadata --no-write-lock-file path:. >/dev/null
  nix eval --no-write-lock-file --json path:.#devShells --apply "attrs: builtins.attrNames attrs" >/dev/null
  nix eval --offline --read-only --no-write-lock-file --json path:.#devShells --apply "attrs: builtins.attrNames attrs" >/dev/null
'
rm -rf /tmp/flake-warmup
chmod -R a+rX /nix /opt/nix-cache
EOF

WORKDIR /work
