# Exocrate: An exoskeleton for your crate

Exocrate is a manager for Rust crate dependencies that are not managed by Cargo
itself, such as external toolchains and large binary archives.

<img src="docs/images/diagram2.png" width="100%">

## Capabilities

Exocrate supports:

- Remote archives fetched by URL and verified by SHA-256 checksum
  (`Source::Remote`).
- Offline/pre-fetched local archives verified by SHA-256 checksum
  (`Source::VerifiedLocal`).
- Unverified local development archives designated by file path
  (`Source::Local`).

Fetching and installing archives requires the default `host-fetch` feature;
without it, only the pure-Rust verification core is compiled.

Exocrate provides mechanisms to download and extract packaged external
dependencies, rewrite environment-dependent paths in installed artifacts,
install contents into platform- and version-keyed directories, and resolve the
active installation directory.

See [`src/lib.rs`](src/lib.rs) for full API documentation and configuration
examples.
