// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeMap, error::Error as _, fs, io, path::Path};

use cargo_anneal::{
    bundle::{
        BUNDLE_HEADER, BundleError, CORRESPONDENCE_ADAPTER_PATHS, CORRESPONDENCE_PROOF_PATHS,
        CORRESPONDENCE_PROVENANCE_NOTE, MINIRUST_UPSTREAM_PIN_PATH, PACKAGED_BUNDLE_DESTINATION,
        PROVENANCE_SOURCES, TRUSTED_BUNDLE_SOURCES, UPSTREAM_PIN_PATH,
        prepare_packaged_bundle_destination, render_bundled_resources,
        render_bundled_resources_parts, render_correspondence_provenance,
        render_correspondence_provenance_from_checkout, validate_bundle_source,
        validate_destination_path, validate_parent_directories,
    },
    sha256_bytes,
};
use serde_json::{Value, json};

#[cfg(unix)]
fn unix_symlink(src: impl AsRef<Path>, dst: impl AsRef<Path>) {
    std::os::unix::fs::symlink(src, dst).unwrap();
}

fn assert_policy<T: std::fmt::Debug>(res: Result<T, BundleError>, needle: &str) {
    let err = res.expect_err("expected BundleError::Policy");
    assert!(matches!(err, BundleError::Policy(_)), "expected Policy error, got {err:?}");
    let msg = err.to_string();
    assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
}

fn make_upstream_pin_json(patched: Value) -> String {
    serde_json::to_string_pretty(&json!({
        "repository": "https://example.invalid/lean-miri",
        "commit": "0123456789abcdef0123456789abcdef01234567",
        "upstream_lean_toolchain": "leanprover/lean4:v4.34.1",
        "build_lean_toolchain": "leanprover/lean4:v4.34.1",
        "patched_files": patched,
    }))
    .unwrap()
}

fn make_minirust_pin_json(files_json: &str) -> String {
    let h = "a".repeat(64);
    format!(
        "{{\"upstream_repo\":\"https://example.invalid/minirust\",\
         \"commit\":\"fedcba9876543210fedcba9876543210fedcba98\",\
         \"tarball_sha256\":\"{h}\",\"file_count\":1,\
         \"manifest_sha256\":\"{h}\",\"files\":{files_json}}}\n"
    )
}

fn seed_synthetic_provenance_root(root: &Path) {
    for rel in TRUSTED_BUNDLE_SOURCES.iter().copied().chain(PROVENANCE_SOURCES.iter().copied()) {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        if rel == UPSTREAM_PIN_PATH {
            let h1 = "b".repeat(64);
            let h2 = "c".repeat(64);
            let patched = json!([
                { "path": "vendor/lean-miri/Z.lean", "upstream_sha256": h1, "patched_sha256": h2 },
                { "path": "vendor/lean-miri/A.lean", "upstream_sha256": h1, "patched_sha256": h2 },
            ]);
            fs::write(&dst, make_upstream_pin_json(patched)).unwrap();
        } else if rel == MINIRUST_UPSTREAM_PIN_PATH {
            let h = "a".repeat(64);
            fs::write(&dst, make_minirust_pin_json(&format!("{{\"spec/m.md\":\"{h}\"}}"))).unwrap();
        } else {
            fs::write(&dst, format!("-- fixture {rel}\n")).unwrap();
        }
    }
}

#[test]
fn bundle_error_and_path_validators_reject_traversal_dirs_and_symlinks() {
    let policy_err = BundleError::Policy("bad path".to_owned());
    assert_eq!(policy_err.to_string(), "bad path");
    assert!(policy_err.source().is_none());

    let io_err = BundleError::Io(io::Error::new(io::ErrorKind::InvalidData, "bad utf8"));
    assert!(io_err.to_string().contains("bad utf8"));
    assert!(io_err.source().is_some());

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    fs::create_dir_all(root.join("dir/sub")).unwrap();
    fs::write(root.join("file_as_dir"), b"x").unwrap();
    fs::write(root.join("dir/sub/ok.txt"), b"ok").unwrap();

    assert_eq!(
        validate_parent_directories(&root, Path::new("dir/sub/ok.txt"), "parent").unwrap(),
        root.join("dir/sub")
    );
    for bad in ["../escape.txt", "/abs/path.txt", "./rel.txt", "file_as_dir/child.txt", "miss/c"] {
        let needle = if bad.starts_with('.') || bad.starts_with('/') {
            "invalid relative parent path"
        } else {
            "parent must be a regular directory"
        };
        assert_policy(validate_parent_directories(&root, Path::new(bad), "parent"), needle);
    }

    assert_eq!(validate_destination_path(&root, "dir/sub/absent.txt").unwrap().1, None);
    let (present_p, present_perms) = validate_destination_path(&root, "dir/sub/ok.txt").unwrap();
    assert_eq!(present_p, root.join("dir/sub/ok.txt"));
    assert_eq!(present_perms.unwrap(), present_p.symlink_metadata().unwrap().permissions());
    assert_policy(validate_destination_path(&root, "dir/sub"), "must be a regular file");
    assert_policy(validate_destination_path(&root, "../bad.txt"), "invalid relative bundle parent");

    // `prepare_packaged_bundle_destination` creates `packaged/` when absent.
    fs::create_dir_all(root.join("trusted/cargo-anneal")).unwrap();
    let (pkg_dest, pkg_perms) = prepare_packaged_bundle_destination(&root).unwrap();
    assert!(pkg_perms.is_none());
    assert_eq!(pkg_dest, root.join(PACKAGED_BUNDLE_DESTINATION));
    fs::write(&pkg_dest, b"// staged\n").unwrap();
    assert!(prepare_packaged_bundle_destination(&root).unwrap().1.is_some());
    fs::remove_file(&pkg_dest).unwrap();
    fs::create_dir(&pkg_dest).unwrap();
    assert_policy(prepare_packaged_bundle_destination(&root), "must be a regular file");
    fs::remove_dir(&pkg_dest).unwrap();

    assert_eq!(
        validate_bundle_source(&root, "dir/sub/ok.txt").unwrap(),
        root.join("dir/sub/ok.txt")
    );
    assert_policy(validate_bundle_source(&root, "dir/sub/nope.txt"), "missing canonical bundle");
    assert_policy(validate_bundle_source(&root, "dir/sub"), "bundle source must be a regular file");
    assert_policy(validate_bundle_source(&root, "../escape"), "invalid relative bundle source");

    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside");
        fs::create_dir_all(&outside).unwrap();
        let outside_file = outside.join("ext.txt");
        fs::write(&outside_file, b"ext").unwrap();

        unix_symlink(&outside_file, root.join("dir/sub/sym.txt"));
        assert_policy(validate_bundle_source(&root, "dir/sub/sym.txt"), "regular file");
        assert_policy(validate_destination_path(&root, "dir/sub/sym.txt"), "regular file");

        unix_symlink(&outside, root.join("sym_dir"));
        assert_policy(validate_bundle_source(&root, "sym_dir/ext.txt"), "regular directory");
        assert_policy(validate_destination_path(&root, "sym_dir/ext.txt"), "regular directory");

        unix_symlink(&outside_file, &pkg_dest);
        assert_policy(prepare_packaged_bundle_destination(&root), "regular file");
        fs::remove_file(&pkg_dest).unwrap();

        let pkg_dir = root.join("trusted/cargo-anneal/packaged");
        fs::remove_dir(&pkg_dir).unwrap();
        unix_symlink(&outside, &pkg_dir);
        assert_policy(prepare_packaged_bundle_destination(&root), "regular directory");
        fs::remove_file(&pkg_dir).unwrap();

        fs::remove_dir_all(root.join("trusted")).unwrap();
        unix_symlink(&outside, root.join("trusted"));
        assert_policy(prepare_packaged_bundle_destination(&root), "regular directory");
    }
}

#[test]
fn render_correspondence_provenance_valid_pins_and_rejections() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("checkout");
    seed_synthetic_provenance_root(&root);

    let mut trusted_map = BTreeMap::new();
    trusted_map.insert("trusted/lean/Trusted.lean", "f".repeat(64));
    let json_text = render_correspondence_provenance(&root, trusted_map.clone()).unwrap();
    assert_eq!(json_text, render_correspondence_provenance(&root, trusted_map.clone()).unwrap());
    let doc: Value = serde_json::from_str(&json_text).unwrap();
    assert_eq!(doc["schema_version"], 1);
    assert_eq!(doc["note"], CORRESPONDENCE_PROVENANCE_NOTE);
    assert_eq!(
        doc["upstream_pin_sha256"],
        sha256_bytes(&fs::read(root.join(UPSTREAM_PIN_PATH)).unwrap())
    );
    assert_eq!(
        doc["minirust_upstream"]["upstream_pin_sha256"],
        sha256_bytes(&fs::read(root.join(MINIRUST_UPSTREAM_PIN_PATH)).unwrap())
    );
    // `patched_files` sorts deterministically by path across input orders.
    assert_eq!(doc["patched_files"][0]["path"], "vendor/lean-miri/A.lean");
    assert_eq!(doc["patched_files"][1]["path"], "vendor/lean-miri/Z.lean");
    assert_eq!(
        doc["correspondence_adapters"].as_object().unwrap().len(),
        CORRESPONDENCE_ADAPTER_PATHS.len()
    );
    assert_eq!(
        doc["correspondence_proofs"].as_object().unwrap().len(),
        CORRESPONDENCE_PROOF_PATHS.len()
    );

    // Malformed, empty, and invalid `patched_files` in `UPSTREAM_PIN.json`.
    let pin_path = root.join(UPSTREAM_PIN_PATH);
    let orig_pin = fs::read_to_string(&pin_path).unwrap();
    let h = "a".repeat(64);
    let bad_hex = format!("{}z", "a".repeat(63));
    for (bad_pin, needle) in [
        ("{\"unknown\":1}\n".to_owned(), "malformed"),
        (orig_pin.replace("https://example.invalid/lean-miri", ""), "empty provenance metadata"),
        (orig_pin.replace("0123456789abcdef0123456789abcdef01234567", ""), "empty provenance"),
        (orig_pin.replace("leanprover/lean4:v4.34.1", ""), "empty provenance metadata"),
        (
            make_upstream_pin_json(
                json!([{ "path": "", "upstream_sha256": h, "patched_sha256": h }]),
            ),
            "invalid patched_files",
        ),
        (
            make_upstream_pin_json(json!([
                { "path": "x.lean", "upstream_sha256": h, "patched_sha256": h },
                { "path": "x.lean", "upstream_sha256": h, "patched_sha256": h },
            ])),
            "invalid patched_files",
        ),
        (
            make_upstream_pin_json(
                json!([{ "path": "x.lean", "upstream_sha256": "bad", "patched_sha256": h }]),
            ),
            "invalid patched_files",
        ),
        (
            make_upstream_pin_json(
                json!([{ "path": "x.lean", "upstream_sha256": h, "patched_sha256": bad_hex }]),
            ),
            "invalid patched_files",
        ),
    ] {
        fs::write(&pin_path, bad_pin).unwrap();
        assert_policy(render_correspondence_provenance(&root, trusted_map.clone()), needle);
    }
    fs::write(&pin_path, orig_pin).unwrap();

    // `vendor/minirust/UPSTREAM_PIN.json` rejections (including duplicate key).
    let mr_path = root.join(MINIRUST_UPSTREAM_PIN_PATH);
    let orig_mr = fs::read_to_string(&mr_path).unwrap();
    for (bad_mr, needle) in [
        ("{bad".to_owned(), "malformed"),
        (
            make_minirust_pin_json(&format!("{{\"a.md\":\"{h}\",\"a.md\":\"{h}\"}}")),
            "duplicate files",
        ),
        (orig_mr.replace("https://example.invalid/minirust", ""), "empty provenance metadata"),
        (orig_mr.replace("fedcba9876543210fedcba9876543210fedcba98", ""), "empty provenance"),
        (orig_mr.replacen(&h, "short", 1), "invalid SHA-256 metadata field"),
        (
            format!(
                "{{\"upstream_repo\":\"r\",\"commit\":\"c\",\"tarball_sha256\":\"{h}\",\
                 \"file_count\":1,\"manifest_sha256\":\"bad\",\"files\":{{\"a.md\":\"{h}\"}}}}"
            ),
            "invalid SHA-256 metadata field",
        ),
        (orig_mr.replace("\"file_count\":1", "\"file_count\":0"), "invalid file_count"),
        (orig_mr.replace("\"file_count\":1", "\"file_count\":2"), "invalid file_count"),
        (make_minirust_pin_json(&format!("{{\"\":\"{h}\"}}")), "invalid files provenance"),
        (
            make_minirust_pin_json(&format!("{{\"a.md\":\"{bad_hex}\"}}")),
            "invalid files provenance",
        ),
    ] {
        fs::write(&mr_path, bad_mr).unwrap();
        assert_policy(render_correspondence_provenance(&root, trusted_map.clone()), needle);
    }
}

#[test]
fn verify_correspondence_lean_inventory_and_provenance_checkout_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("checkout");
    seed_synthetic_provenance_root(&root);

    let from_co: Value =
        serde_json::from_str(&render_correspondence_provenance_from_checkout(&root).unwrap())
            .unwrap();
    let t_lean_map = from_co["trusted_lean"].as_object().unwrap();
    assert_eq!(
        t_lean_map["trusted/lean/Trusted.lean"],
        sha256_bytes(&fs::read(root.join("trusted/lean/Trusted.lean")).unwrap())
    );

    // Extra `.lean` file in `trusted/correspondence` or `correspondence` fails.
    for extra in ["trusted/correspondence/Extra.lean", "correspondence/Extra.lean"] {
        let p = root.join(extra);
        fs::write(&p, b"-- extra\n").unwrap();
        assert_policy(
            render_correspondence_provenance_from_checkout(&root),
            "correspondence provenance inventory mismatch",
        );
        fs::remove_file(&p).unwrap();
    }

    // Missing or directory-replaced listed source fails closed.
    let listed = root.join(CORRESPONDENCE_PROOF_PATHS[0]);
    let orig = fs::read(&listed).unwrap();
    fs::remove_file(&listed).unwrap();
    assert_policy(
        render_correspondence_provenance_from_checkout(&root),
        "missing canonical bundle source",
    );
    fs::create_dir(&listed).unwrap();
    assert_policy(
        render_correspondence_provenance_from_checkout(&root),
        "bundle source must be a regular file",
    );
    fs::remove_dir(&listed).unwrap();
    fs::write(&listed, &orig).unwrap();

    // Missing `trusted/lean/` file stops checkout provenance hashing.
    let t_file = root.join("trusted/lean/Trusted.lean");
    fs::remove_file(&t_file).unwrap();
    assert_policy(
        render_correspondence_provenance_from_checkout(&root),
        "missing canonical bundle source",
    );
    fs::write(&t_file, b"-- restored\n").unwrap();

    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside");
        fs::create_dir_all(&outside).unwrap();
        let outside_lean = outside.join("Symlinked.lean");
        fs::write(&outside_lean, b"-- outside\n").unwrap();

        unix_symlink(&outside_lean, root.join("correspondence/Symlinked.lean"));
        assert_policy(render_correspondence_provenance_from_checkout(&root), "symlink forbidden");
        fs::remove_file(root.join("correspondence/Symlinked.lean")).unwrap();

        fs::remove_dir_all(root.join("correspondence")).unwrap();
        unix_symlink(&outside, root.join("correspondence"));
        assert_policy(
            render_correspondence_provenance_from_checkout(&root),
            "bundle source parent must be a regular directory",
        );
    }
}

#[test]
fn render_bundled_resources_matches_parts_header_and_fails_on_bad_sources() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    for rel in TRUSTED_BUNDLE_SOURCES.iter().copied().chain(PROVENANCE_SOURCES.iter().copied()) {
        let dst = root.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(repo_root.join(rel), &dst).unwrap();
    }

    let parts = render_bundled_resources_parts(&root).unwrap();
    assert_eq!(parts.entries.len(), TRUSTED_BUNDLE_SOURCES.len());
    for (idx, (path, text)) in parts.entries.iter().enumerate() {
        assert_eq!(*path, TRUSTED_BUNDLE_SOURCES[idx]);
        assert_eq!(text, &fs::read_to_string(root.join(path)).unwrap());
    }

    let rendered = render_bundled_resources(&root).unwrap();
    assert_eq!(rendered, render_bundled_resources(&root).unwrap());
    assert!(rendered.starts_with(BUNDLE_HEADER));
    assert!(rendered.ends_with("];\n"));
    assert!(render_correspondence_provenance_from_checkout(&root).is_ok());

    let first_src = root.join(TRUSTED_BUNDLE_SOURCES[0]);
    let orig = fs::read(&first_src).unwrap();
    fs::remove_file(&first_src).unwrap();
    assert_policy(render_bundled_resources(&root), "missing canonical bundle source");
    fs::create_dir(&first_src).unwrap();
    assert_policy(render_bundled_resources(&root), "bundle source must be a regular file");
    fs::remove_dir(&first_src).unwrap();

    #[cfg(unix)]
    {
        let outside = tmp.path().join("outside.lean");
        fs::write(&outside, &orig).unwrap();
        unix_symlink(&outside, &first_src);
        assert_policy(render_bundled_resources(&root), "bundle source must be a regular file");
    }
    let _ = orig;
}
