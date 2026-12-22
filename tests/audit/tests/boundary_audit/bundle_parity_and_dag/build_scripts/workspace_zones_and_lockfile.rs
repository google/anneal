// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

fn create_crate(root: &Path, rel_dir: &str, pkg_name: &str, extra_toml: &str) {
    let crate_dir = root.join(rel_dir);
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(crate_dir.join("src/lib.rs"), b"").unwrap();
    let manifest = format!(
        "[package]\nname = \"{pkg_name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{extra_toml}"
    );
    fs::write(crate_dir.join("Cargo.toml"), manifest).unwrap();
}

fn write_root_workspace(root: &Path, members: &[&str], exclude: &[&str]) {
    let mut manifest = format!("[workspace]\nresolver = \"2\"\nmembers = {members:?}\n");
    if !exclude.is_empty() {
        manifest.push_str(&format!("exclude = {exclude:?}\n"));
    }
    fs::write(root.join("Cargo.toml"), manifest).unwrap();
}

fn write_lockfile(dir: &Path, local_names: &[&str]) {
    let mut lock_body = String::from("version = 4\n");
    for name in local_names {
        lock_body.push_str(&format!("\n[[package]]\nname = \"{name}\"\nversion = \"0.1.0\"\n"));
    }
    fs::write(dir.join("Cargo.lock"), lock_body).unwrap();
}

fn base_workspace() -> tempfile::TempDir {
    let temp_dir = tempfile::tempdir().unwrap();
    create_crate(temp_dir.path(), "trusted/rustc-capture", "anneal-rustc-capture", "");
    write_root_workspace(temp_dir.path(), &["trusted/rustc-capture"], &[]);
    write_lockfile(temp_dir.path(), &["anneal-rustc-capture"]);
    temp_dir
}

fn assert_rejected(checkout: &Path, expected_needle: &str) {
    assert!(!expected_needle.is_empty(), "expected diagnostic needle must not be empty");
    let err = match check_cargo_boundary(checkout) {
        Err(err) => err,
        Ok(()) => panic!("expected cargo-boundary rejection matching {expected_needle:?}"),
    };
    assert_eq!(err.code, 1, "unexpected exit code while checking {expected_needle:?}: {err}");
    assert_eq!(
        err.phase, "cargo-boundary",
        "unexpected phase while checking {expected_needle:?}: {err}",
    );
    assert!(
        err.message.contains(expected_needle),
        "expected {expected_needle:?} in {:?}",
        err.message,
    );
}

fn write_and_reject(checkout: &Path, rel_path: &str, body: &str, needle: &str) {
    fs::write(checkout.join(rel_path), body).unwrap();
    assert_rejected(checkout, needle);
}

#[test]
fn enforces_four_zone_lattice_and_dependency_table_containment() {
    // Positive lattice: Tests -> Trusted, Crates -> Trusted (publish = true),
    // and Tools -> Crates/Tests (proc-macro = true) must pass.
    let pos_dir = tempfile::tempdir().unwrap();
    let pos_root = pos_dir.path();
    create_crate(pos_root, "trusted/rustc-capture", "anneal-rustc-capture", "");
    create_crate(pos_root, "trusted/core_lib", "core_lib", "");
    let dep_core = "core_lib = { path = \"../../trusted/core_lib\" }\n";
    create_crate(
        pos_root,
        "tests/harness",
        "harness",
        &format!("publish = false\n[dependencies]\n{dep_core}"),
    );
    create_crate(
        pos_root,
        "crates/pub_lib",
        "pub_lib",
        &format!("publish = true\n[dependencies]\n{dep_core}"),
    );
    create_crate(
        pos_root,
        "tools/tool_bin",
        "tool_bin",
        concat!(
            "publish = false\n[lib]\nproc-macro = true\n[dependencies]\n",
            "pub_lib = { path = \"../../crates/pub_lib\" }\n",
            "harness = { path = \"../../tests/harness\" }\n",
        ),
    );
    write_root_workspace(
        pos_root,
        &["trusted/rustc-capture", "trusted/core_lib", "tests/harness"],
        &["crates/pub_lib", "tools/tool_bin"],
    );
    write_lockfile(pos_root, &["anneal-rustc-capture", "core_lib", "harness"]);
    write_lockfile(&pos_root.join("crates/pub_lib"), &["pub_lib", "core_lib"]);
    write_lockfile(
        &pos_root.join("tools/tool_bin"),
        &["tool_bin", "pub_lib", "core_lib", "harness"],
    );
    check_cargo_boundary(pos_root).expect("valid four-zone lattice should pass");

    // Excluded and unknown zones are rejected inside `workspace.members`.
    let zone_ws = base_workspace();
    let zone_root = zone_ws.path();
    create_crate(zone_root, "crates/c1", "c1", "");
    create_crate(zone_root, "tools/t1", "t1", "publish = false\n");
    create_crate(zone_root, "other/o1", "o1", "");
    for (member, needle) in [
        ("crates/c1", "crates/ crate must be in workspace.exclude, not workspace.members"),
        ("tools/t1", "tools/ crate must be in workspace.exclude, not workspace.members"),
        ("other/o1", "workspace member outside trusted/, tests/, crates/, or tools/:"),
    ] {
        write_root_workspace(zone_root, &["trusted/rustc-capture", member], &[]);
        assert_rejected(zone_root, needle);
    }

    // Disallowed cross-zone edges across every Cargo dependency table.
    let lat_ws = base_workspace();
    let lat_root = lat_ws.path();
    create_crate(lat_root, "trusted/t_src", "t_src", "");
    create_crate(lat_root, "tests/s_crate", "s_crate", "publish = false\n");
    create_crate(lat_root, "crates/c_crate", "c_crate", "");
    create_crate(lat_root, "tools/u_crate", "u_crate", "publish = false\n");
    write_lockfile(&lat_root.join("crates/c_crate"), &["c_crate"]);
    write_lockfile(&lat_root.join("tools/u_crate"), &["u_crate"]);
    write_root_workspace(
        lat_root,
        &["trusted/rustc-capture", "trusted/t_src", "tests/s_crate"],
        &["crates/c_crate", "tools/u_crate"],
    );
    for (src_rel, src_name, dst_path, table) in [
        ("trusted/t_src", "t_src", "../../tests/s_crate", "dependencies"),
        ("trusted/t_src", "t_src", "../../crates/c_crate", "dev-dependencies"),
        ("trusted/t_src", "t_src", "../../tools/u_crate", "dev_dependencies"),
        ("tests/s_crate", "s_crate", "../../crates/c_crate", "build-dependencies"),
        ("tests/s_crate", "s_crate", "../../tools/u_crate", "build_dependencies"),
        ("crates/c_crate", "c_crate", "../../tests/s_crate", "target.'cfg(unix)'.dependencies"),
        ("crates/c_crate", "c_crate", "../../tools/u_crate", "dependencies"),
    ] {
        let pub_line = if src_rel.starts_with("tests/") { "publish = false\n" } else { "" };
        create_crate(
            lat_root,
            src_rel,
            src_name,
            &format!("{pub_line}[{table}]\nbad_dep = {{ path = \"{dst_path}\" }}\n"),
        );
        assert_rejected(lat_root, "path dependency violates monotonic boundary targeting");
        create_crate(lat_root, src_rel, src_name, pub_line);
    }

    // Invalid dep table, custom registry, bad path, and bad targets.
    create_crate(lat_root, "trusted/unreg", "unreg", "");
    create_crate(lat_root, "other/ext_z", "ext_z", "");
    let invalid_tbl = "dependencies = 123\n[package]\nname = \"t_src\"\nversion = \"0.1.0\"\n";
    write_and_reject(lat_root, "trusted/t_src/Cargo.toml", invalid_tbl, "invalid dependencies in");
    for (dep_line, needle) in [
        ("d = { version = \"1.0\", registry = \"custom\" }", "custom-registry"),
        ("d = { path = 123 }", "non-string path dependency"),
        ("d = { path = \"../missing\" }", "target does not exist:"),
        ("d = { path = \"../../other/ext_z\" }", "outside trusted/, tests/"),
        ("d = { path = \"../unreg\" }", "points to non-member crate:"),
    ] {
        create_crate(lat_root, "trusted/t_src", "t_src", &format!("[dependencies]\n{dep_line}\n"));
        assert_rejected(lat_root, needle);
    }
}

#[test]
fn validates_member_package_metadata_target_sections_and_cargo_lock() {
    let workspace = base_workspace();
    let root = workspace.path();
    create_crate(root, "trusted/probe", "probe", "[lib]\nproc-macro = false\n");
    create_crate(root, "tests/t_crate", "t_crate", "publish = false\n");
    create_crate(root, "tools/u_crate", "u_crate", "publish = false\n");
    write_lockfile(&root.join("tools/u_crate"), &["u_crate"]);
    write_root_workspace(
        root,
        &["trusted/rustc-capture", "trusted/probe", "tests/t_crate"],
        &["tools/u_crate"],
    );
    check_cargo_boundary(root).expect("proc-macro = false in trusted/ should be admitted");

    let no_name = "[package]\nversion = \"0.1.0\"\n";
    write_and_reject(root, "trusted/probe/Cargo.toml", no_name, "missing package.name in");
    create_crate(root, "trusted/probe", "", "");
    assert_rejected(root, "missing package.name in");
    create_crate(root, "trusted/probe", "probe", "");

    for (rel, pkg, extra, needle) in [
        ("tests/t_crate", "t_crate", "", "non-trusted test crate must set publish = false"),
        ("tests/t_crate", "t_crate", "publish = true\n", "non-trusted test crate must set"),
        ("tools/u_crate", "u_crate", "", "non-trusted tool crate must set publish = false"),
        ("tools/u_crate", "u_crate", "publish = true\n", "non-trusted tool crate must set"),
    ] {
        create_crate(root, rel, pkg, extra);
        assert_rejected(root, needle);
        create_crate(root, rel, pkg, "publish = false\n");
    }

    for (sec_toml, needle) in [
        ("[[bin]]\nname = \"b\"\nproc_macro = true\n", "bin.proc_macro"),
        ("[[example]]\nname = \"e\"\ncrate_type = [\"proc-macro\"]\n", "crate_type"),
        ("[[test]]\nname = \"t\"\ncrate-type = \"lib\"\n", "test.crate-type"),
        ("[[bench]]\nname = \"b\"\ncrate-type = [123]\n", "bench.crate-type entry"),
        ("[lib]\npath = 123\n", "invalid lib.path in"),
    ] {
        create_crate(root, "trusted/probe", "probe", sec_toml);
        assert_rejected(root, needle);
    }
    create_crate(root, "trusted/probe", "probe", "");

    let sha = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let base_lock = format!(
        "version = 4\n[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
         [[package]]\nname = \"probe\"\nversion = \"0.1.0\"\n\
         [[package]]\nname = \"t_crate\"\nversion = \"0.1.0\"\n\
         [[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{sha}\"\n"
    );
    fs::write(root.join("Cargo.lock"), &base_lock).unwrap();
    check_cargo_boundary(root).expect("valid crates.io Cargo.lock should pass");

    let git_lock = "version = 4\n[[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n\
                    source = \"git+https://example.invalid/repo.git\"\n";
    let bad_sha = "version = 4\n[[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n\
                   source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
                   checksum = \"bad\"\n";
    let local_sha = format!(
        "version = 4\n[[package]]\nname = \"probe\"\nversion = \"0.1.0\"\nchecksum = \"{sha}\"\n"
    );
    let rogue = "version = 4\n[[package]]\nname = \"rogue\"\nversion = \"0.1.0\"\n";
    for (content, needle) in [
        ("version = 3\n", "Cargo.lock must have version = 4"),
        (git_lock, "untrusted dependency source in Cargo.lock"),
        (bad_sha, "missing or invalid checksum in Cargo.lock"),
        (&local_sha, "untrusted local package without source in Cargo.lock"),
        (rogue, "untrusted local package without source in Cargo.lock"),
    ] {
        write_and_reject(root, "Cargo.lock", content, needle);
    }

    let outside = tempfile::tempdir().unwrap();
    let outside_lock = outside.path().join("Cargo.lock");
    fs::write(&outside_lock, &base_lock).unwrap();
    fs::remove_file(root.join("Cargo.lock")).unwrap();
    symlink(&outside_lock, root.join("Cargo.lock")).unwrap();
    assert_rejected(root, "expected a regular file");
}

#[test]
fn validates_excluded_subworkspaces_trees_and_root_manifest() {
    let workspace = base_workspace();
    let root = workspace.path();
    create_crate(root, "crates/c1", "c1", "");
    write_root_workspace(root, &["trusted/rustc-capture"], &["crates/c1"]);
    assert_rejected(root, "missing required Cargo.lock in");

    write_lockfile(&root.join("crates/c1"), &["c1"]);
    check_cargo_boundary(root).expect("valid excluded crates/ member with Cargo.lock passes");
    write_and_reject(
        root,
        "crates/c1/Cargo.toml",
        "[workspace]\nmembers = []\n",
        "disallowed [workspace] in excluded crate outside tools/:",
    );
    create_crate(root, "crates/c1", "c1", "");

    create_crate(root, "tools/ws/sub", "ws_sub", "publish = false\n");
    write_lockfile(&root.join("tools/ws"), &["ws_sub"]);
    write_root_workspace(root, &["trusted/rustc-capture"], &["crates/c1", "tools/ws"]);
    for (ws_toml, needle) in [
        ("[workspace]\nresolver = \"1\"\nmembers = [\"sub\"]\n", "[workspace] resolver must be"),
        (
            "[workspace]\nresolver = \"2\"\nmembers = [\"sub\"]\nexclude = [\"x\"]\n",
            "workspace.exclude",
        ),
        ("[workspace]\nresolver = \"2\"\nmembers = [\"../escape\"]\n", "unclean member path in"),
    ] {
        write_and_reject(root, "tools/ws/Cargo.toml", ws_toml, needle);
    }
    let valid_ws = "[workspace]\nresolver = \"2\"\nmembers = [\"sub\"]\n";
    fs::write(root.join("tools/ws/Cargo.toml"), valid_ws).unwrap();
    check_cargo_boundary(root).expect("valid excluded tools/ subworkspace passes");
    fs::remove_file(root.join("tools/ws/Cargo.lock")).unwrap();
    assert_rejected(root, "missing required Cargo.lock in");
    write_lockfile(&root.join("tools/ws"), &["ws_sub"]);

    // `scan_excluded_tree` checks across `crates/` and `tools/`.
    let outside = tempfile::tempdir().unwrap();
    fs::write(outside.path().join("dummy"), b"x").unwrap();
    fs::create_dir_all(root.join("crates/c1/sub")).unwrap();
    let tc_needle = "forbidden Cargo/toolchain override under crates/:";
    write_and_reject(root, "crates/c1/sub/rust-toolchain.toml", "[toolchain]\n", tc_needle);
    fs::remove_dir_all(root.join("crates/c1/sub")).unwrap();

    fs::create_dir_all(root.join("tools/unreg")).unwrap();
    let toml_needle = "unregistered Cargo manifest under tools/:";
    write_and_reject(root, "tools/unreg/Cargo.toml", "[package]\nname=\"u\"\n", toml_needle);
    fs::remove_file(root.join("tools/unreg/Cargo.toml")).unwrap();
    write_and_reject(root, "tools/unreg/Cargo.lock", "version = 4\n", "unregistered Cargo.lock");
    fs::remove_dir_all(root.join("tools/unreg")).unwrap();

    symlink(outside.path(), root.join("tools/sym")).unwrap();
    assert_rejected(root, "disallowed symlink under tools/:");
    fs::remove_dir_all(root.join("tools")).unwrap();
    write_root_workspace(root, &["trusted/rustc-capture"], &[]);
    fs::remove_dir_all(root.join("crates")).unwrap();
    symlink(outside.path(), root.join("crates")).unwrap();
    assert_rejected(root, "crates/ must be a regular directory");
    fs::remove_file(root.join("crates")).unwrap();
    fs::write(root.join("flake.nix"), "{}\n").unwrap();
    fs::write(root.join("flake.lock"), "{}\n").unwrap();
    let root_files = ["Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"];
    let entries: Vec<String> = root_files
        .iter()
        .enumerate()
        .map(|(idx, rel)| {
            let dig = anneal_audit::sha256_file(&root.join(rel), "cargo-boundary").unwrap();
            format!("{dig} {}{rel}", if idx == 0 { "*" } else { " " })
        })
        .collect();
    let valid_manifest = format!("# comment\n{}\n", entries.join("\n"));
    let rm_rel = "trusted/root-manifest.sha256";
    fs::write(root.join(rm_rel), &valid_manifest).unwrap();
    check_cargo_boundary(root).expect("valid root-manifest.sha256 passes");
    write_and_reject(root, rm_rel, &format!("{valid_manifest}{}\n", entries[0]), "duplicate entry");
    let bad_sha = valid_manifest.replacen(&entries[0][..64], &"f".repeat(64), 1);
    write_and_reject(root, rm_rel, &bad_sha, "root TCB manifest digest mismatch");
    for missing in root_files {
        let kept: Vec<String> = entries.iter().filter(|l| !l.ends_with(missing)).cloned().collect();
        let needle = format!("root-manifest.sha256 missing required entry: {missing}");
        write_and_reject(root, rm_rel, &kept.join("\n"), &needle);
    }
    fs::remove_file(root.join(rm_rel)).unwrap();
    symlink(outside.path().join("dummy"), root.join(rm_rel)).unwrap();
    assert_rejected(root, "expected a regular file");
}
