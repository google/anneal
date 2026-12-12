// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::fs;

use super::*;

struct CfgFx {
    _dir: tempfile::TempDir,
    root: std::path::PathBuf,
    pkg: std::path::PathBuf,
    cargo_home: std::path::PathBuf,
    path_env: std::ffi::OsString,
    counter: std::cell::Cell<usize>,
}

impl CfgFx {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().to_path_buf();
        let pkg = root.join("pkg");
        let cargo_home = root.join("custom-cargo-home");
        fs::create_dir_all(pkg.join("src")).unwrap();
        fs::create_dir_all(pkg.join("proof")).unwrap();
        fs::create_dir_all(pkg.join(".cargo")).unwrap();
        fs::create_dir_all(&cargo_home).unwrap();
        fs::write(
            pkg.join("Cargo.toml"),
            "[package]\nname = \"cfg_edge\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(pkg.join("src/lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
        fs::write(pkg.join("proof/Spec.lean"), b"-- stub\n").unwrap();
        let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
        if let Some(op) = env::var_os("PATH") {
            paths.extend(env::split_paths(&op));
        }
        let path_env = env::join_paths(paths).unwrap();
        Self { _dir: dir, root, pkg, cargo_home, path_env, counter: std::cell::Cell::new(0) }
    }

    fn probe(
        &self,
        use_custom_home: bool,
    ) -> (std::process::Output, serde_json::Value, std::path::PathBuf) {
        let n = self.counter.get();
        self.counter.set(n + 1);
        let ev = self.root.join(format!("ev-{n}"));
        let mut cmd = command(Route::Direct, &self.root);
        cmd.env("PATH", &self.path_env);
        if use_custom_home {
            cmd.env("CARGO_HOME", &self.cargo_home);
        }
        // Pass `--capture`, `--sysroot`, and `--lean` unconditionally so the
        // test stays hermetic even when `anneal-rustc-capture` exists on PATH.
        cmd.args(["verify", "--format", "json", "--manifest-path"])
            .arg(self.pkg.join("Cargo.toml"))
            .arg("--proof-dir")
            .arg(self.pkg.join("proof"))
            .arg("--capture")
            .arg(self.root.join("missing-capture"))
            .arg("--sysroot")
            .arg(&self.root)
            .arg("--lean")
            .arg(self.root.join("missing-lean"))
            .arg("--artifacts")
            .arg(&ev);
        let out = cmd.output().unwrap();
        let rec: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        (out, rec, ev)
    }

    fn admit(&self, rel: &str, bytes: &[u8], use_home: bool) {
        let path = if use_home { self.cargo_home.join(rel) } else { self.pkg.join(rel) };
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        let (out, rec, _) = self.probe(use_home);
        assert_result(&out, 2, "", "");
        assert_eq!(rec["phase"], "capture-tool", "{rel}: {rec}");
        fs::remove_file(&path).unwrap();
    }

    fn reject(&self, rel: &str, bytes: &[u8], use_home: bool, needle: &str) {
        let path = if use_home { self.cargo_home.join(rel) } else { self.pkg.join(rel) };
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, bytes).unwrap();
        let (out, rec, ev) = self.probe(use_home);
        fs::remove_file(&path).unwrap();
        assert_reject(&out, &rec, &ev, needle, rel);
    }
}

fn assert_reject(
    out: &std::process::Output,
    rec: &serde_json::Value,
    ev: &Path,
    needle: &str,
    label: &str,
) {
    assert_result(out, 1, "", "");
    assert_eq!(rec["status"], "unsupported", "{label}: {rec}");
    assert_eq!(rec["phase"], "cargo", "{label}: {rec}");
    assert!(
        rec["detail"].as_str().unwrap_or("").contains(needle),
        "{label}: expected {needle:?} in {rec}"
    );
    assert!(!ev.join("request.json").exists(), "{label}: unexpected request.json");
}

#[test]
fn admits_valid_integers_escapes_dotted_keys_tabs_crlf_and_arrays() {
    let fx = CfgFx::new();

    // Exercise every allowed workspace table, integer form, escape sequence,
    // literal string, tab, dotted key, CRLF line ending, and multi-line array.
    let valid_ws = "\r\n# leading comment\r\n\r\n\
        [ alias ] # trailing comment\r\n\
        empty_basic = \"\" # end comment\r\n\
        empty_lit = '' # literal comment\r\n\
        lit_bs = 'no\\escape' # keep backslash\r\n\
        esc = \"\\b\\t\\n\\f\\r\\e\\\"\\\\\\x41\\u0041\\U00000041\"\r\n\
        ints = [0, +0, -0, +42, -1_000, 1_2_3,]\r\n\
        mixed = [\r\n\ttrue,\r\n\tfalse,\r\n\t# array comment\r\n\r\n\
        \t0,\r\n\t-5,\r\n\t'lit',\r\n\t\"esc\\n\"\r\n]\r\n\
        arr_empty = []\r\n\
        arr_one = [\"a\"]\r\n\
        arr_trail = [\"a\",]\r\n\
        [ term . progress ]\r\n\
        \ta . b-c\t. d_e = true\t# tabbed dotted key\r\n\
        when = 'never'\r\n\
        [doc]\r\nbrowser = [\"echo\"]\r\n\
        [cargo-new]\r\nvcs = \"none\"\r\n\
        [future-incompat-report]\r\nfrequency = \"never\"\r\n";
    fx.admit(".cargo/config.toml", valid_ws.as_bytes(), false);

    // Confirm `AmbientHost` accepts `net`, `registries`, `registry`, `source`.
    let valid_home = "\
        [alias]\nb = \"b\"\n\
        [term]\ncolor = 'auto'\n\
        [doc]\nbrowser = [\"x\"]\n\
        [cargo-new]\nvcs = 'none'\n\
        [future-incompat-report]\nfrequency = 'never'\n\
        [net]\noffline = true\nretry = +3\n\
        [registries.corp]\nindex = \"sparse+https://example.invalid/\"\n\
        [registry]\ndefault = \"corp\"\n\
        [source.crates-io]\nreplace-with = \"vendored\"\n";
    fx.admit("config.toml", valid_home.as_bytes(), true);
}

#[test]
fn rejects_integer_string_escape_key_header_and_control_edges() {
    let fx = CfgFx::new();

    for (label, body, needle) in [
        ("int_00", "[alias]\nk = 00\n", "unsupported value"),
        ("int_01", "[alias]\nk = 01\n", "unsupported value"),
        ("int_neg01", "[alias]\nk = -01\n", "unsupported value"),
        ("int_pos01", "[alias]\nk = +01\n", "unsupported value"),
        ("int_lead_", "[alias]\nk = _1\n", "unsupported value"),
        ("int_trail_", "[alias]\nk = 1_\n", "unsupported value"),
        ("int_dbl_", "[alias]\nk = 1__2\n", "unsupported value"),
        ("int_plus", "[alias]\nk = +\n", "unsupported value"),
        ("int_minus", "[alias]\nk = -\n", "unsupported value"),
        ("int_hex_u", "[alias]\nk = 1_a\n", "unsupported value"),
        ("int_exp", "[alias]\nk = 1e5\n", "unsupported value"),
        ("bool_bad", "[alias]\nk = tru\n", "unsupported value"),
        ("esc_x_short", "[alias]\nk = \"\\x4\"\n", "invalid string escape"),
        ("esc_x_hex", "[alias]\nk = \"\\x4g\"\n", "invalid string escape"),
        ("esc_u_short", "[alias]\nk = \"\\u004\"\n", "invalid string escape"),
        ("esc_u_hex", "[alias]\nk = \"\\u004g\"\n", "invalid string escape"),
        ("esc_bigu_short", "[alias]\nk = \"\\U0000004\"\n", "invalid string escape"),
        ("esc_bigu_hex", "[alias]\nk = \"\\U0000004g\"\n", "invalid string escape"),
        ("esc_eof", "[alias]\nk = \"abc\\", "invalid string escape"),
        ("str_unterm", "[alias]\nk = \"abc\n", "unterminated string"),
        ("lit_unterm", "[alias]\nk = 'abc\n", "unterminated literal string"),
        ("lit_trail", "[alias]\nk = 'a' trailing\n", "unexpected trailing text"),
        ("str_trail", "[alias]\nk = \"a\" trailing\n", "unexpected trailing text"),
        ("int_trail", "[alias]\nk = 0 trailing\n", "unexpected trailing text"),
        ("ml_str", "[alias]\nk = \"\"\"a\"\"\"\n", "multi-line string"),
        ("ml_lit", "[alias]\nk = '''a'''\n", "multi-line string"),
        ("inline_tbl", "[alias]\nk = { a = 1 }\n", "inline table"),
        ("hdr_trail_empty", "[alias.]\n", "malformed header"),
        ("hdr_lead_dot", "[.alias]\n", "malformed header"),
        ("hdr_dbl_dot", "[alias..sub]\n", "malformed header"),
        ("hdr_trail", "[alias] trailing\n", "unexpected trailing text"),
        ("hdr_aot", "[[alias]]\n", "array of tables"),
        ("hdr_unclosed", "[alias\n", "malformed header"),
        ("key_dbl_dot", "[alias]\na..b = 1\n", "unsupported key"),
        ("key_lead_dot", "[alias]\n.a = 1\n", "unsupported key"),
        ("key_trail_dot", "[alias]\na. = 1\n", "unsupported key"),
        ("key_bad_char", "[alias]\na$b = 1\n", "unsupported key"),
        ("key_quoted", "[alias]\n\"a\" = 1\n", "unsupported key"),
        ("line_no_eq", "[alias]\nnoequals\n", "unrecognized line"),
        ("top_level_key", "paths = []\n", "top-level key paths"),
        (
            "dup_dotted_subtable",
            "[term]\nprogress.when = \"never\"\n[term.progress]\nwhen = \"never\"\n",
            "duplicate key term.progress.when",
        ),
        ("dup_table_ws", "[alias]\n[ alias ]\n", "duplicate table [alias]"),
        ("ctrl_nul", "[alias]\nk = \"\u{0000}\"\n", "control character"),
        ("ctrl_vt", "[alias]\nk = \"\u{000b}\"\n", "control character"),
        ("ctrl_del", "[alias]\nk = \"\u{007f}\"\n", "control character"),
        ("bom", "\u{feff}[alias]\n", "byte-order mark"),
    ] {
        fx.reject(".cargo/config.toml", body.as_bytes(), false, needle);
        let _ = label;
    }
}

#[test]
fn rejects_array_syntax_and_reports_exact_offending_lines() {
    let fx = CfgFx::new();

    for (label, body, needle) in [
        ("arr_lead_comma", "[alias]\nb = [, \"a\"]\n", "line 2: unsupported value"),
        ("arr_dbl_comma", "[alias]\nb = [\"a\",, \"b\"]\n", "line 2: unsupported value"),
        ("arr_missing_comma", "[alias]\nb = [\n  \"a\"\n  \"b\"\n]\n", "line 4: malformed array"),
        ("arr_nested", "[alias]\nb = [\n  [\"a\"]\n]\n", "line 3: nested array"),
        ("arr_trail", "[alias]\nb = [\"a\"] trailing\n", "line 2: unexpected trailing text"),
        (
            "arr_unterm_line",
            "[alias]\nb = [\n  \"a\",\n  # still open\n",
            "line 2: unterminated array",
        ),
        (
            "arr_ctrl_vt",
            "[alias]\nb = [\n  \"ok\",\n  \"x\u{000b}\",\n]\n",
            "line 4: control character in array",
        ),
    ] {
        fx.reject(".cargo/config.toml", body.as_bytes(), false, needle);
        let _ = label;
    }
}

#[test]
fn enforces_max_config_bytes_special_files_dual_files_and_table_policies() {
    let fx = CfgFx::new();

    // Exact `MAX_CONFIG_BYTES` (65536) is admitted; `65537` bytes is rejected.
    let header = b"[alias]\n";
    let mut exact = Vec::with_capacity(65_536);
    exact.extend_from_slice(header);
    exact.resize(65_536, b' ');
    exact[header.len()] = b'#';
    fx.admit(".cargo/config.toml", &exact, false);

    let mut over = exact;
    over.push(b' ');
    assert_eq!(over.len(), 65_537);
    fx.reject(".cargo/config.toml", &over, false, "larger than 65536 bytes");

    // Non-UTF-8 file inside workspace fails closed.
    fx.reject(".cargo/config.toml", b"[alias]\n# \xff\n", false, "not UTF-8");

    // Directory named `.cargo/config.toml` fails closed.
    let dir_cfg = fx.pkg.join(".cargo/config.toml");
    fs::create_dir(&dir_cfg).unwrap();
    let (out, rec, ev) = fx.probe(false);
    fs::remove_dir(&dir_cfg).unwrap();
    assert_reject(&out, &rec, &ev, "not a regular file", "dir config.toml");

    // Symlinked workspace `.cargo/config.toml` fails closed.
    #[cfg(unix)]
    {
        let target = fx.root.join("real-cfg.toml");
        fs::write(&target, b"[alias]\nb = \"build\"\n").unwrap();
        let link = fx.pkg.join(".cargo/config.toml");
        std::os::unix::fs::symlink(&target, &link).unwrap();
        let (out, rec, ev) = fx.probe(false);
        fs::remove_file(&link).unwrap();
        assert_reject(&out, &rec, &ev, "symlink", "symlink config.toml");
    }

    // Both `.cargo/config.toml` and `.cargo/config` are checked when present.
    fs::write(fx.pkg.join(".cargo/config.toml"), b"[alias]\nb = \"build\"\n").unwrap();
    fx.reject(".cargo/config", b"[net]\nretry = 1\n", false, ".cargo/config: table [net]");
    fs::remove_file(fx.pkg.join(".cargo/config.toml")).unwrap();

    // `net`/`registries`/`registry`/`source` are refused in workspace only.
    for tbl in ["net", "registries", "registry", "source"] {
        let cfg = format!("[{tbl}]\n");
        let needle = format!("table [{tbl}]");
        fx.reject(".cargo/config.toml", cfg.as_bytes(), false, &needle);
    }

    // Compilation and override tables are refused in both workspace and host.
    for (tbl, body) in [
        ("build", "[build]\nrustflags = []\n"),
        ("target", "[target.'cfg(all())']\nrustflags = []\n"),
        ("profile", "[profile.dev]\nopt-level = 3\n"),
        ("unstable", "[unstable]\nbuild-std = [\"core\"]\n"),
        ("env", "[env]\nX = \"1\"\n"),
        ("patch", "[patch.crates-io]\na = { path = \"x\" }\n"),
        ("http", "[http]\nproxy = \"http://x\"\n"),
        ("install", "[install]\nroot = \"/tmp/x\"\n"),
        ("resolver", "[resolver]\nincompatible-rust-versions = \"allow\"\n"),
    ] {
        let needle = format!("table [{tbl}]");
        fx.reject(".cargo/config.toml", body.as_bytes(), false, &needle);
        fx.reject("config.toml", body.as_bytes(), true, &needle);
    }
}
