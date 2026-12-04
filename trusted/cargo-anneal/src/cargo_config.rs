// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fail-closed admission of benign `.cargo/config{,.toml}` and
//! `$CARGO_HOME/config{,.toml}` files for Cargo-based shortcuts.
//!
//! Cargo shortcuts (`verify --manifest-path`, `shard-plan --manifest-path`)
//! build their own `rustc` invocation instead of running Cargo, so any Cargo
//! configuration that would change compilation (flags, wrappers, targets,
//! environment, patches, profiles, ...) cannot be honored and must be refused.
//! Two fail-closed policies share one deliberately small TOML subset parser:
//!
//! - [`CargoConfigPolicy::InWorkspace`] (`source_root..=workspace_root`) admits
//!   only [`ALLOWED_TABLES`]: command aliases, terminal output, `cargo doc`
//!   browser settings, `cargo new` templates, and future-incompatibility
//!   reporting.
//! - [`CargoConfigPolicy::AmbientHost`] (ancestors strictly above
//!   `workspace_root` and `$CARGO_HOME/config{,.toml}`) additionally admits
//!   `net`, `registries`, `registry`, and `source` (`[source.crates-io]`,
//!   `[source.vendored-sources]`, ...) needed by offline or vendored developer
//!   and CI Cargo homes while still rejecting `[build]`, `[target]`,
//!   `[profile]`, `[unstable]`, `[env]`, `[patch]`, `[http]`, `[install]`, and
//!   all other tables.
//!
//! Both policies check files against the same restricted TOML grammar:
//!
//! - blank lines and `#` comments;
//! - single-line `[table]` or `[table.sub.key]` headers with bare-key
//!   segments, whose top-level table is allowed by the active policy;
//! - `key = value` entries (bare or dotted bare keys) inside such a table,
//!   whose value is a single-line basic or literal string, a boolean, a
//!   decimal integer, or an array of those (which may span lines).
//!
//! Anything else, including multi-line strings, inline tables, arrays of
//! tables, quoted keys, top-level keys, duplicate tables or keys, and any line
//! this parser does not fully understand, is rejected. Rejecting a valid but
//! unusual file only sends the user to an explicit `--request`; admitting a
//! file whose meaning this parser misread could silently drop configuration
//! the user expects to apply.

use std::{
    collections::BTreeSet,
    fs,
    io::{self, Read as _},
    path::Path,
};

/// Lists the top-level Cargo configuration tables that never affect how
/// `rustc` compiles the crate inside `source_root..=workspace_root`: command
/// aliases, terminal output, `cargo doc` browser settings, `cargo new`
/// templates, and future-incompatibility reporting.
pub const ALLOWED_TABLES: &[&str] =
    &["alias", "term", "doc", "cargo-new", "future-incompat-report"];

/// Lists the top-level Cargo configuration tables admitted in ambient host
/// configuration (ancestors strictly above `workspace_root` and `$CARGO_HOME`):
/// [`ALLOWED_TABLES`] plus `net`, `registries`, `registry`, and `source` for
/// offline or vendored host setups (dependency-free shortcut crates never
/// resolve external crates or sources during `rustc` capture).
pub const ALLOWED_AMBIENT_HOST_TABLES: &[&str] = &[
    "alias",
    "term",
    "doc",
    "cargo-new",
    "future-incompat-report",
    "net",
    "registries",
    "registry",
    "source",
];

/// Selects which non-compilation Cargo configuration tables are admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CargoConfigPolicy {
    /// Package and workspace directories (`source_root..=workspace_root`).
    InWorkspace,
    /// Ancestor directories strictly above `workspace_root` and `$CARGO_HOME`.
    AmbientHost,
}

impl CargoConfigPolicy {
    /// Return the top-level Cargo tables admitted under this policy.
    pub const fn allowed_tables(self) -> &'static [&'static str] {
        match self {
            Self::InWorkspace => ALLOWED_TABLES,
            Self::AmbientHost => ALLOWED_AMBIENT_HOST_TABLES,
        }
    }
}

/// Bounds the size of an admitted config file.
pub const MAX_CONFIG_BYTES: u64 = 64 * 1024;

/// Bounds the size of a `Cargo.toml` manifest inspected by the Cargo shortcut.
pub const MAX_MANIFEST_BYTES: u64 = 1024 * 1024;

/// Maximum nesting depth of arrays and inline tables in a `Cargo.toml`
/// manifest.
const MAX_MANIFEST_DEPTH: usize = 64;

/// Check the Cargo configuration file at `path` under `policy`.
///
/// Returns `Ok(())` only for a regular, non-symlink, UTF-8 file of at most
/// [`MAX_CONFIG_BYTES`] that lies entirely within `policy`'s admitted subset.
/// Otherwise returns a short reason suitable for a failure detail.
pub fn check_config_file(path: &Path, policy: CargoConfigPolicy) -> Result<(), String> {
    let text = read_regular_utf8_no_follow(path, MAX_CONFIG_BYTES)?;
    check_config_text(&text, policy)
}

/// Check a `Cargo.toml` package or workspace manifest at `path` for tables
/// that change compilation semantics beyond what the Cargo shortcut reproduces.
///
/// Fails closed on symlinks, non-regular files, oversized or non-UTF-8 files,
/// unparseable TOML, and manifests defining `[profile.*]`, `[patch.*]`,
/// `[replace]`, `[lints]`, or `[workspace.lints]` in any TOML spelling
/// (standard tables, array-of-tables headers, quoted/escaped keys, dotted keys,
/// or inline tables).
pub fn check_cargo_manifest_file(path: &Path) -> Result<(), String> {
    let text = read_regular_utf8_no_follow(path, MAX_MANIFEST_BYTES)?;
    check_cargo_manifest_text(&text)
}

/// Read a regular, non-symlink UTF-8 file of at most `max_bytes` bytes.
fn read_regular_utf8_no_follow(path: &Path, max_bytes: u64) -> Result<String, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("cannot inspect: {e}"))?;
    if meta.file_type().is_symlink() {
        return Err("symlink".to_owned());
    }
    if !meta.is_file() {
        return Err("not a regular file".to_owned());
    }
    if meta.len() > max_bytes {
        return Err(format!("larger than {max_bytes} bytes"));
    }
    let bytes = read_bounded_no_follow(path, max_bytes).map_err(|e| format!("cannot read: {e}"))?;
    if bytes.len() as u64 > max_bytes {
        return Err(format!("larger than {max_bytes} bytes"));
    }
    String::from_utf8(bytes).map_err(|_| "not UTF-8".to_owned())
}

/// Read at most `max_bytes + 1` bytes, refusing to follow a symlink
/// planted after the metadata check and rejecting a non-regular open handle.
fn read_bounded_no_follow(path: &Path, max_bytes: u64) -> io::Result<Vec<u8>> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = opts.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("not a regular file"));
    }
    let mut bytes = Vec::new();
    file.take(max_bytes + 1).read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Check Cargo configuration `text` against the subset admitted by `policy`.
pub fn check_config_text(text: &str, policy: CargoConfigPolicy) -> Result<(), String> {
    let allowed_tables = policy.allowed_tables();
    if text.starts_with('\u{feff}') {
        return Err("byte-order mark".to_owned());
    }
    let mut lines = text.split('\n').enumerate().peekable();
    let mut section: Option<String> = None;
    let mut tables = BTreeSet::new();
    let mut keys = BTreeSet::new();
    while let Some((index, raw)) = lines.next() {
        let line_no = index + 1;
        let line = raw.strip_suffix('\r').unwrap_or(raw);
        let at = |reason: &str| format!("line {line_no}: {reason}");
        if line.chars().any(|c| c.is_control() && c != '\t') {
            return Err(at("control character"));
        }
        let trimmed = line.trim_matches([' ', '\t']);
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix('[') {
            if rest.starts_with('[') {
                return Err(at("array of tables"));
            }
            // Name a forbidden bare top-level table (such as `target` in
            // `[target.'cfg(..)']`) before judging the rest of the header.
            let first = rest.split(['.', ']']).next().unwrap_or("").trim_matches([' ', '\t']);
            if parse_key_path(first).is_some() && !allowed_tables.contains(&first) {
                return Err(format!("table [{first}]"));
            }
            let (header, after) = rest.split_once(']').ok_or_else(|| at("malformed header"))?;
            expect_line_end(after).map_err(|r| at(&r))?;
            let segments = parse_key_path(header).ok_or_else(|| at("malformed header"))?;
            if !allowed_tables.contains(&segments[0]) {
                return Err(format!("table [{}]", segments[0]));
            }
            let name = segments.join(".");
            if !tables.insert(name.clone()) {
                return Err(at(&format!("duplicate table [{name}]")));
            }
            section = Some(name);
            continue;
        }
        let (key, value) = trimmed.split_once('=').ok_or_else(|| at("unrecognized line"))?;
        let segments = parse_key_path(key).ok_or_else(|| at("unsupported key"))?;
        let Some(current) = &section else {
            return Err(format!("top-level key {}", segments.join(".")));
        };
        let full = format!("{current}.{}", segments.join("."));
        if !keys.insert(full.clone()) {
            return Err(at(&format!("duplicate key {full}")));
        }
        let value = value.trim_start_matches([' ', '\t']);
        if let Some(mut rest) = value.strip_prefix('[') {
            // Arrays may span lines; each continuation line holds more
            // elements, separators, comments, or the closing bracket.
            // Errors name the line being scanned, while an unterminated
            // array names the line that opened it.
            let mut expect_element = true;
            let mut cur_no = line_no;
            let at_cur = |cur_no: usize, reason: &str| format!("line {cur_no}: {reason}");
            loop {
                match scan_array(rest, &mut expect_element).map_err(|r| at_cur(cur_no, &r))? {
                    ArrayScan::Closed(after) => {
                        expect_line_end(after).map_err(|r| at_cur(cur_no, &r))?;
                        break;
                    }
                    ArrayScan::Open => {
                        let Some((next_index, next)) = lines.next() else {
                            return Err(at("unterminated array"));
                        };
                        cur_no = next_index + 1;
                        let next = next.strip_suffix('\r').unwrap_or(next);
                        if next.chars().any(|c| c.is_control() && c != '\t') {
                            return Err(at_cur(cur_no, "control character in array"));
                        }
                        rest = next;
                    }
                }
            }
        } else {
            let after = scan_scalar(value).map_err(|r| at(&r))?;
            expect_line_end(after).map_err(|r| at(&r))?;
        }
    }
    Ok(())
}

/// Parse a dotted path of bare keys (`a.b-c.d_e`), allowing spaces or tabs
/// around each segment, and return its segments.
fn parse_key_path(raw: &str) -> Option<Vec<&str>> {
    let segments: Vec<&str> = raw.split('.').map(|s| s.trim_matches([' ', '\t'])).collect();
    let bare = |s: &&str| {
        !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    };
    segments.iter().all(bare).then_some(segments)
}

/// Accept only trailing whitespace or a `#` comment.
fn expect_line_end(rest: &str) -> Result<(), String> {
    let rest = rest.trim_start_matches([' ', '\t']);
    if rest.is_empty() || rest.starts_with('#') {
        Ok(())
    } else {
        Err("unexpected trailing text".to_owned())
    }
}

/// Scan one scalar value at the start of `s` and return the remaining text.
fn scan_scalar(s: &str) -> Result<&str, String> {
    if s.starts_with("\"\"\"") || s.starts_with("'''") {
        return Err("multi-line string".to_owned());
    }
    if let Some(rest) = s.strip_prefix('"') {
        return scan_basic_string(rest);
    }
    if let Some(rest) = s.strip_prefix('\'') {
        let end = rest.find('\'').ok_or_else(|| "unterminated literal string".to_owned())?;
        return Ok(&rest[end + 1..]);
    }
    if s.starts_with('{') {
        return Err("inline table".to_owned());
    }
    let end = s.find([' ', '\t', ',', ']', '#']).unwrap_or(s.len());
    let (token, rest) = s.split_at(end);
    if matches!(token, "true" | "false") || is_decimal_integer(token) {
        Ok(rest)
    } else {
        Err("unsupported value".to_owned())
    }
}

/// Scan the remainder of a single-line basic string after its opening quote.
fn scan_basic_string(s: &str) -> Result<&str, String> {
    let mut chars = s.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => return Ok(&s[i + 1..]),
            '\\' => {
                let digits = match chars.next() {
                    Some((_, 'b' | 't' | 'n' | 'f' | 'r' | 'e' | '"' | '\\')) => 0,
                    Some((_, 'x')) => 2,
                    Some((_, 'u')) => 4,
                    Some((_, 'U')) => 8,
                    _ => return Err("invalid string escape".to_owned()),
                };
                for _ in 0..digits {
                    match chars.next() {
                        Some((_, h)) if h.is_ascii_hexdigit() => {}
                        _ => return Err("invalid string escape".to_owned()),
                    }
                }
            }
            _ => {}
        }
    }
    Err("unterminated string".to_owned())
}

/// Return whether `token` is a TOML decimal integer (`0`, `-12`, `1_000`).
fn is_decimal_integer(token: &str) -> bool {
    let digits = token.strip_prefix(['+', '-']).unwrap_or(token);
    let bytes = digits.as_bytes();
    !bytes.is_empty()
        && bytes.iter().all(|b| b.is_ascii_digit() || *b == b'_')
        && bytes[0].is_ascii_digit()
        && bytes[bytes.len() - 1].is_ascii_digit()
        && !digits.contains("__")
        && (bytes[0] != b'0' || bytes.len() == 1)
}

enum ArrayScan<'a> {
    Closed(&'a str),
    Open,
}

/// Scan array content on one line, tracking whether an element or a
/// separator comes next across continuation lines.
fn scan_array<'a>(mut s: &'a str, expect_element: &mut bool) -> Result<ArrayScan<'a>, String> {
    loop {
        s = s.trim_start_matches([' ', '\t']);
        if s.is_empty() || s.starts_with('#') {
            return Ok(ArrayScan::Open);
        }
        if let Some(rest) = s.strip_prefix(']') {
            return Ok(ArrayScan::Closed(rest));
        }
        if *expect_element {
            if s.starts_with('[') {
                return Err("nested array".to_owned());
            }
            s = scan_scalar(s)?;
            *expect_element = false;
        } else if let Some(rest) = s.strip_prefix(',') {
            s = rest;
            *expect_element = true;
        } else {
            return Err("malformed array".to_owned());
        }
    }
}

/// Check `Cargo.toml` manifest `text` for unsupported compilation-affecting
/// sections and keys (`[profile.*]`, `[patch.*]`, `[replace]`, `[lints]`,
/// `[workspace.lints]`, `cargo-features`, `package.forced-target`, and
/// `package.default-target`) using a fail-closed TOML parser.
pub fn check_cargo_manifest_text(text: &str) -> Result<(), String> {
    if text.starts_with('\u{feff}') {
        return Err("byte-order mark".to_owned());
    }
    ManifestParser::new(text).parse_document()
}

fn forbidden_manifest_section(path: &[String]) -> Option<&'static str> {
    match path.first().map(String::as_str) {
        Some("profile") => Some("table [profile]"),
        Some("patch") => Some("table [patch]"),
        Some("replace") => Some("table [replace]"),
        Some("lints") => Some("table [lints]"),
        Some("workspace") if path.get(1).map(String::as_str) == Some("lints") => {
            Some("table [workspace.lints]")
        }
        Some("cargo-features") => Some("key cargo-features"),
        Some("package" | "project") if path.get(1).map(String::as_str) == Some("forced-target") => {
            Some("key package.forced-target")
        }
        Some("package" | "project")
            if path.get(1).map(String::as_str) == Some("default-target") =>
        {
            Some("key package.default-target")
        }
        _ => None,
    }
}

struct ManifestParser<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
}

impl<'a> ManifestParser<'a> {
    const fn new(src: &'a str) -> Self {
        Self { src, pos: 0, line: 1 }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        if c == '\n' {
            self.line += 1;
        }
        Some(c)
    }

    fn starts_with(&self, prefix: &str) -> bool {
        self.rest().starts_with(prefix)
    }

    fn err(&self, reason: &str) -> String {
        format!("line {}: {reason}", self.line)
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t')) {
            self.bump();
        }
    }

    fn consume_newline(&mut self) -> Result<bool, String> {
        match self.peek() {
            Some('\n') => {
                self.bump();
                Ok(true)
            }
            Some('\r') => {
                self.bump();
                if self.peek() == Some('\n') {
                    self.bump();
                    Ok(true)
                } else {
                    Err(self.err("bare carriage return"))
                }
            }
            _ => Ok(false),
        }
    }

    fn skip_comment(&mut self) -> Result<(), String> {
        debug_assert_eq!(self.peek(), Some('#'));
        self.bump();
        while let Some(c) = self.peek() {
            if c == '\n' || c == '\r' {
                break;
            }
            if c.is_control() && c != '\t' {
                return Err(self.err("control character in comment"));
            }
            self.bump();
        }
        Ok(())
    }

    fn skip_ws_comments_newlines(&mut self) -> Result<(), String> {
        loop {
            self.skip_ws();
            match self.peek() {
                Some('#') => self.skip_comment()?,
                Some('\n' | '\r') => {
                    self.consume_newline()?;
                }
                _ => return Ok(()),
            }
        }
    }

    fn expect_eol(&mut self) -> Result<(), String> {
        self.skip_ws();
        if self.peek() == Some('#') {
            self.skip_comment()?;
        }
        if self.peek().is_none() || self.consume_newline()? {
            Ok(())
        } else {
            Err(self.err("unexpected trailing text"))
        }
    }

    fn parse_document(&mut self) -> Result<(), String> {
        let mut current_table: Vec<String> = Vec::new();
        loop {
            self.skip_ws_comments_newlines()?;
            let Some(c) = self.peek() else {
                break;
            };
            if c == '[' {
                let is_array_table = self.starts_with("[[");
                self.bump();
                if is_array_table {
                    self.bump();
                }
                self.skip_ws();
                let segs = self.parse_dotted_key()?;
                self.skip_ws();
                if is_array_table {
                    if !self.starts_with("]]") {
                        return Err(self.err("malformed array-of-tables header"));
                    }
                    self.bump();
                    self.bump();
                } else if self.peek() == Some(']') {
                    self.bump();
                } else {
                    return Err(self.err("malformed table header"));
                }
                self.expect_eol()?;
                if let Some(sec) = forbidden_manifest_section(&segs) {
                    return Err(sec.to_owned());
                }
                current_table = segs;
            } else {
                let key_segs = self.parse_dotted_key()?;
                self.skip_ws();
                if self.peek() != Some('=') {
                    return Err(self.err("expected `=` after key"));
                }
                self.bump();
                self.skip_ws();
                let mut full = current_table.clone();
                full.extend(key_segs);
                if let Some(sec) = forbidden_manifest_section(&full) {
                    return Err(sec.to_owned());
                }
                self.parse_value(&full, 0)?;
                self.expect_eol()?;
            }
        }
        Ok(())
    }

    fn parse_dotted_key(&mut self) -> Result<Vec<String>, String> {
        let mut segs = vec![self.parse_key_segment()?];
        loop {
            self.skip_ws();
            if self.peek() == Some('.') {
                self.bump();
                self.skip_ws();
                segs.push(self.parse_key_segment()?);
            } else {
                break;
            }
        }
        Ok(segs)
    }

    fn parse_key_segment(&mut self) -> Result<String, String> {
        if self.starts_with("\"\"\"") || self.starts_with("'''") {
            return Err(self.err("multi-line string key is invalid"));
        }
        match self.peek() {
            Some('"') => self.parse_basic_string(),
            Some('\'') => self.parse_literal_string(),
            Some(_) => {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                if self.pos == start {
                    return Err(self.err("expected key"));
                }
                Ok(self.src[start..self.pos].to_owned())
            }
            None => Err(self.err("unexpected end of file expecting key")),
        }
    }

    fn parse_escape(&mut self) -> Result<char, String> {
        match self.bump() {
            Some('b') => Ok('\u{0008}'),
            Some('t') => Ok('\t'),
            Some('n') => Ok('\n'),
            Some('f') => Ok('\u{000c}'),
            Some('r') => Ok('\r'),
            Some('e') => Ok('\u{001b}'),
            Some('"') => Ok('"'),
            Some('\\') => Ok('\\'),
            Some('x') => self.parse_hex_escape(2),
            Some('u') => self.parse_hex_escape(4),
            Some('U') => self.parse_hex_escape(8),
            _ => Err(self.err("invalid string escape")),
        }
    }

    fn parse_hex_escape(&mut self, digits: usize) -> Result<char, String> {
        let mut val = 0u32;
        for _ in 0..digits {
            let Some(c) = self.bump() else {
                return Err(self.err("invalid string escape"));
            };
            let Some(d) = c.to_digit(16) else {
                return Err(self.err("invalid string escape"));
            };
            val = (val << 4) | d;
        }
        char::from_u32(val).ok_or_else(|| self.err("invalid Unicode scalar escape"))
    }

    fn parse_basic_string(&mut self) -> Result<String, String> {
        debug_assert_eq!(self.peek(), Some('"'));
        self.bump();
        let mut out = String::new();
        while let Some(c) = self.bump() {
            match c {
                '"' => return Ok(out),
                '\\' => out.push(self.parse_escape()?),
                c if c.is_control() && c != '\t' => {
                    return Err(self.err("control character in string"));
                }
                c => out.push(c),
            }
        }
        Err(self.err("unterminated string"))
    }

    fn parse_multiline_basic_string(&mut self) -> Result<(), String> {
        let start_line = self.line;
        self.bump();
        self.bump();
        self.bump();
        let _ = self.consume_newline()?;
        loop {
            match self.peek() {
                None => return Err(format!("line {start_line}: unterminated multi-line string")),
                Some('"') => {
                    let mut quotes = 0usize;
                    while self.peek() == Some('"') {
                        self.bump();
                        quotes += 1;
                    }
                    if quotes >= 6 {
                        return Err(self.err("too many consecutive quotes in multi-line string"));
                    }
                    if quotes >= 3 {
                        return Ok(());
                    }
                }
                Some('\\') => {
                    self.bump();
                    let saved_pos = self.pos;
                    let saved_line = self.line;
                    self.skip_ws();
                    if self.consume_newline()? {
                        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
                            if matches!(self.peek(), Some('\n' | '\r')) {
                                self.consume_newline()?;
                            } else {
                                self.bump();
                            }
                        }
                    } else {
                        self.pos = saved_pos;
                        self.line = saved_line;
                        let _ = self.parse_escape()?;
                    }
                }
                Some('\n' | '\r') => {
                    self.consume_newline()?;
                }
                Some(c) if c.is_control() && c != '\t' => {
                    return Err(self.err("control character in multi-line string"));
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
    }

    fn parse_literal_string(&mut self) -> Result<String, String> {
        debug_assert_eq!(self.peek(), Some('\''));
        self.bump();
        let mut out = String::new();
        while let Some(c) = self.bump() {
            match c {
                '\'' => return Ok(out),
                c if c.is_control() && c != '\t' => {
                    return Err(self.err("control character in literal string"));
                }
                c => out.push(c),
            }
        }
        Err(self.err("unterminated literal string"))
    }

    fn parse_multiline_literal_string(&mut self) -> Result<(), String> {
        let start_line = self.line;
        self.bump();
        self.bump();
        self.bump();
        let _ = self.consume_newline()?;
        loop {
            match self.peek() {
                None => {
                    return Err(format!(
                        "line {start_line}: unterminated multi-line literal string"
                    ));
                }
                Some('\'') => {
                    let mut quotes = 0usize;
                    while self.peek() == Some('\'') {
                        self.bump();
                        quotes += 1;
                    }
                    if quotes >= 6 {
                        return Err(
                            self.err("too many consecutive quotes in multi-line literal string")
                        );
                    }
                    if quotes >= 3 {
                        return Ok(());
                    }
                }
                Some('\n' | '\r') => {
                    self.consume_newline()?;
                }
                Some(c) if c.is_control() && c != '\t' => {
                    return Err(self.err("control character in multi-line literal string"));
                }
                Some(_) => {
                    self.bump();
                }
            }
        }
    }

    fn parse_value(&mut self, key_path: &[String], depth: usize) -> Result<(), String> {
        if depth > MAX_MANIFEST_DEPTH {
            return Err(self.err("nesting depth exceeded"));
        }
        if self.starts_with("\"\"\"") {
            self.parse_multiline_basic_string()
        } else if self.peek() == Some('"') {
            let _ = self.parse_basic_string()?;
            Ok(())
        } else if self.starts_with("'''") {
            self.parse_multiline_literal_string()
        } else if self.peek() == Some('\'') {
            let _ = self.parse_literal_string()?;
            Ok(())
        } else if self.peek() == Some('[') {
            self.parse_array(key_path, depth + 1)
        } else if self.peek() == Some('{') {
            self.parse_inline_table(key_path, depth + 1)
        } else {
            self.parse_bare_scalar()
        }
    }

    fn parse_array(&mut self, key_path: &[String], depth: usize) -> Result<(), String> {
        let start_line = self.line;
        self.bump();
        loop {
            self.skip_ws_comments_newlines()?;
            match self.peek() {
                None => return Err(format!("line {start_line}: unterminated array")),
                Some(']') => {
                    self.bump();
                    return Ok(());
                }
                _ => {
                    self.parse_value(key_path, depth)?;
                    self.skip_ws_comments_newlines()?;
                    match self.peek() {
                        Some(',') => {
                            self.bump();
                        }
                        Some(']') => {
                            self.bump();
                            return Ok(());
                        }
                        None => return Err(format!("line {start_line}: unterminated array")),
                        _ => return Err(self.err("malformed array")),
                    }
                }
            }
        }
    }

    fn parse_inline_table(&mut self, parent_path: &[String], depth: usize) -> Result<(), String> {
        let start_line = self.line;
        self.bump();
        loop {
            self.skip_ws_comments_newlines()?;
            match self.peek() {
                None => return Err(format!("line {start_line}: unterminated inline table")),
                Some('}') => {
                    self.bump();
                    return Ok(());
                }
                _ => {
                    let key_segs = self.parse_dotted_key()?;
                    self.skip_ws();
                    if self.peek() != Some('=') {
                        return Err(self.err("expected `=` in inline table"));
                    }
                    self.bump();
                    self.skip_ws();
                    let mut child_path = parent_path.to_vec();
                    child_path.extend(key_segs);
                    if let Some(sec) = forbidden_manifest_section(&child_path) {
                        return Err(sec.to_owned());
                    }
                    self.parse_value(&child_path, depth)?;
                    self.skip_ws_comments_newlines()?;
                    match self.peek() {
                        Some(',') => {
                            self.bump();
                        }
                        Some('}') => {
                            self.bump();
                            return Ok(());
                        }
                        None => {
                            return Err(format!("line {start_line}: unterminated inline table"));
                        }
                        _ => return Err(self.err("malformed inline table")),
                    }
                }
            }
        }
    }

    fn parse_bare_scalar(&mut self) -> Result<(), String> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if matches!(c, ' ' | '\t' | '\n' | '\r' | ',' | ']' | '}' | '#') {
                break;
            }
            if c.is_control() {
                return Err(self.err("control character in value"));
            }
            self.bump();
        }
        let mut token = &self.src[start..self.pos];
        if token.is_empty() {
            return Err(self.err("missing value"));
        }
        if !token.is_ascii() {
            return Err(self.err("unsupported value"));
        }
        // Handle RFC 3339 date-time with a single space separator
        // (`YYYY-MM-DD HH:MM:SS`).
        if is_toml_date(token) && self.peek() == Some(' ') {
            let saved_pos = self.pos;
            let saved_line = self.line;
            self.bump();
            let time_start = self.pos;
            while let Some(c) = self.peek() {
                if matches!(c, ' ' | '\t' | '\n' | '\r' | ',' | ']' | '}' | '#') {
                    break;
                }
                if c.is_control() {
                    return Err(self.err("control character in value"));
                }
                self.bump();
            }
            let time_part = &self.src[time_start..self.pos];
            if time_part.is_ascii() && is_toml_time_with_optional_offset(time_part) {
                token = &self.src[start..self.pos];
            } else {
                self.pos = saved_pos;
                self.line = saved_line;
            }
        }
        if matches!(token, "true" | "false")
            || is_toml_integer(token)
            || is_toml_float(token)
            || is_toml_datetime(token)
        {
            Ok(())
        } else {
            Err(self.err("unsupported value"))
        }
    }
}

fn has_valid_underscores(s: &str, is_digit: impl Fn(u8) -> bool) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && bytes.iter().all(|&b| is_digit(b) || b == b'_')
        && is_digit(bytes[0])
        && is_digit(bytes[bytes.len() - 1])
        && !s.contains("__")
}

fn is_toml_integer(token: &str) -> bool {
    if let Some(hex) = token.strip_prefix("0x") {
        return has_valid_underscores(hex, |b| b.is_ascii_hexdigit());
    }
    if let Some(oct) = token.strip_prefix("0o") {
        return has_valid_underscores(oct, |b| matches!(b, b'0'..=b'7'));
    }
    if let Some(bin) = token.strip_prefix("0b") {
        return has_valid_underscores(bin, |b| matches!(b, b'0' | b'1'));
    }
    is_decimal_integer(token)
}

fn is_toml_float(token: &str) -> bool {
    let unsigned = token.strip_prefix(['+', '-']).unwrap_or(token);
    if matches!(unsigned, "inf" | "nan") {
        return true;
    }
    let (mantissa, exp) = match unsigned.find(['e', 'E']) {
        Some(idx) => (&unsigned[..idx], Some(&unsigned[idx + 1..])),
        None => (unsigned, None),
    };
    let has_dot = mantissa.contains('.');
    if !has_dot && exp.is_none() {
        return false;
    }
    let valid_int = |part: &str| {
        has_valid_underscores(part, |b| b.is_ascii_digit())
            && (!part.starts_with('0') || part.len() == 1)
    };
    if let Some((int_part, frac_part)) = mantissa.split_once('.') {
        if !valid_int(int_part) || !has_valid_underscores(frac_part, |b| b.is_ascii_digit()) {
            return false;
        }
    } else if !valid_int(mantissa) {
        return false;
    }
    if let Some(exp_part) = exp {
        let exp_digits = exp_part.strip_prefix(['+', '-']).unwrap_or(exp_part);
        if !has_valid_underscores(exp_digits, |b| b.is_ascii_digit()) {
            return false;
        }
    }
    true
}

fn is_toml_date(token: &str) -> bool {
    let b = token.as_bytes();
    b.len() == 10
        && b[4] == b'-'
        && b[7] == b'-'
        && b[..4].iter().all(u8::is_ascii_digit)
        && b[5..7].iter().all(u8::is_ascii_digit)
        && b[8..10].iter().all(u8::is_ascii_digit)
}

fn is_toml_time(token: &str) -> bool {
    let (hms, frac) = match token.split_once('.') {
        Some((h, f)) => (h, Some(f)),
        None => (token, None),
    };
    let b = hms.as_bytes();
    let valid_hms = b.len() == 8
        && b[2] == b':'
        && b[5] == b':'
        && b[..2].iter().all(u8::is_ascii_digit)
        && b[3..5].iter().all(u8::is_ascii_digit)
        && b[6..8].iter().all(u8::is_ascii_digit);
    valid_hms && frac.is_none_or(|f| !f.is_empty() && f.bytes().all(|c| c.is_ascii_digit()))
}

fn is_toml_time_with_optional_offset(token: &str) -> bool {
    if !token.is_ascii() {
        return false;
    }
    if let Some(t) = token.strip_suffix(['Z', 'z']) {
        return is_toml_time(t);
    }
    if token.len() > 6 {
        let (t, off) = token.split_at(token.len() - 6);
        let ob = off.as_bytes();
        if matches!(ob[0], b'+' | b'-')
            && ob[3] == b':'
            && ob[1..3].iter().all(u8::is_ascii_digit)
            && ob[4..6].iter().all(u8::is_ascii_digit)
        {
            return is_toml_time(t);
        }
    }
    is_toml_time(token)
}

fn is_toml_datetime(token: &str) -> bool {
    if !token.is_ascii() {
        return false;
    }
    if is_toml_date(token) || is_toml_time(token) {
        return true;
    }
    if token.len() > 11 && is_toml_date(&token[..10]) {
        let sep = token.as_bytes()[10];
        if matches!(sep, b'T' | b't' | b' ') {
            return is_toml_time_with_optional_offset(&token[11..]);
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(test)]
    fn check_benign_config_text(text: &str) -> Result<(), String> {
        check_config_text(text, CargoConfigPolicy::InWorkspace)
    }

    #[cfg(test)]
    fn check_benign_config_file(path: &Path) -> Result<(), String> {
        check_config_file(path, CargoConfigPolicy::InWorkspace)
    }

    #[test]
    fn admits_non_compilation_tables() {
        for text in [
            "",
            "\n# only a comment\n\n",
            "[alias]\nnightly_docs = \"doc --no-deps -Zunstable-options\"\n",
            "[alias]\nb = \"build\"\nxtask = [\"run\", \"--package\", 'xtask', \"--\"]\n",
            "[alias]\nmulti = [\n  \"run\", # comment\n  \"--release\",\n]\n",
            "[term]\nverbose = false\ncolor = 'auto'\nprogress.when = \"never\"\n",
            "[term.progress]\nwidth = 80\n",
            "[doc]\nbrowser = [\"firefox\", \"--new-tab\"] # trailing\n",
            "[cargo-new]\nvcs = \"none\"\n",
            "[future-incompat-report]\nfrequency = \"never\"\n",
            "\r\n[ alias ]\r\nt = \"test \\\"q\\\" \\u00e9\"\r\n",
            "[alias]\nempty = []\nn = -1_000\n",
        ] {
            assert_eq!(check_benign_config_text(text), Ok(()), "{text:?}");
        }
    }

    #[test]
    fn rejects_compilation_tables_and_ambiguous_syntax() {
        for (text, reason) in [
            ("[build]\nrustflags = [\"--cfg\", \"x\"]\n", "table [build]"),
            ("[target.'cfg(all())']\nrustflags = []\n", "table [target]"),
            ("[target.x86_64-unknown-linux-gnu]\nlinker = \"cc\"\n", "table [target]"),
            ("[env]\nFOO = \"1\"\n", "table [env]"),
            ("[profile.dev]\nopt-level = 3\n", "table [profile]"),
            ("[patch.crates-io]\nfoo = { path = \"x\" }\n", "table [patch]"),
            ("[source.crates-io]\nreplace-with = \"v\"\n", "table [source]"),
            ("[registries.x]\nindex = \"y\"\n", "table [registries]"),
            ("[registry]\ndefault = \"x\"\n", "table [registry]"),
            ("[unstable]\nbuild-std = [\"core\"]\n", "table [unstable]"),
            ("[net]\noffline = true\n", "table [net]"),
            ("[http]\nproxy = \"x\"\n", "table [http]"),
            ("[install]\nroot = \"x\"\n", "table [install]"),
            ("[resolver]\nincompatible-rust-versions = \"allow\"\n", "table [resolver]"),
            ("paths = [\"x\"]\n", "top-level key paths"),
            ("build.rustc-wrapper = \"evil\"\n", "top-level key build.rustc-wrapper"),
            ("include = \"other.toml\"\n[alias]\n", "top-level key include"),
            ("[\"build\"]\nrustflags = []\n", "malformed header"),
            ("[alias.\"x\"]\n", "malformed header"),
            ("[[alias]]\n", "array of tables"),
            ("[alias]\n\"b\" = \"build\"\n", "unsupported key"),
            ("[alias]\nb = \"\"\"\nbuild\"\"\"\n", "multi-line string"),
            ("[alias]\nb = '''build'''\n", "multi-line string"),
            ("[alias]\nb = { x = 1 }\n", "inline table"),
            ("[alias]\nb = [[\"x\"]]\n", "nested array"),
            ("[alias]\nb = [\"x\"\n", "unterminated array"),
            ("[alias]\nb = [\"x\" \"y\"]\n", "malformed array"),
            ("[alias]\nb = \"build\n", "unterminated string"),
            ("[alias]\nb = \"\\q\"\n", "invalid string escape"),
            ("[alias]\nb = build\n", "unsupported value"),
            ("[alias]\nb = 1.5\n", "unsupported value"),
            ("[alias]\nb = 0x10\n", "unsupported value"),
            ("[alias]\nb = \"x\" y\n", "unexpected trailing text"),
            ("[alias] x\n", "unexpected trailing text"),
            ("[alias\n", "malformed header"),
            ("[alias]\nb\n", "unrecognized line"),
            ("[alias]\nb = \"x\"\nb = \"y\"\n", "duplicate key alias.b"),
            ("[alias]\n[alias]\n", "duplicate table [alias]"),
            ("[alias]\nb = \"x\u{1b}\"\n", "control character"),
            ("\u{feff}[alias]\n", "byte-order mark"),
            ("[alias]\n[build]\n", "table [build]"),
        ] {
            let err = check_benign_config_text(text).expect_err(text);
            assert!(err.contains(reason), "{text:?}: {err}");
        }
    }

    #[test]
    fn array_errors_name_the_offending_line() {
        let err = |text: &str| check_benign_config_text(text).unwrap_err();
        assert_eq!(err("[alias]\nb = [\n  \"x\",\n  { y = 1 },\n]\n"), "line 4: inline table");
        assert_eq!(err("[alias]\nb = [\n  \"x\"\n  \"y\"\n]\n"), "line 4: malformed array");
        assert_eq!(err("[alias]\nb = [\n  \"x\u{7}\",\n]\n"), "line 3: control character in array");
        assert_eq!(err("[alias]\nb = [\n  \"x\",\n] y\n"), "line 4: unexpected trailing text");
        assert_eq!(err("[alias]\nb = [\n  \"x\",\n"), "line 2: unterminated array");
    }

    #[test]
    fn file_check_rejects_symlinks_special_and_oversized_files() {
        let dir = tempfile::tempdir().unwrap();
        let ok = dir.path().join("config.toml");
        fs::write(&ok, "[alias]\nb = \"build\"\n").unwrap();
        assert_eq!(check_benign_config_file(&ok), Ok(()));

        let big = dir.path().join("big.toml");
        let mut text = "[alias]\n".to_owned();
        while text.len() as u64 <= MAX_CONFIG_BYTES {
            text.push_str("# padding padding padding padding padding\n");
        }
        fs::write(&big, text).unwrap();
        assert!(check_benign_config_file(&big).unwrap_err().contains("larger than"));

        let bad_utf8 = dir.path().join("bad.toml");
        fs::write(&bad_utf8, b"[alias]\n# \xff\n").unwrap();
        assert_eq!(check_benign_config_file(&bad_utf8).unwrap_err(), "not UTF-8");

        let subdir = dir.path().join("sub");
        fs::create_dir(&subdir).unwrap();
        assert_eq!(check_benign_config_file(&subdir).unwrap_err(), "not a regular file");

        #[cfg(unix)]
        {
            let link = dir.path().join("link.toml");
            std::os::unix::fs::symlink(&ok, &link).unwrap();
            assert_eq!(check_benign_config_file(&link).unwrap_err(), "symlink");
            assert_eq!(
                check_config_file(&link, CargoConfigPolicy::AmbientHost).unwrap_err(),
                "symlink"
            );
        }
    }

    #[test]
    fn ambient_host_policy_admits_net_registries_and_source_while_rejecting_overrides() {
        for text in [
            "",
            "# offline/vendored developer Cargo home\n",
            "[net]\noffline = true\ngit-fetch-with-cli = true\nretry = 3\n",
            "[registries.corp]\nindex = \"sparse+https://corp.invalid/index/\"\n",
            "[registry]\ndefault = \"corp\"\nglobal-credential-providers = [\"cargo:token\"]\n",
            "[source.crates-io]\nreplace-with = \"vendored-sources\"\n\
             [source.vendored-sources]\ndirectory = '/opt/vendor'\n",
            "[alias]\nb = \"build\"\n[term]\ncolor = \"auto\"\n[net]\nretry = 1\n",
        ] {
            assert_eq!(check_config_text(text, CargoConfigPolicy::AmbientHost), Ok(()), "{text:?}");
        }

        // `InWorkspace` still rejects `[net]`, `[registries]`, `[registry]`,
        // and `[source]`.
        for (text, reason) in [
            ("[net]\noffline = true\n", "table [net]"),
            ("[registries.corp]\nindex = \"sparse+https://x/\"\n", "table [registries]"),
            ("[registry]\ndefault = \"x\"\n", "table [registry]"),
            ("[source.crates-io]\nreplace-with = \"v\"\n", "table [source]"),
        ] {
            assert_eq!(
                check_config_text(text, CargoConfigPolicy::InWorkspace).unwrap_err(),
                reason
            );
        }

        // `AmbientHost` still fails closed on compilation tables, `[http]`,
        // top-level keys, inline tables, multi-line strings, arrays of tables,
        // and malformed TOML (including non-ASCII UTF-8 boundaries).
        for (text, reason) in [
            ("[build]\nrustc = \"/tmp/rustc\"\n", "table [build]"),
            ("[build]\nrustc-wrapper = \"sccache\"\n", "table [build]"),
            ("[build]\njobs = 8\n", "table [build]"),
            ("[target.'cfg(all())']\nrustflags = []\n", "table [target]"),
            ("[target.x86_64-unknown-linux-gnu]\nlinker = \"clang\"\n", "table [target]"),
            ("[profile.dev]\noverflow-checks = true\n", "table [profile]"),
            ("[unstable]\nbuild-std = [\"core\"]\n", "table [unstable]"),
            ("[env]\nRUSTFLAGS = \"--cfg=x\"\n", "table [env]"),
            ("[patch.crates-io]\nfoo = { path = \"x\" }\n", "table [patch]"),
            ("[http]\nproxy = \"x\"\n", "table [http]"),
            ("[install]\nroot = \"x\"\n", "table [install]"),
            ("[resolver]\nincompatible-rust-versions = \"allow\"\n", "table [resolver]"),
            ("build.rustc-wrapper = \"wrap\"\n", "top-level key build.rustc-wrapper"),
            (
                "env.CARGO_ENCODED_RUSTFLAGS = \"--cfg=x\"\n",
                "top-level key env.CARGO_ENCODED_RUSTFLAGS",
            ),
            ("[[registries.extra.items]]\nname = \"a\"\n", "array of tables"),
            ("[source.vendored]\ndirectory = \"\"\"\n/opt/vendor\n\"\"\"\n", "multi-line string"),
            ("[net]\nextra = { retry = 1 }\n", "inline table"),
            ("[net]\nx = \"\\u000é\"\n", "invalid string escape"),
            ("[net]\nx = \"\\U0000000é\"\n", "invalid string escape"),
            ("[net]\nx = 123456789é00\n", "unsupported value"),
        ] {
            let err = check_config_text(text, CargoConfigPolicy::AmbientHost).expect_err(text);
            assert!(err.contains(reason), "{text:?}: {err}");
        }
    }

    #[test]
    fn cargo_manifest_validator_admits_benign_manifests_and_rejects_overrides() {
        for text in [
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n\
             [features]\ndefault = []\nprofile = []\n\n\
             [[bin]]\nname = \"demo\"\npath = \"src/main.rs\"\n\n\
             [target.'cfg(unix)'.dependencies]\nlibc = { version = \"0.2\", optional = true }\n",
            "[package]\nname = \"ml\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
             description = \"\"\"\n[profile.dev]\npanic = \"abort\"\n\"\"\"\n\
             notes = '''\n[lints.rust]\nwarnings = \"deny\"\n'''\n",
            "[workspace]\nresolver = \"2\"\nmembers = [\"a\", \"b\",]\n\
             [workspace.package]\nversion = \"0.1.0\"\n\
             [package.metadata.lints]\nignored = 1.5e2\nwhen = 2026-12-03 12:34:56Z\n",
            "[package.metadata.release]\n\
             pre-release-replacements = [\n\
               { file = \"CHANGELOG.md\", search = \"x\", replace = \"y\", \
                 profile = \"dev\", patch = \"p\", lints = \"l\" },\n\
             ]\n",
        ] {
            assert_eq!(check_cargo_manifest_text(text), Ok(()), "{text:?}");
        }

        for (text, expected) in [
            ("[package]\nname = \"x\"\n[profile.dev]\npanic = \"abort\"\n", "table [profile]"),
            ("[profile.release]\noverflow-checks = true\n", "table [profile]"),
            ("profile.dev.panic = \"abort\"\n", "table [profile]"),
            ("[\"\\u0070rofile\".dev]\npanic = \"abort\"\n", "table [profile]"),
            ("[patch.crates-io]\nfoo = { path = \"../foo\" }\n", "table [patch]"),
            ("[replace]\n\"foo:0.1.0\" = { path = \"../foo\" }\n", "table [replace]"),
            ("[lints.rust]\nunexpected_cfgs = \"allow\"\n", "table [lints]"),
            ("lints.workspace = true\n", "table [lints]"),
            ("[workspace.lints.rust]\nwarnings = \"deny\"\n", "table [workspace.lints]"),
            (
                "[workspace]\nmembers = [\"a\"]\nlints.rust.warnings = \"deny\"\n",
                "table [workspace.lints]",
            ),
            (
                "workspace = { members = [\"a\"], lints = { rust = { warnings = \"deny\" } } }\n",
                "table [workspace.lints]",
            ),
            ("cargo-features = [\"per-package-target\"]\n[package]\nname = \"x\"\n", "key cargo-features"),
            ("\"cargo-features\" = [\"edition2024\"]\n", "key cargo-features"),
            (
                "[package]\nname = \"x\"\nforced-target = \"x86_64-unknown-none\"\n",
                "key package.forced-target",
            ),
            (
                "[package]\nname = \"x\"\ndefault-target = \"x86_64-unknown-none\"\n",
                "key package.default-target",
            ),
            (
                "package = { name = \"x\", forced-target = \"x86_64-unknown-none\" }\n",
                "key package.forced-target",
            ),
            (
                "[project]\nname = \"x\"\ndefault-target = \"x86_64-unknown-none\"\n",
                "key package.default-target",
            ),
            ("[package\nname = \"bad\"\n", "malformed table header"),
            ("\u{feff}[package]\nname = \"bom\"\n", "byte-order mark"),
            ("[package]\nx = 2026-01-01T12:00:00éé\n", "unsupported value"),
        ] {
            let err = check_cargo_manifest_text(text).expect_err(text);
            assert!(err.contains(expected), "{text:?}: {err}");
        }

        let dir = tempfile::tempdir().unwrap();
        let real = dir.path().join("Cargo.toml");
        fs::write(&real, "[package]\nname = \"ok\"\nversion = \"0.1.0\"\n").unwrap();
        assert_eq!(check_cargo_manifest_file(&real), Ok(()));
        #[cfg(unix)]
        {
            let link = dir.path().join("link.toml");
            std::os::unix::fs::symlink(&real, &link).unwrap();
            assert_eq!(check_cargo_manifest_file(&link).unwrap_err(), "symlink");
        }
    }
}
