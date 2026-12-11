// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Informal Trace Format (ITF v1) encoder (`anneal-trace-itf`), TLC 2.15
//! `-tool` stream decoder (supporting both BFS `2217` and DFID `2216` state
//! frames with strict contiguous 1..n state validation and TLC string
//! unescaping), Kani concrete-playback extractor, and safe Rust `#[test]`
//! replay code generator.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    sha256::{json_quote, rust_quote},
    spec_core::{validate_ident, validate_rust_path, StateBridgeMode},
};

/// Typed value inside an ITF v1 state frame or action argument list.
/// Encodes integers with the ITF ADR `#bigint` object form so `i128` values
/// never lose precision or violate ITF v1 JSON rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ItfValue {
    Bool(bool),
    Int(i128),
    Str(String),
    List(Vec<ItfValue>),
    Set(Vec<ItfValue>),
    Record(BTreeMap<String, ItfValue>),
    Unserializable(String),
}

impl ItfValue {
    /// Encodes a value as ITF v1 JSON (`#bigint`, `#set`, `#unserializable`,
    /// never bare JSON numbers or `null`).
    pub fn to_itf_json(&self) -> String {
        match self {
            ItfValue::Bool(b) => b.to_string(),
            ItfValue::Int(n) => format!("{{\"#bigint\":\"{n}\"}}"),
            ItfValue::Str(s) => json_quote(s),
            ItfValue::List(items) => {
                let inner: Vec<String> = items.iter().map(ItfValue::to_itf_json).collect();
                format!("[{}]", inner.join(","))
            }
            ItfValue::Set(items) => {
                let inner: Vec<String> = items.iter().map(ItfValue::to_itf_json).collect();
                format!("{{\"#set\":[{}]}}", inner.join(","))
            }
            ItfValue::Record(map) => {
                let inner: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("{}:{}", json_quote(k), v.to_itf_json()))
                    .collect();
                format!("{{{}}}", inner.join(","))
            }
            ItfValue::Unserializable(raw) => format!("{{\"#unserializable\":{}}}", json_quote(raw)),
        }
    }
}

/// Decoded `_action` entry attached to every non-initial ITF state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionLabel {
    pub name: String,
    pub args: Vec<ItfValue>,
}

/// One state frame in an ITF v1 trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItfState {
    pub index: usize,
    pub action: Option<ActionLabel>,
    pub vars: BTreeMap<String, ItfValue>,
}

/// Canonical ITF v1 trace carried on the counterexample bus (encode-only).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItfTrace {
    pub source: String,
    pub vars: Vec<String>,
    pub states: Vec<ItfState>,
}

impl ItfTrace {
    /// Serializes the trace to valid ITF v1 JSON (`#bigint` integers, tagged
    /// `{"tag":"none"}` for initial `_action` rather than bare `null`).
    pub fn to_json(&self) -> String {
        let mut decl_vars = self.vars.clone();
        if !decl_vars.iter().any(|v| v == "_action") {
            decl_vars.push("_action".to_string());
        }
        let vars_json: Vec<String> = decl_vars.iter().map(|v| json_quote(v)).collect();
        let mut states_json = Vec::with_capacity(self.states.len());
        for st in &self.states {
            let mut fields = vec![format!("\"#meta\":{{\"index\":{}}}", st.index)];
            for (k, v) in &st.vars {
                if k == "#meta" || k == "_action" {
                    continue;
                }
                fields.push(format!("{}:{}", json_quote(k), v.to_itf_json()));
            }
            let act_json = match &st.action {
                None => "{\"tag\":\"none\"}".to_string(),
                Some(a) => {
                    let args: Vec<String> = a.args.iter().map(ItfValue::to_itf_json).collect();
                    format!(
                        "{{\"tag\":\"action\",\"name\":{},\"args\":[{}]}}",
                        json_quote(&a.name),
                        args.join(",")
                    )
                }
            };
            fields.push(format!("\"_action\":{act_json}"));
            states_json.push(format!("{{{}}}", fields.join(",")));
        }
        format!(
            "{{\"#meta\":{{\"format\":\"ITF\",\"source\":{}}},\"params\":[],\"vars\":[{}],\"states\":[{}]}}",
            json_quote(&self.source), vars_json.join(","), states_json.join(",")
        )
    }

    /// Constructs a valid ITF v1 single-step trace from a function-contract
    /// counterexample, defining every declared variable in every state
    /// (`result` is tagged `none` in state 0 and `some` in state 1 when an
    /// observed return value is supplied).
    pub fn from_single_step(
        source: impl Into<String>,
        fn_name: impl Into<String>,
        args: Vec<ItfValue>,
        observed_return: Option<ItfValue>,
    ) -> Self {
        let (mut vars, mut init_vars, mut post_vars) =
            (vec!["_action".to_string()], BTreeMap::new(), BTreeMap::new());
        if let Some(ret) = observed_return {
            vars.push("result".to_string());
            init_vars.insert(
                "result".into(),
                ItfValue::Record(BTreeMap::from([("tag".into(), ItfValue::Str("none".into()))])),
            );
            post_vars.insert(
                "result".into(),
                ItfValue::Record(BTreeMap::from([
                    ("tag".into(), ItfValue::Str("some".into())),
                    ("value".into(), ret),
                ])),
            );
        }
        Self {
            source: source.into(),
            vars,
            states: vec![
                ItfState { index: 0, action: None, vars: init_vars },
                ItfState {
                    index: 1,
                    action: Some(ActionLabel { name: fn_name.into(), args }),
                    vars: post_vars,
                },
            ],
        }
    }
}

/// Parses and unescapes a TLA+ string literal (`"..."`), rejecting interior
/// unescaped quotes and malformed escape sequences.
fn parse_tla_string(s: &str) -> Result<String, String> {
    let mut chars = s.chars();
    if chars.next() != Some('"') {
        return Err(format!("expected opening quote in TLA+ string `{s}`"));
    }
    let mut out = String::new();
    let mut closed = false;
    while let Some(ch) = chars.next() {
        match ch {
            '\\' => match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('f') => out.push('\x0c'),
                Some(other) => {
                    return Err(format!("unsupported TLA+ string escape `\\{other}`"));
                }
                None => {
                    return Err(format!("unterminated escape in TLA+ string `{s}`"));
                }
            },
            '"' => {
                closed = true;
                break;
            }
            other => out.push(other),
        }
    }
    if !closed || chars.next().is_some() {
        return Err(format!("malformed TLA+ string literal `{s}`"));
    }
    Ok(out)
}

/// Parses a single TLA+ expression value from TLC `-tool` output. Fails closed
/// on unrecognized TLA+ syntax and unescapes TLC string literals properly.
pub fn parse_tla_value(raw: &str) -> Result<ItfValue, String> {
    let s = raw.trim();
    if s == "TRUE" {
        return Ok(ItfValue::Bool(true));
    }
    if s == "FALSE" {
        return Ok(ItfValue::Bool(false));
    }
    if let Ok(n) = s.parse::<i128>() {
        return Ok(ItfValue::Int(n));
    }
    if s.starts_with('"') {
        return Ok(ItfValue::Str(parse_tla_string(s)?));
    }
    let parse_seq = |inner: &str| -> Result<Vec<ItfValue>, String> {
        if inner.is_empty() {
            return Ok(Vec::new());
        }
        split_top_level(inner, ',')?.iter().map(|p| parse_tla_value(p)).collect()
    };
    if s.starts_with("<<") && s.ends_with(">>") {
        return Ok(ItfValue::List(parse_seq(s[2..s.len() - 2].trim())?));
    }
    if s.starts_with('{') && s.ends_with('}') {
        return Ok(ItfValue::Set(parse_seq(s[1..s.len() - 1].trim())?));
    }
    if s.starts_with('[') && s.ends_with(']') {
        let inner = s[1..s.len() - 1].trim();
        let mut map = BTreeMap::new();
        if !inner.is_empty() {
            for p in split_top_level(inner, ',')? {
                let (k, v) =
                    p.split_once("|->").ok_or_else(|| format!("malformed record field `{p}`"))?;
                let key = k.trim();
                let valid_tla_key = !key.is_empty()
                    && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    && key.bytes().any(|b| b.is_ascii_alphabetic());
                if !valid_tla_key {
                    return Err(format!("invalid TLA+ record field name `{key}`"));
                }
                if map.insert(key.to_string(), parse_tla_value(v)?).is_some() {
                    return Err(format!("duplicate TLA+ record field `{key}`"));
                }
            }
        }
        return Ok(ItfValue::Record(map));
    }
    Err(format!("unsupported TLA+ value syntax `{s}`"))
}

fn split_top_level(s: &str, sep: char) -> Result<Vec<String>, String> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut depth: i32 = 0;
    let mut in_str = false;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if in_str {
            if ch == '\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if ch == '"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if ch == '"' {
            in_str = true;
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && &bytes[i..i + 2] == b"<<" {
            depth += 1;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && &bytes[i..i + 2] == b">>" {
            depth -= 1;
            if depth < 0 {
                return Err(format!("unbalanced delimiters in TLA+ value `{s}`"));
            }
            i += 2;
            continue;
        }
        match ch {
            '[' | '{' | '(' => depth += 1,
            ']' | '}' | ')' => {
                depth -= 1;
                if depth < 0 {
                    return Err(format!("unbalanced delimiters in TLA+ value `{s}`"));
                }
            }
            c if c == sep && depth == 0 => {
                let elem = s[start..i].trim();
                if elem.is_empty() {
                    return Err(format!("empty element before `{sep}` in TLA+ value `{s}`"));
                }
                parts.push(elem.to_string());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if depth != 0 || in_str {
        return Err(format!("unbalanced delimiters in TLA+ value `{s}`"));
    }
    let tail = s[start..].trim();
    if tail.is_empty() {
        return Err(format!("trailing `{sep}` or empty element in TLA+ value `{s}`"));
    }
    parts.push(tail.to_string());
    Ok(parts)
}

/// Decodes TLC 2.15 `-tool` safety counterexample state frames into an ITF v1
/// trace.
///
/// Accepts both BFS safety trace frames (`2217`, `EC.TLC_STATE_PRINT2`) and
/// DFID/simulation trace frames (`2216`, `EC.TLC_STATE_PRINT1`), joining
/// TLC's 80-column pretty-printed continuation lines back onto their preceding
/// variable assignment before parsing each TLA+ value. Fails closed on:
/// - liveness lasso/stuttering tail markers (`2122` / `2218`);
/// - non-contiguous state numbering (must start at 1 and increment by 1);
/// - non-NONE `_action` in state 1 or missing `_action` in any state > 1;
/// - duplicate keys or per-state variable-set mismatches (`-difftrace`).
pub fn decode_tlc_tool_trace(tlc_stdout: &str) -> Result<ItfTrace, String> {
    if tlc_stdout.contains("@!@!@STARTMSG 2122:") || tlc_stdout.contains("@!@!@STARTMSG 2218:") {
        return Err(
            "TLC liveness stuttering/lasso trace (2122/2218) is unsupported by safety replay"
                .to_string(),
        );
    }

    let mut cursor = tlc_stdout;
    let mut states = Vec::new();
    let mut var_names: Vec<String> = Vec::new();
    let mut expected_var_keys: Option<BTreeSet<String>> = None;

    while let Some((code, pos)) = find_next_tlc_state_msg(cursor) {
        let prefix = format!("@!@!@STARTMSG {code}:");
        let end_marker = format!("@!@!@ENDMSG {code} @!@!@");
        let after = &cursor[pos + prefix.len()..];
        let nl = after.find('\n').ok_or_else(|| format!("truncated TLC {code} header"))?;
        let body_start = &after[nl + 1..];
        let end_pos =
            body_start.find(&end_marker).ok_or_else(|| format!("missing TLC {code} ENDMSG"))?;
        let block = &body_start[..end_pos];
        if block.contains("@!@!@STARTMSG ") {
            return Err(format!("missing TLC {code} ENDMSG before next STARTMSG"));
        }
        cursor = &body_start[end_pos + end_marker.len()..];

        let mut lines = block.lines().map(str::trim).filter(|l| !l.is_empty());
        let first = lines.next().ok_or_else(|| format!("empty TLC {code} state block"))?;
        let (idx_raw, suffix_raw) =
            first.split_once(':').ok_or_else(|| format!("missing `:` in TLC header `{first}`"))?;
        let state_num: usize =
            idx_raw.trim().parse().map_err(|_| format!("invalid TLC state index `{first}`"))?;
        let expected_state_num = states.len() + 1;
        if state_num != expected_state_num {
            return Err(format!(
                "non-contiguous TLC trace: expected state {expected_state_num}, got {state_num}"
            ));
        }
        let index = state_num - 1;
        let mut vars = BTreeMap::new();
        let mut seen_keys: BTreeSet<String> = BTreeSet::new();
        let mut action: Option<ActionLabel> = None;

        // Reassemble 80-column wrapped continuation lines produced by TLC's
        // `PrettyPrint.mypp(v, 80)`: multi-variable frames prefix every
        // variable assignment with `/\ `, while single-variable frames omit
        // `/\ ` and treat every subsequent line as a continuation.
        let mut body_lines: Vec<&str> = Vec::new();
        let suffix = suffix_raw.trim();
        if !suffix.is_empty() && !(suffix.starts_with('<') && suffix.ends_with('>')) {
            if suffix.contains(" = ") || suffix.ends_with(" =") {
                body_lines.push(suffix);
            } else {
                return Err(format!("unexpected TLC state header suffix `{suffix}`"));
            }
        }
        body_lines.extend(lines);
        if body_lines.is_empty() {
            return Err(format!("TLC state {state_num} has no variable assignments"));
        }
        let multi_var = body_lines[0].starts_with("/\\ ");
        let mut assignments: Vec<String> = Vec::new();
        for raw_ln in body_lines {
            if multi_var {
                if let Some(rest) = raw_ln.strip_prefix("/\\ ") {
                    assignments.push(rest.to_string());
                } else if let Some(prev) = assignments.last_mut() {
                    prev.push(' ');
                    prev.push_str(raw_ln);
                } else {
                    return Err(format!("malformed TLC state line `{raw_ln}`"));
                }
            } else if assignments.is_empty() {
                assignments.push(raw_ln.to_string());
            } else {
                if raw_ln.starts_with("/\\ ") {
                    return Err(format!(
                        "unexpected `/\\ ` in single-variable TLC state {state_num}"
                    ));
                }
                assignments[0].push(' ');
                assignments[0].push_str(raw_ln);
            }
        }

        for ln in assignments {
            let (k, v) =
                ln.split_once(" = ").ok_or_else(|| format!("malformed TLC state line `{ln}`"))?;
            let key = k.trim();
            if key.is_empty() || key == "#meta" {
                return Err(format!("invalid TLC variable name `{key}` in state {state_num}"));
            }
            if key != "_action" {
                validate_ident(key)?;
            }
            if !seen_keys.insert(key.to_string()) {
                return Err(format!("duplicate variable `{key}` in TLC state {state_num}"));
            }
            let parsed = parse_tla_value(v)?;
            if !var_names.iter().any(|existing| existing == key) {
                var_names.push(key.to_string());
            }
            if key == "_action" {
                match parsed {
                    ItfValue::Str(ref s) if s == "NONE" => action = None,
                    ItfValue::Record(mut rec) => {
                        let name = match rec.remove("name") {
                            Some(ItfValue::Str(s)) if !s.is_empty() => s,
                            _ => {
                                return Err("TLC `_action` record missing non-empty string `name`"
                                    .to_string())
                            }
                        };
                        let args = match rec.remove("args") {
                            Some(ItfValue::List(xs)) => xs,
                            None => Vec::new(),
                            _ => return Err("TLC `_action.args` must be a tuple/list".to_string()),
                        };
                        if !rec.is_empty() {
                            return Err(format!(
                                "unexpected extra key(s) in TLC `_action` record: {:?}",
                                rec.keys().collect::<Vec<_>>()
                            ));
                        }
                        action = Some(ActionLabel { name, args });
                    }
                    other => {
                        return Err(format!("unexpected `_action` value `{other:?}` in TLC trace"))
                    }
                }
            } else {
                vars.insert(key.to_string(), parsed);
            }
        }

        if index == 0 && action.is_some() {
            return Err("TLC initial state 1 must not carry a non-NONE `_action`".to_string());
        }
        if index > 0 && action.is_none() {
            return Err(format!(
                "TLC state {state_num} is missing `_action`; export `_action` with a TLC VIEW excluding `_action`"
            ));
        }

        match &expected_var_keys {
            None => expected_var_keys = Some(seen_keys),
            Some(expected) if expected != &seen_keys => {
                return Err(format!(
                    "TLC state {state_num} variable set mismatches state 1 (difftrace/missing variables unsupported)"
                ));
            }
            Some(_) => {}
        }

        states.push(ItfState { index, action, vars });
    }

    if states.is_empty() {
        return Err("no TLC 2217/2216 counterexample state blocks found".to_string());
    }
    if !var_names.iter().any(|v| v == "_action") {
        var_names.push("_action".to_string());
    }
    Ok(ItfTrace { source: "tlc@2.15 -tool".to_string(), vars: var_names, states })
}

fn find_next_tlc_state_msg(haystack: &str) -> Option<(&'static str, usize)> {
    let p2217 = haystack.find("@!@!@STARTMSG 2217:").map(|p| ("2217", p));
    let p2216 = haystack.find("@!@!@STARTMSG 2216:").map(|p| ("2216", p));
    match (p2217, p2216) {
        (Some(a), Some(b)) => Some(if a.1 <= b.1 { a } else { b }),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

/// Extracts `(generated, distinct)` state counts from TLC `-tool` output.
pub fn parse_tlc_state_counts(tlc_stdout: &str) -> Option<(u64, u64)> {
    let mut last = None;
    for line in tlc_stdout.lines() {
        if let Some(pos) = line.find(" states generated, ") {
            let left = line[..pos].trim();
            let rest = &line[pos + " states generated, ".len()..];
            let (Some(gen_tok), Some(dist_tok)) =
                (left.split_whitespace().last(), rest.split_whitespace().next())
            else {
                continue;
            };
            if let (Ok(g), Ok(d)) = (gen_tok.parse::<u64>(), dist_tok.parse::<u64>()) {
                last = Some((g, d));
            }
        }
    }
    last
}

/// Extracts concrete byte vectors emitted by Kani's
/// `-Z concrete-playback --concrete-playback=print` output so they can replay
/// under stock `cargo test` via direct target calls or a playback shim.
pub fn extract_kani_concrete_vals(kani_stdout: &str) -> Result<Vec<Vec<u8>>, String> {
    let needle = "let concrete_vals: Vec<Vec<u8>> = vec![";
    let start =
        kani_stdout.find(needle).ok_or_else(|| "Kani concrete_vals block not found".to_string())?;
    let after = &kani_stdout[start + needle.len()..];
    let end =
        after.find("];").ok_or_else(|| "unterminated Kani concrete_vals block".to_string())?;
    let body = &after[..end];
    let mut out = Vec::new();
    let mut cursor = body;
    while let Some(vpos) = cursor.find("vec![") {
        let vbody = &cursor[vpos + 5..];
        let vend = vbody
            .find(']')
            .ok_or_else(|| "unterminated inner vec! in concrete_vals".to_string())?;
        let slice = &vbody[..vend];
        let mut bytes = Vec::new();
        for tok in slice.split(',') {
            let t = tok.trim();
            if t.is_empty() {
                continue;
            }
            let num_str = t.strip_suffix("u8").unwrap_or(t);
            let val: u8 = num_str
                .parse()
                .map_err(|_| format!("invalid byte literal `{t}` in concrete_vals"))?;
            bytes.push(val);
        }
        out.push(bytes);
        cursor = &vbody[vend + 1..];
    }
    if out.is_empty() {
        return Err("Kani concrete_vals contained zero byte vectors".to_string());
    }
    Ok(out)
}

/// Decodes little-endian `usize` (8 bytes) from a Kani `concrete_vals` entry,
/// failing closed on values exceeding the host `usize::MAX`.
pub fn decode_kani_usize_le(bytes: &[u8]) -> Result<usize, String> {
    let arr: [u8; 8] =
        bytes.try_into().map_err(|_| format!("expected 8 bytes for usize, got {}", bytes.len()))?;
    usize::try_from(u64::from_le_bytes(arr))
        .map_err(|_| "Kani usize value overflows host usize".to_string())
}

/// Generates a deterministic compiled Rust `#[test]` replaying an ITF v1 trace
/// against real handlers.
///
/// Validates all Rust identifiers and paths, checks the invariant at both the
/// initial state (state 0) and after every transition, escapes string literals
/// with valid Rust `\u{...}` escapes, rejects unrenderable record/set literals,
/// and for `StateBridgeMode::ShadowWrapper` asserts ONLY fields listed in
/// `public_observers` so partial field observability is honored.
pub fn generate_rust_replay_test(
    test_name: &str,
    sut_type: &str,
    bridge_mode: StateBridgeMode,
    public_observers: Option<&[&str]>,
    trace: &ItfTrace,
) -> Result<String, String> {
    validate_ident(test_name)?;
    validate_rust_path(sut_type)?;
    if trace.states.is_empty() {
        return Err("cannot generate replay test from empty trace".to_string());
    }
    if bridge_mode == StateBridgeMode::ShadowWrapper && public_observers.is_none() {
        return Err(
            "shadow_wrapper replay requires an explicit public_observers allowlist".to_string()
        );
    }

    let safe_source: String =
        trace.source.chars().map(|c| if c == '\n' || c == '\r' { ' ' } else { c }).collect();
    let mut out = String::new();
    out.push_str(&format!(
        "// Generated from ITF v1 ({safe_source}; state_projection = {})\n",
        bridge_mode.as_str()
    ));
    out.push_str("#[test]\n");
    out.push_str(&format!("fn {test_name}() {{\n"));
    out.push_str(&format!("    let mut sut = {sut_type}::new();\n"));

    let should_assert = |field: &str| -> bool {
        match (bridge_mode, public_observers) {
            (StateBridgeMode::ShadowWrapper, Some(obs)) => obs.contains(&field),
            _ => true,
        }
    };

    if let Some(init) = trace.states.first() {
        if init.action.is_some() {
            return Err("initial state 0 must not carry a non-None `_action`".to_string());
        }
        for (k, v) in &init.vars {
            validate_ident(k)?;
            if should_assert(k) {
                out.push_str(&format!("    assert_eq!(sut.project_{k}(), {});\n", rust_lit(v)?));
            }
        }
        out.push_str(
            "    assert!(sut.check_invariant(), \"invariant violated at initial state 0\");\n",
        );
    }
    for st in trace.states.iter().skip(1) {
        let act =
            st.action.as_ref().ok_or_else(|| format!("state {} missing _action", st.index))?;
        let method = to_snake_case(&act.name);
        validate_ident(&method)?;
        let mut args = Vec::with_capacity(act.args.len());
        for a in &act.args {
            args.push(rust_lit(a)?);
        }
        out.push_str(&format!("    sut.{method}({});\n", args.join(", ")));
        for (k, v) in &st.vars {
            validate_ident(k)?;
            if should_assert(k) {
                out.push_str(&format!("    assert_eq!(sut.project_{k}(), {});\n", rust_lit(v)?));
            }
        }
        out.push_str(&format!(
            "    assert!(sut.check_invariant(), \"invariant violated at step {}\");\n",
            st.index
        ));
    }
    out.push_str("}\n");
    Ok(out)
}

fn rust_lit(v: &ItfValue) -> Result<String, String> {
    match v {
        ItfValue::Bool(b) => Ok(b.to_string()),
        ItfValue::Int(n) => Ok(n.to_string()),
        ItfValue::Str(s) => Ok(rust_quote(s)),
        ItfValue::List(xs) => {
            let mut items = Vec::with_capacity(xs.len());
            for x in xs {
                items.push(rust_lit(x)?);
            }
            Ok(format!("vec![{}]", items.join(", ")))
        }
        ItfValue::Set(_) | ItfValue::Record(_) | ItfValue::Unserializable(_) => {
            Err(format!("ITF value `{v:?}` cannot be lowered to a primitive Rust literal"))
        }
    }
}

fn to_snake_case(name: &str) -> String {
    let mut out = String::new();
    for (i, ch) in name.chars().enumerate() {
        if ch.is_uppercase() {
            if i > 0 {
                out.push('_');
            }
            for lc in ch.to_lowercase() {
                out.push(lc);
            }
        } else {
            out.push(ch);
        }
    }
    out
}
