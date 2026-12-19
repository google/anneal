// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! RFC 8785 (JSON Canonicalization Scheme — JCS) serializer.
//!
//! Guarantees deterministic, byte-identical JSON output suitable for
//! cryptographic
//! SHA-256 content addressing:
//! - No insignificant whitespace
//! - Object keys sorted strictly by UTF-16 code unit order (RFC 8785 §3.2.3)
//! - Minimal string escaping (RFC 8785 §3.2.2.2)
//! - ES6 / IEEE-754 number serialization (RFC 8785 §3.2.2.3)

use std::cmp::Ordering;

use serde::Serialize;
use serde_json::Value;

use crate::ModelError;

/// Serialize any `Serialize` value into its RFC 8785 canonical JSON string.
pub fn to_jcs_string<T: Serialize>(value: &T) -> Result<String, ModelError> {
    let json =
        serde_json::to_value(value).map_err(|e| ModelError::Canonicalization(e.to_string()))?;
    canonicalize_value(&json)
}

/// Serialize any `Serialize` value into its RFC 8785 canonical UTF-8 byte
/// vector.
pub fn to_jcs_bytes<T: Serialize>(value: &T) -> Result<Vec<u8>, ModelError> {
    Ok(to_jcs_string(value)?.into_bytes())
}

/// Serialize a `serde_json::Value` into its RFC 8785 canonical JSON string.
pub fn canonicalize_value(value: &Value) -> Result<String, ModelError> {
    let mut out = String::new();
    write_canonical(value, &mut out)?;
    Ok(out)
}

fn write_canonical(value: &Value, out: &mut String) -> Result<(), ModelError> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Number(num) => write_number(num, out)?,
        Value::String(s) => write_string(s, out),
        Value::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_canonical(item, out)?;
            }
            out.push(']');
        }
        Value::Object(map) => {
            let mut entries: Vec<(&String, &Value)> = map.iter().collect();
            entries.sort_by(|(a, _), (b, _)| cmp_utf16_code_units(a, b));
            out.push('{');
            for (idx, (k, v)) in entries.into_iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_string(k, out);
                out.push(':');
                write_canonical(v, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

/// RFC 8785 §3.2.3: compare two UTF-8 strings by their UTF-16 code unit
/// sequences.
fn cmp_utf16_code_units(a: &str, b: &str) -> Ordering {
    a.encode_utf16().cmp(b.encode_utf16())
}

/// RFC 8785 §3.2.2.2: minimal string escaping.
fn write_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// RFC 8785 §3.2.2.3: ECMAScript `Number::toString` formatting.
fn write_number(num: &serde_json::Number, out: &mut String) -> Result<(), ModelError> {
    if let Some(i) = num.as_i64() {
        use std::fmt::Write as _;
        let _ = write!(out, "{i}");
        return Ok(());
    }
    if let Some(u) = num.as_u64() {
        use std::fmt::Write as _;
        let _ = write!(out, "{u}");
        return Ok(());
    }
    let Some(f) = num.as_f64() else {
        return Err(ModelError::Canonicalization(format!(
            "unsupported JSON number: {num}"
        )));
    };
    write_es6_f64(f, out)
}

fn write_es6_f64(f: f64, out: &mut String) -> Result<(), ModelError> {
    if !f.is_finite() {
        return Err(ModelError::Canonicalization(
            "non-finite IEEE-754 numbers (NaN/Infinity) are invalid in JCS".to_string(),
        ));
    }
    if f == 0.0 {
        out.push('0');
        return Ok(());
    }
    if f < 0.0 {
        out.push('-');
    }
    let abs = f.abs();
    // Rust's `{:e}` uses Dragonbox/Ryū shortest round-trip representation.
    let sci = format!("{abs:e}");
    let Some((mantissa, exp_str)) = sci.split_once('e') else {
        return Err(ModelError::Canonicalization(format!(
            "unexpected scientific formatting: {sci}"
        )));
    };
    let exp: i32 = exp_str
        .parse()
        .map_err(|_| ModelError::Canonicalization(format!("invalid exponent: {exp_str}")))?;

    let mut digits = String::with_capacity(mantissa.len());
    for b in mantissa.bytes() {
        if b != b'.' {
            digits.push(b as char);
        }
    }
    while digits.len() > 1 && digits.ends_with('0') {
        digits.pop();
    }

    let k = digits.len() as i32;
    let n = exp + 1;

    if k <= n && n <= 21 {
        out.push_str(&digits);
        for _ in 0..(n - k) {
            out.push('0');
        }
    } else if 0 < n && n <= 21 {
        let split = n as usize;
        out.push_str(&digits[..split]);
        out.push('.');
        out.push_str(&digits[split..]);
    } else if -6 < n && n <= 0 {
        out.push_str("0.");
        for _ in 0..(-n) {
            out.push('0');
        }
        out.push_str(&digits);
    } else {
        if k == 1 {
            out.push_str(&digits);
        } else {
            out.push_str(&digits[..1]);
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        let e = n - 1;
        if e >= 0 {
            out.push('+');
            use std::fmt::Write as _;
            let _ = write!(out, "{e}");
        } else {
            use std::fmt::Write as _;
            let _ = write!(out, "{e}");
        }
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn rfc8785_key_sorting_utf16_order() {
        // RFC 8785 Section 3.2.3 sorting test vector:
        // U+1F600 encodes as surrogate pair D83D DE00 in UTF-16,
        // which MUST sort BEFORE U+FB33 (FB33) in UTF-16 order even though
        // U+1F600 > U+FB33 in Unicode scalar value / UTF-8 order.
        let v = json!({
            "\u{fb33}": "Hebrew Letter Dalet With Dagesh",
            "\u{1f600}": "Emoji: Grinning Face",
            "\u{20ac}": "Euro Sign",
            "\r": "Carriage Return",
            "1": "One",
            "\u{0080}": "Control",
            "\u{00f6}": "Latin Small Letter O With Diaeresis",
            "\u{1f601}": "Beaming Face"
        });
        let got = canonicalize_value(&v).unwrap();
        let expected = "{\"\\r\":\"Carriage Return\",\"1\":\"One\",\"\u{0080}\":\"Control\",\"\u{00f6}\":\"Latin Small Letter O With Diaeresis\",\"\u{20ac}\":\"Euro Sign\",\"\u{1f600}\":\"Emoji: Grinning Face\",\"\u{1f601}\":\"Beaming Face\",\"\u{fb33}\":\"Hebrew Letter Dalet With Dagesh\"}";
        assert_eq!(got, expected);
    }

    #[test]
    fn rfc8785_number_vectors() {
        let cases: &[(f64, &str)] = &[
            (0.0, "0"),
            (-0.0, "0"),
            (1e20, "100000000000000000000"),
            (1e21, "1e+21"),
            (1e-6, "0.000001"),
            (1e-7, "1e-7"),
            (1e30, "1e+30"),
            (4.50, "4.5"),
            (2e-3, "0.002"),
            (0.000000000000000000000000001, "1e-27"),
            (-1.25e-8, "-1.25e-8"),
            (333_333_333.333_333_3, "333333333.3333333"),
        ];
        for &(num, expected) in cases {
            let mut out = String::new();
            write_es6_f64(num, &mut out).unwrap();
            assert_eq!(out, expected, "failed for {num:?}");
        }
    }

    #[test]
    fn rfc8785_rejects_non_finite_floats() {
        let mut out = String::new();
        assert!(write_es6_f64(f64::NAN, &mut out).is_err());
        assert!(write_es6_f64(f64::INFINITY, &mut out).is_err());
        assert!(write_es6_f64(f64::NEG_INFINITY, &mut out).is_err());
    }

    #[test]
    fn rfc8785_control_char_escaping() {
        let v = json!({"a": "\u{0000}\u{0008}\u{000c}\n\r\t\u{001f}\"\\"});
        assert_eq!(
            canonicalize_value(&v).unwrap(),
            r#"{"a":"\u0000\b\f\n\r\t\u001f\"\\"}"#
        );
    }
}
