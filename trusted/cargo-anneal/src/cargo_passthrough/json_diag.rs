// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo JSON diagnostic relay for IDE (`rust-analyzer`) and terminal output.

use std::io::Write;

/// Forward Cargo's `--message-format=json` lines to caller stdout when JSON
/// mode was explicitly requested, or print Cargo's rendered diagnostics to
/// stderr in human mode so compiler errors reach the user intact.
pub fn relay_cargo_json_output(
    stdout_bytes: &[u8],
    caller_requests_json: bool,
    out: &mut impl Write,
    err: &mut impl Write,
) -> std::io::Result<()> {
    let text = String::from_utf8_lossy(stdout_bytes);
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if caller_requests_json {
            writeln!(out, "{trimmed}")?;
            continue;
        }
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(trimmed)
            && val.get("reason").and_then(|v| v.as_str()) == Some("compiler-message")
            && let Some(rendered) = val.pointer("/message/rendered").and_then(|v| v.as_str())
        {
            write!(err, "{rendered}")?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relays_raw_json_for_ides_and_rendered_text_for_humans() {
        let stream = concat!(
            "{\"reason\":\"compiler-message\",\"message\":{\"rendered\":\"warning: unused\\n\"}}\n",
            "{\"reason\":\"compiler-artifact\",\"package_id\":\"p#1\"}\n",
        );
        let mut out = Vec::new();
        let mut err = Vec::new();
        relay_cargo_json_output(stream.as_bytes(), true, &mut out, &mut err).unwrap();
        assert_eq!(String::from_utf8(out).unwrap(), stream);
        assert!(err.is_empty());

        let mut out_h = Vec::new();
        let mut err_h = Vec::new();
        relay_cargo_json_output(stream.as_bytes(), false, &mut out_h, &mut err_h).unwrap();
        assert!(out_h.is_empty());
        assert_eq!(String::from_utf8(err_h).unwrap(), "warning: unused\n");
    }
}
