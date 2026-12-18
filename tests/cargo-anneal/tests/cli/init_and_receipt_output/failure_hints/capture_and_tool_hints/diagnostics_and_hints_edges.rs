// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for `diagnostics::hint_for_failure` across CLI `--format=json`
// covering capture-tool, audit/proof/retention `None` suppression, capture
// arrays, audit policy rules, import hints, and Lean JSON error summarization.

use super::super::super::*;

const PINNED_COMMIT: &str = "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1";

fn cap_json(crate_root: &str, scope: &str) -> String {
    format!(
        "{{\"schema_version\":5,\"compiler\":{{\"commit\":\"{PINNED_COMMIT}\"}},\
         \"configuration\":{{\"crate_root\":\"{crate_root}\",\"crate_name\":\"demo\",\
         \"crate_type\":\"lib\",\"panic\":\"unwind\",\"overflow_checks\":false,\
         \"target\":\"x86_64-unknown-linux-gnu\",\"edition\":\"2024\",\"cfg\":[],\
         \"env\":{{}}}},\"source_files\":[],\"census\":[],\"selected\":[],\
         \"program\":{{\"scope\":{scope},\"bodies\":[]}}}}"
    )
}

fn setup_basic_crate(root: &Path) {
    for d in ["src", "proof", "sys"] {
        std::fs::create_dir_all(root.join(d)).unwrap();
    }
    let toml = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    for (rel, body) in
        [("Cargo.toml", toml), ("src/lib.rs", "pub fn id(x: u8) -> u8 { x }\n"), ("lean", "stub\n")]
    {
        std::fs::write(root.join(rel), body).unwrap();
    }
    let cj = cap_json("src/lib.rs", "{\"kind\":\"crate\"}");
    #[cfg(unix)]
    write_exec(
        &root.join("cap"),
        &format!(
            "#!/bin/sh\no=''\nwhile [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && \
             o=\"$1\"; shift; done\nmkdir -p \"$o\"; printf '%s\\n' '{cj}' > \"$o/capture.json\"\n\
             printf -- '-- c\\n' > \"$o/Captured.lean\"\nprintf '{{\"status\":\"captured\"}}\\n'\n"
        ),
    );
    #[cfg(not(unix))]
    std::fs::write(root.join("cap"), format!("stub:{cj}\n")).unwrap();
}

#[cfg(unix)]
fn write_exec(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::write(path, body).unwrap();
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
}

fn parse_json(out: &std::process::Output) -> serde_json::Value {
    serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("invalid JSON stdout ({e}): {out:?}"))
}

fn verify_json(root: &Path, spec: &str, extra: Option<&str>, rc: i32) -> serde_json::Value {
    let base = "verify --format=json --manifest-path=Cargo.toml --proof-dir=proof";
    let mut cmd = command(Route::Direct, root);
    cmd.args(base.split(' ')).args(spec.split(' '));
    if let Some(a) = extra {
        cmd.arg(a);
    }
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(rc), "{out:?}");
    parse_json(&out)
}

#[test]
fn toolchain_proof_and_retention_hint_boundaries() {
    let tmp = tempfile::tempdir().unwrap();
    let p = tmp.path();
    setup_basic_crate(p);

    // Proof failure NOT matching missing-dir or source-role omits `hint`.
    std::fs::write(p.join("proof/Proof.lean"), "prelude\n").unwrap();
    let p_args = "verify --format=json --capture=cap --sysroot=sys --lean=lean \
                  rustc src/lib.rs --crate-name=demo --spec-file=Spec=proof/missing.lean \
                  --proof-file=Proof=proof/Proof.lean";
    let proof_out = command(Route::Direct, p).args(p_args.split(' ')).output().unwrap();
    assert_eq!(proof_out.status.code(), Some(2), "{proof_out:?}");
    let proof_rec = parse_json(&proof_out);
    assert_eq!(proof_rec["phase"], "proof");
    assert!(proof_rec.get("hint").is_none(), "unexpected proof hint: {proof_rec}");

    // Retention failure NOT caused by an existing directory omits `hint`.
    std::fs::write(p.join("proof/Spec.lean"), "prelude\n").unwrap();
    let reg_parent = p.join("reg-parent");
    std::fs::write(&reg_parent, b"file").unwrap();
    let ret_rec = verify_json(
        p,
        "--capture=cap --sysroot=sys --lean=lean --artifacts",
        Some(reg_parent.join("sub").to_str().unwrap()),
        2,
    );
    assert_eq!(ret_rec["phase"], "retention");
    assert!(ret_rec.get("hint").is_none(), "unexpected retention hint: {ret_rec}");

    // `capture-tool` error names setup archive or explicit flags.
    let cap_rec = verify_json(p, "--capture=missing-cap --sysroot=sys --lean=lean", None, 2);
    assert_eq!(cap_rec["phase"], "capture-tool");
    let cap_hint = cap_rec["hint"].as_str().unwrap();
    assert!(cap_hint.contains(PINNED_COMMIT), "{cap_hint}");
    let exp_cap =
        if cfg!(feature = "setup") { "--local-archive" } else { "default `setup` feature" };
    assert!(cap_hint.contains(exp_cap), "{cap_hint}");

    // Non-timeout, non-JSON `audit` error emits no hint.
    #[cfg(unix)]
    {
        let bad_lean = p.join("bad-lean.sh");
        write_exec(&bad_lean, "#!/bin/sh\necho bad-version >&2\nexit 1\n");
        let args = "--allow-unpinned-lean --allow-unsandboxed-elaboration \
                    --capture=cap --sysroot=sys --lean";
        let rec = verify_json(p, args, Some(bad_lean.to_str().unwrap()), 2);
        assert_eq!(rec["phase"], "audit", "{rec}");
        assert!(rec.get("hint").is_none(), "{rec}");
    }
}

#[cfg(unix)]
#[test]
fn capture_envelope_empty_guidance_two_item_and_diagnostics_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let p = tmp.path();
    setup_basic_crate(p);
    std::fs::write(p.join("proof/Spec.lean"), "prelude\n").unwrap();
    std::fs::write(p.join("proof/Proof.lean"), "prelude\n").unwrap();

    let cap = p.join("fake-cap.sh");
    write_exec(
        &cap,
        "#!/bin/sh\nset -eu\no=''\n\
         while [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && o=\"$1\"; shift; done\n\
         mkdir -p \"$o\"; d=$(dirname \"$0\")\n\
         if [ -e \"$d/cap.json\" ]; then cp \"$d/cap.json\" \"$o/capture.json\"; fi\n\
         cat \"$d/cap.out\"; exit $(cat \"$d/cap.rc\")\n",
    );
    let run_cap = |out_json: &str, rc: u8, cap_json: Option<&str>| -> Option<String> {
        let cj = p.join("cap.json");
        let _ = cap_json.map_or_else(|| std::fs::remove_file(&cj), |b| std::fs::write(&cj, b));
        std::fs::write(p.join("cap.out"), out_json).unwrap();
        std::fs::write(p.join("cap.rc"), format!("{rc}\n")).unwrap();
        let tail = "--sysroot=sys --lean=lean rustc src/lib.rs --crate-name=demo \
                    --spec-file=Spec=proof/Spec.lean --proof-file=Proof=proof/Proof.lean";
        let out = command(Route::Direct, p)
            .args(["verify", "--format=json", "--capture", cap.to_str().unwrap()])
            .args(tail.split(' '))
            .output()
            .unwrap();
        let v = parse_json(&out);
        assert_eq!(v["phase"], "capture", "{v}");
        v["hint"].as_str().map(str::to_owned)
    };
    let cap_u = |pairs: &[(&str, &str)]| -> String {
        let items: Vec<_> =
            pairs.iter().map(|(pa, r)| serde_json::json!({"path": pa, "reason": r})).collect();
        serde_json::json!({"status": "unsupported", "unsupported": items}).to_string()
    };

    // Schema 5 + mismatched compiler commit triggers toolchain mismatch hint.
    let h_commit =
        run_cap("", 0, Some(r#"{"schema_version":5,"compiler":{"commit":"deadbeef"}}"#)).unwrap();
    assert!(
        h_commit.contains("capture schema 5") && h_commit.contains(PINNED_COMMIT),
        "{h_commit}"
    );

    // Empty `unsupported` falls through to `diagnostics` with `; ` join.
    let h_empty = run_cap(
        r#"{"status":"unsupported","unsupported":[],"diagnostics":["first note","second note"]}"#,
        1,
        None,
    )
    .unwrap();
    assert!(h_empty.starts_with("Capture rejected compilation: first note; second note."));
    assert!(!h_empty.contains("Unsupported MIR in"), "{h_empty}");

    // Missing `path`/`reason` default to `<item>` and `unsupported construct`.
    let h_def = run_cap(r#"{"status":"unsupported","unsupported":[{}]}"#, 1, None).unwrap();
    assert!(h_def.contains("`<item>`: unsupported construct"), "{h_def}");

    // Exactly 2 items lists both without `(+N more)` suffix.
    let h_two = run_cap(&cap_u(&[("f1", "r1"), ("f2", "r2")]), 1, None).unwrap();
    assert!(h_two.contains("`f1`: r1; `f2`: r2.") && !h_two.contains("(+"), "{h_two}");

    // First unmatched + second matched uses item 1; first matched wins.
    let s2 = cap_u(&[("a", "other"), ("b", "unsupported type: str")]);
    assert!(run_cap(&s2, 1, None).unwrap().contains("references or pointers to other types"));
    let s3 = cap_u(&[
        ("a", "enum payloads are unsupported: E"),
        ("b", "body mixes reference and raw-pointer locals"),
    ]);
    let hw = run_cap(&s3, 1, None).unwrap();
    assert!(hw.contains("fieldless local enums") && !hw.contains("aliasing"), "{hw}");

    // `diagnostics` matches 2nd entry and omits hint on empty or non-str.
    let dr = r#"{"status":"unsupported","diagnostics":["ctx","in drop glue: T"]}"#;
    let hd = run_cap(dr, 1, None).unwrap();
    assert!(hd.starts_with("Capture rejected compilation: ctx; in drop glue: T."), "{hd}");
    assert!(hd.contains("drop glue of `Vec`"), "{hd}");
    assert_eq!(run_cap(r#"{"status":"unsupported","diagnostics":[]}"#, 1, None), None);
    assert_eq!(run_cap(r#"{"status":"unsupported","diagnostics":[42]}"#, 1, None), None);
}

#[cfg(unix)]
struct AuditEnv(tempfile::TempDir);

#[cfg(unix)]
impl AuditEnv {
    fn new() -> Self {
        let d = tempfile::tempdir().unwrap();
        let p = d.path();
        for s in ["bin", "lib/lean/Init", "s"] {
            std::fs::create_dir_all(p.join(s)).unwrap();
        }
        std::fs::write(p.join("lib.rs"), "pub fn id(x: u8) -> u8 { x }\n").unwrap();
        for f in ["Spec.lean", "Proof.lean"] {
            std::fs::write(p.join(f), "prelude\n").unwrap();
        }
        for m in ["", "/Coe", "/Core", "/Extra", "/Notation", "/Prelude", "/SizeOf", "/Tactics"] {
            std::fs::write(p.join(format!("lib/lean/Init{m}.olean")), b"olean\x02x").unwrap();
        }
        let tail = "\"importAll\":false,\"isExported\":true,\"isMeta\":false";
        let fnd = ["Coe", "Core", "Notation", "Prelude", "SizeOf", "Tactics"];
        let ce = ["Coe", "Notation", "Prelude", "SizeOf", "Tactics"]
            .map(|x| format!("{{\"module\":\"Init.{x}\",{tail}}}"))
            .join(",");
        let g = fnd.map(|k| format!("\"Init.{k}\":[{}]", if k == "Core" { &ce } else { "" }));
        let rj = format!("{{\"ok\":true,\"result\":{{\"graph\":{{{}}}}}}}", g.join(","));
        std::fs::write(p.join("resolve.json"), rj).unwrap();
        let dq = p.to_str().unwrap().replace('\'', "'\\''");
        let awk_p = "s=$0;sub(/.*\"sources\":\\[\\[/,\"\",s);sub(/\\]\\].*/,\"\",s);\
            n=split(s,a,/\\],\\[/);for(i=1;i<=n;i++){split(a[i],b,\"\\\"\");m=b[2];";
        let awk_c = format!(
            "{{{awk_p}r=r (i>1?\",\":\"\") \"\\\"\" m \"\\\"\";}}\
             print \"{{\\\"ok\\\":true,\\\"result\\\":{{\\\"checked\\\":[\" r \"],\
             \\\"userDeclarations\\\":[]}}}}\"}}"
        );
        let at = tail.replace('"', "\\\"");
        let awk_h = format!(
            "{{{awk_p}im=(m==hm&&hi!=\"\")?\"{{\\\"module\\\":\\\"\" hi \"\\\",{at}}}\":\"\";\
             r=r (i>1?\",\":\"\") \"{{\\\"module\\\":\\\"\" m \"\\\",\\\"imports\\\":[\" im \
             \"],\\\"isModule\\\":false}}\";}}print \"{{\\\"ok\\\":true,\\\"result\\\":{{\
             \\\"headers\\\":[\" r \"]}}}}\"}}"
        );
        let lean = format!(
            "#!/bin/sh\nset -eu\nd='{dq}'\n\
             [ \"${{1:-}}\" = --version ] && printf 'Lean (version 4.35.0)\\n' && exit 0\n\
             [ \"${{1:-}}\" = --print-prefix ] && printf '%s\\n' \"$d\" && exit 0\n\
             o=''; rm=0; pv=''; lt=''\n\
             while [ $# -gt 0 ]; do case \"$1\" in -o) shift; o=\"$1\";; --run) rm=1;; esac; \
             pv=\"$lt\"; lt=\"$1\"; shift; done\n\
             if [ \"$rm\" -eq 1 ]; then case $(cat \"$pv\") in\n\
               *resolve-imports*) cat \"$d/resolve.json\" > \"$lt\";;\n\
               *spec-preflight*) if [ -f \"$d/pf.err\" ]; then printf \
                 '{{\"ok\":false,\"category\":\"policy\",\"message\":\"%s\"}}\\n' \
                 \"$(cat \"$d/pf.err\")\" > \"$lt\"; exit 1; fi\n\
                 awk '{awk_c}' \"$pv\" > \"$lt\";;\n\
               *headers*) hm=''; hi=''; [ -f \"$d/hdrs.txt\" ] && read -r hm hi < \"$d/hdrs.txt\"\n\
                 awk -v hm=\"$hm\" -v hi=\"$hi\" '{awk_h}' \"$pv\" > \"$lt\";;\n\
               *) printf '{{\"ok\":true,\"result\":{{}}}}\\n' > \"$lt\";; esac; exit 0; fi\n\
             case \"$o\" in */Proof.olean|Proof.olean) cat \"$d/out\"; exit $(cat \"$d/rc\");; \
             esac\n[ -n \"$o\" ] && printf 'olean\\002s' > \"$o\"; exit 0\n"
        );
        let cj = cap_json("lib.rs", "{\"kind\":\"selected_unit\",\"roots\":[\"id\"]}");
        let cap = format!(
            "#!/bin/sh\nset -eu\no=''\n\
             while [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && o=\"$1\"; shift; done\n\
             mkdir -p \"$o\"; printf '%s\\n' '{cj}' > \"$o/capture.json\"\n\
             printf -- '-- c\\n' > \"$o/Captured.lean\"; printf '{{\"status\":\"captured\"}}\\n'\n"
        );
        write_exec(&p.join("bin/lean"), &lean);
        write_exec(&p.join("c"), &cap);
        Self(d)
    }

    fn run_verify(&self) -> (i32, serde_json::Value) {
        let p = self.0.path();
        let pre = "verify --format=json --no-cache --allow-unpinned-lean \
                   --allow-unsandboxed-elaboration";
        let post = "rustc lib.rs --crate-name=demo --select=id \
                    --spec-file=Spec=Spec.lean --proof-file=Proof=Proof.lean";
        let [c, s, l] = ["c", "s", "bin/lean"].map(|k| p.join(k).to_str().unwrap().to_owned());
        let out = command(Route::Direct, p)
            .args(pre.split(' '))
            .args(["--capture", &c, "--sysroot", &s, "--lean", &l])
            .args(post.split(' '))
            .output()
            .unwrap();
        (out.status.code().unwrap_or(-1), parse_json(&out))
    }
}

#[cfg(unix)]
#[test]
fn audit_import_and_spec_preflight_policy_hint_edges() {
    let e = AuditEnv::new();
    let p = e.0.path();
    std::fs::write(p.join("out"), "").unwrap();
    std::fs::write(p.join("rc"), "0\n").unwrap();

    for (m, imp, has, ban) in [
        ("Spec", "Proof", "move proof automation imports", ""),
        ("Spec", "Init", "Lean specification module `Spec` must begin with `prelude`", "MirWp"),
        ("Proof", "Init", "Lean module `Proof` must begin with `prelude`", "specification"),
        ("Spec", "Init.Extra", "never `Anneal.*`", "begin the file with `prelude`"),
        ("Proof", "Init.Extra", "`Init.Extra` is not in the pinned import lock for `Proof`", ""),
    ] {
        std::fs::write(p.join("hdrs.txt"), format!("{m} {imp}\n")).unwrap();
        let (rc, v) = e.run_verify();
        assert_eq!(rc, 1, "{m}<-{imp}: {v}");
        let hint = v["hint"].as_str().unwrap();
        assert!(
            hint.contains(has) && (ban.is_empty() || !hint.contains(ban)),
            "{m}<-{imp}: {hint}"
        );
    }
    std::fs::remove_file(p.join("hdrs.txt")).unwrap();

    for (msg, expected) in [
        (
            "policy:Lean.Parser.Tactic.tacticSorry in specification",
            Some("strictly forbidden in specification modules"),
        ),
        ("policy:target theorem type differs from Expected.claim", Some("`Proof.verify`")),
        (
            "policy:unsupported declaration kind Lean.Parser.Command.example in specification",
            Some("`example` is disallowed in `Spec.lean`"),
        ),
        ("policy:extra guard in specification", Some("strict pure syntactic subset")),
        ("policy:unrelated policy failure", None),
    ] {
        std::fs::write(p.join("pf.err"), msg).unwrap();
        let (rc, v) = e.run_verify();
        assert_eq!(rc, 1, "{msg}: {v}");
        match expected {
            Some(needle) => assert!(v["hint"].as_str().unwrap().contains(needle), "{msg}: {v}"),
            None => assert!(v.get("hint").is_none(), "expected no hint for {msg}: {v}"),
        }
    }
}

#[cfg(unix)]
#[test]
fn lean_error_summarizer_and_filename_display_edges() {
    let e = AuditEnv::new();
    let p = e.0.path();
    std::fs::write(p.join("rc"), "1\n").unwrap();

    let el = |f: Option<&str>, pos: Option<(u64, u64)>, data: &str| {
        let mut o = serde_json::json!({"severity": "error", "data": data});
        if let Some(s) = f {
            o["fileName"] = serde_json::json!(s);
        }
        if let Some((l, c)) = pos {
            o["pos"] = serde_json::json!({"line": l, "column": c});
        }
        o.to_string()
    };
    let rh = |s: &str| -> Option<String> {
        std::fs::write(p.join("out"), s).unwrap();
        let (rc, v) = e.run_verify();
        assert_eq!(rc, 2, "{v}");
        v["hint"].as_str().map(str::to_owned)
    };

    let two = format!(
        "noise\n{{\"severity\":\"warning\",\"fileName\":\"P.lean\",\"data\":\"w\"}}\n{}\n{}\n",
        el(Some("/tmp/deep/Helper.lean"), None, "first   spaced\n\tmsg"),
        el(Some("/work/ro/Spec.lean"), Some((4, 2)), "second"),
    );
    assert_eq!(rh(&two).unwrap(), "Helper.lean: first spaced msg (+1 more Lean diagnostic(s)).");
    let hg = rh(&el(Some("/work/generated/Captured.lean"), Some((2, 5)), "Type mismatch")).unwrap();
    assert!(hg.starts_with("Captured.lean:2:5:") && hg.contains("Captured.program"));
    let s140 = "a".repeat(140);
    assert_eq!(rh(&el(None, Some((1, 1)), &s140)).unwrap(), format!("Proof.lean:1:1: {s140}."));
    let h145 = rh(&el(None, Some((3, 4)), &format!("{} unsolved goals", "b".repeat(145)))).unwrap();
    assert!(
        h145.starts_with(&format!("Proof.lean:3:4: {}...", "b".repeat(140)))
            && h145.contains("Complete the remaining proof goal(s)"),
        "{h145}"
    );
    let hph = rh(&el(None, None, "don't know how to synthesize placeholder")).unwrap();
    assert!(hph.contains("Complete the remaining proof goal(s)"), "{hph}");
    assert_eq!(rh("plain lean text error\n"), None);
}
