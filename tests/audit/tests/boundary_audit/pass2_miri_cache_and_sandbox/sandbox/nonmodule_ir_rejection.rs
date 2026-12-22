// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-module `.ir` and `.ir.sig` cold-compile sidecar rejection assertions.

use super::*;

pub(super) fn assert_nonmodule_ir_sidecars_rejected(fix: &TempFixture, vendor_dir: &Path) {
    // Case 5: A non-module cold compile (`olean_server_sha256` and
    // `olean_private_sha256` both `None`) that emits `.ir` or `.ir.sig`
    // alongside a digest-matching `.olean` must still be rejected with Door 1
    // operational exit code `2`, staging and caching nothing.
    for (module, stem, leaf, ext) in [
        ("Miri.ExtraIr", "Miri/ExtraIr", "ExtraIr", "ir"),
        ("Miri.ExtraIrSig", "Miri/ExtraIrSig", "ExtraIrSig", "ir.sig"),
    ] {
        let sidecar_rel = format!("{stem}.{ext}");
        let sidecar_leaf = format!("{leaf}.{ext}");
        let src = format!(
            "import Lean.Elab.Command\n\
             namespace {module}\n\
             run_cmd do\n\
               IO.FS.writeFile \"out/{sidecar_leaf}\" \"fake-ir\"\n\
             def x : Nat := 1\n\
             end {module}\n"
        );
        let src_rel = format!("{stem}.lean");
        let src_path = vendor_dir.join(&src_rel);
        fs::write(&src_path, &src).unwrap();

        let mut ir_probe = fix.checker();
        ir_probe.set_require_mir_wp(false);
        ir_probe.run().unwrap();
        let ir_probe_out = ir_probe.stage().join("out");
        fs::create_dir_all(ir_probe_out.join("Miri")).unwrap();
        let olean_rel = format!("{stem}.olean");
        ir_probe
            .process(
                "probe-nonmodule-ir",
                &[
                    "-j1".to_string(),
                    "-M2048".to_string(),
                    "-t0".to_string(),
                    "-DElab.async=false".to_string(),
                    "-Ddebug.skipKernelTC=false".to_string(),
                    "-R".to_string(),
                    vendor_dir.to_string_lossy().into_owned(),
                    "-o".to_string(),
                    ir_probe_out.join(&olean_rel).to_string_lossy().into_owned(),
                    src_path.to_string_lossy().into_owned(),
                ],
            )
            .unwrap();
        assert!(
            !ir_probe_out.join(format!("{stem}.olean.server")).exists()
                && !ir_probe_out.join(format!("{stem}.olean.private")).exists(),
            "{module} must compile as a non-module entry"
        );
        let olean_sha = sha256_file(&ir_probe_out.join(&olean_rel), "test").unwrap();

        let ir_cache = tempfile::Builder::new()
            .prefix("anneal-sandbox-nonmodule-ir-cache-")
            .tempdir()
            .unwrap();
        let ir_entry = MiriClosureEntry {
            module: module.to_string(),
            path: src_rel.clone(),
            olean_sha256: olean_sha,
            olean_server_sha256: None,
            olean_private_sha256: None,
        };
        let ir_sources = BTreeMap::from([(src_rel, sha256_bytes(src.as_bytes()))]);
        let mut c5 = fix.checker();
        c5.set_require_mir_wp(false);
        c5.set_miri_cache_dir(Some(ir_cache.path().to_path_buf()));
        c5.run().unwrap();
        let err5 =
            c5.verify_and_stage_miri_entries(vendor_dir, &[ir_entry], &ir_sources).unwrap_err();
        assert_eq!(err5.code, 2, "expected Door 1 error for non-module {ext} sidecar: {err5}");
        assert_eq!(err5.phase, "door1");
        let expected_diag = format!("unexpected compiler output {sidecar_leaf}");
        assert!(err5.message.contains(&expected_diag), "expected `{expected_diag}`, got: {err5}");
        assert!(
            !c5.stage().join("miri-lib").join(&olean_rel).exists()
                && !c5.stage().join("miri-lib").join(&sidecar_rel).exists()
                && !ir_cache.path().join(&olean_rel).exists()
                && !ir_cache.path().join(&sidecar_rel).exists(),
            "rejected non-module {ext} output must not be staged or cached"
        );
    }
}

// Door 1 checks: output promotion modes, .ir cleanup, missing required files,
// truncated/non-v2 headers, directories, hardlinks, and symlinks.
#[cfg(unix)]
#[test]
fn door1_olean_promotion_sidecar_header_and_metadata_gates() {
    use std::os::unix::fs::PermissionsExt;

    use cargo_anneal::sandbox as sb;

    let tmp = tempfile::Builder::new().prefix("anneal-door1-").tempdir().unwrap();
    let r = tmp.path();
    let w = |p: &Path, f: &str, b: &[u8]| fs::write(p.join(f), b).unwrap();
    fs::create_dir_all(r.join("wrong")).unwrap();
    w(&r.join("wrong"), "Other.olean", b"olean\x02ok");
    let we =
        sb::validate_and_promote_olean(&r.join("wrong"), "Foo.olean", &r.join("F")).unwrap_err();
    assert!(we.message.contains("unexpected compiler outputs"), "{we}");

    let promote = BTreeSet::from(["Mod.olean".into(), "Mod.olean.server".into()]);
    let discard = BTreeSet::from(["Mod.ir".into(), "Mod.ir.sig".into()]);
    let vp = sb::validate_and_promote_olean_set_with_digests;
    let run = |tag: &str, f: &dyn Fn(&Path)| {
        let (out, dest) = (r.join(format!("o-{tag}")), r.join(format!("d-{tag}")));
        fs::create_dir_all(&out).unwrap();
        f(&out);
        vp(&out, &promote, &discard, "Mod.olean", &dest).map(|m| (out, dest, m))
    };
    let (ok_o, ok_d, digs) = run("ok", &|d| {
        w(d, "Mod.olean", b"olean\x02mod");
        w(d, "Mod.olean.server", b"olean\x02srv");
        w(d, "Mod.ir", b"ir");
        w(d, "Mod.ir.sig", b"sig");
    })
    .unwrap();
    assert_eq!(digs[&ok_d.join("Mod.olean")], sha256_bytes(b"olean\x02mod"));
    assert_eq!(digs[&ok_d.join("Mod.olean.server")], sha256_bytes(b"olean\x02srv"));
    for f in ["Mod.olean", "Mod.olean.server"] {
        assert_eq!(fs::metadata(ok_d.join(f)).unwrap().permissions().mode() & 0o777, 0o444);
    }
    for f in ["Mod.ir", "Mod.ir.sig"] {
        assert!(!ok_o.join(f).exists() && !ok_d.join(f).exists());
    }

    let sib = r.join("sib.olean");
    w(r, "sib.olean", b"olean\x02sib");
    for (tag, want) in [
        ("omit", "compiler omitted required output Mod.olean"),
        ("trunc", "truncated header"),
        ("v3", "unsupported or malformed .olean header"),
        ("dir", "is not a regular file"),
        ("hl", "hardlink count 2 (expected 1)"),
        ("sym", "rejected on open"),
    ] {
        let err = run(tag, &|d| match tag {
            "omit" => w(d, "Mod.olean.server", b"olean\x02srv"),
            "trunc" => w(d, "Mod.olean", b"ol"),
            "v3" => {
                w(d, "Mod.olean", b"olean\x02m");
                w(d, "Mod.olean.server", b"olean\x03s");
            }
            "dir" => {
                w(d, "Mod.olean", b"olean\x02m");
                fs::create_dir_all(d.join("Mod.ir")).unwrap();
            }
            "hl" => fs::hard_link(&sib, d.join("Mod.olean")).unwrap(),
            _ => symlink(&sib, d.join("Mod.olean")).unwrap(),
        })
        .unwrap_err();
        assert!(err.message.contains(want), "{tag}: {err}");
    }
}

// Miri sidecar cache hits, stale sidecar removal, private-only .ir discard,
// duplicate closure entries, self-imports, and closure import cycles.
#[test]
fn miri_sidecar_cache_dag_and_private_ir_discard_boundaries() {
    let fix = TempFixture::new(None);
    let tmp = tempfile::Builder::new().prefix("anneal-miri-ext-").tempdir().unwrap();
    let vendor = fix.root.join("fake-vendor");
    fs::create_dir_all(vendor.join("Miri")).unwrap();
    let mut probe = fix.checker();
    probe.set_require_mir_wp(false);
    probe.run().unwrap();
    fs::create_dir_all(probe.stage().join("out")).unwrap();

    let sh = |b: &[u8]| sha256_bytes(b);
    let ent = |m: &str, ol, s, pv| MiriClosureEntry {
        module: format!("Miri.{m}"),
        path: format!("Miri/{m}.lean"),
        olean_sha256: ol,
        olean_server_sha256: s,
        olean_private_sha256: pv,
    };
    let mut compile = |m: &str, src: &str| {
        let p = vendor.join(format!("Miri/{m}.lean"));
        let out = probe.stage().join(format!("p/{m}.olean"));
        fs::write(&p, src).unwrap();
        fs::create_dir_all(out.parent().unwrap()).unwrap();
        let (v, o, s) = (vendor.display(), out.display(), p.display());
        let a = ["-j1", "-R", &v.to_string(), "-o", &o.to_string(), &s.to_string()];
        probe.process("probe-miri", &a.map(str::to_owned)).unwrap();
        let [sv, pv] = ["server", "private"].map(|x| {
            let q = probe.stage().join(format!("p/{m}.olean.{x}"));
            q.exists().then(|| sha256_file(&q, "t").unwrap())
        });
        ent(m, sha256_file(&out, "t").unwrap(), sv, pv)
    };
    let run_stage = |cache: Option<&Path>, ents: &[MiriClosureEntry], srcs: &[(&str, &str)]| {
        let map = srcs.iter().map(|(m, s)| (format!("Miri/{m}.lean"), sh(s.as_bytes()))).collect();
        let mut c = fix.checker();
        c.set_require_mir_wp(false);
        c.set_miri_cache_dir(cache.map(Path::to_path_buf));
        c.run().unwrap();
        c.verify_and_stage_miri_entries(&vendor, ents, &map).map(|p| (c, p))
    };

    // 1. Duplicate module rejected; private-only entry discards .ir cleanly.
    let ts = "prelude\nimport Init.Core\nnamespace Miri.Tiny\ndef x : Nat := 1\nend Miri.Tiny\n";
    let te = compile("Tiny", ts);
    let ed = run_stage(None, &[te.clone(), te.clone()], &[("Tiny", ts)]).err().unwrap();
    assert!(ed.code == 1 && ed.message.contains("duplicate Miri closure module"), "{ed}");

    let ps = "import Lean.Elab.Command\nnamespace Miri.PrivIr\nrun_cmd do\n  IO.FS.writeBinFile \"out/PrivIr.olean.private\" ⟨#[111,108,101,97,110,2]⟩\n  IO.FS.writeFile \"out/PrivIr.ir\" \"ir\"\ndef x : Nat := 1\nend Miri.PrivIr\n";
    let mut pe = compile("PrivIr", ps);
    pe.olean_private_sha256 = Some(sh(b"olean\x02"));
    let (_cp, pl) = run_stage(None, &[pe], &[("PrivIr", ps)]).unwrap();
    assert!(pl.join("Miri/PrivIr.olean.private").is_file() && !pl.join("Miri/PrivIr.ir").exists());

    // 2. Module cache hit stages sidecars; stale sidecars are pruned on heal.
    let ms = "module\nprelude\npublic import Init.Core\nnamespace Miri.ModCache\npublic def x : Nat := 1\nprivate def h : Nat := 2\nend Miri.ModCache\n";
    let me = compile("ModCache", ms);
    assert!(me.olean_server_sha256.is_some() && me.olean_private_sha256.is_some());
    let (mc, sc) = (tmp.path().join("mc"), tmp.path().join("sc"));
    fs::create_dir_all(&mc).unwrap();
    run_stage(Some(&mc), std::slice::from_ref(&me), &[("ModCache", ms)]).unwrap();
    fs::write(vendor.join("Miri/ModCache.lean"), "bad!\n").unwrap();
    let (_ch, hit) = run_stage(Some(&mc), &[me], &[("ModCache", "bad!\n")]).unwrap();
    let scp = |r: &Path, m| ["server", "private"].map(|e| r.join(format!("Miri/{m}.olean.{e}")));
    assert!(scp(&hit, "ModCache").iter().all(|p| p.is_file()));

    fs::create_dir_all(sc.join("Miri")).unwrap();
    scp(&sc, "Tiny").into_iter().for_each(|p| fs::write(p, b"s").unwrap());
    run_stage(Some(&sc), &[te], &[("Tiny", ts)]).unwrap();
    assert!(scp(&sc, "Tiny").iter().all(|p| !p.exists()));

    // 3. Self-imports and multi-module import cycles fail closed.
    let z = |m| ent(m, "0".repeat(64), None, None);
    let imp = |d| format!("prelude\nimport Init.Core\nimport Miri.{d}\n");
    let (si, sa, sb) = (imp("SelfImp"), imp("CycB"), imp("CycA"));
    for (m, s) in [("SelfImp", &si), ("CycA", &sa), ("CycB", &sb)] {
        fs::write(vendor.join(format!("Miri/{m}.lean")), s).unwrap();
    }
    let (cy, cs) = ([z("CycA"), z("CycB")], [("CycA", sa.as_str()), ("CycB", sb.as_str())]);
    for (es, ss, w) in [
        (&[z("SelfImp")][..], &[("SelfImp", si.as_str())][..], "self-import in Miri closure"),
        (&cy, &cs, "import cycle in Miri closure"),
    ] {
        let e = run_stage(None, es, ss).err().unwrap();
        assert!(e.code == 1 && e.message.contains(w), "{e}");
    }
}
