// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_lower_common::{chunk, scc, digest}`,
//! exercising list-chunking boundaries, Tarjan/Kahn SCC ordering, and FIPS
//! 180-4 SHA-256 block-padding edges.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use anneal_lower_common::{
    chunk::{hoist_list, join_balanced, HoistedList, INLINE_LIMIT, LEAF_LEN},
    digest::{sha256, sha256_hex, sha256sum_line},
    scc::{callee_first_sccs, SccComponent},
};

fn make_graph(pairs: &[(&str, &str)]) -> BTreeMap<String, BTreeSet<String>> {
    let mut g: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller, callee) in pairs {
        g.entry((*caller).to_owned()).or_default().insert((*callee).to_owned());
    }
    g
}

fn strs(xs: &[&str]) -> Vec<String> {
    xs.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn chunk_hoist_list_and_join_balanced_boundaries() {
    assert_eq!(LEAF_LEN, 16);
    assert_eq!(INLINE_LIMIT, 64);

    assert_eq!(join_balanced(&[], "EMPTY", "join"), "EMPTY");
    assert_eq!(join_balanced(&strs(&["solo"]), "EMPTY", "join"), "solo");
    assert_eq!(join_balanced(&strs(&["a", "b"]), "EMPTY", "join"), "(join a b)");
    assert_eq!(join_balanced(&strs(&["a", "b", "c"]), "EMPTY", "join"), "(join a (join b c))");
    assert_eq!(
        join_balanced(&strs(&["a", "b", "c", "d", "e"]), "EMPTY", "join"),
        "(join (join a b) (join c (join d e)))"
    );

    let empty = hoist_list("chunk", "Nat", &[]);
    assert_eq!(empty, HoistedList { defs: Vec::new(), expr: "[]".into() });

    let one = hoist_list("chunk", "Nat", &strs(&["item0"]));
    assert_eq!(one.defs, vec!["def chunk_0 : List Nat := [\n  item0\n]\n"]);
    assert_eq!(one.expr, "chunk_0");

    let sixteen: Vec<String> = (0..16).map(|i| format!("n{i}")).collect();
    let exact_leaf = hoist_list("leaf", "UInt8", &sixteen);
    assert_eq!(exact_leaf.defs.len(), 1);
    assert_eq!(exact_leaf.expr, "leaf_0");
    assert!(exact_leaf.defs[0].starts_with("def leaf_0 : List UInt8 := [\n  n0,\n"));
    assert!(exact_leaf.defs[0].ends_with("  n15\n]\n"));

    let seventeen: Vec<String> = (0..17).map(|i| format!("n{i}")).collect();
    let two_leaves = hoist_list("leaf", "UInt8", &seventeen);
    assert_eq!(two_leaves.defs.len(), 2);
    assert_eq!(two_leaves.defs[1], "def leaf_1 : List UInt8 := [\n  n16\n]\n");
    assert_eq!(two_leaves.expr, "(_root_.List.append leaf_0 leaf_1)");

    let thirty_three: Vec<String> = (0..33).map(|i| format!("n{i}")).collect();
    let three_leaves = hoist_list("p", "Expr", &thirty_three);
    assert_eq!(three_leaves.defs.len(), 3);
    assert_eq!(three_leaves.expr, "(_root_.List.append p_0 (_root_.List.append p_1 p_2))");
    assert_eq!(three_leaves.defs[2], "def p_2 : List Expr := [\n  n32\n]\n");
}

#[test]
fn scc_empty_self_loop_and_duplicate_edges() {
    assert_eq!(callee_first_sccs(&[], &BTreeMap::new()), Ok(Vec::new()));

    let single = callee_first_sccs(&strs(&["solo"]), &BTreeMap::new()).unwrap();
    assert_eq!(
        single,
        vec![SccComponent { scc_id: 0, members: strs(&["solo"]), is_cyclic: false }]
    );

    let self_loop = callee_first_sccs(&strs(&["spin"]), &make_graph(&[("spin", "spin")])).unwrap();
    assert_eq!(
        self_loop,
        vec![SccComponent { scc_id: 0, members: strs(&["spin"]), is_cyclic: true }]
    );

    let dup_err = callee_first_sccs(&strs(&["b", "a", "b"]), &BTreeMap::new())
        .expect_err("duplicate node must be rejected");
    assert!(dup_err.contains("duplicate node identities in SCC input"), "{dup_err}");

    // Edges whose source or target lies outside `nodes` are ignored.
    let ext = make_graph(&[("ext_caller", "kept"), ("kept", "ext_callee")]);
    let ext_sccs = callee_first_sccs(&strs(&["kept"]), &ext).unwrap();
    assert_eq!(
        ext_sccs,
        vec![SccComponent { scc_id: 0, members: strs(&["kept"]), is_cyclic: false }]
    );
}

#[test]
fn scc_diamond_tie_breaking_and_overlapping_cycles() {
    // Disconnected leaves plus shared callee diamond test Reverse heap order.
    let dag = make_graph(&[
        ("z_top", "z_leaf"),
        ("a_top", "m_mid"),
        ("b_top", "m_mid"),
        ("m_mid", "z_leaf"),
    ]);
    let nodes = strs(&["z_top", "c_iso", "b_top", "a_iso", "z_leaf", "m_mid", "a_top"]);
    let ordered = callee_first_sccs(&nodes, &dag).unwrap();
    let expected: Vec<SccComponent> =
        ["a_iso", "c_iso", "z_leaf", "m_mid", "a_top", "b_top", "z_top"]
            .into_iter()
            .enumerate()
            .map(|(scc_id, m)| SccComponent { scc_id, members: strs(&[m]), is_cyclic: false })
            .collect();
    assert_eq!(ordered, expected);

    // Diamond with cross-edges into already-popped SCCs + overlapping cycles.
    let cyc = make_graph(&[
        ("m", "a"),
        ("m", "b"),
        ("a", "b"),
        ("p", "q"),
        ("q", "r"),
        ("r", "p"),
        ("q", "t"),
        ("t", "u"),
        ("u", "q"),
        ("x", "p"),
    ]);
    let cyc_nodes = strs(&["x", "u", "t", "r", "q", "p", "m", "b", "a"]);
    let cyc_sccs = callee_first_sccs(&cyc_nodes, &cyc).unwrap();
    assert_eq!(
        cyc_sccs,
        vec![
            SccComponent { scc_id: 0, members: strs(&["b"]), is_cyclic: false },
            SccComponent { scc_id: 1, members: strs(&["a"]), is_cyclic: false },
            SccComponent { scc_id: 2, members: strs(&["m"]), is_cyclic: false },
            SccComponent { scc_id: 3, members: strs(&["p", "q", "r", "t", "u"]), is_cyclic: true },
            SccComponent { scc_id: 4, members: strs(&["x"]), is_cyclic: false },
        ]
    );
}

#[test]
fn digest_sha256_block_boundaries_and_sum_line() {
    assert_eq!(
        sha256(b""),
        [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
            0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
            0x78, 0x52, 0xb8, 0x55,
        ]
    );

    let vectors: &[(usize, &str)] = &[
        (0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
        (56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
        (63, "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"),
        (64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        (119, "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"),
        (120, "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"),
    ];
    for &(len, expected) in vectors {
        let data = vec![b'a'; len];
        assert_eq!(sha256_hex(&data), expected, "len={len}");
    }

    let all_bytes: Vec<u8> = (0u8..=255u8).collect();
    assert_eq!(
        sha256_hex(&all_bytes),
        "40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880"
    );

    assert_eq!(
        sha256sum_line(b"abc", "dir/Spec.lean"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  dir/Spec.lean\n"
    );
}
