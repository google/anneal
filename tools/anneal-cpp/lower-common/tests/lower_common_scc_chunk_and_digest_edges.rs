// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};

use anneal_lower_common::{
    chunk::{hoist_list, join_balanced, HoistedList, INLINE_LIMIT, LEAF_LEN},
    digest::{sha256, sha256_hex, sha256sum_line},
    scc::{callee_first_sccs, SccComponent},
};

fn build_graph(pairs: &[(&str, &str)]) -> BTreeMap<String, BTreeSet<String>> {
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller, callee) in pairs {
        adj.entry((*caller).to_owned()).or_default().insert((*callee).to_owned());
    }
    adj
}

fn own_names(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

fn scc(id: usize, members: &[&str], is_cyclic: bool) -> SccComponent {
    SccComponent { scc_id: id, members: own_names(members), is_cyclic }
}

fn hex_of_digest(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

#[test]
fn scc_tarjan_on_stack_lowlink_and_input_validation_edges() {
    // Empty input returns empty even when external edge map is non-empty.
    let ext_only = build_graph(&[("ghost_a", "ghost_b")]);
    assert_eq!(callee_first_sccs(&[], &ext_only).unwrap(), Vec::new());

    // Single isolated node and single self-loop edge.
    assert_eq!(
        callee_first_sccs(&own_names(&["solo"]), &BTreeMap::new()).unwrap(),
        vec![scc(0, &["solo"], false)],
    );
    assert_eq!(
        callee_first_sccs(&own_names(&["self_fn"]), &build_graph(&[("self_fn", "self_fn")]))
            .unwrap(),
        vec![scc(0, &["self_fn"], true)],
    );

    // Adjacent and non-adjacent duplicate node identities fail closed.
    for dup_nodes in [vec!["a", "a"], vec!["b", "a", "b"]] {
        let err = callee_first_sccs(&own_names(&dup_nodes), &BTreeMap::new()).unwrap_err();
        assert!(err.contains("duplicate node identities in SCC input"), "{err}");
    }

    // External caller keys and external callees do not alter cycles or nodes.
    let ext_edges = build_graph(&[
        ("ext_caller", "alpha"),
        ("ext_caller", "ext_callee"),
        ("alpha", "ext_callee"),
        ("beta", "beta"),
        ("beta", "ext_callee"),
    ]);
    assert_eq!(
        callee_first_sccs(&own_names(&["alpha", "beta"]), &ext_edges).unwrap(),
        vec![scc(0, &["alpha"], false), scc(1, &["beta"], true)],
    );

    // Tarjan on_stack[w] cross-edge guard: `a` is popped before `b -> c -> a`.
    let cross_acyclic = build_graph(&[("b", "c"), ("c", "a")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["a", "b", "c"]), &cross_acyclic).unwrap(),
        vec![scc(0, &["a"], false), scc(1, &["c"], false), scc(2, &["b"], false)],
    );

    // Cross-edge from a later cycle into popped `a`, plus caller `d -> c`.
    let cross_cycle = build_graph(&[("b", "c"), ("c", "b"), ("c", "a"), ("d", "c")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["a", "b", "c", "d"]), &cross_cycle).unwrap(),
        vec![scc(0, &["a"], false), scc(1, &["b", "c"], true), scc(2, &["d"], false)],
    );

    // Overlapping figure-8 cycles merge via lowlink propagation into one SCC.
    let fig8 =
        build_graph(&[("a", "b"), ("b", "c"), ("c", "a"), ("c", "d"), ("d", "e"), ("e", "c")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["e", "b", "d", "a", "c"]), &fig8).unwrap(),
        vec![scc(0, &["a", "b", "c", "d", "e"], true)],
    );

    // Multi-node SCC with chord + self-loop above a shared leaf callee.
    let chord = build_graph(&[
        ("n0", "n1"),
        ("n1", "n2"),
        ("n2", "n0"),
        ("n0", "n2"),
        ("n1", "n1"),
        ("n2", "n3"),
    ]);
    assert_eq!(
        callee_first_sccs(&own_names(&["n3", "n2", "n1", "n0"]), &chord).unwrap(),
        vec![scc(0, &["n3"], false), scc(1, &["n0", "n1", "n2"], true)],
    );
}

#[test]
fn scc_kahn_tie_break_dedup_deep_chain_and_permutation_edges() {
    // Ready components tie-break by UTF-8 byte order of smallest member.
    let tie_graph = build_graph(&[("b", "z"), ("z", "b"), ("c", "d"), ("d", "c")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["c", "a", "z", "Z", "d", "b"]), &tie_graph).unwrap(),
        vec![
            scc(0, &["Z"], false),
            scc(1, &["a"], false),
            scc(2, &["b", "z"], true),
            scc(3, &["c", "d"], true),
        ],
    );

    // Ready component `y` must precede callee `z` even though `x -> z` runs
    // first in Tarjan DFS and emits `z` at raw component index 0.
    let raw_vs_name = build_graph(&[("x", "z")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["x", "y", "z"]), &raw_vs_name).unwrap(),
        vec![scc(0, &["y"], false), scc(1, &["z"], false), scc(2, &["x"], false)],
    );

    // Dynamic unlock priority: `a` unlocks `b` (before ready `c`), and
    // unlocked components order by smallest member (`b` < `c`; `[b, z]` <
    // `[c, d]`) rather than Tarjan finish index or largest member.
    let unlock = build_graph(&[("b", "a")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["a", "b", "c"]), &unlock).unwrap(),
        vec![scc(0, &["a"], false), scc(1, &["b"], false), scc(2, &["c"], false)],
    );
    let unlock_raw = build_graph(&[("0", "a"), ("0", "c"), ("c", "a"), ("b", "a")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["0", "a", "b", "c"]), &unlock_raw).unwrap(),
        vec![
            scc(0, &["a"], false),
            scc(1, &["b"], false),
            scc(2, &["c"], false),
            scc(3, &["0"], false),
        ],
    );
    let unlock_sccs =
        build_graph(&[("b", "z"), ("z", "b"), ("z", "a"), ("c", "d"), ("d", "c"), ("d", "a")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["a", "b", "c", "d", "z"]), &unlock_sccs).unwrap(),
        vec![scc(0, &["a"], false), scc(1, &["b", "z"], true), scc(2, &["c", "d"], true)],
    );

    // Inter-SCC parallel edge deduplication: 4 edges between {f, g} and {x, y}.
    let parallel_cross = build_graph(&[
        ("f", "g"),
        ("g", "f"),
        ("x", "y"),
        ("y", "x"),
        ("f", "x"),
        ("f", "y"),
        ("g", "x"),
        ("g", "y"),
    ]);
    assert_eq!(
        callee_first_sccs(&own_names(&["f", "g", "x", "y"]), &parallel_cross).unwrap(),
        vec![scc(0, &["x", "y"], true), scc(1, &["f", "g"], true)],
    );

    // Diamond DAG tests caller/pending counts and deterministic left < right.
    let diamond =
        build_graph(&[("top", "left"), ("top", "right"), ("left", "leaf"), ("right", "leaf")]);
    assert_eq!(
        callee_first_sccs(&own_names(&["top", "right", "leaf", "left"]), &diamond).unwrap(),
        vec![
            scc(0, &["leaf"], false),
            scc(1, &["left"], false),
            scc(2, &["right"], false),
            scc(3, &["top"], false),
        ],
    );

    // Permutation invariance across forward, reversed, and rotated node lists.
    let mixed = build_graph(&[
        ("caller", "b"),
        ("b", "c"),
        ("c", "b"),
        ("c", "leaf"),
        ("caller", "leaf"),
        ("other", "leaf"),
    ]);
    let base_nodes = own_names(&["caller", "b", "c", "leaf", "other"]);
    let mut rev_nodes = base_nodes.clone();
    rev_nodes.reverse();
    let mut rot_nodes = base_nodes.clone();
    rot_nodes.rotate_left(2);
    let expected = callee_first_sccs(&base_nodes, &mixed).unwrap();
    assert_eq!(callee_first_sccs(&rev_nodes, &mixed).unwrap(), expected);
    assert_eq!(callee_first_sccs(&rot_nodes, &mixed).unwrap(), expected);

    // Deep 2,500-node chain exercises iterative stack without recursion blowup.
    let chain_len = 2500usize;
    let chain_nodes: Vec<String> = (0..chain_len).map(|idx| format!("n{idx:04}")).collect();
    let mut chain_edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for idx in 0..chain_len - 1 {
        chain_edges
            .entry(chain_nodes[idx].clone())
            .or_default()
            .insert(chain_nodes[idx + 1].clone());
    }
    let forward = callee_first_sccs(&chain_nodes, &chain_edges).unwrap();
    assert_eq!(forward.len(), chain_len);
    for (pos, comp) in forward.iter().enumerate() {
        assert_eq!(comp.scc_id, pos);
        assert!(!comp.is_cyclic);
        assert_eq!(comp.members, vec![chain_nodes[chain_len - 1 - pos].clone()]);
    }
    let rev_chain: Vec<String> = chain_nodes.iter().rev().cloned().collect();
    assert_eq!(callee_first_sccs(&rev_chain, &chain_edges).unwrap(), forward);
}

#[test]
fn chunk_constants_balanced_join_and_hoist_boundary_edges() {
    assert_eq!(LEAF_LEN, 16);
    assert_eq!(INLINE_LIMIT, 64);

    // join_balanced handles 0, 1, 2, 3, and 5 parts with len / 2 left split.
    assert_eq!(join_balanced(&[], "List.nil", "op"), "List.nil");
    assert_eq!(join_balanced(&own_names(&["x0"]), "List.nil", "op"), "x0");
    assert_eq!(join_balanced(&own_names(&["x0", "x1"]), "List.nil", "op"), "(op x0 x1)");
    assert_eq!(
        join_balanced(&own_names(&["x0", "x1", "x2"]), "List.nil", "op"),
        "(op x0 (op x1 x2))",
    );
    assert_eq!(
        join_balanced(&own_names(&["x0", "x1", "x2", "x3", "x4"]), "List.nil", "op"),
        "(op (op x0 x1) (op x2 (op x3 x4)))",
    );

    // hoist_list at 0 and 1 items verifies exact formatting and empty expr.
    assert_eq!(hoist_list("p", "Ty", &[]), HoistedList { defs: Vec::new(), expr: "[]".to_owned() });
    assert_eq!(
        hoist_list("p", "Ty", &own_names(&["v0"])),
        HoistedList {
            defs: vec!["def p_0 : List Ty := [\n  v0\n]\n".to_owned()],
            expr: "p_0".to_owned(),
        },
    );

    // Exact LEAF_LEN boundaries: 16 (1 def), 17 (2 defs), 32 (2), 33 (3).
    let make_items =
        |count: usize| -> Vec<String> { (0..count).map(|idx| format!("v{idx}")).collect() };
    let hoist16 = hoist_list("p", "Nat", &make_items(16));
    assert_eq!(hoist16.defs.len(), 1);
    assert_eq!(hoist16.expr, "p_0");
    let expected16_body = (0..16).map(|idx| format!("v{idx}")).collect::<Vec<_>>().join(",\n  ");
    assert_eq!(hoist16.defs[0], format!("def p_0 : List Nat := [\n  {expected16_body}\n]\n"));

    let hoist17 = hoist_list("p", "Nat", &make_items(17));
    assert_eq!(hoist17.defs.len(), 2);
    assert_eq!(hoist17.defs[0], hoist16.defs[0]);
    assert_eq!(hoist17.defs[1], "def p_1 : List Nat := [\n  v16\n]\n");
    assert_eq!(hoist17.expr, "(_root_.List.append p_0 p_1)");

    let hoist32 = hoist_list("p", "Nat", &make_items(32));
    assert_eq!(hoist32.defs.len(), 2);
    assert_eq!(hoist32.expr, "(_root_.List.append p_0 p_1)");

    let hoist33 = hoist_list("p", "Nat", &make_items(33));
    assert_eq!(hoist33.defs.len(), 3);
    assert_eq!(hoist33.defs[2], "def p_2 : List Nat := [\n  v32\n]\n");
    assert_eq!(hoist33.expr, "(_root_.List.append p_0 (_root_.List.append p_1 p_2))");
}

#[test]
fn digest_sha256_padding_binary_and_sum_line_edges() {
    // Block-padding boundary lengths (55, 56, 63, 64, 65, 119, 120).
    let padding_vectors: &[(usize, &str)] = &[
        (55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
        (56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
        (63, "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"),
        (64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        (65, "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"),
        (119, "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"),
        (120, "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"),
    ];
    for &(len, expected_hex) in padding_vectors {
        let payload = vec![b'a'; len];
        let raw = sha256(&payload);
        assert_eq!(hex_of_digest(&raw), expected_hex, "len={len}");
        assert_eq!(sha256_hex(&payload), expected_hex, "len={len}");
    }

    // FIPS 180-4 112-byte two-block ASCII vector.
    let fips_112 = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklm\
                     ghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
    let fips_112_hex = "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1";
    assert_eq!(hex_of_digest(&sha256(fips_112)), fips_112_hex);
    assert_eq!(sha256_hex(fips_112), fips_112_hex);

    // Binary high-bit payloads and full 0..=255 ramp verify raw bytes and %02x.
    let ramp256: Vec<u8> = (0u8..=255u8).collect();
    let binary_vectors: &[(&[u8], &str)] = &[
        (&[0x00], "6e340b9cffb37a989ca544e6bb780a2c78901d3fb33738768511a30617afa01d"),
        (&[0x80], "76be8b528d0075f7aae98d6fa57a6d3c83ae480a8469e668d7b0af968995ac71"),
        (&[0xff], "a8100ae6aa1940d0b663bb31cd466142ebbdbd5187131b92d93818987832eb89"),
        (&ramp256, "40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880"),
    ];
    for &(payload, expected_hex) in binary_vectors {
        let raw = sha256(payload);
        let hex = sha256_hex(payload);
        assert_eq!(hex.len(), 64);
        assert_eq!(hex_of_digest(&raw), expected_hex);
        assert_eq!(hex, expected_hex);
    }

    // sha256sum_line on empty payload and paths with subdirs/spaces.
    assert_eq!(
        sha256sum_line(b"", "empty.lean"),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  empty.lean\n",
    );
    assert_eq!(
        sha256sum_line(b"abc", "dir/my file.lean"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad  dir/my file.lean\n",
    );
}
