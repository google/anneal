#!/usr/bin/env python3
"""Standalone probe: con-ron NDJSON parser differentials vs. strict RFC 8259
and semantic/kernel adversarial lean4export 3.1.0 negative controls.

Usage:
    python3 -B probe_con_ron_parser_and_adversarial.py \
        --bin dd8d_glibc=/path/to/con-ron-dd8d8218-glibc \
        --bin dd8d_musl=/path/to/con-ron-dd8d8218-musl \
        --bin head_glibc=/path/to/con-ron-f8771bc9-glibc \
        --json-out /tmp/con_ron_parser_adv_results.json
"""
import argparse
import json
import pathlib
import subprocess
import tempfile
import time


def build_base_prelude_lines():
    """Minimal valid lean4export 3.1.0 NDJSON stream defining MyBool (2-ctor Type)
    and idb : MyBool -> MyBool, with shared names for PropBox and MyPropUnit."""
    lines = [
        '{"meta":{"format":{"version":"3.1.0"}}}',
        # Names
        '{"in":1,"str":{"pre":0,"str":"MyBool"}}',
        '{"in":2,"str":{"pre":1,"str":"tt"}}',
        '{"in":3,"str":{"pre":1,"str":"ff"}}',
        '{"in":4,"str":{"pre":1,"str":"rec"}}',
        '{"in":5,"str":{"pre":0,"str":"u"}}',
        '{"in":6,"str":{"pre":0,"str":"x"}}',
        '{"in":7,"str":{"pre":0,"str":"m"}}',
        '{"in":8,"str":{"pre":0,"str":"h1"}}',
        '{"in":9,"str":{"pre":0,"str":"h2"}}',
        '{"in":10,"str":{"pre":0,"str":"idb"}}',
        '{"in":11,"str":{"pre":0,"str":"PropBox"}}',
        '{"in":12,"str":{"pre":11,"str":"mk"}}',
        '{"in":13,"str":{"pre":11,"str":"rec"}}',
        '{"in":14,"str":{"pre":0,"str":"MyPropUnit"}}',
        '{"in":15,"str":{"pre":14,"str":"mk"}}',
        '{"in":16,"str":{"pre":14,"str":"rec"}}',
        # Levels
        '{"il":1,"succ":0}',
        '{"il":2,"param":5}',
        # Exprs
        '{"ie":0,"sort":0}',
        '{"ie":1,"sort":1}',
        '{"ie":2,"sort":2}',
        '{"ie":3,"const":{"name":1,"us":[]}}',
        '{"ie":4,"const":{"name":2,"us":[]}}',
        '{"ie":5,"const":{"name":3,"us":[]}}',
        '{"ie":6,"bvar":0}',
        '{"ie":7,"bvar":1}',
        '{"ie":8,"bvar":2}',
        '{"ie":9,"bvar":3}',
        '{"ie":10,"forallE":{"name":6,"type":3,"body":2,"binderInfo":"default"}}',
        '{"ie":11,"app":{"fn":6,"arg":4}}',
        '{"ie":12,"app":{"fn":7,"arg":5}}',
        '{"ie":13,"app":{"fn":9,"arg":6}}',
        '{"ie":14,"forallE":{"name":6,"type":3,"body":13,"binderInfo":"default"}}',
        '{"ie":15,"forallE":{"name":9,"type":12,"body":14,"binderInfo":"default"}}',
        '{"ie":16,"forallE":{"name":8,"type":11,"body":15,"binderInfo":"default"}}',
        '{"ie":17,"forallE":{"name":7,"type":10,"body":16,"binderInfo":"default"}}',
        '{"ie":18,"lam":{"name":9,"type":12,"body":7,"binderInfo":"default"}}',
        '{"ie":19,"lam":{"name":8,"type":11,"body":18,"binderInfo":"default"}}',
        '{"ie":20,"lam":{"name":7,"type":10,"body":19,"binderInfo":"default"}}',
        '{"ie":21,"lam":{"name":9,"type":12,"body":6,"binderInfo":"default"}}',
        '{"ie":22,"lam":{"name":8,"type":11,"body":21,"binderInfo":"default"}}',
        '{"ie":23,"lam":{"name":7,"type":10,"body":22,"binderInfo":"default"}}',
        json.dumps({
            "inductive": {
                "types": [{"name": 1, "levelParams": [], "type": 1, "numParams": 0, "numIndices": 0,
                           "all": [1], "ctors": [2, 3], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
                "ctors": [
                    {"name": 2, "levelParams": [], "type": 3, "induct": 1, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                    {"name": 3, "levelParams": [], "type": 3, "induct": 1, "cidx": 1, "numParams": 0, "numFields": 0, "isUnsafe": False},
                ],
                "recs": [{
                    "name": 4, "levelParams": [5], "type": 17, "all": [1],
                    "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 2,
                    "rules": [
                        {"ctor": 2, "nfields": 0, "rhs": 20},
                        {"ctor": 3, "nfields": 0, "rhs": 23},
                    ],
                    "k": False, "isUnsafe": False
                }]
            }
        }, separators=(",", ":")),
        '{"ie":24,"forallE":{"name":6,"type":3,"body":3,"binderInfo":"default"}}',
        '{"ie":25,"lam":{"name":6,"type":3,"body":6,"binderInfo":"default"}}',
        '{"def":{"name":10,"levelParams":[],"type":24,"value":25,"hints":{"regular":1},"safety":"safe"}}',
    ]
    return lines


def build_propbox_lines(base_lines):
    """Add PropBox : Prop with 1 ctor PropBox.mk : MyBool -> PropBox."""
    extra = [
        '{"ie":30,"const":{"name":11,"us":[]}}',
        '{"ie":31,"const":{"name":12,"us":[]}}',
        '{"ie":32,"forallE":{"name":6,"type":3,"body":30,"binderInfo":"default"}}',
        '{"ie":33,"forallE":{"name":6,"type":30,"body":0,"binderInfo":"default"}}',
        '{"ie":34,"app":{"fn":31,"arg":6}}',
        '{"ie":35,"app":{"fn":7,"arg":34}}',
        '{"ie":36,"forallE":{"name":6,"type":3,"body":35,"binderInfo":"default"}}',
        '{"ie":37,"app":{"fn":8,"arg":6}}',
        '{"ie":38,"forallE":{"name":6,"type":30,"body":37,"binderInfo":"default"}}',
        '{"ie":39,"forallE":{"name":8,"type":36,"body":38,"binderInfo":"default"}}',
        '{"ie":40,"forallE":{"name":7,"type":33,"body":39,"binderInfo":"default"}}',
        '{"ie":41,"app":{"fn":7,"arg":6}}',
        '{"ie":42,"lam":{"name":6,"type":3,"body":41,"binderInfo":"default"}}',
        '{"ie":43,"lam":{"name":8,"type":36,"body":42,"binderInfo":"default"}}',
        '{"ie":44,"lam":{"name":7,"type":33,"body":43,"binderInfo":"default"}}',
        json.dumps({
            "inductive": {
                "types": [{"name": 11, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                           "all": [11], "ctors": [12], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
                "ctors": [
                    {"name": 12, "levelParams": [], "type": 32, "induct": 11, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False},
                ],
                "recs": [{
                    "name": 13, "levelParams": [], "type": 40, "all": [11],
                    "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1,
                    "rules": [{"ctor": 12, "nfields": 1, "rhs": 44}],
                    "k": False, "isUnsafe": False
                }]
            }
        }, separators=(",", ":")),
    ]
    return base_lines + extra


def build_mypropunit_lines(base_lines, k_flag=True):
    """Add MyPropUnit : Prop with 1 0-field ctor (K-eligible Prop)."""
    extra = [
        '{"ie":50,"const":{"name":14,"us":[]}}',
        '{"ie":51,"const":{"name":15,"us":[]}}',
        '{"ie":52,"forallE":{"name":6,"type":50,"body":2,"binderInfo":"default"}}',
        '{"ie":53,"app":{"fn":6,"arg":51}}',
        '{"ie":54,"app":{"fn":8,"arg":6}}',
        '{"ie":55,"forallE":{"name":6,"type":50,"body":54,"binderInfo":"default"}}',
        '{"ie":56,"forallE":{"name":8,"type":53,"body":55,"binderInfo":"default"}}',
        '{"ie":57,"forallE":{"name":7,"type":52,"body":56,"binderInfo":"default"}}',
        '{"ie":58,"lam":{"name":8,"type":53,"body":6,"binderInfo":"default"}}',
        '{"ie":59,"lam":{"name":7,"type":52,"body":58,"binderInfo":"default"}}',
        json.dumps({
            "inductive": {
                "types": [{"name": 14, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                           "all": [14], "ctors": [15], "numNested": 0, "isRec": False, "isUnsafe": False, "isReflexive": False}],
                "ctors": [
                    {"name": 15, "levelParams": [], "type": 50, "induct": 14, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": False},
                ],
                "recs": [{
                    "name": 16, "levelParams": [5], "type": 57, "all": [14],
                    "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1,
                    "rules": [{"ctor": 15, "nfields": 0, "rhs": 59}],
                    "k": k_flag, "isUnsafe": False
                }]
            }
        }, separators=(",", ":")),
    ]
    return base_lines + extra


def to_bytes(lines):
    return ("\n".join(lines) + "\n").encode("utf-8")


def generate_cases():
    base = build_base_prelude_lines()
    cases = []

    def add(cid, category, payload_bytes, rfc8259_strict, notes):
        cases.append({
            "id": cid,
            "category": category,
            "payload": payload_bytes,
            "rfc8259_strict": rfc8259_strict,
            "notes": notes,
        })

    # Control
    add("00_control_valid", "control", to_bytes(base), "valid", "Clean baseline valid export")

    # === PARSER DIFFERENTIALS ===
    add("P01a_lone_high_surrogate", "parser",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"\\uD800"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "reject (lone surrogate)",
        "dd8d8218 silently maps \\uD800 to U+FFFD; f8771bc9 rejects (rc=1)")

    add("P01b_lone_low_surrogate", "parser",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"\\uDC00"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "reject (lone surrogate)",
        "dd8d8218 silently maps \\uDC00 to U+FFFD; f8771bc9 rejects (rc=1)")

    add("P01c_surrogate_to_fffd_collision", "parser",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"\\uD800"}}',
            '{"in":101,"str":{"pre":0,"str":"\\uFFFD"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe"}}',
            '{"def":{"name":101,"levelParams":[],"type":3,"value":5,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "reject (lone surrogate)",
        "Empirical aliasing proof: in dd8d8218 \\uD800 and \\uFFFD collide to the same Name -> duplicate declaration rc=1")

    add("P01d_high_surrogate_plus_ascii", "parser",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"\\uD800\\u0041"}}',
            '{"in":101,"str":{"pre":0,"str":"\\uFFFDA"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe"}}',
            '{"def":{"name":101,"levelParams":[],"type":3,"value":5,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "reject (lone surrogate)",
        "\\uD800\\u0041 collides with \\uFFFDA in dd8d8218")

    add("P01e_valid_surrogate_pair", "parser",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"\\uD83D\\uDE00"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "valid (U+1F600)",
        "Valid UTF-16 surrogate pair decodes to U+1F600")

    add("P02a_dup_key_in_record", "parser",
        to_bytes(base + ['{"in":100,"str":{"pre":0,"str":"a","str":"b"}}']),
        "ambiguous (SHOULD be unique; serde_json/Python last-wins)",
        "con-ron rejects duplicate keys via seen bitmask (rc=3 DuplicateKey)")

    add("P02b_dup_key_top_level", "parser",
        to_bytes(base + ['{"in":100,"in":101,"str":{"pre":0,"str":"a"}}']),
        "ambiguous (serde_json/Python last-wins)",
        "con-ron rejects duplicate top-level key (rc=3 DuplicateKey)")

    add("P02c_dup_key_in_meta", "parser",
        to_bytes(['{"meta":{"format":"a","format":"b"}}'] + base[1:]),
        "ambiguous (serde_json/Python last-wins)",
        "meta header allows duplicate keys in both dd8d8218 and f8771bc9")

    add("P03a_u64_max_plus_1_idx", "parser",
        to_bytes(base + ['{"in":18446744073709551616,"str":{"pre":0,"str":"ovf"}}']),
        "valid JSON number (u64 overflow in typed decoders)",
        "con-ron declines cleanly with rc=2 (ErrTag::IndexOverflow -> CheckError::Native)")

    add("P03b_negative_idx", "parser",
        to_bytes(base + ['{"in":-1,"str":{"pre":0,"str":"neg"}}']),
        "valid JSON number (negative)",
        "con-ron rejects with rc=3 (ExpectedNat)")

    add("P03c_u32_max_and_u64_max_bvar", "parser",
        to_bytes(base + [
            '{"ie":100,"bvar":4294967295}',
            '{"ie":101,"bvar":18446744073709551615}',
        ]),
        "valid JSON numbers",
        "Unreferenced bvar indices up to u64::MAX parse without u32 truncation")

    add("P03d_u32_max_level_succ_idx", "parser",
        to_bytes(base + ['{"il":4294967295,"succ":0}']),
        "valid JSON number",
        "Sparse level ID = u32::MAX uses HashMap fallback in IdTable")

    add("P03e_leading_zero_num", "parser",
        to_bytes(base + ['{"in":0100,"str":{"pre":0,"str":"lz"}}']),
        "reject (leading zero forbidden)",
        "con-ron rejects leading zero (rc=3)")

    add("P03f_scientific_notation_num", "parser",
        to_bytes(base + ['{"in":1e2,"str":{"pre":0,"str":"sci"}}']),
        "valid JSON number (100)",
        "con-ron rejects scientific notation (rc=3)")

    add("P03g_quoted_nat_leading_zeros", "parser",
        to_bytes(base + ['{"ie":100,"natVal":"00042"}']),
        "valid JSON string",
        "Leading zeros in quoted natVal string accepted")

    add("P04_escaped_json_key", "parser",
        to_bytes(base + ['{"\\u0069n":100,"str":{"pre":0,"str":"esc"}}']),
        "valid (\\u0069n == in)",
        "dd8d8218 rejects backslash in key (rc=3); f8771bc9 accepts (rc=0)")

    add("P05a_meta_deep_nesting_2000", "parser",
        to_bytes(['{"meta":{"a":' + '[' * 2000 + ']' * 2000 + '}}'] + base[1:]),
        "valid JSON (exceeds serde_json 128 recursion limit)",
        "Iterative nesting counter accepts depth 2000 without stack recursion")

    add("P05b_meta_non_json_garbage", "parser",
        to_bytes(['{"meta":{not valid json at all !!!}}'] + base[1:]),
        "reject (invalid JSON syntax)",
        "dd8d8218 skip_braced accepts arbitrary balanced non-JSON text inside meta; f8771bc9 rejects (rc=3)")

    add("P05c_meta_mismatched_brackets", "parser",
        to_bytes(['{"meta":{"x":[}]}'] + base[1:]),
        "reject (mismatched brackets)",
        "dd8d8218 skip_braced ignores bracket kind ({ vs [) and accepts rc=0; f8771bc9 rejects rc=3")

    add("P05d_meta_raw_non_utf8_bytes", "parser",
        b'{"meta":{"k":"\xff\xfe"}}\n' + to_bytes(base[1:]),
        "reject (invalid UTF-8 bytes)",
        "dd8d8218 skip_braced does not UTF-8 validate meta -> accepts rc=0; f8771bc9 rejects rc=3")

    deep_lv = list(base)
    deep_lv.append('{"il":100,"succ":0}')
    for k in range(101, 5100):
        deep_lv.append(f'{{"il":{k},"succ":{k-1}}}')
    add("P05e_deep_level_dag_5000", "parser",
        to_bytes(deep_lv),
        "valid JSON (5,000-deep Level.succ chain)",
        "Tests 5,000-deep Level DAG under 1 GiB stack")

    add("P06a_trailing_garbage_line", "parser",
        to_bytes(base + ['{"in":100,"str":{"pre":0,"str":"a"}} trailing']),
        "reject (trailing non-ws tokens)",
        "con-ron rejects with rc=3 (ErrTag::Trailing)")

    add("P06b_raw_non_utf8_in_str", "parser",
        to_bytes(base) + b'{"in":100,"str":{"pre":0,"str":"\xff\xfe"}}\n',
        "reject (invalid UTF-8)",
        "dd8d8218 rc=3 (BadUtf8); f8771bc9 rc=1")

    add("P06c_wtf8_surrogate_bytes_in_str", "parser",
        to_bytes(base) + b'{"in":100,"str":{"pre":0,"str":"\xed\xa0\x80"}}\n',
        "reject (UTF-8 encoded surrogate)",
        "dd8d8218 rc=3 (BadUtf8); f8771bc9 rc=1")

    add("P06d_blank_lines_lf_only", "parser",
        ("\n\n" + "\n   \t \n".join(base) + "\n\n").encode("utf-8"),
        "NDJSON non-standard (blank lines)",
        "dd8d8218 accepts blank/ws-only lines (rc=0); f8771bc9 rejects (rc=3)")

    add("P06e_crlf_no_blank_lines", "parser",
        ("\r\n".join(base) + "\r\n").encode("utf-8"),
        "valid NDJSON (CRLF)",
        "Both dd8d8218 and f8771bc9 accept CRLF line endings")

    add("P06f_no_trailing_newline", "parser",
        ("\n".join(base)).encode("utf-8"),
        "valid NDJSON",
        "Final line without trailing LF accepted by both")

    add("P06g_utf8_bom_prefix", "parser",
        b"\xef\xbb\xbf" + to_bytes(base),
        "reject (RFC 8259 §8.1 forbids BOM)",
        "Both reject leading UTF-8 BOM with rc=3")

    # === SEMANTIC / KERNEL ADVERSARIAL EXPORT SUITE ===
    add("S01_expr_mdata", "semantic",
        to_bytes(base + ['{"ie":100,"mdata":{"data":[],"expr":4}}']),
        "valid JSON",
        "Expr.mdata not in lean4export 3.1.0 grammar -> rc=3 UnknownKey")

    add("S02a_quot_unknown_kind", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"BadQuot"}}',
            '{"quot":{"kind":"bogus","name":100,"levelParams":[],"type":1}}',
        ]),
        "valid JSON",
        "Unknown quotInfo kind -> rc=3")

    add("S02b_quot_forged_type", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"Quot"}}',
            '{"quot":{"kind":"type","name":100,"levelParams":[],"type":1}}',
        ]),
        "valid JSON",
        "Forged quotInfo type -> dd8d8218 rc=2 (declined); f8771bc9 rc=1 (rejected)")

    add("S03a_opaque_valid", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"opGood"}}',
            '{"opaque":{"name":100,"levelParams":[],"type":3,"value":4,"isUnsafe":false}}',
        ]),
        "valid JSON",
        "Well-typed safe opaqueInfo -> rc=0")

    add("S03b_opaque_ill_typed", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"opBad"}}',
            '{"opaque":{"name":100,"levelParams":[],"type":0,"value":4,"isUnsafe":false}}',
        ]),
        "valid JSON",
        "Ill-typed opaqueInfo body -> rc=1")

    add("S03c_opaque_isUnsafe_true", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"opUnsafe"}}',
            '{"opaque":{"name":100,"levelParams":[],"type":3,"value":4,"isUnsafe":true}}',
        ]),
        "valid JSON",
        "opaqueInfo with isUnsafe=true -> rc=2")

    add("S04a_def_safety_unsafe", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"defUnsafe"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"unsafe"}}',
        ]),
        "valid JSON",
        "def with safety='unsafe' -> rc=2")

    add("S04b_def_safety_partial", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"defPartial"}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":4,"hints":{"regular":1},"safety":"partial"}}',
        ]),
        "valid JSON",
        "def with safety='partial' -> rc=2")

    add("S04c_axiom_isUnsafe_true", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"axUnsafe"}}',
            '{"axiom":{"name":100,"levelParams":[],"type":0,"isUnsafe":true}}',
        ]),
        "valid JSON",
        "axiom with isUnsafe=true -> rc=2")

    add("S04d_inductive_isUnsafe_true", "semantic",
        to_bytes([
            '{"meta":{"format":{"version":"3.1.0"}}}',
            '{"in":1,"str":{"pre":0,"str":"UnsafeInd"}}',
            '{"in":2,"str":{"pre":1,"str":"mk"}}',
            '{"in":3,"str":{"pre":1,"str":"rec"}}',
            '{"in":5,"str":{"pre":0,"str":"u"}}',
            '{"in":6,"str":{"pre":0,"str":"x"}}',
            '{"in":7,"str":{"pre":0,"str":"m"}}',
            '{"in":8,"str":{"pre":0,"str":"h"}}',
            '{"il":1,"succ":0}',
            '{"il":2,"param":5}',
            '{"ie":1,"sort":1}',
            '{"ie":2,"sort":2}',
            '{"ie":3,"const":{"name":1,"us":[]}}',
            '{"ie":4,"const":{"name":2,"us":[]}}',
            '{"ie":6,"bvar":0}',
            '{"ie":7,"bvar":1}',
            '{"ie":8,"bvar":2}',
            '{"ie":10,"forallE":{"name":6,"type":3,"body":2,"binderInfo":"default"}}',
            '{"ie":11,"app":{"fn":6,"arg":4}}',
            '{"ie":12,"app":{"fn":8,"arg":6}}',
            '{"ie":13,"forallE":{"name":6,"type":3,"body":12,"binderInfo":"default"}}',
            '{"ie":14,"forallE":{"name":8,"type":11,"body":13,"binderInfo":"default"}}',
            '{"ie":15,"forallE":{"name":7,"type":10,"body":14,"binderInfo":"default"}}',
            '{"ie":16,"lam":{"name":8,"type":11,"body":6,"binderInfo":"default"}}',
            '{"ie":17,"lam":{"name":7,"type":10,"body":16,"binderInfo":"default"}}',
            json.dumps({
                "inductive": {
                    "types": [{"name": 1, "levelParams": [], "type": 1, "numParams": 0, "numIndices": 0,
                               "all": [1], "ctors": [2], "numNested": 0, "isRec": False, "isUnsafe": True, "isReflexive": False}],
                    "ctors": [{"name": 2, "levelParams": [], "type": 3, "induct": 1, "cidx": 0, "numParams": 0, "numFields": 0, "isUnsafe": True}],
                    "recs": [{"name": 3, "levelParams": [5], "type": 15, "all": [1],
                              "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1,
                              "rules": [{"ctor": 2, "nfields": 0, "rhs": 17}], "k": False, "isUnsafe": True}]
                }
            }, separators=(",", ":")),
        ]),
        "valid JSON",
        "inductive with isUnsafe=true -> rc=2")

    add("S05_duplicate_const_name", "semantic",
        to_bytes(base + [
            '{"def":{"name":10,"levelParams":[],"type":24,"value":25,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "valid JSON",
        "Duplicate declaration name -> rc=1")

    add("S06a_cyclic_self_def", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"loopDef"}}',
            '{"ie":100,"const":{"name":100,"us":[]}}',
            '{"def":{"name":100,"levelParams":[],"type":3,"value":100,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "valid JSON",
        "Self-referential definition -> rc=1 (unknown constant)")

    add("S06b_forward_expr_ref", "semantic",
        to_bytes(base + [
            '{"ie":100,"app":{"fn":101,"arg":4}}',
            '{"ie":101,"const":{"name":10,"us":[]}}',
        ]),
        "valid JSON",
        "Forward Expr DAG reference -> rc=3")

    add("S06c_cyclic_expr_self_ref", "semantic",
        to_bytes(base + ['{"ie":100,"app":{"fn":100,"arg":4}}']),
        "valid JSON",
        "Self-referential Expr ID -> rc=3")

    add("S06d_forward_level_ref", "semantic",
        to_bytes(base + [
            '{"il":100,"succ":101}',
            '{"il":101,"succ":0}',
        ]),
        "valid JSON",
        "Forward Level ID -> rc=3")

    for digits in (10000, 50000, 250000):
        add(f"S07_huge_nat_{digits}_digits", "semantic",
            to_bytes(base + [
                f'{{"in":100,"str":{{"pre":0,"str":"bigNat{digits}"}}}}',
                '{"in":101,"str":{"pre":0,"str":"Nat"}}',
                '{"ie":100,"const":{"name":101,"us":[]}}',
                f'{{"ie":101,"natVal":"{"9" * digits}"}}',
                '{"def":{"name":100,"levelParams":[],"type":100,"value":101,"hints":{"regular":1},"safety":"safe"}}',
            ]),
            "valid JSON",
            f"{digits}-digit natVal literal (O(limbs^2/19) decimal conversion stress)")

    add("S08_non_strictly_positive_inductive", "semantic",
        to_bytes(base + [
            '{"in":100,"str":{"pre":0,"str":"BadPos"}}',
            '{"in":101,"str":{"pre":100,"str":"mk"}}',
            '{"in":102,"str":{"pre":100,"str":"rec"}}',
            '{"ie":100,"const":{"name":100,"us":[]}}',
            '{"ie":101,"const":{"name":101,"us":[]}}',
            '{"ie":102,"forallE":{"name":6,"type":100,"body":3,"binderInfo":"default"}}',
            '{"ie":103,"forallE":{"name":6,"type":102,"body":100,"binderInfo":"default"}}',
            '{"ie":104,"forallE":{"name":6,"type":100,"body":2,"binderInfo":"default"}}',
            '{"ie":105,"app":{"fn":101,"arg":6}}',
            '{"ie":106,"app":{"fn":7,"arg":105}}',
            '{"ie":107,"forallE":{"name":6,"type":102,"body":106,"binderInfo":"default"}}',
            '{"ie":108,"app":{"fn":8,"arg":6}}',
            '{"ie":109,"forallE":{"name":6,"type":100,"body":108,"binderInfo":"default"}}',
            '{"ie":110,"forallE":{"name":8,"type":107,"body":109,"binderInfo":"default"}}',
            '{"ie":111,"forallE":{"name":7,"type":104,"body":110,"binderInfo":"default"}}',
            '{"ie":112,"app":{"fn":7,"arg":6}}',
            '{"ie":113,"lam":{"name":6,"type":102,"body":112,"binderInfo":"default"}}',
            '{"ie":114,"lam":{"name":8,"type":107,"body":113,"binderInfo":"default"}}',
            '{"ie":115,"lam":{"name":7,"type":104,"body":114,"binderInfo":"default"}}',
            json.dumps({
                "inductive": {
                    "types": [{"name": 100, "levelParams": [], "type": 1, "numParams": 0, "numIndices": 0,
                               "all": [100], "ctors": [101], "numNested": 0, "isRec": True, "isUnsafe": False, "isReflexive": False}],
                    "ctors": [{"name": 101, "levelParams": [], "type": 103, "induct": 100, "cidx": 0, "numParams": 0, "numFields": 1, "isUnsafe": False}],
                    "recs": [{"name": 102, "levelParams": [5], "type": 111, "all": [100],
                              "numParams": 0, "numIndices": 0, "numMotives": 1, "numMinors": 1,
                              "rules": [{"ctor": 101, "nfields": 1, "rhs": 115}], "k": False, "isUnsafe": False}]
                }
            }, separators=(",", ":")),
        ]),
        "valid JSON",
        "Non-strictly-positive inductive (BadPos -> MyBool) -> BadPos -> rc=1")

    forged_rec_base = list(base)
    ind_obj = json.loads(forged_rec_base[-4])
    ind_obj["inductive"]["recs"][0]["rules"][1]["rhs"] = 20
    forged_rec_base[-4] = json.dumps(ind_obj, separators=(",", ":"))
    add("S09a_forged_rec_rule_unused", "semantic",
        to_bytes(forged_rec_base),
        "valid JSON",
        "Unused forged RecRule RHS: dd8d8218 ignores rules (rc=0); f8771bc9 checks rule RHS types (rc=1)")

    add("S09b_forged_rec_rule_exploit", "semantic",
        to_bytes(forged_rec_base + [
            '{"in":100,"str":{"pre":0,"str":"Eq"}}',
            '{"in":101,"str":{"pre":100,"str":"refl"}}',
            '{"in":102,"str":{"pre":0,"str":"exploitThm"}}',
            '{"ie":100,"const":{"name":100,"us":[1]}}',
            '{"ie":101,"const":{"name":101,"us":[1]}}',
            '{"ie":102,"const":{"name":4,"us":[1]}}',
            '{"ie":103,"lam":{"name":6,"type":3,"body":3,"binderInfo":"default"}}',
            '{"ie":104,"app":{"fn":102,"arg":103}}',
            '{"ie":105,"app":{"fn":104,"arg":4}}',
            '{"ie":106,"app":{"fn":105,"arg":5}}',
            '{"ie":107,"app":{"fn":106,"arg":5}}',
            '{"ie":108,"app":{"fn":100,"arg":3}}',
            '{"ie":109,"app":{"fn":108,"arg":107}}',
            '{"ie":110,"app":{"fn":109,"arg":4}}',
            '{"ie":111,"app":{"fn":101,"arg":3}}',
            '{"ie":112,"app":{"fn":111,"arg":4}}',
            '{"thm":{"name":102,"levelParams":[],"type":110,"value":112}}',
        ]),
        "valid JSON",
        "Theorem exploiting forged RecRule RHS -> rejected rc=1 in both")

    forged_isk_true = list(base)
    ind_obj2 = json.loads(forged_isk_true[-4])
    ind_obj2["inductive"]["recs"][0]["k"] = True
    forged_isk_true[-4] = json.dumps(ind_obj2, separators=(",", ":"))
    add("S09c_forged_isK_true_on_2ctor", "semantic",
        to_bytes(forged_isk_true),
        "valid JSON",
        "Forged k=true on 2-ctor Type MyBool -> rejected rc=1")

    add("S09d_valid_isK_true_on_prop_unit", "semantic",
        to_bytes(build_mypropunit_lines(base, k_flag=True)),
        "valid JSON",
        "Control: valid 1-ctor 0-field Prop with k=true -> rc=0")

    add("S09e_forged_isK_false_on_k_eligible", "semantic",
        to_bytes(build_mypropunit_lines(base, k_flag=False)),
        "valid JSON",
        "Forged k=false on K-eligible Prop -> rejected rc=1")

    pb = build_propbox_lines(base)
    add("S10a_propbox_control", "semantic",
        to_bytes(pb),
        "valid JSON",
        "Control: PropBox : Prop holding MyBool -> rc=0")

    add("S10b_expr_proj_prop_into_type", "semantic",
        to_bytes(pb + [
            '{"in":100,"str":{"pre":0,"str":"badProj"}}',
            '{"ie":100,"proj":{"typeName":11,"idx":0,"struct":6}}',
            '{"ie":101,"forallE":{"name":6,"type":30,"body":3,"binderInfo":"default"}}',
            '{"ie":102,"lam":{"name":6,"type":30,"body":100,"binderInfo":"default"}}',
            '{"def":{"name":100,"levelParams":[],"type":101,"value":102,"hints":{"regular":1},"safety":"safe"}}',
        ]),
        "valid JSON",
        "Expr.proj projecting Type field (MyBool) out of Prop structure PropBox -> rejected rc=1")

    return cases


def test_python_json(payload: bytes):
    try:
        text = payload.decode("utf-8")
    except UnicodeDecodeError as e:
        return f"utf8_err:{e.reason}"
    for idx, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            json.loads(line)
        except json.JSONDecodeError as e:
            return f"json_err@L{idx}:{e.msg}"
    return "ok"


def run_checker(bin_path: str, ndjson_path: str, timeout: int = 60):
    t0 = time.monotonic()
    try:
        res = subprocess.run(
            [bin_path, "--verified", "--jobs=1", ndjson_path],
            capture_output=True, text=True, timeout=timeout,
        )
        elapsed = round(time.monotonic() - t0, 4)
        out = (res.stdout.strip() + " | " + res.stderr.strip()).strip(" |")
        if len(out) > 200:
            out = out[:197] + "..."
        return {"rc": res.returncode, "time_s": elapsed, "msg": out}
    except subprocess.TimeoutExpired:
        return {"rc": -999, "time_s": timeout, "msg": "TIMEOUT"}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", action="append", required=True, help="label=/path/to/con-ron")
    ap.add_argument("--json-out", type=pathlib.Path)
    args = ap.parse_args()

    bins = [spec.split("=", 1) for spec in args.bin]
    cases = generate_cases()
    results = []
    with tempfile.TemporaryDirectory(prefix="conron_adv_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        for c in cases:
            f = tmp_dir / f"{c['id']}.ndjson"
            f.write_bytes(c["payload"])
            py_res = test_python_json(c["payload"])
            row = {
                "id": c["id"],
                "category": c["category"],
                "bytes": len(c["payload"]),
                "rfc8259_strict": c["rfc8259_strict"],
                "python_json": py_res,
                "notes": c["notes"],
                "checkers": {},
            }
            parts = []
            for label, bpath in bins:
                r = run_checker(bpath, str(f))
                row["checkers"][label] = r
                parts.append(f"{label}:rc={r['rc']}({r['time_s']}s)")
            results.append(row)
            print(f"{c['id']:38s} | py={py_res[:18]:18s} | {' '.join(parts)}")

    if args.json_out:
        args.json_out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
