#!/usr/bin/env python3
"""Revalidate con-ron --verified across standard deriving clauses, Nat.* primitives,
minimal exporter prerequisite fixes, ground hoisting, and --no-pins diagnostics."""
import argparse
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

LEAN_CASES = {
    "drv_enum_Repr": "inductive E where | a | b | c deriving Repr\ntheorem t : Repr.reprPrec E.a 0 = Repr.reprPrec E.a 0 := rfl\n",
    "drv_enum_BEq": "inductive E where | a | b | c deriving BEq\ntheorem t : (E.a == E.b) = false := rfl\n",
    "drv_enum_DecidableEq": "inductive E where | a | b | c deriving DecidableEq\ntheorem t : decide (E.a = E.a) = true := rfl\n",
    "drv_enum_Inhabited": "inductive E where | a | b | c deriving Inhabited\ntheorem t : (default : E) = E.a := rfl\n",
    "drv_enum_Ord": "inductive E where | a | b | c deriving Ord\ntheorem t : compare E.a E.b = Ordering.lt := rfl\n",
    "drv_enum_Hashable": "inductive E where | a | b | c deriving Hashable\ntheorem t : hash E.a = hash E.a := rfl\n",
    "drv_enum_Nonempty": "inductive E where | a | b | c deriving Nonempty\ntheorem t : Nonempty E := inferInstance\n",
    "drv_struct_Repr": "structure S where\n  x : Nat\n  y : Bool\nderiving Repr\ntheorem t : Repr.reprPrec (S.mk 1 true) 0 = Repr.reprPrec (S.mk 1 true) 0 := rfl\n",
    "drv_struct_BEq": "structure S where\n  x : Nat\n  y : Bool\nderiving BEq\ntheorem t : (S.mk 1 true == S.mk 1 true) = true := rfl\n",
    "drv_struct_DecidableEq": "structure S where\n  x : Nat\n  y : Bool\nderiving DecidableEq\ntheorem t : decide (S.mk 1 true = S.mk 1 true) = true := rfl\n",
    "drv_struct_Inhabited": "structure S where\n  x : Nat\n  y : Bool\nderiving Inhabited\ntheorem t : (default : S) = S.mk 0 false := rfl\n",
    "drv_struct_Ord": "structure S where\n  x : Nat\n  y : Bool\nderiving Ord\ntheorem t : compare (S.mk 1 false) (S.mk 1 true) = Ordering.lt := rfl\n",
    "drv_struct_Hashable": "structure S where\n  x : Nat\n  y : Bool\nderiving Hashable\ntheorem t : hash (S.mk 1 true) = hash (S.mk 1 true) := rfl\n",
    "drv_struct_Nonempty": "structure S where\n  x : Nat\n  y : Bool\nderiving Nonempty\ntheorem t : Nonempty S := inferInstance\n",
    "drv_rec_Repr": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving Repr\ntheorem t : Repr.reprPrec (T.leaf 1) 0 = Repr.reprPrec (T.leaf 1) 0 := rfl\n",
    "drv_rec_BEq": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving BEq\ntheorem t : (T.leaf 1 == T.leaf 1) = true := rfl\n",
    "drv_rec_DecidableEq": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving DecidableEq\ntheorem t : decide (T.leaf 1 = T.leaf 1) = true := rfl\n",
    "drv_rec_Inhabited": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving Inhabited\ntheorem t : (default : T) = T.leaf 0 := rfl\n",
    "drv_rec_Ord_opaque": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving Ord\ntheorem t : compare (T.leaf 1) (T.leaf 2) = compare (T.leaf 1) (T.leaf 2) := rfl\n",
    "drv_rec_Hashable": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving Hashable\ntheorem t : hash (T.leaf 1) = hash (T.leaf 1) := rfl\n",
    "drv_rec_Nonempty": "inductive T where | leaf : Nat -> T | node : T -> T -> T deriving Nonempty\ntheorem t : Nonempty T := inferInstance\n",
    "plain_match_hasNotBit": "inductive C where | r | g | b | y | m\ndef isWarm : C -> Bool\n  | .r => true\n  | .y => true\n  | _ => false\ntheorem t : isWarm .r = true := rfl\n",
    "nat_div": "theorem t : Nat.div 17 5 = 3 := rfl\n",
    "nat_mod": "theorem t : Nat.mod 17 5 = 2 := rfl\n",
    "nat_gcd": "theorem t : Nat.gcd 18 12 = 6 := rfl\n",
    "nat_land": "theorem t : Nat.land 14 7 = 6 := rfl\n",
    "nat_lor": "theorem t : Nat.lor 10 5 = 15 := rfl\n",
    "nat_xor": "theorem t : Nat.xor 14 7 = 9 := rfl\n",
    "nat_shiftLeft": "theorem t : Nat.shiftLeft 3 4 = 48 := rfl\n",
    "nat_shiftRight": "theorem t : Nat.shiftRight 48 4 = 3 := rfl\n",
    "nat_pow": "theorem t : Nat.pow 2 10 = 1024 := rfl\n",
    "nat_beq": "theorem t : Nat.beq 5 5 = true := rfl\n",
    "nat_ble": "theorem t : Nat.ble 3 5 = true := rfl\n",
    "nat_add": "theorem t : Nat.add 3 5 = 8 := rfl\n",
    "nat_sub": "theorem t : Nat.sub 8 5 = 3 := rfl\n",
    "nat_mul": "theorem t : Nat.mul 3 5 = 15 := rfl\n",
    "nat_pred": "theorem t : Nat.pred 5 = 4 := rfl\n",
}

MINIMAL_FIX_TARGETS = {
    "drv_struct_Ord": [["Nat.mul", "t"], ["t", "Nat.mul"]],
    "drv_rec_BEq": [["Nat.mul", "t"]],
    "plain_match_hasNotBit": [["Nat.mul", "t"]],
    "nat_land": [["Nat.mul", "t"], ["t", "Nat.mul"]],
    "nat_lor": [["Nat.mul", "t"]],
    "nat_xor": [["Nat.mul", "t"]],
    "nat_shiftLeft": [["Nat.sub", "t"], ["Nat.ble", "t"], ["Nat.sub", "Nat.ble", "t"], ["t", "Nat.sub", "Nat.ble"]],
}


def run(cmd, env=None):
    t0 = time.monotonic()
    p = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, env=env)
    return p.returncode, p.stdout.strip(), p.stderr.strip(), round(time.monotonic() - t0, 4)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-bin", required=True, help="Path to Lean v4.35.0 bin/ directory")
    ap.add_argument("--con-ron", default="", help="Optional alternate con-ron binary (defaults to <lean-bin>/con-ron)")
    ap.add_argument("--json-out", default="", help="Optional JSON summary output path")
    args = ap.parse_args()

    lean_bin = Path(args.lean_bin)
    con_ron = Path(args.con_ron) if args.con_ron else lean_bin / "con-ron"

    with tempfile.TemporaryDirectory(prefix="con_ron_deriving_nat_") as td:
        work = Path(td)
        env = os.environ.copy()
        env["LEAN_PATH"] = f"{work}:{lean_bin.parent / 'lib' / 'lean'}"
        results = {}

        for name, src in LEAN_CASES.items():
            mod = f"M_{name}"
            lf = work / f"{mod}.lean"
            of = work / f"{mod}.olean"
            nd = work / f"{mod}.ndjson"
            lf.write_text(src)
            rc_l, out_l, err_l, _ = run([lean_bin / "lean", "-R", work, "-o", of, lf], env=env)
            if rc_l != 0:
                results[name] = {"stage": "lean", "rc": rc_l, "err": (out_l + " " + err_l).strip()}
                print(f"{name:24s} | LEAN FAIL rc={rc_l}")
                continue
            rc_e, out_e, err_e, _ = run([lean_bin / "leanexport", mod, "--", "t"], env=env)
            assert rc_e == 0, f"leanexport failed on {name}: {err_e}"
            nd.write_text(out_e)
            rc_c, out_c, err_c, dt_c = run([con_ron, "--verified", "--jobs=1", nd])
            rec = {"bytes": len(out_e), "rc": rc_c, "stdout": out_c, "stderr": err_c, "wall_s": dt_c}
            if name in MINIMAL_FIX_TARGETS:
                fixes = []
                for targets in MINIMAL_FIX_TARGETS[name]:
                    fnd = work / f"{mod}_{'_'.join(targets)}.ndjson"
                    rc_ef, out_ef, err_ef, _ = run([lean_bin / "leanexport", mod, "--"] + targets, env=env)
                    assert rc_ef == 0, err_ef
                    fnd.write_text(out_ef)
                    rc_cf, out_cf, err_cf, dt_cf = run([con_ron, "--verified", "--jobs=1", fnd])
                    fixes.append({"targets": targets, "bytes": len(out_ef), "rc": rc_cf, "stdout": out_cf, "stderr": err_cf})
                rec["fixes"] = fixes
            results[name] = rec
            print(f"{name:24s} | rc={rc_c} | {(out_c or err_c)[:72]}")

        # Verify --no-pins behavior on nat_div (pin-certified) vs nat_add (structural)
        rc_np_div, out_np_div, err_np_div, _ = run([con_ron, "--verified", "--no-pins", "--jobs=1", work / "M_nat_div.ndjson"])
        rc_np_add, out_np_add, err_np_add, _ = run([con_ron, "--verified", "--no-pins", "--jobs=1", work / "M_nat_add.ndjson"])
        results["_no_pins_nat_div"] = {"rc": rc_np_div, "stdout": out_np_div, "stderr": err_np_div}
        results["_no_pins_nat_add"] = {"rc": rc_np_add, "stdout": out_np_add, "stderr": err_np_add}
        print(f"--no-pins nat_div: rc={rc_np_div} {err_np_div[:70]}")
        print(f"--no-pins nat_add: rc={rc_np_add} {out_np_add[:70]}")

        if args.json_out:
            Path(args.json_out).write_text(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
