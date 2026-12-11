-- Minimal Lean v4.35.0 reproducers for `con-ron --verified`
-- `declined: unsupported Nat.div/mod environment` on trimmed `leanexport` cones.
--
-- Export any of `t_ord`, `t_beq`, `t_match`, `t_land`, or `t_shl` alone via:
--   leanexport ReproDerivingOrdAndPins -- t_ord
-- and check with `con-ron --verified`:
--   * `t_ord`, `t_beq`, `t_match`, `t_land` all decline at `def Nat.land` because
--     `Nat.hasNotBit` -> `Nat.land` -> `Nat.bitwise` computes `r + r` (never
--     mentioning `Nat.mul`), whereas `con-ron`'s `nat_op_deps(Nat.land)` requires
--     `Nat.mul` for its characteristic equation `2 * ((x/2) &&& (y/2)) + ...`.
--     Exporting with `-- Nat.mul <target>` (or `-- <target> Nat.mul`, hoisted by
--     `hoist_nat_op_ground`) passes (`rc=0`).
--   * `t_shl` declines at `def Nat.shiftLeft` because `Nat.shiftLeft` is
--     structurally recursive using `Nat.mul` and `Nat.add` without `Nat.sub` or
--     `Nat.ble`, whereas `nat_op_deps(Nat.shiftLeft)` requires both. Exporting
--     with `-- Nat.sub Nat.ble t_shl` (or `-- t_shl Nat.sub Nat.ble`) passes.

structure MyStruct where
  x : Nat
  y : Bool
deriving Ord

theorem t_ord : compare (MyStruct.mk 1 false) (MyStruct.mk 1 true) = Ordering.lt := rfl

inductive MyTree where
  | leaf : Nat -> MyTree
  | node : MyTree -> MyTree -> MyTree
deriving BEq

theorem t_beq : (MyTree.leaf 1 == MyTree.leaf 1) = true := rfl

inductive Color where | r | g | b | y | m

def isWarm : Color -> Bool
  | .r => true
  | .y => true
  | _ => false

theorem t_match : isWarm .r = true := rfl

theorem t_land : Nat.land 14 7 = 6 := rfl

theorem t_shl : Nat.shiftLeft 3 4 = 48 := rfl
