prelude

inductive MBool : Type where
  | ff : MBool
  | tt : MBool

inductive BinNat : Type where
  | z : BinNat
  | b0 : BinNat -> BinNat
  | b1 : BinNat -> BinNat

inductive OptBinNat : Type where
  | none : OptBinNat
  | some : BinNat -> OptBinNat

inductive Mutability : Type where
  | notMut : Mutability
  | mut_ : Mutability

inductive ProjElem : Type where
  | deref : ProjElem
  | field : BinNat -> ProjElem
  | index : BinNat -> ProjElem
  | constIndex : BinNat -> ProjElem
  | subslice : ProjElem
  | downcast : BinNat -> ProjElem
  | opaqueCast : ProjElem

inductive ProjList : Type where
  | nil : ProjList
  | cons : ProjElem -> ProjList -> ProjList

inductive Place : Type where
  | mk : BinNat -> ProjList -> Place

inductive Operand : Type where
  | copy : Place -> Operand
  | move : Place -> Operand
  | constVal : BinNat -> Operand

inductive OpList : Type where
  | nil : OpList
  | cons : Operand -> OpList -> OpList

inductive BinOp : Type where
  | add : BinOp
  | sub : BinOp
  | mul : BinOp
  | div : BinOp
  | rem : BinOp
  | bitXor : BinOp
  | bitAnd : BinOp
  | bitOr : BinOp
  | shl : BinOp
  | shr : BinOp
  | eq : BinOp
  | lt : BinOp
  | le : BinOp
  | ne : BinOp
  | ge : BinOp
  | gt : BinOp
  | cmp : BinOp
  | offset : BinOp

inductive UnOp : Type where
  | not : UnOp
  | neg : UnOp
  | ptrMeta : UnOp

inductive Rvalue : Type where
  | useOp : Operand -> MBool -> Rvalue
  | ref_ : Mutability -> Place -> Rvalue
  | rawPtr : Mutability -> Place -> Rvalue
  | len : Place -> Rvalue
  | cast : BinNat -> Operand -> Rvalue
  | binOp : BinOp -> Operand -> Operand -> Rvalue
  | unOp : UnOp -> Operand -> Rvalue
  | aggregate : BinNat -> OpList -> Rvalue
  | discriminant : Place -> Rvalue
  | repeat_ : Operand -> BinNat -> Rvalue
  | shallowInitBox : Operand -> Rvalue
  | copyForDeref : Place -> Rvalue
  | other : BinNat -> Rvalue

inductive Statement : Type where
  | assign : Place -> Rvalue -> Statement
  | placeMention : Place -> Statement
  | storageLive : BinNat -> Statement
  | storageDead : BinNat -> Statement
  | setDiscriminant : Place -> BinNat -> Statement
  | nop : Statement
  | other : BinNat -> Statement

inductive StmtList : Type where
  | nil : StmtList
  | cons : Statement -> StmtList -> StmtList

inductive SwitchTarget : Type where
  | arm : BinNat -> BinNat -> SwitchTarget

inductive TargetList : Type where
  | nil : TargetList
  | cons : SwitchTarget -> TargetList -> TargetList

inductive Terminator : Type where
  | goto_ : BinNat -> Terminator
  | switchInt : Operand -> TargetList -> BinNat -> Terminator
  | return_ : Terminator
  | unreachable : Terminator
  | drop_ : Place -> BinNat -> OptBinNat -> Terminator
  | call_ : BinNat -> OpList -> Place -> OptBinNat -> Terminator
  | assert_ : Operand -> MBool -> BinNat -> Terminator
  | resume : Terminator
  | terminate : Terminator
  | other : BinNat -> Terminator

inductive BasicBlock : Type where
  | mk : MBool -> StmtList -> Terminator -> BasicBlock

inductive BlockList : Type where
  | nil : BlockList
  | cons : BasicBlock -> BlockList -> BlockList

inductive MirBody : Type where
  | mk : BinNat -> BinNat -> BlockList -> MirBody

inductive MEq {α : Type} : α -> α -> Prop where
  | refl (a : α) : MEq a a
