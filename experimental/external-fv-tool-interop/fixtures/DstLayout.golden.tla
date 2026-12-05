\* protocol_spec_sha256: sha256:e933e9878134df30b3e39f49d381e6dd467f66dfc9f026f651d760d04f08c441
---- MODULE DstLayout ----
EXTENDS Integers, Sequences
CONSTANTS MaxFields
VARIABLES align, size, fields, finalized, _action

View == <<align, size, fields, finalized>>

Init ==
  /\ align = (1)
  /\ size = (0)
  /\ fields = (0)
  /\ finalized = (FALSE)
  /\ _action = "NONE"

Extend(fa) ==
  /\ (finalized = FALSE /\ fields < MaxFields)
  /\ ((align' = IF fa > align THEN fa ELSE align) /\ (size' = size + ((fa - (size % fa)) % fa) + fa) /\ (fields' = fields + 1) /\ (finalized' = FALSE))
  /\ _action' = [name |-> "Extend", args |-> <<fa>>]

PadToAlign ==
  /\ (finalized = FALSE)
  /\ ((align' = align) /\ (size' = size + ((align - (size % align)) % align)) /\ (fields' = fields) /\ (finalized' = TRUE))
  /\ _action' = [name |-> "PadToAlign", args |-> <<>>]

PadToAlignBugControl ==
  /\ (finalized = FALSE)
  /\ ((align' = align) /\ (size' = size) /\ (fields' = fields) /\ (finalized' = TRUE))
  /\ _action' = [name |-> "PadToAlign", args |-> <<>>]

Next ==
  \/ (\E fa \in {1, 2, 4} : Extend(fa))
  \/ PadToAlign

NextPadToAlignBugControl ==
  \/ (\E fa \in {1, 2, 4} : Extend(fa))
  \/ PadToAlignBugControl

FinalAligned == finalized => (size % align = 0)
TlaOnlyGhost == fields <= MaxFields
====
