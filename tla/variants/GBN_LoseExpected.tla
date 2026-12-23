---- MODULE GBN_LoseExpected ----
(***************************************************************************)
(* GBN liveness without assumption 13 (eventual delivery of the expected  *)
(* message). The specification is unchanged, with its fairness            *)
(* conditions; only the premise of the liveness property is weakened to   *)
(* "duplication eventually stops", as in ABP. TLC finds a behaviour where *)
(* the network loses every copy of the expected message while later       *)
(* messages keep the receiver busy, so the extra premise is needed.       *)
(***************************************************************************)

EXTENDS GBN

LivenessWithoutLoseExpected == <>[][~(DuplicateData \/ DuplicateAck)]_vars => <>(output = Input)
====