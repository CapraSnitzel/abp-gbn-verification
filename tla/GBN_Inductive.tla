---------------------------- MODULE GBN_Inductive ----------------------------
(***************************************************************************)
(* Inductive invariant for Go-Back-N.                                      *)
(*                                                                         *)
(* Inv strengthens Safety so that every step of GBN preserves it. TLC      *)
(* checks this by starting from EVERY state of bounded size that satisfies *)
(* Inv (IndInit), not only from the protocol's initial state, and checking *)
(* that Inv still holds after one step. This is the invariant the Lean     *)
(* proof of GBN safety uses.                                               *)
(*                                                                         *)
(* Inv holds only when W <= M - 1. With W = M, TLC finds a state that      *)
(* satisfies Inv and a step that breaks it.                                *)
(***************************************************************************)
EXTENDS GBN

\* All sequences over S of length at most n.
BSeq(S, n) == UNION {[1..k -> S] : k \in 0..n}

\* An ack carries only an index modulo M. Its true index is recovered from
\* base: the unique index in base..(base + M - 1) with that residue.
\* Inv states that every ack is for an index in base..expected, a range of
\* at most W + 1 <= M indices, so this decoding gives the true index.
AckIdx(a) == base + ((a + M - (base % M)) % M)

Inv ==
    /\ TypeOK
    /\ Safety
    \* The receiver has delivered exactly the messages before expected.
    /\ Len(output) = expected
    \* Window: the receiver is at most W messages ahead of the sender.
    /\ base <= expected
    /\ expected <= base + W
    \* Each data message in transit: its sequence number is its index
    \* modulo M, it lies in the sender's window, and it is at most W
    \* messages behind the receiver.
    /\ \A i \in 1..Len(data_chan):
          /\ data_chan[i].seq = data_chan[i].data % M
          /\ data_chan[i].data < base + W
          /\ expected <= data_chan[i].data + W
    \* Data order (this is where FIFO enters): a message ahead of another
    \* in the channel is less than W indices above it. So when the receiver
    \* accepts a message and moves on, no message behind it is too old.
    /\ \A i, j \in 1..Len(data_chan) :
          i < j => data_chan[i].data < data_chan[j].data + W
    \* Each ack in transit is for an index between base and expected.
    /\ \A i \in 1..Len(ack_chan) : AckIdx(ack_chan[i]) <= expected
    \* Ack order: acks are in non-decreasing order of index.
    /\ \A i, j \in 1..Len(ack_chan) :
          i < j => AckIdx(ack_chan[i]) <= AckIdx(ack_chan[j])

\* Every state of bounded size that satisfies Inv. Since Inv fixes output
\* as the first expected messages of Input, output is generated directly
\* instead of enumerating every sequence and filtering.
IndInit == /\ base \in 0..N
           /\ expected \in 0..N
           /\ data_chan \in BSeq(DataMsg, CHAN_CAPACITY)
           /\ ack_chan \in BSeq(AckMsg, CHAN_CAPACITY)
           /\ output = SubSeq(Input, 1, expected)
           /\ Inv

=============================================================================