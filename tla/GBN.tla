---- MODULE GBN ----
(***************************************************************************)
(* Go-Back-N (GBN) sliding-window protocol.                                *)
(*                                                                         *)
(* A sender transmits the messages of Input, in order, to a receiver over  *)
(* two unreliable FIFO channels: data_chan (sender to receiver) and        *)
(* ack_chan (receiver to sender). The network may lose or duplicate any    *)
(* message but never reorders them.                                        *)
(*                                                                         *)
(* The sender may have up to W unacknowledged messages in flight. Each     *)
(* message carries a sequence number modulo M. The receiver accepts only   *)
(* the next message it expects and answers every data message with a      *)
(* cumulative ack carrying the next index it expects, modulo M.            *)
(*                                                                         *)
(* GBN is correct when W <= M - 1. This module does not assume it, so the  *)
(* same file can be checked with W = M to obtain a counterexample. With    *)
(* M = 2 and W = 1, GBN is the Alternating Bit Protocol (see ABP.tla).     *)
(*                                                                         *)
(* Message contents are represented by their index in the input (data     *)
(* independence), as in ABP.tla.                                           *)
(***************************************************************************)
EXTENDS Naturals, Sequences

CONSTANTS 
    N,              \* number of messages to transmit
    M,              \* sequence numbers are taken modulo M
    W,              \* window size: maximum number of unacknowledged messages
    CHAN_CAPACITY   \* bound on each channel, to keep the state space finite

VARIABLES 
    base,      \* sender: index of the oldest unacknowledged message
    expected,  \* receiver: index of the next message it will accept
    data_chan, \* data messages in transit, oldest first
    ack_chan,  \* acks in transit, oldest first
    output     \* messages delivered by the receiver, in order

vars == <<base, expected, data_chan, ack_chan, output>>

ASSUME N \in Nat /\ 0 < N
ASSUME W \in Nat /\ 1 <= W
ASSUME M \in Nat /\ 2 <= M
ASSUME CHAN_CAPACITY \in Nat /\ 1 < CHAN_CAPACITY

-----------------------------------------------------------------------------
(***************************************************************************)
(* Data and types                                                          *)
(***************************************************************************)

\* The messages to transmit: Input[i] is message number i - 1.
Input == [i \in 1..N |-> i - 1]

Data == {Input[i] : i \in 1..N}
SeqNum == 0..(M - 1)

\* A data message carries its payload and its sequence number.
DataMsg == [data : Data, seq : SeqNum]

\* An ack is the next index the receiver expects, modulo M.
AckMsg == SeqNum

TypeOK == /\ base \in 0..N
          /\ expected \in 0..N
          /\ data_chan \in Seq(DataMsg)
          /\ Len(data_chan) <= CHAN_CAPACITY
          /\ ack_chan \in Seq(AckMsg)
          /\ Len(ack_chan) <= CHAN_CAPACITY
          /\ output \in Seq(Data)

\* Safety: the output is always a prefix of the input, so messages are
\* delivered in order, with nothing lost or duplicated.
Safety == /\ Len(output) <= N
          /\ output = SubSeq(Input, 1, Len(output))

-----------------------------------------------------------------------------
(***************************************************************************)
(* Initial state                                                           *)
(***************************************************************************)

Init == /\ base = 0
        /\ expected = 0
        /\ data_chan = <<>>
        /\ ack_chan = <<>>
        /\ output = <<>>

-----------------------------------------------------------------------------
(***************************************************************************)
(* Sender                                                                  *)
(***************************************************************************)

\* The sender transmits message k, which must lie in the current window.
\* This covers both first transmissions and retransmissions after a
\* timeout, in any order, so it covers every timeout policy.
Send(k) == /\ base <= k
           /\ k < base + W
           /\ k < N
           /\ Len(data_chan) < CHAN_CAPACITY
           /\ data_chan' = Append(data_chan, [data |-> Input[k + 1], seq |-> k % M])
           /\ UNCHANGED <<base, expected, ack_chan, output>>

SendData == \E k \in 0..(N - 1) : Send(k)

\* The sender receives the oldest ack. Its distance d from base modulo M
\* says how many messages the receiver has accepted beyond base. If d is
\* at most W, the window slides forward by d; otherwise the ack is stale
\* and ignored. The decoding is unambiguous only when W <= M - 1.
ReceiveAck == /\ 0 < Len(ack_chan)
              /\ LET d == (Head(ack_chan) + M - (base % M)) % M IN
                    base' = (IF d <= W THEN base + d ELSE base)
              /\ ack_chan' = Tail(ack_chan)
              /\ UNCHANGED <<expected, data_chan, output>>

-----------------------------------------------------------------------------
(***************************************************************************)
(* Receiver                                                                *)
(***************************************************************************)

\* The receiver takes the oldest data message (FIFO). It accepts it if its
\* sequence number matches the next expected index modulo M, and discards
\* it otherwise. In both cases it sends a cumulative ack with the next
\* index it expects, modulo M. If the ack channel is full, the ack is
\* dropped, which counts as a loss: the receiver never waits for the
\* network.
ReceiveData == /\ 0 < Len(data_chan)
               /\ LET m == Head(data_chan)
                      accept == m.seq = expected % M
                      next == IF accept THEN expected + 1 ELSE expected
                  IN /\ output' = IF accept THEN Append(output, m.data) ELSE output
                     /\ expected' = next
                     /\ ack_chan' = IF Len(ack_chan) < CHAN_CAPACITY
                                    THEN Append(ack_chan, next % M)
                                    ELSE ack_chan
               /\ data_chan' = Tail(data_chan)
               /\ UNCHANGED base

-----------------------------------------------------------------------------
(***************************************************************************)
(* Network: loss and duplication, but no reordering                        *)
(***************************************************************************)

\* Any message in a channel may be lost.
LoseData == /\ 0 < Len(data_chan)
            /\ \E i \in 1..Len(data_chan) :
                    data_chan' = SubSeq(data_chan, 1, i - 1) \o SubSeq(data_chan, i + 1, Len(data_chan))
            /\ UNCHANGED <<base, expected, ack_chan, output>>

LoseAck == /\ 0 < Len(ack_chan)
           /\ \E i \in 1..Len(ack_chan) :
                    ack_chan' = SubSeq(ack_chan, 1, i - 1) \o SubSeq(ack_chan, i + 1, Len(ack_chan))
           /\ UNCHANGED <<base, expected, data_chan, output>>

\* Any message may be duplicated; the copy is placed right after the
\* original, so the channel order is preserved.
DuplicateData == /\ 0 < Len(data_chan)
                 /\ Len(data_chan) < CHAN_CAPACITY
                 /\ \E i \in 1..Len(data_chan) :
                         data_chan' = SubSeq(data_chan, 1, i) \o <<data_chan[i]>> \o SubSeq(data_chan, i + 1, Len(data_chan))
                 /\ UNCHANGED <<base, expected, ack_chan, output>>

DuplicateAck == /\ 0 < Len(ack_chan)
                /\ Len(ack_chan) < CHAN_CAPACITY
                /\ \E i \in 1..Len(ack_chan) :
                        ack_chan' = SubSeq(ack_chan, 1, i) \o <<ack_chan[i]>> \o SubSeq(ack_chan, i + 1, Len(ack_chan))
                /\ UNCHANGED <<base, expected, data_chan, output>>

\* Termination: every message is acknowledged and both channels are empty.
\* This stuttering step keeps TLC from reporting a deadlock.
Done == /\ base = N
        /\ Len(data_chan) = 0
        /\ Len(ack_chan) = 0
        /\ UNCHANGED vars

-----------------------------------------------------------------------------
(***************************************************************************)
(* Specification                                                           *)
(***************************************************************************)

Next == \/ SendData
        \/ ReceiveData
        \/ ReceiveAck
        \/ LoseData
        \/ LoseAck
        \/ DuplicateData
        \/ DuplicateAck
        \/ Done

\* Fairness applies to the protocol actions only, never to the network.
\* It is on Send(base), not on SendData: with fairness on SendData, the
\* sender could keep sending later messages and never retransmit the
\* oldest one. Fairness on Send(base) models the retransmission timeout.
Spec == /\ Init
        /\ [][Next]_vars
        /\ SF_vars(Send(base))
        /\ SF_vars(ReceiveData)
        /\ SF_vars(ReceiveAck)

-----------------------------------------------------------------------------
(***************************************************************************)
(* Liveness                                                                *)
(***************************************************************************)

\* The network loses a copy of the message the receiver is waiting for.
\* This is a special case of LoseData.
LoseExpected == /\ \E i \in 1..Len(data_chan) :
                      /\ data_chan[i].seq = expected % M
                      /\ data_chan' = SubSeq(data_chan, 1, i - 1) \o SubSeq(data_chan, i + 1, Len(data_chan))
                /\  UNCHANGED <<base, expected, ack_chan, output>>

\* Every message is eventually delivered, provided that the network
\* eventually stops duplicating messages and stops losing the message the
\* receiver is waiting for. Other data messages and acks may still be lost
\* forever.
\*
\* Fairness on the protocol actions alone is not enough. With unlimited
\* duplication, stale copies can keep the receiver busy forever, as in ABP.
\* With unlimited loss, the network can lose every copy of the expected
\* message while delivering later ones, which the receiver discards. ABP
\* does not need the second assumption because it has only one message
\* in flight.
Liveness == <>[][~(DuplicateData \/ DuplicateAck \/ LoseExpected)]_vars => <>(output = Input)
=============================================================================