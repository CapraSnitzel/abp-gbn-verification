---- MODULE ABP_Reorder ----
\* ABP.tla with a reordering data channel: only ReceiveData differs.

EXTENDS Naturals, Sequences

\* Number of messages, bound on each channel.
CONSTANTS N, CHAN_CAPACITY

\* Sender's bit, receiver's bit, sender's current message, channels, delivered messages.
VARIABLES sbit, rbit, idx, data_chan, ack_chan, output

vars == <<sbit, rbit, idx, data_chan, ack_chan, output>>

ASSUME N \in Nat /\ 0 < N
ASSUME CHAN_CAPACITY \in Nat /\ 1 < CHAN_CAPACITY

\* <<0, 1, ..., N - 1>>: messages are represented by their index.
Input == [i \in 1..N |-> i - 1]

Data == {Input[i] : i \in 1..N}
Bit == {0, 1}

DataMsg == [data : Data, mbit : Bit]

\* Data is a ghost field: the sender reads only abit.
AckMsg == [data : Data, abit : Bit]

TypeOK == /\ sbit \in Bit
          /\ rbit \in Bit
          /\ idx \in 0..N
          /\ data_chan \in Seq(DataMsg)
          /\ Len(data_chan) <= CHAN_CAPACITY
          /\ ack_chan \in Seq(AckMsg)
          /\ Len(ack_chan) <= CHAN_CAPACITY
          /\ output \in Seq(Data)

\* Output is a prefix of Input.
Safety == /\ Len(output) <= N
          /\ output = SubSeq(Input, 1, Len(output))

Init == /\ sbit = 0
        /\ rbit = 0
        /\ idx = 0
        /\ data_chan = <<>>
        /\ ack_chan = <<>>
        /\ output = <<>>

\* Send or resend the current message.
SendData == /\ idx < N
            /\ Len(data_chan) < CHAN_CAPACITY
            /\ data_chan' = Append(data_chan, [data |-> Input[idx + 1], mbit |-> sbit])
            /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

\* Matching bit: move to the next message; otherwise ignore the ack.
ReceiveAck == /\ 0 < Len(ack_chan)
              /\ LET m == Head(ack_chan) IN
                    IF m.abit = sbit
                    THEN /\ sbit' = (sbit + 1) % 2
                         /\ idx' = idx + 1
                    ELSE UNCHANGED <<sbit, idx>>
              /\ ack_chan' = Tail(ack_chan)
              /\ UNCHANGED <<rbit, data_chan, output>>

\* Takes the message at any position i, not only the head.
ReceiveData == /\ 0 < Len(data_chan)
               /\ \E i \in 1..Len(data_chan) :
                    LET m == data_chan[i] IN
                        /\ IF m.mbit = rbit
                            THEN /\ output' = Append(output, m.data)
                                 /\ rbit' = (rbit + 1) % 2
                            ELSE UNCHANGED <<rbit, output>>
                        /\ ack_chan' = IF Len(ack_chan) < CHAN_CAPACITY
                                       THEN Append(ack_chan, [data |-> m.data, abit |-> m.mbit])
                                       ELSE ack_chan
                        /\ data_chan' = SubSeq(data_chan, 1, i - 1) \o SubSeq(data_chan, i + 1, Len(data_chan))
               /\ UNCHANGED <<sbit, idx>>

\* Lose any data message.
LoseData == /\ 0 < Len(data_chan)
            /\ \E i \in 1..Len(data_chan) :
                    data_chan' = SubSeq(data_chan, 1, i - 1) \o SubSeq(data_chan, i + 1, Len(data_chan))
            /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

\* Lose any ack.
LoseAck == /\ 0 < Len(ack_chan)
           /\ \E i \in 1..Len(ack_chan) :
                   ack_chan' = SubSeq(ack_chan, 1, i - 1) \o SubSeq(ack_chan, i + 1, Len(ack_chan))
           /\ UNCHANGED <<sbit, rbit, idx, data_chan, output>>

\* The copy is placed next to the original.
DuplicateData == /\ 0 < Len(data_chan)
                 /\ Len(data_chan) < CHAN_CAPACITY
                 /\ \E i \in 1..Len(data_chan) :
                         data_chan' = SubSeq(data_chan, 1, i) \o <<data_chan[i]>> \o SubSeq(data_chan, i + 1, Len(data_chan))
                 /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

\* The copy is placed next to the original.
DuplicateAck == /\ 0 < Len(ack_chan)
                /\ Len(ack_chan) < CHAN_CAPACITY
                /\ \E i \in 1..Len(ack_chan) :
                        ack_chan' = SubSeq(ack_chan, 1, i) \o <<ack_chan[i]>> \o SubSeq(ack_chan, i + 1, Len(ack_chan))
                /\ UNCHANGED <<sbit, rbit, idx, data_chan, output>>

\* Everything acked: stutter, so TLC reports no deadlock.
Done == /\ idx = N
        /\ Len(data_chan) = 0
        /\ Len(ack_chan) = 0
        /\ UNCHANGED vars

Next == \/ SendData
        \/ ReceiveData
        \/ ReceiveAck
        \/ LoseData
        \/ LoseAck
        \/ DuplicateData
        \/ DuplicateAck
        \/ Done

\* Strong fairness on the protocol actions only.
Spec == /\ Init
        /\ [][Next]_vars
        /\ SF_vars(SendData)
        /\ SF_vars(ReceiveData)
        /\ SF_vars(ReceiveAck)

\* If duplication eventually stops, every message is delivered.
Liveness == <>[][~(DuplicateData \/ DuplicateAck)]_vars => <>(output = Input)
====