---- MODULE ABP_Reorder ----
EXTENDS Naturals, Sequences

CONSTANTS N, CHAN_CAPACITY

VARIABLES sbit, rbit, idx, data_chan, ack_chan, output

vars == <<sbit, rbit, idx, data_chan, ack_chan, output>>

ASSUME N \in Nat /\ 0 < N
ASSUME CHAN_CAPACITY \in Nat /\ 1 < CHAN_CAPACITY

Input == [i \in 1..N |-> i - 1]

Data == {Input[i] : i \in 1..N}
Bit == {0, 1}

DataMsg == [data : Data, mbit : Bit]
AckMsg == [data : Data, abit : Bit]

TypeOK == /\ sbit \in Bit
          /\ rbit \in Bit
          /\ idx \in 0..N
          /\ data_chan \in Seq(DataMsg)
          /\ Len(data_chan) <= CHAN_CAPACITY
          /\ ack_chan \in Seq(AckMsg)
          /\ Len(ack_chan) <= CHAN_CAPACITY
          /\ output \in Seq(Data)

Safety == /\ Len(output) <= N
          /\ output = SubSeq(Input, 1, Len(output))

Init == /\ sbit = 0
        /\ rbit = 0
        /\ idx = 0
        /\ data_chan = <<>>
        /\ ack_chan = <<>>
        /\ output = <<>>

SendData == /\ idx < N
            /\ Len(data_chan) < CHAN_CAPACITY
            /\ data_chan' = Append(data_chan, [data |-> Input[idx + 1], mbit |-> sbit])
            /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

ReceiveAck == /\ 0 < Len(ack_chan)
              /\ LET m == Head(ack_chan) IN
                    IF m.abit = sbit
                    THEN /\ sbit' = (sbit + 1) % 2
                         /\ idx' = idx + 1
                    ELSE UNCHANGED <<sbit, idx>>
              /\ ack_chan' = Tail(ack_chan)
              /\ UNCHANGED <<rbit, data_chan, output>>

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

LoseData == /\ 0 < Len(data_chan)
            /\ \E i \in 1..Len(data_chan) :
                    data_chan' = SubSeq(data_chan, 1, i - 1) \o SubSeq(data_chan, i + 1, Len(data_chan))
            /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

LoseAck == /\ 0 < Len(ack_chan)
           /\ \E i \in 1..Len(ack_chan) :
                   ack_chan' = SubSeq(ack_chan, 1, i - 1) \o SubSeq(ack_chan, i + 1, Len(ack_chan))
           /\ UNCHANGED <<sbit, rbit, idx, data_chan, output>>

DuplicateData == /\ 0 < Len(data_chan)
                 /\ Len(data_chan) < CHAN_CAPACITY
                 /\ \E i \in 1..Len(data_chan) :
                         data_chan' = SubSeq(data_chan, 1, i) \o <<data_chan[i]>> \o SubSeq(data_chan, i + 1, Len(data_chan))
                 /\ UNCHANGED <<sbit, rbit, idx, ack_chan, output>>

DuplicateAck == /\ 0 < Len(ack_chan)
                /\ Len(ack_chan) < CHAN_CAPACITY
                /\ \E i \in 1..Len(ack_chan) :
                        ack_chan' = SubSeq(ack_chan, 1, i) \o <<ack_chan[i]>> \o SubSeq(ack_chan, i + 1, Len(ack_chan))
                /\ UNCHANGED <<sbit, rbit, idx, data_chan, output>>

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

Spec == /\ Init
        /\ [][Next]_vars
        /\ SF_vars(SendData)
        /\ SF_vars(ReceiveData)
        /\ SF_vars(ReceiveAck)

Liveness == <>[][~(DuplicateData \/ DuplicateAck)]_vars => <>(output = Input)
====