---- MODULE ABP_Inductive ----
EXTENDS ABP

BSeq(S, n) == UNION {[1..k -> S]: k \in 0..n}

Sorted(ch) == \A k \in 1..(Len(ch) - 1) : ch[k].data <= ch[k+1].data

Inv == /\ TypeOK 
       /\ Safety
       /\ rbit = Len(output) % 2
       /\ sbit = idx % 2
       /\ Len(output) \in {idx, idx + 1}
       /\ \A k \in 1..Len(ack_chan) : (ack_chan[k].data = idx) => (Len(output) = idx + 1)
       /\ \A k \in 1..Len(ack_chan) :
            /\ ack_chan[k].abit = ack_chan[k].data % 2
            /\ ack_chan[k].data \in {idx - 1, idx}
       /\ \A k \in 1..Len(data_chan) :
            /\ data_chan[k].mbit = data_chan[k].data % 2
            /\ data_chan[k].data \in {idx - 1, idx}
       /\ Sorted(ack_chan)
       /\ Sorted(data_chan)
       /\ (Len(output) = idx + 1) => \A k \in 1..Len(data_chan) : data_chan[k].data = idx
       

IndInit == /\ sbit \in Bit
           /\ rbit \in Bit
           /\ idx \in 0..N
           /\ data_chan \in BSeq(DataMsg, CHAN_CAPACITY)
           /\ ack_chan \in BSeq(AckMsg, CHAN_CAPACITY)
           /\ output \in BSeq(Data, N)
           /\ Inv

====