# Counterexample traces
 
This folder holds counterexample traces found by TLC. Most of them come from deliberately modified versions of the specifications in `../tla/`. Each entry below says which spec and which change produced the trace, which property failed, and what the trace shows.
 
The specifications in `../tla/` are the correct versions. To reproduce a trace, apply the listed change to a copy of the spec and run TLC with the listed constants.
 
**Spec history.** Some traces were produced before `ReceiveData` was changed. In the earlier version, the receiver could only receive a data message when the ack channel had room for the ack. In the current version, the receiver always receives, and the ack is dropped (lost) when the ack channel is full. Each entry says which version was used.
 
## Safety
 
### `receiver-without-bit-check.tlc`
 
| | |
| --- | --- |
| **Spec** | `tla/ABP.tla`, earlier `ReceiveData` |
| **Change** | In `ReceiveData`, the condition `m.mbit = rbit` replaced by `TRUE`, so the receiver accepts every message |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 5 states |
 
**What it shows:** the sender sends message 0 twice (a retransmission), and the receiver delivers both copies, so `output = <<0, 0>>` instead of a prefix of `<<0, 1, 2>>`. No loss or duplication action is involved: retransmission alone creates duplicates. The receiver's bit check is therefore necessary even on a channel that never duplicates messages. The ack channel is never full in this trace, so the change to `ReceiveData` does not affect it.
 
### `abp-reordering.tlc`
 
| | |
| --- | --- |
| **Spec** | `tla/variants/ABP_Reorder.tla`, current `ReceiveData` |
| **Change** | In `ReceiveData`, the receiver takes the data message at any position of `data_chan` instead of the head, so the data channel is no longer FIFO. Everything else is identical to `tla/ABP.tla`. |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 8 states |
 
**What it shows:** message 0 is sent twice, and one copy is delivered, leaving a stale copy with bit 0 in the channel. The sender moves on to message 1 (bit 1), and the receiver takes it before the stale copy, which flips `rbit` back to 0. The stale copy then arrives, its bit matches `rbit`, and it is delivered again: `output = <<0, 1, 0>>`. With a FIFO channel, the stale copy would have arrived first, while `rbit = 1`, and been discarded. ABP therefore depends on the FIFO assumption: a single bit cannot distinguish an old message from a new one once the bit has wrapped around.
 
## Liveness
 
### `abp-no-fairness.tlc`
 
| | |
| --- | --- |
| **Spec** | `tla/ABP.tla`, earlier `ReceiveData` |
| **Change** | `Spec == Init /\ [][Next]_vars`, with no fairness conditions; liveness checked as `<>(output = Input)` |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Liveness` |
| **Length** | 9 states, then stuttering forever |
 
**What it shows:** messages 0 and 1 are delivered, and message 2 is sent twice. From then on, nothing happens: the behaviour stutters forever, even though `ReceiveData` is enabled. Without fairness, the specification allows the system to stop, so liveness requires a fairness assumption.
 
### `abp-receiver-blocked-by-full-ack-channel.tlc`
 
| | |
| --- | --- |
| **Spec** | `tla/ABP.tla`, earlier `ReceiveData` |
| **Change** | Strong fairness on `SendData`, `ReceiveData` and `ReceiveAck`; liveness checked as `<>(output = Input)` |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Liveness` |
| **Length** | Loop from state 5 to state 10 |
 
**What it shows:** the network keeps the ack channel full with duplicates of a stale ack, and loses each new data message. Because the earlier `ReceiveData` needed room in the ack channel, it is never enabled during the loop, so strong fairness cannot force it. This exposed an unrealistic modelling choice: a real receiver does not wait for the network. `ReceiveData` was changed so that an ack is dropped when the ack channel is full.
 
### `abp-loss-and-duplication-starve-receiver.tlc`
 
| | |
| --- | --- |
| **Spec** | `tla/ABP.tla`, current `ReceiveData` |
| **Change** | Strong fairness on `SendData`, `ReceiveData` and `ReceiveAck`; liveness checked as `<>(output = Input)`, without the finite-duplication assumption |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Liveness` |
| **Length** | Loop from state 9 to state 13 |
 
**What it shows:** in every round of the loop, the sender sends the new message 2, the network loses it, the network duplicates a stale copy of message 1, and the receiver takes the stale copy, discards it and acks it. All three protocol actions fire infinitely often, so the fairness conditions hold, yet message 2 is never delivered. Fairness on actions is not fairness on messages: with unlimited loss and duplication, the network can keep the channel full of stale copies forever. The current `Liveness` property therefore assumes that duplication happens only finitely often.
 