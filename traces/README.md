# Counterexample traces

This folder holds the counterexample traces that TLC finds for the broken variants in `../tla/variants/`. Each variant changes one thing in the correct specification (`../tla/ABP.tla` or `../tla/GBN.tla`), or checks a property without one of its assumptions. Each entry below says which files produce the trace, which property fails, and what the trace shows.

## Files and regeneration

Each trace is saved twice:

- `<name>.txt`: the readable trace, as TLC prints it;
- `<name>.tlc`: the same trace in TLC's binary format. It is not human-readable; TLC can load it again with `-loadTrace tlc <file>`.

The VS Code extension cannot run every variant: `ABP_NoFairness.cfg` and `GBN_WM.cfg` are configurations for the unchanged `ABP.tla` and `GBN.tla`, with no spec of the same name next to them, and `ABP_UnlimitedDup.tla` and `GBN_LoseExpected.tla` extend `ABP.tla` and `GBN.tla`, which the extension does not find from `variants/`. Use the command line. To rerun every variant and rewrite both files for every trace, run from anywhere in the repository:

```sh
bash traces/regenerate.sh
```

The script runs TLC with a single worker, so the safety traces are the same on every run. The liveness traces (`abp-no-fairness`, `abp-unlimited-duplication`, `gbn-lose-expected`) can still differ between runs: TLC may report a different behaviour that violates the same property, so check their descriptions below after regenerating them. `abp-reordering` and `gbn-window-equals-modulus` must stay exactly as they are, because `lean/AbpGbn/ABPReorder.lean` and `lean/AbpGbn/GBNWindowEqModulus.lean` replay them step by step.

## Safety

### `abp-receiver-without-bit-check`

| | |
| --- | --- |
| **Files** | `tla/variants/ABP_NoBitCheck.tla`, `tla/variants/ABP_NoBitCheck.cfg` |
| **Change** | In `ReceiveData`, the receiver delivers every data message, without comparing its bit with `rbit` |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 5 states |

**What it shows:** the sender sends message 0 twice (a retransmission), and the receiver delivers both copies, so `output = <<0, 0>>` instead of a prefix of `<<0, 1, 2>>`. No loss or duplication action is involved: retransmission alone creates duplicates. The receiver's bit check is therefore necessary even on a channel that never duplicates messages.

### `abp-reordering`

| | |
| --- | --- |
| **Files** | `tla/variants/ABP_Reorder.tla`, `tla/variants/ABP_Reorder.cfg` |
| **Change** | In `ReceiveData`, the receiver takes the data message at any position of `data_chan` instead of the head, so the data channel is no longer FIFO. Everything else is identical to `tla/ABP.tla` |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 8 states |
| **Replayed in Lean** | `ABPReorder.reorder_unsafe` in `lean/AbpGbn/ABPReorder.lean`, for every N ≥ 2 |

**What it shows:** message 0 is sent twice, and one copy is delivered, leaving a stale copy with bit 0 in the channel. The sender moves on to message 1 (bit 1), and the receiver takes it before the stale copy, which flips `rbit` back to 0. The stale copy then arrives, its bit matches `rbit`, and it is delivered again: `output = <<0, 1, 0>>`. With a FIFO channel, the stale copy would have arrived first, while `rbit = 1`, and been discarded. ABP therefore depends on the FIFO assumption: a single bit cannot distinguish an old message from a new one once the bit has wrapped around.

### `gbn-window-equals-modulus`

| | |
| --- | --- |
| **Files** | `tla/GBN.tla` , `tla/variants/GBN_WM.cfg` |
| **Change** | None in the spec: only the constants set W = M |
| **Constants** | `N = 3`, `M = 2`, `W = 2`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 7 states |
| **Replayed in Lean** | `GBNWindowEqModulus.window_eq_modulus_unsafe` in `lean/AbpGbn/GBNWindowEqModulus.lean`, for every N ≥ 2. Lean's channels are unbounded, so its last state keeps an ack that TLC drops from the full ack channel |

**What it shows:** the sender sends messages 0 and 1, then resends message 0 before any ack arrives. The receiver accepts 0 and 1 and now expects message 2, whose sequence number is 2 mod 2 = 0. The stale copy of message 0 also has sequence number 0, so the receiver accepts it as message 2: `output = <<0, 1, 0>>`. With a window of M messages, two messages in flight can share a sequence number, so the receiver cannot tell an old message from a new one. GBN therefore needs W ≤ M − 1. No loss or duplication action is involved: retransmission alone is enough.

### `gbn-reordering`

| | |
| --- | --- |
| **Files** | `tla/variants/GBN_Reorder.tla`, `tla/variants/GBN_Reorder.cfg` |
| **Change** | In `ReceiveData`, the receiver takes the data message at any position of `data_chan` instead of the head, so the data channel is no longer FIFO. Everything else is identical to `tla/GBN.tla` |
| **Constants** | `N = 4`, `M = 3`, `W = 2`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 10 states |

**What it shows:** message 0 is sent twice, and one copy is delivered, leaving a stale copy in the channel. The receiver then takes messages 1 and 2 before the stale copy, so it moves on to message 3, whose sequence number is 3 mod 3 = 0. The stale copy of message 0 then arrives with sequence number 0 and is accepted as message 3: `output = <<0, 1, 2, 0>>`. With a FIFO channel, the stale copy would have arrived first, while the receiver expected message 1, and been discarded. The window W = 2 ≤ M − 1 is correct on a FIFO channel, so GBN, like ABP, depends on the FIFO assumption. With `N = 3`, the same run is caught by `TypeOK` instead, because the stale copy would be a fourth message.

## Liveness

### `abp-no-fairness`

| | |
| --- | --- |
| **Files** | `tla/ABP.tla` , `tla/variants/ABP_NoFairness.cfg` |
| **Change** | The configuration uses `INIT Init` and `NEXT Next` instead of `SPECIFICATION Spec`, so there are no fairness conditions |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Liveness` |
| **Length** | 7 states, then stuttering forever |

**What it shows:** messages 0 and 1 are sent, delivered and acknowledged. Then nothing happens: the behaviour stutters forever, even though `SendData` is enabled for message 2. Without fairness, the specification allows the system to stop, so liveness requires a fairness assumption. The premise of `Liveness` (duplication eventually stops) holds trivially here, since nothing happens at all.

### `abp-unlimited-duplication`

| | |
| --- | --- |
| **Files** | `tla/variants/ABP_UnlimitedDup.tla`, `tla/variants/ABP_UnlimitedDup.cfg` |
| **Change** | `ABP_UnlimitedDup.tla` extends `ABP.tla` with `NaiveLiveness == <>(output = Input)`: liveness without the premise that duplication eventually stops. The specification keeps its fairness conditions |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `NaiveLiveness` |
| **Length** | 13 states, then a loop back to state 9 |

**What it shows:** after messages 0 and 1 are delivered, stale copies of message 1 stay in the data channel. In every round of the loop, the receiver takes a stale copy, discards it and acks it; the sender sends message 2 and ignores the stale ack; the network loses message 2 and duplicates the remaining stale copy of message 1. All three protocol actions fire infinitely often, so the fairness conditions hold, yet message 2 is never delivered. Fairness on actions is not fairness on messages: with unlimited loss and duplication, the network can keep the channel full of stale copies forever. The `Liveness` property in `ABP.tla` therefore assumes that duplication happens only finitely often.

### `gbn-lose-expected`

| | |
| --- | --- |
| **Files** | `tla/variants/GBN_LoseExpected.tla`, `tla/variants/GBN_LoseExpected.cfg` |
| **Change** | `GBN_LoseExpected.tla` extends `GBN.tla` with `LivenessWithoutLoseExpected`: liveness whose premise is only that duplication eventually stops, as in ABP, without assumption 13 (the expected message is eventually not lost). The specification keeps its fairness conditions |
| **Constants** | `N = 3`, `M = 3`, `W = 2`, `CHAN_CAPACITY = 2` |
| **Violated** | `LivenessWithoutLoseExpected` |
| **Length** | 8 states, then a loop back to state 4 |

**What it shows:** message 0 is delivered and acknowledged, so `base = expected = 1`. In every round of the loop, the sender sends messages 1 and 2, the network loses message 1, the receiver discards message 2 and acks 1 again, and the sender takes that ack without moving its window. `Send(base)`, `ReceiveData` and `ReceiveAck` all fire infinitely often and nothing is duplicated, so the premise and the fairness conditions hold, yet message 1 is never delivered. Unlike ABP, GBN can keep the receiver busy with later messages while the expected one is always lost, so its liveness property also assumes that the expected message is eventually not lost.

## Removed trace

An earlier trace, `abp-receiver-blocked-by-full-ack-channel`, came from a previous version of `ReceiveData` in which the receiver could only receive when the ack channel had room. The network kept the ack channel full, so strong fairness could never force `ReceiveData`. This led to the current model, where an ack is dropped when the ack channel is full (assumption 17 in the main README). The trace was removed because it does not apply to the current specification.