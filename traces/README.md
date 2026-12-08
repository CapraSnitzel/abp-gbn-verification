# Counterexample traces

This folder holds counterexample traces found by TLC. Most of them come from deliberately modified versions of the specifications in `../tla/`. Each entry below says what was changed to produce the trace, which property failed, and what the trace shows.

The specifications in `../tla/` are the correct versions. To reproduce a trace, apply the listed change to a copy of the spec and run TLC with the listed constants.

## Traces

### `receiver-without-bit-check.tlc`

| | |
| --- | --- |
| **Spec** | `tla/ABP.tla` |
| **Change** | In `ReceiveData`, the condition `m.mbit = rbit` replaced by `TRUE`, so the receiver accepts every message |
| **Constants** | `N = 3`, `CHAN_CAPACITY = 2` |
| **Violated** | `Safety` |
| **Length** | 5 states |

**What it shows:** the sender sends message 0 twice (a retransmission), and the receiver delivers both copies, so `output = <<0, 0>>` instead of a prefix of `<<0, 1, 2>>`. No loss or duplication action is involved: retransmission alone creates duplicates. The receiver's bit check is therefore necessary even on a channel that never duplicates messages.