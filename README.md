# abp-gbn-verification
 
Verification of the **Alternating Bit Protocol (ABP)** and **Go-Back-N (GBN)** with **TLA+** and **Lean 4**.
 
CS-550 Formal Verification, EPFL, final group project 2026–2027.
Team: _Richard Alexandru PETRE_, _Nail LARAQUI-HOUSSEINI_, _Adrian MARTINEZ GAO_
 
---
 
## Overview
 
ABP and GBN are sliding-window protocols for reliable, in-order delivery over a channel that loses and duplicates messages. ABP is the special case of GBN with sequence numbers modulo M = 2 and window size W = 1. GBN is correct only if W ≤ M − 1.
 
The project uses two complementary tools:
 
- **TLA+ / TLC** model-checks small configurations exhaustively. It checks safety and liveness, finds counterexamples for broken variants, and tests candidate invariants before they are proved.
- **Lean 4** proves safety for **all** reachable states, with no bound on channel size or number of messages, and for **all** valid window parameters.
 
## Repository structure
 
```
abp-gbn-verification/
├── README.md
├── tla/                              # TLA+ specifications and TLC configurations
│   ├── run_tlc.sh                    # runs TLC; finds tla2tools.jar automatically
│   ├── ABP_Inductive.cfg
│   ├── ABP_Inductive.tla             # inductive invariant check for ABP
│   ├── ABP.cfg
│   ├── ABP.tla
│   ├── GBN_Inductive.cfg
│   ├── GBN_Inductive.tla             # inductive invariant check for GBN
│   ├── GBN.cfg
│   ├── GBN.tla
│   ├── bounds/                       # larger configurations for scalability runs
│   │   ├── README.md
│   │   └── *.cfg
│   └── variants/                     # broken variants, expected to fail
│       ├── ABP_Reorder.tla           # ABP with a reordering data channel
│       ├── ABP_Reorder.cfg
│       ├── ABP_NoFairness.cfg        # ABP.tla without fairness
│       ├── ABP_UnlimitedDup.tla      # ABP liveness without finite duplication
│       ├── ABP_UnlimitedDup.cfg
│       ├── ABP_NoBitCheck.tla        # ABP whose receiver ignores the bit
│       ├── ABP_NoBitCheck.cfg
│       ├── GBN_Reorder.tla           # GBN with a reordering data channel
│       ├── GBN_Reorder.cfg
│       ├── GBN_LoseExpected.tla      # GBN liveness without eventual delivery of the expected message
│       ├── GBN_LoseExpected.cfg
│       └── GBN_WM.cfg                # GBN.tla with W = M
├── lean/                             # Lean 4 project (Lake, no Mathlib)
│   ├── lakefile.lean
│   ├── lake-manifest.json
│   ├── lean-toolchain
│   ├── AbpGbn.lean                   # root module, imports the files below
│   └── AbpGbn/
│       ├── ListLemmas.lean           # list lemmas shared by ABP and GBN
│       ├── ABP.lean
│       ├── ABPReorder.lean           # ABP with reordering: replays the TLC counterexample
│       ├── GBN.lean
│       └── GBNWindowEqModulus.lean   # GBN with W = M: replays the TLC counterexample
└── traces/                           # TLC counterexample traces
    ├── README.md
    ├── regenerate.sh                 # reruns every variant and rewrites the traces
    └── *.txt, *.tlc                  # readable trace, and the same trace in TLC's binary format
```
  
## Assumptions
 
Every result in this repository holds under the following assumptions. They are shared by the TLA+ and Lean models.
 
### Channel
 
1. **Loss:** any message on either channel may be lost at any time.
2. **Duplication:** any message may be duplicated; the copy appears next to the original.
3. **FIFO:** messages that are not lost arrive in the order they were sent.
4. **No corruption:** corrupted messages are detected by a checksum and dropped, so corruption is modelled as loss.
5. **Arbitrary delay:** a message may stay in the channel for any amount of time.
6. **Symmetric channels:** the data channel and the ack channel both satisfy 1–5.
 
### Protocol and environment
 
7. **Two parties, one direction:** one sender and one receiver; data flows one way and acks flow back.
8. **No crashes:** both parties run forever and never lose their state.
9. **Finite input:** the sender has a fixed list of N messages to deliver. In GBN, the sender may send any message in its window, in any order.
10. **Nondeterministic timeouts:** the sender may retransmit at any moment, which covers every timeout policy.
11. **Fairness (liveness only):** the protocol actions are strongly fair: an action that is enabled infinitely often eventually happens. These actions are receiving a data message, receiving an ack, and sending. For sending, ABP has fairness on sending its single message; GBN has it on sending the oldest unacknowledged message (`Send(base)`), which models the retransmission timeout. The network actions (loss and duplication) have no fairness.
12. **Finite duplication (liveness only):** the network duplicates messages only finitely often. Loss may continue forever. Without this assumption, the network can keep stale copies in the channel forever and starve the receiver (see `traces/`).
13. **Eventual delivery of the expected message (GBN liveness only):** the network eventually stops losing the message the receiver is waiting for. Other messages and acks may still be lost forever. Without this assumption, the network can lose every copy of the expected message while delivering later ones, which the receiver discards. ABP does not need it because it has only one message in flight.
14. **GBN parameters:** W ≥ 1, M ≥ 2, and W ≤ M − 1 for the correct protocol.
 
### Modelling
 
15. **Data independence:** message contents are represented by their index in the input.
16. **Ghost indices:** each message carries its true index for the proofs only; the protocol never reads it.
17. **Bounded channels in TLC:** each channel holds at most `CHAN_CAPACITY` messages. When the receiver sends an ack and the ack channel is full, the ack is dropped, which counts as a loss (assumption 1). The receiver never waits for the network.
18. **TLC bounds:** model-checking results hold for the bounds given in each `.cfg` file.
19. **Abstraction level:** we model the protocol logic, not real packets, headers or timers.
 
### Deliberately violated in broken variants
 
- FIFO (3) → reordering channel (`tla/variants/ABP_Reorder.tla`)
- FIFO (3) → reordering channel for GBN (`tla/variants/GBN_Reorder.tla`)
- Fairness (11) → liveness without fairness (`tla/variants/ABP_NoFairness.cfg`)
- Finite duplication (12) → liveness with unlimited duplication (`tla/variants/ABP_UnlimitedDup.tla`)
- Eventual delivery of the expected message (13) → GBN liveness without it (`tla/variants/GBN_LoseExpected.tla`)
- W ≤ M − 1 (14) → GBN with W = M (`tla/variants/GBN_WM.cfg`, replayed in Lean in `lean/AbpGbn/GBNWindowEqModulus.lean`)
 
## Properties
 
- **Safety:** the receiver's output is always a prefix of the sender's input (in order, no loss, no duplication). ABP and GBN use the same definition:
  `Len(output) <= N /\ output = SubSeq(Input, 1, Len(output))`
- **ABP inductive invariant `Inv`** (in `tla/ABP_Inductive.tla`): a strengthening of safety that every step preserves, which is what the Lean proof needs. Besides safety, it states that:
  - each bit equals its side's position modulo 2 (`sbit = idx % 2`, `rbit = Len(output) % 2`);
  - the receiver is at most one message ahead of the sender (`Len(output) \in {idx, idx + 1}`);
  - every message and ack in transit is for the current or the previous message, with the matching bit;
  - every data message in transit carries a valid input index (`data < N`). In TLA+ this follows from `TypeOK`; in Lean, `data : Nat` allows any number, so `Inv` states it explicitly;
  - an ack for the current message exists only once the receiver has delivered it;
  - once the receiver has delivered the current message, only copies of it remain in the data channel;
  - each channel is sorted by message index, old before new (this is where FIFO enters).
- **GBN inductive invariant `Inv`** (in `tla/GBN_Inductive.tla`): the same role for GBN. Besides safety, it states that:
  - the receiver has delivered exactly the messages before `expected` (`Len(output) = expected`);
  - the receiver is at most W messages ahead of the sender (`base <= expected <= base + W`);
  - every data message in transit has sequence number equal to its index modulo M, lies in the sender's window (`x < base + W`), and is at most W messages behind the receiver (`expected <= x + W`);
  - a data message ahead of another in the channel is less than W indices above it (`x < y + W`); this is where FIFO enters;
  - every ack in transit is for an index between `base` and `expected`, and acks are in non-decreasing order of index.

  An ack carries only an index modulo M; `AckIdx` recovers the true index from `base`, which is unambiguous because every ack is within W ≤ M − 1 of `base`.
- **Liveness:** every message is eventually delivered (TLC only), under the assumptions of the protocol:
  - ABP, if duplication eventually stops:
    `<>[][~(DuplicateData \/ DuplicateAck)]_vars => <>(output = Input)`
  - GBN, if duplication eventually stops and the expected message is eventually not lost:
    `<>[][~(DuplicateData \/ DuplicateAck \/ LoseExpected)]_vars => <>(output = Input)`
 
## Results
 
| Result | Tool | Status | Details |
| --- | --- | --- | --- |
| ABP safety | TLC | ☑ | N = 3, capacity 2: 93 distinct states, diameter 14, no deadlock |
| ABP liveness | TLC | ☑ | N = 3, capacity 2; strong fairness on the protocol actions; assumes finitely many duplications |
| ABP inductive invariant `Inv` | TLC | ☑ | Checked from every state satisfying `Inv`. N = 3, capacity 2: exactly 93 states satisfy `Inv`, the same as the reachable states. N = 4, capacity 3: 276 states satisfy `Inv`, again exactly the reachable states (24 minutes, see [`tla/bounds/README.md`](tla/bounds/README.md)) |
| GBN safety (W = M − 1) | TLC | ☑ | N = 3, M = 3, W = 2, capacity 2: 408 distinct states, diameter 14, no deadlock |
| GBN liveness | TLC | ☑ | N = 3, M = 3, W = 2, capacity 2; strong fairness on `Send(base)`, `ReceiveData` and `ReceiveAck`; assumes finitely many duplications and that the expected message is eventually not lost |
| GBN inductive invariant `Inv` | TLC | ☑ | Checked from every state satisfying `Inv`. N = 3, M = 3, W = 2, capacity 2: 410 states satisfy `Inv` (408 are reachable). Also passes with N = 4, M = 4, W = 3, capacity 3 (9,368 states). Fails with W = M, as expected |
| Counterexample: ABP with reordering | TLC | ☑ | N = 3, capacity 2: `Safety` violated after 8 states |
| Counterexample: ABP without fairness | TLC | ☑ | `variants/ABP_NoFairness.cfg`, N = 3, capacity 2: `Liveness` violated; after delivering messages 0 and 1, the system stops |
| Counterexample: ABP with unlimited duplication | TLC | ☑ | `variants/ABP_UnlimitedDup.tla`, N = 3, capacity 2: liveness without the finite-duplication premise is violated despite fairness; stale copies starve the receiver |
| Counterexample: GBN with W = M | TLC | ☑ | N = 3, M = 2, W = 2, capacity 2: `Safety` violated after 7 states; a stale message 0 is accepted as message 2 |
| Counterexample: GBN with reordering | TLC | ☑ | N = 4, M = 3, W = 2, capacity 2: `Safety` violated after 10 states; a stale message 0 is accepted as message 3 |
| Counterexample: GBN without eventual delivery of the expected message | TLC | ☑ | `variants/GBN_LoseExpected.tla`, N = 3, M = 3, W = 2, capacity 2: liveness with only the finite-duplication premise is violated despite fairness; the network loses every copy of the expected message 1, and the receiver discards message 2 |
| ABP safety, unbounded | Lean | ☑ | `ABP.safety` in `lean/AbpGbn/ABP.lean`: every reachable state is safe, for every N, with unbounded channels. Proved through the inductive invariant `Inv` (13 fields) |
| GBN safety, all M and W with 1 ≤ W ≤ M − 1 | Lean | ☑ | `GBN.safety` in `lean/AbpGbn/GBN.lean`: every reachable state is safe, for every N, with unbounded channels. Proved through the inductive invariant `Inv` (12 fields) |
| Counterexample replayed: ABP with reordering | Lean | ☑ | `ABPReorder.reorder_unsafe` in `lean/AbpGbn/ABPReorder.lean`: with reordering, an unsafe state is reachable for every N ≥ 2. Replays `traces/abp-reordering.txt` step by step |
| Counterexample replayed: GBN with W = M | Lean | ☑ | `GBNWindowEqModulus.window_eq_modulus_unsafe` in `lean/AbpGbn/GBNWindowEqModulus.lean`: with M = W = 2, an unsafe state is reachable in the unchanged GBN model for every N ≥ 2, so `W < M` in `GBN.safety` is necessary. Replays `traces/gbn-window-equals-modulus.txt` step by step |
 
Sanity check: removing the receiver's bit check (`tla/variants/ABP_NoBitCheck.tla`) violates `Safety`, even without network duplication, because retransmission alone creates duplicates. All counterexample traces are documented in [`traces/README.md`](traces/README.md).
 
Larger configurations for ABP (up to N = 10, capacity 6) also pass; see [`tla/bounds/README.md`](tla/bounds/README.md).
 
## Building and checking
 
### Requirements
 
- Java 11 or later and the TLA+ tools (`tla2tools.jar`). The TLA+ VS Code extension includes `tla2tools.jar`.
- [`elan`](https://github.com/leanprover/elan), which installs the Lean version pinned in `lean/lean-toolchain` (`leanprover/lean4:v4.34.1`, the course toolchain)
 
### TLA+
 
With the VS Code extension: open a `.tla` file and run **TLA+: Check model with TLC**; the extension uses the `.cfg` file with the same name in the same folder. Run the variants from the command line instead: `variants/ABP_NoFairness.cfg` and `variants/GBN_WM.cfg` check the unchanged `ABP.tla` and `GBN.tla`, so they have no matching spec in `variants/`, and `variants/ABP_UnlimitedDup.tla` and `variants/GBN_LoseExpected.tla` extend `ABP.tla` and `GBN.tla`, which the extension does not find from `variants/`.
 
From the command line, use `tla/run_tlc.sh` (macOS and Linux). It runs TLC with all CPU cores, finds `tla2tools.jar` in the TLA+ VS Code extension, and works from any folder of the repository. Spec and configuration paths are relative to `tla/`:
 
```sh
./tla/run_tlc.sh -config ABP.cfg ABP.tla
./tla/run_tlc.sh -config GBN.cfg GBN.tla
./tla/run_tlc.sh -config variants/ABP_Reorder.cfg variants/ABP_Reorder.tla
./tla/run_tlc.sh -config variants/ABP_NoFairness.cfg ABP.tla
./tla/run_tlc.sh -config variants/ABP_UnlimitedDup.cfg variants/ABP_UnlimitedDup.tla
./tla/run_tlc.sh -config variants/ABP_NoBitCheck.cfg variants/ABP_NoBitCheck.tla
./tla/run_tlc.sh -config variants/GBN_WM.cfg GBN.tla
./tla/run_tlc.sh -config variants/GBN_Reorder.cfg variants/GBN_Reorder.tla
./tla/run_tlc.sh -config variants/GBN_LoseExpected.cfg variants/GBN_LoseExpected.tla
```

To rerun every variant and rewrite the saved traces in `traces/`, run `bash traces/regenerate.sh`.
 
If the script cannot find `tla2tools.jar` (for example, without the VS Code extension), download it from the [TLA+ releases](https://github.com/tlaplus/tlaplus/releases) and point to it:
 
```sh
export TLA2TOOLS=/path/to/tla2tools.jar
```
 
On the first use after cloning, make the script executable with `chmod +x tla/run_tlc.sh` if needed. On Windows, run TLC directly: `java -cp path\to\tla2tools.jar tlc2.TLC -workers auto -config ABP.cfg ABP.tla` from the `tla` folder.
 
Each `.cfg` file lists the constants (bounds) and the properties being checked. `ABP.tla` and `GBN.tla` are expected to pass; the files in `variants/` are expected to violate the property named in the Results table.
 
**Inductiveness check.** `ABP_Inductive.tla` extends `ABP.tla` with the invariant `Inv` and an initial predicate `IndInit` that ranges over *every* state of bounded size satisfying `Inv`, not just the protocol's initial state. Checking `Inv` from there shows that every step preserves it:
 
```sh
./tla/run_tlc.sh -config ABP_Inductive.cfg ABP_Inductive.tla
./tla/run_tlc.sh -config GBN_Inductive.cfg GBN_Inductive.tla
```
 
In VS Code, open `ABP_Inductive.tla` or `GBN_Inductive.tla` and run **TLA+: Check model with TLC**; the extension picks up the matching `.cfg` file automatically.
 
**Larger bounds.** The configurations in `tla/bounds/` check ABP with larger constants. Commands and results are in [`tla/bounds/README.md`](tla/bounds/README.md).

### Lean
 
```sh
cd lean
lake build
```
 
A successful `lake build` means every theorem is checked by Lean. To confirm that no proof is left unfinished:
 
```sh
grep -rn "sorry" AbpGbn
```
 
This should print nothing.