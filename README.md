# abp-gbn-verification

Verification of the **Alternating Bit Protocol (ABP)** and **Go-Back-N (GBN)** with **TLA+** and **Lean 4**.

CS-550 Formal Verification, EPFL, final group project 2026–2027.
Team: _[Name 1]_, _[Name 2]_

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
├── tla/                  # TLA+ specifications and TLC configurations
│   ├── ABP.tla
│   ├── ABP.cfg
│   ├── GBN.tla
│   ├── GBN.cfg
│   └── variants/         # broken variants (reordering, W = M, no fairness)
├── lean/                 # Lean 4 project (Lake + Mathlib)
│   ├── lakefile.lean
│   ├── lean-toolchain
│   └── AbpGbn/
│       ├── ABP.lean
│       └── GBN.lean
└── traces/               # saved TLC counterexample traces
```

_The file layout is a plan and will be updated as the project evolves._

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
9. **Finite input:** the sender has a fixed list of N messages to deliver.
10. **Nondeterministic timeouts:** the sender may retransmit at any moment, which covers every timeout policy.
11. **Fairness (liveness only):** a message retransmitted infinitely often is eventually received.
12. **GBN parameters:** W ≥ 1, M ≥ 2, and W ≤ M − 1 for the correct protocol.

### Modelling

13. **Data independence:** message contents are represented by their index in the input.
14. **Ghost indices:** each message carries its true index for the proofs only; the protocol never reads it.
15. **TLC bounds:** model-checking results hold for the bounds given in each `.cfg` file.
16. **Abstraction level:** we model the protocol logic, not real packets, headers or timers.

### Deliberately violated in broken variants

- FIFO (3) → reordering channel
- W ≤ M − 1 (12) → GBN with W = M
- Fairness (11) → liveness without fairness

## Properties

- **Safety:** the receiver's output is always a prefix of the sender's input (in order, no loss, no duplication).
- **Liveness:** every message in the input is eventually delivered (TLC only, under fairness).

## Results

| Result | Tool | Status |
| --- | --- | --- |
| ABP safety | TLC | ☐ |
| ABP liveness | TLC | ☐ |
| GBN safety (W = M − 1) | TLC | ☐ |
| GBN liveness | TLC | ☐ |
| Counterexample: ABP with reordering | TLC | ☐ |
| Counterexample: GBN with W = M | TLC | ☐ |
| Counterexample: no fairness | TLC | ☐ |
| ABP safety, unbounded | Lean | ☐ |
| GBN safety, all M and W with W ≤ M − 1 | Lean | ☐ |
| Counterexamples replayed | Lean | ☐ |

## Building and checking

### Requirements

- Java 11 or later and the TLA+ tools (`tla2tools.jar`), or the TLA+ VS Code extension
- [`elan`](https://github.com/leanprover/elan) (installs the Lean version pinned in `lean/lean-toolchain`)

### TLA+

With the VS Code extension: open a `.tla` file and run **TLA+: Check model with TLC**.

From the command line:

```sh
cd tla
java -cp /path/to/tla2tools.jar tlc2.TLC -config ABP.cfg ABP.tla
java -cp /path/to/tla2tools.jar tlc2.TLC -config GBN.cfg GBN.tla
```

Each `.cfg` file lists the constants (bounds) and the properties being checked.

### Lean

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib (do this first, or the build takes hours)
lake build
```

A successful `lake build` means every theorem is checked by Lean. To confirm that no proof is left unfinished:

```sh
grep -rn "sorry" lean/AbpGbn
```

This should print nothing.

## References

- Bartlett, Scantlebury and Wilkinson, "A note on reliable full-duplex transmission over half-duplex links", CACM, 1969.
- Lamport, *Specifying Systems: The TLA+ Language and Tools*, Addison-Wesley, 2002.
- Avigad, de Moura, Kong and Ullrich, *Theorem Proving in Lean 4*.
- Kurose and Ross, *Computer Networking: A Top-Down Approach*, chapter 3.