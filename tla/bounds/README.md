# Larger bounds

These configurations check the ABP specification (`tla/ABP.tla`) and its inductive invariant (`tla/ABP_Inductive.tla`) with larger constants than the reference configurations in `tla/`. All of them pass.

## Running

From anywhere in the repository:

```sh
./tla/run_tlc.sh -config bounds/ABP_N5_C2.cfg ABP.tla
./tla/run_tlc.sh -config bounds/ABP_N3_C3.cfg ABP.tla
./tla/run_tlc.sh -config bounds/ABP_N3_C4.cfg ABP.tla
./tla/run_tlc.sh -config bounds/ABP_N4_C3.cfg ABP.tla
./tla/run_tlc.sh -config bounds/ABP_N10_C6.cfg ABP.tla
./tla/run_tlc.sh -config bounds/ABP_Inductive_N4_C2.cfg ABP_Inductive.tla   # about 20 seconds
./tla/run_tlc.sh -config bounds/ABP_Inductive_N4_C3.cfg ABP_Inductive.tla   # about 25 minutes
```

File names give the constants: `ABP_N5_C2.cfg` sets N = 5 and `CHAN_CAPACITY` = 2. The `ABP_*` configurations check `Safety` and `Liveness`; `ABP_Inductive_*` checks that `Inv` is inductive.

## Results

| Configuration | Check | Distinct states | Diameter | Time |
| --- | --- | --- | --- | --- |
| N = 3, capacity 2 (`../ABP.cfg`, reference) | Safety, liveness | 93 | 14 | < 1 s |
| N = 5, capacity 2 | Safety, liveness | 165 | 20 | < 1 s |
| N = 3, capacity 3 | Safety, liveness | 196 | 16 | < 1 s |
| N = 3, capacity 4 | Safety, liveness | 355 | 18 | < 1 s |
| N = 4, capacity 3 | Safety, liveness | 276 | 19 | < 1 s |
| N = 10, capacity 6 | Safety, liveness | 3,633 | 43 | ~1 s |
| N = 3, capacity 2 (`../ABP_Inductive.cfg`, reference) | Inductive invariant `Inv` | 93 satisfy `Inv` | – | 1 s |
| N = 4, capacity 2 | Inductive invariant `Inv` | 129 satisfy `Inv` | – | 20 s |
| N = 4, capacity 3 | Inductive invariant `Inv` | 276 satisfy `Inv` | – | 23 min 55 s |

Times are on an 8-core laptop.

## Observations

- **Checking reachable states stays fast.** The state space grows linearly with N and polynomially with the channel capacity, because every channel holds only copies of two consecutive messages, sorted by index.
- **The inductiveness check is the bottleneck.** `IndInit` first enumerates every bounded state (about 2.3 billion for N = 4, capacity 3) and then keeps those that satisfy `Inv`. Its cost grows roughly like (2N)^(2 × capacity), since both channels range over all bounded sequences.
- **`Inv` matches the reachable states exactly.** For N = 3, capacity 2 (93 states), N = 4, capacity 2 (129 states) and N = 4, capacity 3 (276 states), the states satisfying `Inv` are exactly the reachable ones.