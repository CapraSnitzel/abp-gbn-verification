import AbpGbn.GBN

open GBN

/-!
# GBN with W = M: replay of the TLC counterexample

`GBN.safety` needs `W < M`. This file shows that the condition is necessary:
with `M = 2` and `W = 2`, an unsafe state is reachable in the unchanged GBN
model, for every number of messages `n ≥ 2`.

The six steps replay `traces/gbn-window-equals-modulus.txt` (from
`tla/variants/GBN_WM.cfg`) one by one: the sender sends messages 0 and 1,
the receiver accepts 0, the sender resends 0, the receiver accepts 1 and now
expects message 2, whose sequence number is `2 % 2 = 0`; the stale copy of
message 0 has the same sequence number and is accepted as message 2.

The data channel and the output match TLC's states exactly. The ack channel
differs only in the last state: Lean's channels are unbounded, so the ack sent
in the last step is kept, while in TLC the full ack channel drops it.
-/

namespace GBNWindowEqModulus

/-- Sequence numbers modulo 2. -/
abbrev M : Nat := 2

/-- Window size 2, equal to `M`: one more than `GBN.safety` allows. -/
abbrev W : Nat := 2

/-- State 1: the initial state. -/
def state_1 : State := init

/-- State 2: the sender has sent message 0, with sequence number 0. -/
def state_2 : State := {
  base := 0,
  expected := 0,
  dataChan := [{ data := 0, seq := 0 }],
  ackChan := [],
  output := []
}

/-- State 3: the sender has also sent message 1, with sequence number 1. -/
def state_3 : State := {
  base := 0,
  expected := 0,
  dataChan := [{ data := 0, seq := 0}, { data := 1, seq := 1 }],
  ackChan := [],
  output := []
}

/-- State 4: the receiver has accepted message 0 and acks index 1. -/
def state_4 : State := {
    base := 0,
    expected := 1,
    dataChan := [{ data := 1, seq := 1 }],
    ackChan := [{ seq := 1, idx := 1 }],
    output := [0]
  }

/-- State 5: before any ack arrives, the sender resends message 0. -/
def state_5 : State := {
    base := 0,
    expected := 1,
    dataChan := [{ data := 1, seq := 1 }, { data := 0, seq := 0 }],
    ackChan := [{ seq := 1, idx := 1 }],
    output := [0]
  }

/-- State 6: the receiver has accepted message 1 and now expects message 2,
whose sequence number is `2 % 2 = 0`. The stale copy of message 0 is next. -/
def state_6 : State := {
    base := 0,
    expected := 2,
    dataChan := [{ data := 0, seq := 0 }],
    ackChan := [{ seq := 1, idx := 1 }, { seq := 0, idx := 2 }],
    output := [0, 1]
  }

/-- State 7: the stale copy of message 0 has sequence number 0, which matches,
so the receiver accepts it as message 2. The output is no longer a prefix of
the input. -/
def state_7 : State := {
    base := 0,
    expected := 3,
    dataChan := [],
    ackChan := [{ seq := 1, idx := 1 }, { seq := 0, idx := 2 }, { seq := 1, idx := 3 }],
    output := [0, 1, 0]
  }

/-- State 1 is reachable: it is the initial state. -/
theorem reach_1 (n : Nat) : Reachable n M W state_1 := by
  exact Reachable.init

/-- State 2 is reachable: `send` message 0 (it lies in the window `[0, 2)`). -/
theorem reach_2 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_2 := by
  exact Reachable.step state_1 state_2 (reach_1 n)
    (Step.send state_1 0 (by simp [state_1, init]) (by simp [state_1, init]) (by omega))

/-- State 3 is reachable: `send` message 1 (it lies in the window `[0, 2)`). -/
theorem reach_3 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_3 := by
  exact Reachable.step state_2 state_3 (reach_2 n hn)
    (Step.send state_2 1 (by simp [state_2]) (by simp [state_2]) (by omega))

/-- State 4 is reachable: `receiveDataNew` on message 0, whose sequence number
0 matches `expected % M = 0`. -/
theorem reach_4 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_4 := by
  exact Reachable.step state_3 state_4 (reach_3 n hn)
    (Step.receiveDataNew state_3 { data := 0, seq := 0 } [{ data := 1, seq := 1 }]
      (by simp [state_3]) (by simp [state_3]))

/-- State 5 is reachable: `send` message 0 again (still in the window, since
no ack has been received and `base = 0`). -/
theorem reach_5 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_5 := by
  exact Reachable.step state_4 state_5 (reach_4 n hn)
    (Step.send state_4 0 (by simp [state_4]) (by simp [state_4]) (by omega))

/-- State 6 is reachable: `receiveDataNew` on message 1, whose sequence number
1 matches `expected % M = 1`. -/
theorem reach_6 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_6 := by
  exact Reachable.step state_5 state_6 (reach_5 n hn)
    (Step.receiveDataNew state_5 { data := 1, seq := 1 } [{ data := 0, seq := 0 }]
      (by simp [state_5]) (by simp [state_5]))

/-- State 7 is reachable: `receiveDataNew` on the stale copy of message 0,
whose sequence number 0 matches `expected % M = 2 % 2 = 0`. -/
theorem reach_7 (n : Nat) (hn : 2 ≤ n) : Reachable n M W state_7 := by
  exact Reachable.step state_6 state_7 (reach_6 n hn)
    (Step.receiveDataNew state_6 { data := 0, seq := 0 } []
      (by simp [state_6]) (by simp [state_6]))

/-- State 7 is unsafe: its output `[0, 1, 0]` is not a prefix of
`input n = [0, 1, ..., n - 1]`, for any `n ≥ 2`. -/
theorem unsafe_7 (n : Nat) (hn : 2 ≤ n) : ¬ Safe n state_7 := by
  simp only [Safe, input, state_7]
  intro hp
  rw [List.prefix_iff_eq_take, List.take_range] at hp
  simp [List.length] at hp
  by_cases h3: 3 ≤ n
  · rw [Nat.min_eq_left h3] at hp
    revert hp
    decide
  · have h2 : n = 2 := by omega
    subst h2
    revert hp
    decide

/-- **GBN with W = M is unsafe:** with `M = 2` and `W = 2`, an unsafe state is
reachable for every number of messages `n ≥ 2`. So the hypothesis `W < M` of
`GBN.safety` cannot be dropped. -/
theorem window_eq_modulus_unsafe (n : Nat) (hn : 2 ≤ n) :
  ∃ s : State, Reachable n M W s ∧ ¬ Safe n s := by
  exact ⟨state_7, reach_7 n hn, unsafe_7 n hn⟩

end GBNWindowEqModulus
