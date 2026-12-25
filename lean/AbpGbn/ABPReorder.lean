import AbpGbn.ABP

open ABP

/-!
# ABP with reordering

Replay of the TLC counterexample `traces/abp-reordering.txt`: if the receiver may
take a data message at any position, ABP is unsafe for every `n ≥ 2`.
-/

namespace ABPReorder

/-- The steps of ABP, plus receiving a data message at any position. -/
inductive StepR (n : Nat) : State → State → Prop where
  /-- Any step of ABP. -/
  | step (s s' : State) (h : Step n s s') : StepR n s s'
  /-- Receive an old copy at position `i`, discard it and ack it again. -/
  | receiveDataAtOld (s : State) (i : Nat) (hi : i < s.dataChan.length) (h : s.dataChan[i].mbit ≠ s.rbit) :
      StepR n s { s with
        dataChan := s.dataChan.eraseIdx i,
        ackChan := s.ackChan ++ [{ data := s.dataChan[i].data, abit := s.dataChan[i].mbit }]
      }
  /-- Receive the message at position `i` with the expected bit, deliver it and ack it. -/
  | receiveDataAtNew (s : State) (i : Nat) (hi : i < s.dataChan.length) (h : s.dataChan[i].mbit = s.rbit) :
      StepR n s { s with
        output := s.output ++ [s.dataChan[i].data],
        rbit := (s.rbit + 1) % 2,
        dataChan := s.dataChan.eraseIdx i,
        ackChan := s.ackChan ++ [{ data := s.dataChan[i].data, abit := s.dataChan[i].mbit }]
      }

/-- States reachable from `init` with `StepR`. -/
inductive ReachableR (n: Nat) : State → Prop where
  | init : ReachableR n init
  | step (s s' : State) : ReachableR n s → StepR n s s' → ReachableR n s'

/-- State 1: Initial state. -/
def state_1 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [],
    ackChan := [],
    output := []
  }

/-- State 2: Message 0 sent. -/
def state_2 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [],
    output := []
  }

/-- State 3: Message 0 sent again. -/
def state_3 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}, {data := 0, mbit := 0}],
    ackChan := [],
    output := []
  }

/-- State 4: Message 0 delivered; a copy stays in the channel. -/
def state_4 : State := {
    sbit := 0,
    rbit := 1,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [{data := 0, abit := 0}],
    output := [0]
  }

/-- State 5: Ack for 0 received; the sender moves to message 1. -/
def state_5 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [],
    output := [0]
  }

/-- State 6: Message 1 sent, behind the old copy of 0. -/
def state_6 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}, {data := 1, mbit := 1}],
    ackChan := [],
    output := [0]
  }

/-- State 7: Message 1 delivered before the old copy of 0. -/
def state_7 : State := {
    sbit := 1,
    rbit := 0,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [{data := 1, abit := 1}],
    output := [0, 1]
  }

/-- State 8: The old copy of 0 is delivered again. -/
def state_8 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [],
    ackChan := [{data := 1, abit := 1}, {data := 0, abit := 0}],
    output := [0, 1, 0]
  }

/-- `state_1` is reachable. -/
theorem reach_1 (n : Nat) : ReachableR n state_1 := by
  exact ReachableR.init

/-- `state_2` is reachable. -/
theorem reach_2 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_2 := by
  exact ReachableR.step state_1 state_2 (reach_1 n) (StepR.step state_1 state_2 (Step.sendData state_1 (by simp [state_1]; omega)))

/-- `state_3` is reachable. -/
theorem reach_3 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_3 := by
  exact ReachableR.step state_2 state_3 (reach_2 n hn) (StepR.step state_2 state_3 (Step.sendData state_2 (by simp [state_2]; omega)))

/-- `state_4` is reachable. -/
theorem reach_4 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_4 := by
  exact ReachableR.step state_3 state_4 (reach_3 n hn) (StepR.receiveDataAtNew state_3 0 (by simp [state_3]) (by simp [state_3]))

/-- `state_5` is reachable. -/
theorem reach_5 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_5 := by
  exact ReachableR.step state_4 state_5 (reach_4 n hn) (StepR.step state_4 state_5 (Step.receiveAckNew state_4 { data := 0, abit := 0 } [] (by simp [state_4])))

/-- `state_6` is reachable. -/
theorem reach_6 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_6 := by
  exact ReachableR.step state_5 state_6 (reach_5 n hn) (StepR.step state_5 state_6 (Step.sendData state_5 (by simp [state_5]; omega)))

/-- `state_7` is reachable. This step needs reordering. -/
theorem reach_7 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_7 := by
  exact ReachableR.step state_6 state_7 (reach_6 n hn) (StepR.receiveDataAtNew state_6 1 (by simp [state_6]) (by simp [state_6]))

/-- `state_8` is reachable. -/
theorem reach_8 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_8 := by
  exact ReachableR.step state_7 state_8 (reach_7 n hn) (StepR.receiveDataAtNew state_7 0 (by simp [state_7]) (by simp [state_7]))

/-- `state_8` is unsafe: `[0, 1, 0]` is not a prefix of the input. -/
theorem unsafe_8 (n : Nat) (hn : 2 ≤ n) : ¬ Safe n state_8 := by
  simp only [Safe, input, state_8]
  intro hp
  rw [List.prefix_iff_eq_take, List.take_range] at hp
  simp [List.length] at hp
  by_cases h3 : 3 ≤ n
  · rw [Nat.min_eq_left h3] at hp
    revert hp
    decide
  · have h2 : n = 2 := by omega
    subst h2
    revert hp
    decide

/-- With reordering, ABP is unsafe for every `n ≥ 2`. -/
theorem reorder_unsafe (n : Nat) (hn : 2 ≤ n) :
    ∃ s : State, ReachableR n s ∧ ¬ Safe n s := by
  exact ⟨state_8, reach_8 n hn, unsafe_8 n hn⟩

end ABPReorder
