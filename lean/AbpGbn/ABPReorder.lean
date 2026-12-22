import AbpGbn.ABP

open ABP

namespace ABPReorder

inductive StepR (n : Nat) : State → State → Prop where
  | step (s s' : State) (h : Step n s s') : StepR n s s'
  | receiveDataAtOld (s : State) (i : Nat) (hi : i < s.dataChan.length) (h : s.dataChan[i].mbit ≠ s.rbit) :
      StepR n s { s with
        dataChan := s.dataChan.eraseIdx i,
        ackChan := s.ackChan ++ [{ data := s.dataChan[i].data, abit := s.dataChan[i].mbit }]
      }
  | receiveDataAtNew (s : State) (i : Nat) (hi : i < s.dataChan.length) (h : s.dataChan[i].mbit = s.rbit) :
      StepR n s { s with
        output := s.output ++ [s.dataChan[i].data],
        rbit := (s.rbit + 1) % 2,
        dataChan := s.dataChan.eraseIdx i,
        ackChan := s.ackChan ++ [{ data := s.dataChan[i].data, abit := s.dataChan[i].mbit }]
      }

inductive ReachableR (n: Nat) : State → Prop where
  | init : ReachableR n init
  | step (s s' : State) : ReachableR n s → StepR n s s' → ReachableR n s'

def state_1 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [],
    ackChan := [],
    output := []
  }

def state_2 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [],
    output := []
  }

def state_3 : State := {
    sbit := 0,
    rbit := 0,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}, {data := 0, mbit := 0}],
    ackChan := [],
    output := []
  }

def state_4 : State := {
    sbit := 0,
    rbit := 1,
    idx := 0,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [{data := 0, abit := 0}],
    output := [0]
  }

def state_5 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [],
    output := [0]
  }

def state_6 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}, {data := 1, mbit := 1}],
    ackChan := [],
    output := [0]
  }

def state_7 : State := {
    sbit := 1,
    rbit := 0,
    idx := 1,
    dataChan := [{data := 0, mbit := 0}],
    ackChan := [{data := 1, abit := 1}],
    output := [0, 1]
  }

def state_8 : State := {
    sbit := 1,
    rbit := 1,
    idx := 1,
    dataChan := [],
    ackChan := [{data := 1, abit := 1}, {data := 0, abit := 0}],
    output := [0, 1, 0]
  }

theorem reach_1 (n : Nat) : ReachableR n state_1 := by
  exact ReachableR.init

theorem reach_2 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_2 := by
  exact ReachableR.step state_1 state_2 (reach_1 n) (StepR.step state_1 state_2 (Step.sendData state_1 (by simp [state_1]; omega)))

theorem reach_3 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_3 := by
  exact ReachableR.step state_2 state_3 (reach_2 n hn) (StepR.step state_2 state_3 (Step.sendData state_2 (by simp [state_2]; omega)))

theorem reach_4 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_4 := by
  exact ReachableR.step state_3 state_4 (reach_3 n hn) (StepR.receiveDataAtNew state_3 0 (by simp [state_3]) (by simp [state_3]))

theorem reach_5 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_5 := by
  exact ReachableR.step state_4 state_5 (reach_4 n hn) (StepR.step state_4 state_5 (Step.receiveAckNew state_4 { data := 0, abit := 0 } [] (by simp [state_4])))

theorem reach_6 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_6 := by
  exact ReachableR.step state_5 state_6 (reach_5 n hn) (StepR.step state_5 state_6 (Step.sendData state_5 (by simp [state_5]; omega)))

theorem reach_7 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_7 := by
  exact ReachableR.step state_6 state_7 (reach_6 n hn) (StepR.receiveDataAtNew state_6 1 (by simp [state_6]) (by simp [state_6]))

theorem reach_8 (n : Nat) (hn : 2 ≤ n) : ReachableR n state_8 := by
  exact ReachableR.step state_7 state_8 (reach_7 n hn) (StepR.receiveDataAtNew state_7 0 (by simp [state_7]) (by simp [state_7]))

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

theorem reorder_unsafe (n : Nat) (hn : 2 ≤ n) :
    ∃ s : State, ReachableR n s ∧ ¬ Safe n s := by
  exact ⟨state_8, reach_8 n hn, unsafe_8 n hn⟩

end ABPReorder
