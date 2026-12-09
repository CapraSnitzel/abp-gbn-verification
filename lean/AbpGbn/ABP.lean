namespace ABP

structure DataMsg where
  data : Nat
  mbit: Nat
  deriving Repr, DecidableEq

structure AckMsg where
  data : Nat
  abit : Nat
  deriving Repr, DecidableEq

structure State where
  sbit : Nat
  rbit : Nat
  idx : Nat
  dataChan : List DataMsg
  ackChan : List AckMsg
  output : List Nat
  deriving Repr, DecidableEq

def input (n: Nat) : List Nat := List.range n

def init : State := {sbit := 0, rbit := 0, idx := 0, dataChan := [], ackChan := [], output := []}

inductive Step (n: Nat) : State → State → Prop where
  | sendData (s: State) (h : s.idx < n):
      Step n s { s with dataChan := s.dataChan ++ [{ data := s.idx, mbit := s.sbit }] }
  | receiveAckOld (s: State) (a: AckMsg) (rest: List AckMsg) (h : s.ackChan = a :: rest ∧ a.abit ≠ s.sbit) :
      Step n s {s with ackChan := rest}
  | receiveAckNew (s: State) (a: AckMsg) (rest: List AckMsg) (h : s.ackChan = a :: rest ∧ a.abit = s.sbit) :
      Step n s {s with sbit := (s.sbit + 1) % 2, idx := s.idx + 1, ackChan := rest}
  | receiveDataOld (s: State) (a: DataMsg) (rest: List DataMsg) (h : s.dataChan = a :: rest ∧ a.mbit ≠ s.rbit) :
      Step n s {s with dataChan := rest, ackChan := s.ackChan ++ [{ data := a.data, abit := a.mbit }]}
  | receiveDataNew (s: State) (a: DataMsg) (rest: List DataMsg) (h : s.dataChan = a :: rest ∧ a.mbit = s.rbit) :
      Step n s {s with output := s.output ++ [a.data], rbit := (s.rbit + 1) % 2, dataChan := rest, ackChan := s.ackChan ++ [{ data := a.data, abit := a.mbit }]}
  | loseData (s: State) (i: Nat) (hi : i < s.dataChan.length) :
      Step n s {s with dataChan := s.dataChan.take i ++ s.dataChan.drop (i + 1)}
  | loseAck (s: State) (i: Nat) (hi : i < s.ackChan.length) :
      Step n s {s with ackChan := s.ackChan.take i ++ s.ackChan.drop (i + 1)}
  | duplicateData (s: State) (i: Nat) (hi: i < s.dataChan.length) :
      Step n s {s with dataChan := s.dataChan.take i ++ [s.dataChan[i]] ++ s.dataChan.drop i}
  | duplicateAck (s: State) (i: Nat) (hi: i < s.ackChan.length) :
      Step n s {s with ackChan := s.ackChan.take i ++ [s.ackChan[i]] ++ s.ackChan.drop i}

inductive Reachable (n: Nat) : State → Prop where
  | init : Reachable n init
  | step (s s' : State) : Reachable n s → Step n s s' → Reachable n s'

def Safe (n : Nat) (s : State) : Prop :=
  s.output <+: input n

theorem safety (n : Nat) (s : State) (h : Reachable n s) : Safe n s := by
  sorry

end ABP
