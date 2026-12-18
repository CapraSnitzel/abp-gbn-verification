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

structure Inv (n : Nat) (s: State): Prop where
  data_lt : ∀ m ∈ s.dataChan, m.data < n
  out_prefix : Safe n s
  rbit_eq : s.rbit = s.output.length % 2
  sbit_eq : s.sbit = s.idx % 2
  out_len : s.output.length = s.idx ∨ s.output.length = (s.idx + 1)
  ack_cur_delivered : ∀ a ∈ s.ackChan, (a.data = s.idx) → (s.output.length = s.idx + 1)
  ack_bits : ∀ a ∈ s.ackChan, a.abit = a.data % 2
  ack_range : ∀ a ∈ s.ackChan, (a.data = s.idx - 1) ∨ (a.data = s.idx)
  data_bits : ∀ d ∈ s.dataChan, d.mbit = d.data % 2
  data_range : ∀ d ∈ s.dataChan, (d.data = s.idx - 1) ∨ (d.data = s.idx)
  ack_sorted : List.Pairwise (fun a b => a.data <= b.data) s.ackChan
  data_sorted : List.Pairwise (fun a b => a.data <= b.data) s.dataChan
  delivered_data_cur : (s.output.length = s.idx + 1) → (∀ d ∈ s.dataChan, d.data = s.idx)

theorem inv_init (n : Nat): Inv n init := by
  constructor
  all_goals simp [init, Safe]

theorem inv_sendData (n : Nat) (s : State) (hlt : s.idx < n) (h : Inv n s) :
    Inv n { s with dataChan := s.dataChan ++ [{ data := s.idx, mbit := s.sbit }] } := by
  exact { h with
    data_lt := by
      intro d h1
      simp at h1
      rcases h1 with h1 | h1
      · exact h.data_lt d h1
      · subst h1
        simp
        exact hlt
    data_bits := by
      intro d h1
      simp at h1
      rcases h1 with h2 | h2
      · exact h.data_bits d h2
      · subst h2
        simp only [h.sbit_eq]
    data_range := by
      intro d h1
      simp at h1
      rcases h1 with h2 | h2
      · exact h.data_range d h2
      · subst h2
        simp
    data_sorted := by
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact h.data_sorted
      · simp
      · intro a h1 b h2
        simp at h2
        subst h2
        simp
        have hr := h.data_range a h1
        omega
    delivered_data_cur := by
      intro h1 d h2
      simp at h2
      rcases h2 with h2 | h2
      · exact h.delivered_data_cur h1 d h2
      · subst h2
        simp
  }

theorem mem_of_lose {α : Type} {l : List α} {i : Nat} {x : α}
    (hx : x ∈ l.take i ++ l.drop (i + 1)) : x ∈ l := by
  grind

theorem sorted_of_lose {α : Type} {R : α → α → Prop} {l : List α} (i : Nat)
    (hp : l.Pairwise R) : (l.take i ++ l.drop (i + 1)).Pairwise R := by
  refine hp.sublist ?_
  conv => rhs; rw [← List.take_append_drop i l]
  apply List.Sublist.append
  · exact List.Sublist.refl _
  · rw [show List.drop (i + 1) l = List.drop 1 (List.drop i l) by simp [List.drop_drop]]
    apply List.drop_sublist

theorem inv_loseData (n : Nat) (s : State) (i : Nat) (h : Inv n s) :
    Inv n { s with dataChan := s.dataChan.take i ++ s.dataChan.drop (i + 1) } := by
  exact { h with
    data_lt := by
      intro d h1
      exact h.data_lt d (mem_of_lose h1)
    data_bits := by
      intro d h1
      exact h.data_bits d (mem_of_lose h1)
    data_range := by
      intro d h1
      exact h.data_range d (mem_of_lose h1)
    data_sorted := by
      apply sorted_of_lose
      exact h.data_sorted
    delivered_data_cur := by
      intro h1 d h2
      exact h.delivered_data_cur h1 d (mem_of_lose h2)
  }

theorem inv_loseAck (n : Nat) (s : State) (i : Nat) (h : Inv n s) :
    Inv n { s with ackChan := s.ackChan.take i ++ s.ackChan.drop (i + 1) } := by
  exact { h with
    ack_cur_delivered := by
      intro a h1
      exact h.ack_cur_delivered a (mem_of_lose h1)
    ack_bits := by
      intro a h1
      exact h.ack_bits a (mem_of_lose h1)
    ack_range := by
      intro a h1
      exact h.ack_range a (mem_of_lose h1)
    ack_sorted := by
      apply sorted_of_lose
      exact h.ack_sorted
  }

theorem mem_of_duplicate {α : Type} {l : List α} {i : Nat} {x : α} (hi: i < l.length)
    (hx : x ∈ l.take i ++ [l[i]] ++ l.drop i) : x ∈ l := by
  grind

theorem sorted_of_duplicate {α : Type} {R : α → α → Prop} {l : List α} (i : Nat)
    (hp: l.Pairwise R) (hi: i < l.length) (hrefl : ∀ a, R a a) : (l.take i ++ [l[i]]++ l.drop i).Pairwise R := by
  have hs := hp
  rw [← List.take_append_drop i l] at hs
  rw [List.pairwise_append] at hs
  obtain ⟨hA, hB, hAB⟩ := hs
  simp
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · grind
  · grind
  · intro a h1 b h2
    have htake : List.take (i + 1) l = List.take i l ++ [l[i]] := by simp
    rw [htake] at h1
    simp only [List.mem_append, List.mem_singleton] at h1
    rcases h1 with h1 | h1
    · grind
    · subst h1
      rw [List.drop_eq_getElem_cons hi] at h2 hB   -- Stage 2
      simp only [List.mem_cons] at h2
      rcases h2 with h2 | h2
      · grind
      · exact (List.pairwise_cons.mp hB).1 b h2

theorem inv_duplicateData (n : Nat) (s : State) (i : Nat)
  (hi : i < s.dataChan.length) (h : Inv n s) :
    Inv n {s with dataChan := s.dataChan.take i ++ [s.dataChan[i]] ++ s.dataChan.drop i} := by
  exact { h with
    data_lt := by
      intro d h1
      exact h.data_lt d (mem_of_duplicate hi h1)
    data_bits := by
      intro d h1
      exact h.data_bits d (mem_of_duplicate hi h1)
    data_range := by
      intro d h1
      exact h.data_range d (mem_of_duplicate hi h1)
    data_sorted := by
      apply sorted_of_duplicate
      · exact h.data_sorted
      · simp
    delivered_data_cur := by
      intro h1 d h2
      exact h.delivered_data_cur h1 d (mem_of_duplicate hi h2)
  }

theorem inv_duplicateAck (n : Nat) (s : State) (i : Nat)
  (hi : i < s.ackChan.length) (h : Inv n s) :
    Inv n {s with ackChan := s.ackChan.take i ++ [s.ackChan[i]] ++ s.ackChan.drop i} := by
  exact { h with
    ack_cur_delivered := by
      intro a h1
      exact h.ack_cur_delivered a (mem_of_duplicate hi h1)
    ack_bits := by
      intro a h1
      exact h.ack_bits a (mem_of_duplicate hi h1)
    ack_range := by
      intro a h1
      exact h.ack_range a (mem_of_duplicate hi h1)
    ack_sorted := by
      apply sorted_of_duplicate
      · exact h.ack_sorted
      · simp
  }

theorem mem_of_tail {α : Type} {l rest : List α} {a x : α}
    (hc : l = a :: rest) (hx : x ∈ rest) : x ∈ l := by
  grind

theorem sorted_of_tail {α : Type} {R : α → α → Prop} {l rest : List α} {a : α}
    (hc : l = a :: rest) (hp : l.Pairwise R) : rest.Pairwise R := by
  grind

theorem inv_receiveAckOld (n : Nat) (s : State) (a : AckMsg) (rest : List AckMsg)
    (hc : s.ackChan = a :: rest) (_hb : a.abit ≠ s.sbit) (h : Inv n s) :
    Inv n { s with ackChan := rest } := by
  exact { h with
    ack_cur_delivered := by
      intro ack h1
      exact h.ack_cur_delivered ack (mem_of_tail hc h1)
    ack_bits := by
      intro ack h1
      exact h.ack_bits ack (mem_of_tail hc h1)
    ack_range := by
      intro ack h1
      exact h.ack_range ack (mem_of_tail hc h1)
    ack_sorted := by
      apply sorted_of_tail
      · exact hc
      · exact h.ack_sorted
  }

theorem inv_receiveAckNew (n : Nat) (s : State) (a : AckMsg) (rest : List AckMsg)
    (hc : s.ackChan = a :: rest) (hb : a.abit = s.sbit) (h : Inv n s) :
    Inv n { s with sbit := (s.sbit + 1) % 2, idx := s.idx + 1, ackChan := rest } := by
  have ha_mem : a ∈ s.ackChan := by grind
  have ha_data : a.data = s.idx := by
    have h1 := h.ack_bits a ha_mem
    have h2 := h.ack_range a ha_mem
    have h3 := h.sbit_eq
    omega
  have hlen : s.output.length = s.idx + 1 := by
    have h1 := h.ack_cur_delivered a ha_mem ha_data
    exact h1
  exact { h with
    sbit_eq := by
      have h1 := h.sbit_eq
      simp
      omega
    out_len := by
      simp
      omega
    ack_cur_delivered := by
      intro ack h1 heq
      have h2 := h.ack_range ack (mem_of_tail hc h1)
      simp at heq
      omega
    ack_bits := by
      intro ack h1
      exact h.ack_bits ack (mem_of_tail hc h1)
    ack_range := by
      intro ack h1
      have h2 := h.ack_range ack (mem_of_tail hc h1)
      have h3 := h.ack_sorted
      rw [hc] at h3
      have h4 := (List.pairwise_cons.mp h3).1 ack h1
      simp
      omega
    data_range := by
      intro d h1
      simp
      have h2 := h.delivered_data_cur hlen d h1
      omega
    ack_sorted := by
      apply sorted_of_tail
      · exact hc
      · exact h.ack_sorted
    delivered_data_cur := by
      simp
      intro h1 d h2
      omega
  }

theorem inv_receiveDataOld (n : Nat) (s : State) (d : DataMsg) (rest : List DataMsg)
    (hc : s.dataChan = d :: rest) (hb : d.mbit ≠ s.rbit) (h : Inv n s) :
    Inv n { s with
      ackChan := s.ackChan ++ [{ data := d.data, abit := d.mbit }],
      dataChan := rest} := by
    have hd_mem : d ∈ s.dataChan := by grind
    have hkey : d.data = s.idx → s.output.length = s.idx + 1 := by
      intro h1
      have h2 := h.data_bits d hd_mem
      have h3 := h.rbit_eq
      have h4 := h.out_len
      omega
    exact { h with
      data_lt := by
        intro data h1
        exact h.data_lt data (mem_of_tail hc h1)
      ack_cur_delivered := by
        intro ack h1 h2
        simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact h.ack_cur_delivered ack h1 h2
        · subst h1
          exact hkey h2
      ack_bits := by
        intro ack h1
        simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact h.ack_bits ack h1
        · subst h1
          exact h.data_bits d hd_mem
      ack_range := by
        intro ack h1
        simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact h.ack_range ack h1
        · subst h1
          exact h.data_range d hd_mem
      data_bits := by
        intro data h1
        exact h.data_bits data (mem_of_tail hc h1)
      data_range := by
        intro data h1
        exact h.data_range data (mem_of_tail hc h1)
      ack_sorted := by
        rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · exact h.ack_sorted
        · simp
        · intro ack h1 ack2 h2
          simp at h2
          subst h2
          simp
          have hr := h.data_range d hd_mem
          by_cases hcases : ack.data = s.idx
          · have h_len := h.ack_cur_delivered ack h1 hcases
            have h_data := h.delivered_data_cur h_len d hd_mem
            omega
          · have h_range := h.ack_range ack h1
            omega
      data_sorted := by
        apply sorted_of_tail
        · exact hc
        · exact h.data_sorted
      delivered_data_cur := by
        intro h1 data h2
        exact h.delivered_data_cur h1 data (mem_of_tail hc h2)

    }

theorem inv_receiveDataNew (n : Nat) (s : State) (d : DataMsg) (rest : List DataMsg)
    (hc : s.dataChan = d :: rest) (hb : d.mbit = s.rbit) (h : Inv n s) :
    Inv n { s with
      output := s.output ++ [d.data],
      rbit := (s.rbit + 1) % 2,
      ackChan := s.ackChan ++ [{ data := d.data, abit := d.mbit }],
      dataChan := rest} := by
    have hd_mem : d ∈ s.dataChan := by grind
    have h_len : s.output.length = s.idx := by
      have h1 := h.data_bits d hd_mem
      have h2 := h.data_range d hd_mem
      have h3 := h.rbit_eq
      rcases h.out_len with hl | hl
      · exact hl
      · have h4 := h.delivered_data_cur hl d hd_mem
        omega
    have h_data : d.data = s.idx := by
      have h1 := h.data_bits d hd_mem
      have h2 := h.data_range d hd_mem
      have h3 := h.rbit_eq
      omega
    have h_lt : s.idx < n := by
      have h1 := h.data_lt d hd_mem
      omega
    have h_out : s.output = List.range s.idx := by
      have hp := h.out_prefix
      unfold Safe input at hp
      rw [List.prefix_iff_eq_take] at hp
      rw [hp, h_len]
      rw [List.take_range, Nat.min_eq_left (by omega)]
    exact { h with
      data_lt := by
        intro m h1
        exact h.data_lt m (mem_of_tail hc h1)
      out_prefix := by
        simp only [Safe, input]
        rw [h_out, h_data]
        rw [← List.range_succ]
        show List.range (s.idx + 1) <+: List.range n
        rw [← Nat.min_eq_left (show s.idx + 1 ≤ n by omega), ← List.take_range]
        exact List.take_prefix _ _
      rbit_eq := by
        simp
        have h1 := h.rbit_eq
        omega
      out_len := by
        simp
        omega
      ack_cur_delivered := by grind
      ack_bits := by
        intro a h1
        simp at h1
        rcases h1 with h1 | h1
        · exact h.ack_bits a h1
        · subst h1
          exact h.data_bits d hd_mem
      ack_range := by
        intro a h1
        simp at h1
        rcases h1 with h1 | h1
        · simp
          exact h.ack_range a h1
        · subst h1
          simp
          exact h.data_range d hd_mem
      data_bits := by
        intro data h1
        exact h.data_bits data (mem_of_tail hc h1)
      data_range := by
        intro data h1
        exact h.data_range data (mem_of_tail hc h1)
      ack_sorted := by
        rw [List.pairwise_append]
        refine ⟨?_, ?_, ?_⟩
        · exact h.ack_sorted
        · simp
        · intro ack h1 ack2 h2
          simp at h2
          subst h2
          simp
          have hr := h.ack_range ack h1
          omega
      data_sorted := by
        apply sorted_of_tail
        · exact hc
        · exact h.data_sorted
      delivered_data_cur := by
        intro _ data h2
        simp
        have hm : data ∈ s.dataChan := mem_of_tail hc h2
        have h3 := h.data_range data hm
        have h4 := h.data_sorted
        rw [hc] at h4
        have h5 := (List.pairwise_cons.mp h4).1 data h2
        omega
    }

theorem inv_step (n : Nat) (s s' : State) (hs : Step n s s') (h : Inv n s) :
    Inv n s' := by
  cases hs with
  | sendData hlt => exact inv_sendData n s hlt h
  | receiveAckOld a rest hab => exact inv_receiveAckOld n s a rest hab.1 hab.2 h
  | receiveAckNew a rest hab => exact inv_receiveAckNew n s a rest hab.1 hab.2 h
  | receiveDataOld a rest hab=> exact inv_receiveDataOld n s a rest hab.1 hab.2 h
  | receiveDataNew a rest hab => exact inv_receiveDataNew n s a rest hab.1 hab.2 h
  | loseData i _ => exact inv_loseData n s i h
  | loseAck i _ => exact inv_loseAck n s i h
  | duplicateData i hi => exact inv_duplicateData n s i hi h
  | duplicateAck i hi => exact inv_duplicateAck n s i hi h

theorem reachable_inv (n : Nat) (s : State) (hr : Reachable n s) :
    Inv n s := by
  induction hr with
  | init => exact inv_init n
  | step s s' _ hs hi => exact inv_step n s s' hs hi

theorem safety (n : Nat) (s : State) (h : Reachable n s) : Safe n s := by
  exact (reachable_inv n s h).out_prefix

end ABP
