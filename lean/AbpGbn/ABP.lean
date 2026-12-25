import AbpGbn.ListLemmas

open ListLemmas

/-!
# Alternating Bit Protocol

Lean model of `tla/ABP.tla` and safety proof, using the inductive invariant of
`tla/ABP_Inductive.tla`. Channels are unbounded. The `data` field of an ack is
a ghost field used only in the proofs.
-/

namespace ABP

/-- A data message. -/
structure DataMsg where
  /-- Index of the message in the input. -/
  data : Nat
  /-- Alternating bit. -/
  mbit: Nat
  deriving Repr, DecidableEq

/-- An ack message. -/
structure AckMsg where
  /-- Ghost: index of the acknowledged message. -/
  data : Nat
  /-- Bit of the acknowledged message. -/
  abit : Nat
  deriving Repr, DecidableEq

/-- Global state: sender, receiver and both channels. -/
structure State where
  /-- Sender's bit. -/
  sbit : Nat
  /-- Receiver's expected bit. -/
  rbit : Nat
  /-- Index of the sender's current message. -/
  idx : Nat
  /-- Data channel, oldest first. -/
  dataChan : List DataMsg
  /-- Ack channel, oldest first. -/
  ackChan : List AckMsg
  /-- Messages delivered so far. -/
  output : List Nat
  deriving Repr, DecidableEq

/-- The input `[0, ..., n - 1]`. -/
def input (n: Nat) : List Nat := List.range n

/-- Initial state. -/
def init : State := {sbit := 0, rbit := 0, idx := 0, dataChan := [], ackChan := [], output := []}

/-- One step of the sender, the receiver or the network. -/
inductive Step (n: Nat) : State → State → Prop where
  /-- Send or resend the current message. -/
  | sendData (s: State) (h : s.idx < n):
      Step n s { s with dataChan := s.dataChan ++ [{ data := s.idx, mbit := s.sbit }] }
  /-- Receive an ack with the wrong bit and ignore it. -/
  | receiveAckOld (s: State) (a: AckMsg) (rest: List AckMsg) (h : s.ackChan = a :: rest ∧ a.abit ≠ s.sbit) :
      Step n s { s with ackChan := rest }
  /-- Receive an ack for the current message and move to the next one. -/
  | receiveAckNew (s: State) (a: AckMsg) (rest: List AckMsg) (h : s.ackChan = a :: rest ∧ a.abit = s.sbit) :
      Step n s { s with
        sbit := (s.sbit + 1) % 2,
        idx := s.idx + 1,
        ackChan := rest
      }
  /-- Receive an old copy, discard it and ack it again. -/
  | receiveDataOld (s: State) (a: DataMsg) (rest: List DataMsg) (h : s.dataChan = a :: rest ∧ a.mbit ≠ s.rbit) :
      Step n s { s with
        dataChan := rest,
        ackChan := s.ackChan ++ [{ data := a.data, abit := a.mbit }]
      }
  /-- Receive the expected message, deliver it and ack it. -/
  | receiveDataNew (s: State) (a: DataMsg) (rest: List DataMsg) (h : s.dataChan = a :: rest ∧ a.mbit = s.rbit) :
      Step n s { s with
        output := s.output ++ [a.data],
        rbit := (s.rbit + 1) % 2,
        dataChan := rest,
        ackChan := s.ackChan ++ [{ data := a.data, abit := a.mbit }]
      }
  /-- Lose a data message. -/
  | loseData (s: State) (i: Nat) (hi : i < s.dataChan.length) :
      Step n s { s with dataChan := s.dataChan.take i ++ s.dataChan.drop (i + 1) }
  /-- Lose an ack. -/
  | loseAck (s: State) (i: Nat) (hi : i < s.ackChan.length) :
      Step n s { s with ackChan := s.ackChan.take i ++ s.ackChan.drop (i + 1) }
  /-- Duplicate a data message next to the original. -/
  | duplicateData (s: State) (i: Nat) (hi: i < s.dataChan.length) :
      Step n s { s with dataChan := s.dataChan.take i ++ [s.dataChan[i]] ++ s.dataChan.drop i }
  /-- Duplicate an ack next to the original. -/
  | duplicateAck (s: State) (i: Nat) (hi: i < s.ackChan.length) :
      Step n s { s with ackChan := s.ackChan.take i ++ [s.ackChan[i]] ++ s.ackChan.drop i }

/-- States reachable from `init`. -/
inductive Reachable (n: Nat) : State → Prop where
  | init : Reachable n init
  | step (s s' : State) : Reachable n s → Step n s s' → Reachable n s'

/-- Safety: the output is a prefix of the input. -/
def Safe (n : Nat) (s : State) : Prop :=
  s.output <+: input n

/-- Inductive invariant (`Inv` in `tla/ABP_Inductive.tla`). -/
structure Inv (n : Nat) (s: State): Prop where
  /-- Data messages are valid input indices (implicit in TLA+ from `TypeOK`). -/
  data_lt : ∀ m ∈ s.dataChan, m.data < n
  /-- Safety. -/
  out_prefix : Safe n s
  /-- `rbit` is the output length modulo 2. -/
  rbit_eq : s.rbit = s.output.length % 2
  /-- `sbit` is `idx` modulo 2. -/
  sbit_eq : s.sbit = s.idx % 2
  /-- The receiver is at most one message ahead of the sender. -/
  out_len : s.output.length = s.idx ∨ s.output.length = (s.idx + 1)
  /-- An ack for `idx` exists only after message `idx` is delivered. -/
  ack_cur_delivered : ∀ a ∈ s.ackChan, (a.data = s.idx) → (s.output.length = s.idx + 1)
  /-- Each ack's bit is its index modulo 2. -/
  ack_bits : ∀ a ∈ s.ackChan, a.abit = a.data % 2
  /-- Acks are for `idx - 1` or `idx`. -/
  ack_range : ∀ a ∈ s.ackChan, (a.data = s.idx - 1) ∨ (a.data = s.idx)
  /-- Each data message's bit is its index modulo 2. -/
  data_bits : ∀ d ∈ s.dataChan, d.mbit = d.data % 2
  /-- Data messages are `idx - 1` or `idx`. -/
  data_range : ∀ d ∈ s.dataChan, (d.data = s.idx - 1) ∨ (d.data = s.idx)
  /-- The ack channel is sorted by index. -/
  ack_sorted : List.Pairwise (fun a b => a.data <= b.data) s.ackChan
  /-- The data channel is sorted by index (FIFO). -/
  data_sorted : List.Pairwise (fun a b => a.data <= b.data) s.dataChan
  /-- Once `idx` is delivered, only copies of `idx` are in the data channel. -/
  delivered_data_cur : (s.output.length = s.idx + 1) → (∀ d ∈ s.dataChan, d.data = s.idx)

/-- `Inv` holds initially. -/
theorem inv_init (n : Nat): Inv n init := by
  constructor
  all_goals simp [init, Safe]

/-- Sending preserves `Inv`. -/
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

/-- Losing a data message preserves `Inv`. -/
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

/-- Losing an ack preserves `Inv`. -/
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

/-- Duplicating a data message preserves `Inv`. -/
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

/-- Duplicating an ack preserves `Inv`. -/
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

/-- Ignoring an old ack preserves `Inv`. -/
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

/-- Accepting an ack preserves `Inv`. -/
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

/-- Discarding an old copy preserves `Inv`. -/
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

/-- Delivering a message preserves `Inv`. -/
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

/-- Every step preserves `Inv`. -/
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

/-- `Inv` holds in every reachable state. -/
theorem reachable_inv (n : Nat) (s : State) (hr : Reachable n s) :
    Inv n s := by
  induction hr with
  | init => exact inv_init n
  | step s s' _ hs hi => exact inv_step n s s' hs hi

/-- ABP safety: every reachable state is safe, for every `n`. -/
theorem safety (n : Nat) (s : State) (h : Reachable n s) : Safe n s := by
  exact (reachable_inv n s h).out_prefix

end ABP
