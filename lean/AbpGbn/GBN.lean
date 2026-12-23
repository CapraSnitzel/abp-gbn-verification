import AbpGbn.ListLemmas

open ListLemmas

/-!
# Go-Back-N

Lean model of `tla/GBN.tla`, with the inductive invariant of
`tla/GBN_Inductive.tla`, and the safety proof for every `M` and `W` with
`0 < W` and `W < M` (that is, `1 ≤ W ≤ M - 1`).

Differences from the TLA+ model:
* channels are unbounded, so there is no `CHAN_CAPACITY` and no `Done` step;
* an ack carries a ghost index `idx`, its true index, next to its sequence
  number `seq = idx % M`. The protocol reads only `seq`; `idx` is used only
  in the proofs. In TLA+, `AckIdx` recovers this index from `base`.
* a data message carries its index in the input as `data` (data
  independence, as in ABP), so it needs no separate ghost index.
-/

namespace GBN

/-- A data message from the sender to the receiver. -/
structure DataMsg where
  /-- The message's index in the input, which is also its content (data independence). -/
  data : Nat
  /-- The sequence number, `data % M`: the only part the receiver checks. -/
  seq : Nat
  deriving Repr, DecidableEq

/-- A cumulative ack from the receiver to the sender. -/
structure AckMsg where
  /-- The next index the receiver expects, modulo `M`: the only part the sender reads. -/
  seq : Nat
  /-- Ghost field: the true next expected index. Used only in the proofs. -/
  idx : Nat
  deriving Repr, DecidableEq

/-- A global state of the protocol: both parties and both channels. -/
structure State where
  /-- Sender: index of the oldest unacknowledged message. -/
  base : Nat
  /-- Receiver: index of the next message it will accept. -/
  expected : Nat
  /-- Data messages in transit, oldest first (FIFO). -/
  dataChan : List DataMsg
  /-- Acks in transit, oldest first (FIFO). -/
  ackChan : List AckMsg
  /-- Messages delivered by the receiver, in order. -/
  output : List Nat
  deriving Repr, DecidableEq

/-- The messages to send: `[0, 1, ..., n - 1]`, each represented by its index. -/
def input (n : Nat) : List Nat := List.range n

/-- The initial state: nothing sent, nothing delivered, both channels empty. -/
def init : State := { base := 0, expected := 0, dataChan := [], ackChan := [], output := [] }

/-- The distance of an ack's sequence number from `base`, modulo `M`: how many
messages the receiver has accepted beyond `base`, as the sender computes it
from `seq` alone. It equals `a.idx - s.base` when `W < M` (see `inv_receiveAck`). -/
def ackDist (M : Nat) (s : State) (a : AckMsg) : Nat :=
  (a.seq + M - s.base % M) % M

inductive Step (n M W : Nat) : State → State → Prop where
  /-- The sender sends message `k` of its window. This covers first transmissions
  and retransmissions after a timeout, in any order. -/
  | send (s : State) (k : Nat) (h1 : s.base ≤ k) (h2 : k < s.base + W) (h3 : k < n) :
      Step n M W s { s with dataChan := s.dataChan ++ [{ data := k, seq := k % M }] }
  /-- The sender takes the oldest ack. If its distance from `base` is at most `W`,
  the window slides forward by that distance; otherwise the ack is ignored. -/
  | receiveAck (s : State) (a : AckMsg) (rest : List AckMsg) (hc : s.ackChan = a :: rest) :
      Step n M W s { s with
        ackChan := rest,
        base := if ackDist M s a ≤ W then s.base + ackDist M s a else s.base }
  /-- The receiver takes the oldest data message, whose sequence number matches the
  next expected index modulo `M`. It delivers it and acks the new expected index. -/
  | receiveDataNew (s : State) (d : DataMsg) (rest : List DataMsg)
      (hc : s.dataChan = d :: rest) (hs : d.seq = s.expected % M) :
      Step n M W s { s with
        output := s.output ++ [d.data],
        expected := s.expected + 1,
        dataChan := rest,
        ackChan := s.ackChan ++ [{ seq := (s.expected + 1) % M, idx := s.expected + 1 }] }
  /-- The receiver takes the oldest data message, whose sequence number does not
  match. It discards it and acks the current expected index again. -/
  | receiveDataOld (s : State) (d : DataMsg) (rest : List DataMsg)
      (hc : s.dataChan = d :: rest) (hs : d.seq ≠ s.expected % M) :
      Step n M W s { s with
        dataChan := rest,
        ackChan := s.ackChan ++ [{ seq := s.expected % M, idx := s.expected }] }
  /-- The network loses the data message at position `i`. -/
  | loseData (s : State) (i : Nat) (hi : i < s.dataChan.length) :
      Step n M W s { s with dataChan := s.dataChan.take i ++ s.dataChan.drop (i + 1) }
  /-- The network loses the ack at position `i`. -/
  | loseAck (s : State) (i : Nat) (hi : i < s.ackChan.length) :
      Step n M W s { s with ackChan := s.ackChan.take i ++ s.ackChan.drop (i + 1) }
  /-- The network duplicates the data message at position `i`; the copy is placed
  right after the original, so the order is preserved. -/
  | duplicateData (s : State) (i : Nat) (hi : i < s.dataChan.length) :
      Step n M W s { s with dataChan := s.dataChan.take i ++ [s.dataChan[i]] ++ s.dataChan.drop i }
  /-- The network duplicates the ack at position `i`, next to the original. -/
  | duplicateAck (s : State) (i : Nat) (hi : i < s.ackChan.length) :
      Step n M W s { s with ackChan := s.ackChan.take i ++ [s.ackChan[i]] ++ s.ackChan.drop i }

/-- The states reachable from `init` in any number of steps. -/
inductive Reachable (n M W : Nat) : State → Prop where
  /-- The initial state is reachable. -/
  | init : Reachable n M W init
  /-- A step from a reachable state leads to a reachable state. -/
  | step (s s' : State) : Reachable n M W s → Step n M W s s' → Reachable n M W s'

/-- Safety: the output is a prefix of the input, so messages are delivered in
order, with nothing lost or duplicated. -/
def Safe (n : Nat) (s : State) : Prop :=
  s.output <+: input n

/-- The inductive invariant of `tla/GBN_Inductive.tla`: a strengthening of `Safe`
that every step preserves when `0 < W < M`. -/
structure Inv (n M W : Nat) (s : State) : Prop where
  /-- The output is safe. -/
  out_prefix : Safe n s
  /-- The receiver has delivered exactly the messages before `expected`. -/
  out_len : s.output.length = s.expected
  /-- The receiver is never behind the sender's window. -/
  base_le : s.base ≤ s.expected
  /-- The receiver is at most `W` messages ahead of the sender. -/
  exp_le : s.expected ≤ s.base + W
  /-- Every data message in transit is a valid input index. -/
  data_lt : ∀ d ∈ s.dataChan, d.data < n
  /-- Every data message carries its index modulo `M`. -/
  data_seq : ∀ d ∈ s.dataChan, d.seq = d.data % M
  /-- Every data message in transit lies in the sender's window. -/
  data_hi : ∀ d ∈ s.dataChan, d.data < s.base + W
  /-- Every data message in transit is at most `W` messages behind the receiver. -/
  data_lo : ∀ d ∈ s.dataChan, s.expected ≤ d.data + W
  /-- A data message ahead of another in the channel is less than `W` above it.
  This is where FIFO enters the proof: when the receiver accepts a message and
  moves on, no message behind it is too old. -/
  data_order : s.dataChan.Pairwise (fun x y => x.data < y.data + W)
  /-- Every ack carries its ghost index modulo `M`. -/
  ack_seq : ∀ a ∈ s.ackChan, a.seq = a.idx % M
  /-- Every ack in transit is for an index between `base` and `expected`. -/
  ack_range : ∀ a ∈ s.ackChan, s.base ≤ a.idx ∧ a.idx ≤ s.expected
  /-- Acks in transit are in non-decreasing order of index. -/
  ack_sorted : s.ackChan.Pairwise (fun a b => a.idx ≤ b.idx)

/-! ## The mod lemma: the only use of `W < M` -/

/-- Two numbers closer than `M` that are equal modulo `M` are equal. This is how
`W < M` enters the proof: the receiver can identify a message, and the sender
can decode an ack, from a sequence number alone. -/
theorem mod_window {a b M : Nat} (h : a % M = b % M)
    (h₁ : a < b + M) (h₂ : b < a + M) : a = b := by
  let ha := Nat.div_add_mod a M
  let hb := Nat.div_add_mod b M
  rcases Nat.lt_trichotomy (a / M) (b / M) with hlt | heq | hgt
  · have := Nat.mul_le_mul_left M hlt
    rw [Nat.mul_succ] at this; omega
  · rw [heq] at ha; omega
  · have := Nat.mul_le_mul_left M hgt
    rw [Nat.mul_succ] at this; omega

/-! ## Initial state -/

/-- `Inv` holds in the initial state. -/
theorem inv_init (n M W : Nat) : Inv n M W init := by
  constructor
  all_goals simp [init, Safe]

/-! ## Receiver steps -/

/-- Accepting a message preserves `Inv`. This is the only receiver step that uses
`W < M`: by `mod_window`, the message at the head is exactly the expected one. -/
theorem inv_receiveDataNew (n M W : Nat) (hWM : W < M) (s : State) (d : DataMsg)
    (rest : List DataMsg) (hc : s.dataChan = d :: rest) (hs : d.seq = s.expected % M)
    (h : Inv n M W s) :
    Inv n M W { s with
      output := s.output ++ [d.data],
      expected := s.expected + 1,
      dataChan := rest,
      ackChan := s.ackChan ++ [{ seq := (s.expected + 1) % M, idx := s.expected + 1}] } := by
  let hd_mem : d ∈ s.dataChan := by grind
  -- The receiver identifies the right message: this is where W < M is used.
  let h_data : d.data = s.expected := by
    let h1 := h.data_seq d hd_mem
    let h2 := h.data_hi d hd_mem
    let h3 := h.data_lo d hd_mem
    let h4 := h.base_le
    exact mod_window (M := M) (by omega) (by omega) (by omega)
  let h_lt : s.expected < n := by
    let h1 := h.data_lt d hd_mem
    omega
  let h_out : s.output = List.range s.expected := by
    let hp := h.out_prefix
    unfold Safe input at hp
    rw [List.prefix_iff_eq_take] at hp
    rw [hp, h.out_len]
    rw [List.take_range, Nat.min_eq_left (by omega)]
  exact {
    out_prefix := by
      simp only [Safe, input]
      rw [h_out, h_data, ← List.range_succ]
      show List.range (s.expected + 1) <+: List.range n
      rw [← Nat.min_eq_left (show s.expected + 1 ≤ n by omega), ← List.take_range]
      exact List.take_prefix _ _
    out_len := by
      simp
      exact h.out_len
    base_le := by
      let := h.base_le
      simp
      omega
    exp_le := by
      let := h.data_hi d hd_mem
      simp
      omega
    data_lt := fun m hm => h.data_lt m (mem_of_tail hc hm)
    data_seq := fun m hm => h.data_seq m (mem_of_tail hc hm)
    data_hi := fun m hm => h.data_hi m (mem_of_tail hc hm)
    data_lo := by
      intro m hm
      let h1 := h.data_order
      rw [hc] at h1
      let h2 := (List.pairwise_cons.mp h1).1 m hm
      simp
      omega
    data_order := sorted_of_tail hc h.data_order
    ack_seq := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact h.ack_seq a ha
      · subst ha
        rfl
    ack_range := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · let := h.ack_range a ha
        simp
        omega
      · subst ha
        let := h.base_le
        simp
        omega
    ack_sorted := by
      rw [List.pairwise_append]
      refine ⟨h.ack_sorted, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      let := h.ack_range a ha
      simp
      omega
  }

/-- Discarding a message and acking `expected` again preserves `Inv`. -/
theorem inv_receiveDataOld (n M W : Nat) (s : State) (d : DataMsg)
    (rest : List DataMsg) (hc : s.dataChan = d :: rest) (_hs : d.seq ≠ s.expected % M)
    (h : Inv n M W s) :
    Inv n M W { s with
      dataChan := rest,
      ackChan := s.ackChan ++ [{ seq := s.expected % M, idx := s.expected}] } := by
  exact { h with
    data_lt := fun m hm => h.data_lt m (mem_of_tail hc hm)
    data_seq := fun m hm => h.data_seq m (mem_of_tail hc hm)
    data_hi := fun m hm => h.data_hi m (mem_of_tail hc hm)
    data_lo := fun m hm => h.data_lo m (mem_of_tail hc hm)
    data_order := sorted_of_tail hc h.data_order
    ack_seq := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact h.ack_seq a ha
      · subst ha
        rfl
    ack_range := by
      intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · exact h.ack_range a ha
      · subst ha
        exact ⟨h.base_le, Nat.le_refl _⟩
    ack_sorted := by
      rw [List.pairwise_append]
      refine ⟨h.ack_sorted, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      exact (h.ack_range a ha).2
  }

/-- Removing the element at position `i` gives a sublist. -/
theorem sublist_lose {α : Type} (l : List α) (i : Nat) :
    (l.take i ++ l.drop (i + 1)).Sublist l := by
  rw [← List.eraseIdx_eq_take_drop_succ]
  exact List.eraseIdx_sublist ..

/-- Duplicating the element at position `i` adds no new members. -/
theorem mem_dup {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (m : α)
    (hm : m ∈ l.take i ++ [l[i]] ++ l.drop i) : m ∈ l := by
  grind [List.mem_of_mem_take, List.mem_of_mem_drop, List.getElem_mem]

/-- Duplicating the element at position `i`, right next to the original, preserves
`Pairwise R`. -/
theorem pairwise_dup {α : Type} {R : α → α → Prop} (l : List α) (i : Nat)
    (hi : i < l.length) (hr : R l[i] l[i]) (h : l.Pairwise R) :
    (l.take i ++ [l[i]] ++ l.drop i).Pairwise R := by
  have hd : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hl : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← hd, List.take_append_drop]
  rw [hl] at h
  rw [hd]
  grind [List.pairwise_cons]

/-- Losing a data message preserves `Inv`. -/
theorem inv_loseData (n M W : Nat) (s : State) (i : Nat) (h : Inv n M W s) :
    Inv n M W { s with dataChan := s.dataChan.take i ++ s.dataChan.drop (i + 1) } := by
  have hsub := sublist_lose s.dataChan i
  exact { h with
    data_lt := fun m hm => h.data_lt m (hsub.subset hm)
    data_seq := fun m hm => h.data_seq m (hsub.subset hm)
    data_hi := fun m hm => h.data_hi m (hsub.subset hm)
    data_lo := fun m hm => h.data_lo m (hsub.subset hm)
    data_order := h.data_order.sublist hsub }

/-- Duplicating a data message preserves `Inv`. It needs `0 < W`, because the copy
next to its original must satisfy `x < x + W`. -/
theorem inv_duplicateData (n M W : Nat) (hW : 0 < W) (s : State) (i : Nat)
    (hi : i < s.dataChan.length) (h : Inv n M W s) :
    Inv n M W { s with dataChan := s.dataChan.take i ++ [s.dataChan[i]] ++ s.dataChan.drop i } := by
  exact { h with
    data_lt := fun m hm => h.data_lt m (mem_of_duplicate hi hm)
    data_seq := fun m hm => h.data_seq m (mem_of_duplicate hi hm)
    data_hi := fun m hm => h.data_hi m (mem_of_duplicate hi hm)
    data_lo := fun m hm => h.data_lo m (mem_of_duplicate hi hm)
    -- A copy next to its original needs x < x + W, so W > 0.
    data_order := sorted_of_duplicate i h.data_order hi (fun x => by omega)
  }

/-! ## Sender steps (task 10) -/

/-- Sending a message of the window preserves `Inv`. -/
theorem inv_send (n M W : Nat) (s : State) (k : Nat)
    (h1 : s.base ≤ k) (h2 : k < s.base + W) (h3 : k < n) (h : Inv n M W s) :
    Inv n M W { s with dataChan := s.dataChan ++ [{ data := k, seq := k % M }] } := by
  cases h
  constructor <;> grind [Safe]

/-- The sender decodes an ack correctly. This is where `W < M` is used. -/
theorem ackDist_eq (n M W : Nat) (hWM : W < M) (s : State) (a : AckMsg)
    (ha : a ∈ s.ackChan) (h : Inv n M W s) : ackDist M s a = a.idx - s.base := by
  have := h.ack_range a ha
  have := h.exp_le
  have : s.base % M < M := Nat.mod_lt _ (by omega)
  have hseq : a.seq = (s.base % M + (a.idx - s.base)) % M := by
    rw [h.ack_seq a ha, Nat.mod_add_mod]
    congr 1
    omega
  unfold ackDist
  rw [hseq]
  by_cases hlt : s.base % M + (a.idx - s.base) < M
  · rw [Nat.mod_eq_of_lt hlt]
    have e : s.base % M + (a.idx - s.base) + M - s.base % M = (a.idx - s.base) + M := by
      omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt),
      Nat.mod_eq_of_lt (show s.base % M + (a.idx - s.base) - M < M by omega)]
    have e : s.base % M + (a.idx - s.base) - M + M - s.base % M = a.idx - s.base := by
      omega
    rw [e, Nat.mod_eq_of_lt (by omega)]

/-- Receiving an ack preserves `Inv`. Uses `W < M`: the sender's distance
`ackDist M s a` equals `a.idx - s.base`, so the window slides to `a.idx`. -/
theorem inv_receiveAck (n M W : Nat) (hWM : W < M) (s : State) (a : AckMsg)
    (rest : List AckMsg) (hc : s.ackChan = a :: rest) (h : Inv n M W s) :
    Inv n M W { s with
      ackChan := rest,
      base := if ackDist M s a ≤ W then s.base + ackDist M s a else s.base } := by
  have ha : a ∈ s.ackChan := by grind
  have := ackDist_eq n M W hWM s a ha h
  have := h.ack_range a ha
  have := h.exp_le
  have hbase : (if ackDist M s a ≤ W then s.base + ackDist M s a else s.base) = a.idx := by
    grind
  rw [hbase]
  cases h
  constructor <;> grind [Safe, List.pairwise_cons]

/-- Losing an ack preserves `Inv`. -/
theorem inv_loseAck (n M W : Nat) (s : State) (i : Nat) (h : Inv n M W s) :
    Inv n M W { s with ackChan := s.ackChan.take i ++ s.ackChan.drop (i + 1) } := by
  exact { h with
    ack_seq := fun a ha => h.ack_seq a ((sublist_lose _ _).subset ha)
    ack_range := fun a ha => h.ack_range a ((sublist_lose _ _).subset ha)
    ack_sorted := h.ack_sorted.sublist (sublist_lose _ _) }

/-- Duplicating an ack preserves `Inv`. -/
theorem inv_duplicateAck (n M W : Nat) (s : State) (i : Nat)
    (hi : i < s.ackChan.length) (h : Inv n M W s) :
    Inv n M W { s with ackChan := s.ackChan.take i ++ [s.ackChan[i]] ++ s.ackChan.drop i } := by
  exact { h with
    ack_seq := fun a ha => h.ack_seq a (mem_dup _ i hi a ha)
    ack_range := fun a ha => h.ack_range a (mem_dup _ i hi a ha)
    ack_sorted := pairwise_dup _ i hi (Nat.le_refl _) h.ack_sorted }

/-! ## Safety (task 11) -/

/-- Every step preserves `Inv`, when `0 < W < M`. -/
theorem inv_step (n M W : Nat) (hW : 0 < W) (hWM : W < M) (s s' : State)
    (hs : Step n M W s s') (h : Inv n M W s) : Inv n M W s' := by
  cases hs with
  | send k h1 h2 h3 => exact inv_send n M W s k h1 h2 h3 h
  | receiveAck a rest hc => exact inv_receiveAck n M W hWM s a rest hc h
  | receiveDataNew d rest hc hseq => exact inv_receiveDataNew n M W hWM s d rest hc hseq h
  | receiveDataOld d rest hc hseq => exact inv_receiveDataOld n M W s d rest hc hseq h
  | loseData i hi => exact inv_loseData n M W s i h
  | loseAck i hi => exact inv_loseAck n M W s i h
  | duplicateData i hi => exact inv_duplicateData n M W hW s i hi h
  | duplicateAck i hi => exact inv_duplicateAck n M W s i hi h

/-- `Inv` holds in every reachable state, when `0 < W < M`. -/
theorem reachable_inv (n M W : Nat) (hW : 0 < W) (hWM : W < M) (s : State)
    (hr : Reachable n M W s) : Inv n M W s := by
  induction hr with
  | init => exact inv_init n M W
  | step s s' _ hstep ih => exact inv_step n M W hW hWM s s' hstep ih

/-- **GBN safety:** for every number of messages `n`, every `M` and every `W` with
`1 ≤ W ≤ M - 1`, every reachable state is safe, with unbounded channels. -/
theorem safety (n M W : Nat) (hW : 0 < W) (hWM : W < M) (s : State)
    (h : Reachable n M W s) : Safe n s := (reachable_inv n M W hW hWM s h).out_prefix

end GBN
