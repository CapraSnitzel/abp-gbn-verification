/-!
# List lemmas

Facts about the channel operations (lose, duplicate, take the head), shared by
ABP and GBN.
-/

namespace ListLemmas

/-- Losing an element adds no new element. -/
theorem mem_of_lose {α : Type} {l : List α} {i : Nat} {x : α}
    (hx : x ∈ l.take i ++ l.drop (i + 1)) : x ∈ l := by
  grind

/-- Losing an element preserves `Pairwise R`. -/
theorem sorted_of_lose {α : Type} {R : α → α → Prop} {l : List α} (i : Nat)
    (hp : l.Pairwise R) : (l.take i ++ l.drop (i + 1)).Pairwise R := by
  refine hp.sublist ?_
  conv => rhs; rw [← List.take_append_drop i l]
  apply List.Sublist.append
  · exact List.Sublist.refl _
  · rw [show List.drop (i + 1) l = List.drop 1 (List.drop i l) by simp [List.drop_drop]]
    apply List.drop_sublist

/-- Duplicating an element adds no new element. -/
theorem mem_of_duplicate {α : Type} {l : List α} {i : Nat} {x : α} (hi: i < l.length)
    (hx : x ∈ l.take i ++ [l[i]] ++ l.drop i) : x ∈ l := by
  grind

/-- Duplicating an element next to itself preserves `Pairwise R`, for a reflexive `R`. -/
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
      rw [List.drop_eq_getElem_cons hi] at h2 hB
      simp only [List.mem_cons] at h2
      rcases h2 with h2 | h2
      · grind
      · exact (List.pairwise_cons.mp hB).1 b h2

/-- An element of the tail is in the list. -/
theorem mem_of_tail {α : Type} {l rest : List α} {a x : α}
    (hc : l = a :: rest) (hx : x ∈ rest) : x ∈ l := by
  grind

/-- The tail of a `Pairwise R` list is `Pairwise R`. -/
theorem sorted_of_tail {α : Type} {R : α → α → Prop} {l rest : List α} {a : α}
    (hc : l = a :: rest) (hp : l.Pairwise R) : rest.Pairwise R := by
  grind

end ListLemmas
