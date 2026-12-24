import OMAStatements.S_arxiv_2209_14695

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f93b137642aff7f7e67dda16841888b381542ad8/proofs/arxiv-2209.14695.lean (previous record, independent proof)

open OMA.S_arxiv_2209_14695

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_14695.main := by
  intro n d hn hd hc
  have perm : (∑ i ∈ range n, d * i % n) = ∑ i ∈ range n, i := by
    have inj : Set.InjOn (fun i ↦ d * i % n) (↑(range n) : Set ℕ) := by
      intro a ha b hb hab
      have h : a ≡ b [MOD n] := Nat.ModEq.cancel_left_of_coprime hc.symm hab
      exact (Nat.mod_eq_of_lt (mem_range.mp ha)).symm.trans
        (Eq.trans h (Nat.mod_eq_of_lt (mem_range.mp hb)))
    have eq : (range n).image (fun i ↦ d * i % n) = range n :=
      eq_of_subset_of_card_le (fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.mod_lt _ hn)) (card_image_of_injOn inj).ge
    exact (sum_image (f := id) inj).symm.trans (congrArg (fun s ↦ ∑ i ∈ s, i) eq)
  have h := congrArg (fun f : ℕ → ℕ ↦ ∑ i ∈ range n, f i)
    (funext fun i ↦ Nat.div_add_mod (d * i) n)
  rw [sum_add_distrib, perm, ← mul_sum, ← mul_sum] at h
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [← mul_assoc n (d - 1), mul_comm n (d - 1), mul_assoc (d - 1) n, ← sum_range_id_mul_two]
  have h' := congrArg (· * ∑ i ∈ range n, i) (Nat.sub_add_cancel hd)
  nlinarith only [h, h']
