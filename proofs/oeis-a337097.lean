import OMAStatements.S_oeis_a337097

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a337097.lean#L5-L26 (via LTS Wiki)
-- OEIS A337097. As in the previous proof, a length exceeding the sum
-- of all used values gives a fresh block. If an index i were missed,
-- every start would be at most i despite increasing by at least two.
open OMA.S_oeis_a337097

theorem OMA.solution : type_of% @OMA.S_oeis_a337097.main := by
  have valid (s : ℕ) (u : List ℕ) : 2 ≤ nextLength s u ∧ blockSum s (nextLength s u) ∉ u :=
    Nat.sInf_mem (⟨u.sum + 2, by omega, fun h => by
      have := List.le_sum_of_mem h
      unfold blockSum at this
      exact (by omega : u.sum < u.sum + 2).not_ge
        ((Nat.le_mul_of_pos_right _ (by omega : 0 < 2*s+(u.sum+2))).trans this)⟩ : Set.Nonempty {l | 2 ≤ l ∧ blockSum s l ∉ u})
  refine ⟨fun n => valid _ _, fun i => ?_⟩
  by_contra! h
  have bounds (n : ℕ) : n ≤ (state n).1 ∧ (state n).1 ≤ i := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      refine ⟨?_, h n ih.2⟩
      change n + 1 ≤ (state n).1 + nextLength _ _
      have := (valid (state n).1 (state n).2).1
      omega
  have := bounds (i + 1)
  omega
