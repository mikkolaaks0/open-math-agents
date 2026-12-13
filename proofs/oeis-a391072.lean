import OMAStatements.S_oeis_a391072

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a391072.lean (via LTS Wiki)
open Filter OMA.S_oeis_a391072 in
theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  refine tendsto_atTop_mono' _ (eventually_atTop.2 ⟨3, fun n hn => ?_⟩) tendsto_id
  have h (i : ℕ) : i + 1 ≤ p i := by
    unfold p
    have := Nat.add_two_le_nth_prime (i - 1)
    omega
  change n ≤ candidates n
  rw [candidates, if_neg (by omega), if_neg (by omega)]
  refine (Nat.le_of_lt (h n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_le_iff.mp (Finset.one_le_prod ?_)))
  intro i hi
  have := (Finset.mem_Ico.mp hi).1
  have := h i
  omega
