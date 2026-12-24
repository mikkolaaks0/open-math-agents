import OMAStatements.S_oeis_a062282

-- Credit: @Solfanbtc
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a062282.lean (via LTS Wiki)

open OMA.S_oeis_a062282 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a062282.main := by
  intro n
  have e (k) : chiEven k = if Even k then 1 else 0 := by
    simp only [chiEven, Nat.even_iff]
    split <;> omega
  have h := sum_fiberwise_of_maps_to' (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := range (n+1)) (g := fixedPts)
    (fun σ _ => mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp)))) chiEven
  simpa only [a, card_filter, T, sum_const, smul_eq_mul, e] using h.symm
