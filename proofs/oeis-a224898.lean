import OMAStatements.S_oeis_a224898

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a224898.lean#L3-L20 (via LTS Wiki)
-- No partition of 1 is allowed. At degree 2 only the m = 1 summand contributes.
open PowerSeries OMA.S_oeis_a224898

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224898.main) := by
  intro h
  have z (p : ℕ) : Nat.card (Parts 1 p) = 0 := by
    refine Nat.card_eq_zero.mpr (.inl ⟨fun ⟨l, g, s, _⟩ => ?_⟩)
    cases l <;> simp [gaps] at g s <;> omega
  have e := h 1
  norm_num [z, signedGF, coeff_mk, Finset.sum_range_succ, summand, coeff_C_mul,
    coeff_X_pow_mul', ray, invOneSubPow_val_succ_eq_mk_add_choose ℤ 0] at e
