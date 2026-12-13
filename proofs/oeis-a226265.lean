import OMAStatements.S_oeis_a226265

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a226265.lean#L4-L29 (via LTS Wiki)
-- After cancelling a factor of two, the shifted product is the previous Gaussian binomial.
open OMA.S_oeis_a226265

theorem OMA.solution : type_of% @OMA.S_oeis_a226265.main := by
  intro n hn
  clear hn
  suffices gaussian n = 2 ^ (n + 1) - 1 by rw [count, this]; ring
  induction n with
  | zero => norm_num [gaussian]
  | succ n ih =>
    have shift (i : ℕ) : factor (n + 1) (i + 1) = factor n i := by
      simp only [factor, pow_succ, ← sub_mul]
      exact mul_div_mul_right _ _ two_ne_zero
    rw [gaussian, Finset.prod_range_succ']
    simp only [shift]
    change gaussian n * factor (n + 1) 0 = _
    rw [ih, factor, pow_zero]
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero n)).ne')
