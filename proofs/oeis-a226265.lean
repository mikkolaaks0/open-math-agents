import OMAStatements.S_oeis_a226265

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a226265.lean (via LTS Wiki)
open OMA.S_oeis_a226265 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a226265.main := by
  intro n
  have g : gaussian n = (2 : ℚ)^(n+1) - 1 := by
    induction n with
    | zero => norm_num [gaussian]
    | succ n ih =>
      have s (i : ℕ) : factor (n+1) (i+1) = factor n i := by unfold factor; grind
      have h : (2 : ℚ)^(n+1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
      rw [gaussian, prod_range_succ']
      simp_rw [s]
      rw [← gaussian, ih, factor, pow_zero]
      field_simp
  intro _
  rw [count, g]
  norm_num
