import OMAStatements.S_oeis_a291502

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a291502.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a291514.lean
-- Adapted from A291514's second differences and the existing A291502 divisor bound.
open PowerSeries OMA.S_oeis_a291502

theorem V (n d : ℕ) (hd : 8 < d) : val n 1 8 d = -6 * d := by
  have (k : ℕ) (_ : 0 < k) (_ : k ≤ d) : ⌈(k : ℚ) / d⌉ = 1 :=
    Int.ceil_eq_iff.2 ⟨by simp; positivity, div_le_one_of_le₀ (by norm_cast) (by positivity)⟩
  rw [val, this 1, this 8] <;> try omega
  simp [delta]
  omega

theorem A (n : ℕ) (hn : 10 ≤ n) : a n = -6 * n := by
  unfold a uhat
  refine le_antisymm ((Finset.fold_min_le _).2 (.inr ⟨n, by simp; omega, (V n n (by omega)).le⟩))
    ((Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩)
  have := Nat.divisor_le hd
  by_cases h : 8 < d
  · rw [V n d h]; omega
  · interval_cases d <;> norm_num [val, delta] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291502.main := by
  refine ⟨fun n hn => by rw [A, A, A] <;> omega,
    .trans ?_ (show -X^11 - 5 • X^10 + 55 • (X^2 - X^1) = _ by ring)⟩
  ext n
  simp only [show ∀ f : ℤ⟦X⟧, f * (X-1)^2 = f * X^2 - 2 • (f * X^1) + f from fun f => by ring,
    map_add, map_sub, map_neg, map_nsmul, coeff_X_pow, coeff_mul_X_pow', coeff_mk]
  by_cases h : n < 12
  · interval_cases n <;> decide +kernel
  · simp (disch := omega) [if_neg, if_pos, A]
    omega
