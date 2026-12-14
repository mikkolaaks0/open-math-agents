import OMAStatements.S_oeis_a071717

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a071717.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a071717.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD : (64*X^6)*G = 32*X^4 - 32*X^5 - 96*X^6 + (-32*X^4 - 32*X^5 + 32*X^6)*S := by grind
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (-X + 3 * X ^ 2 + 5 * X ^ 3 - 4 * X ^ 4) + G * (-2 + 5 * X + 2 * X ^ 2
        + 2 * X ^ 3) =
      -2 - X - 6 * X ^ 2 - 3 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (X ^ 9 * (4096) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-64 * X ^ 4 + 192 * X ^ 5 + 320 * X ^ 6 - 256 * X ^ 7) * e2
      - (-256 * X ^ 3 + 832 * X ^ 4 + 1792 * X ^ 5 - 1664 * X ^ 6) * hD + (1024 * X ^ 8
      + 2048 * X ^ 9 - 1024 * X ^ 10 - 2048 * X ^ 11 + 1024 * X ^ 12) * (S * e1
      - 2 * d⁄dX ℚ S * h1)
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+4)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢
  grind
