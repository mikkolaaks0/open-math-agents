import OMAStatements.S_oeis_a117186

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a117186.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a117186.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD :
      (4 * X ^ 3 - 8 * X ^ 4 - 16 * X ^ 5 + 32 * X ^ 6) * G =
      2 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4 - 8 * X ^ 5 + (-2 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4) * S := by
    linear_combination (2 * X ^ 3 - 8 * X ^ 5 + (2 * X ^ 3 - 4 * X ^ 4) * S) * h3 + (X + X ^ 2
      - 4 * X ^ 3 - 4 * X ^ 4 + (X - X ^ 2 - 2 * X ^ 3) * S + (X ^ 2 - 4 * X ^ 4) * S * G
      + (X ^ 2 - 2 * X ^ 3) * S ^ 2 * G) * h2 + (-X + X ^ 2 + 2 * X ^ 3 + (-4 * X ^ 3
      + 8 * X ^ 4) * G + (-X ^ 2 + 2 * X ^ 3) * S * G) * h1
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (X - X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 + 8 * X ^ 5) + G * (1 - 2 * X - 8 * X ^ 2
        + 12 * X ^ 3 + 8 * X ^ 4) =
      1 + 2 * X + X ^ 2 := by
    refine mul_left_cancel₀ (a := (X ^ 4 * (-16 + 32 * X + 64 * X ^ 2 - 128 * X ^ 3) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-4 * X ^ 2 + 4 * X ^ 3 + 24 * X ^ 4 - 16 * X ^ 5 - 32 * X ^ 6) * e2
      - (-8 * X + 12 * X ^ 2 + 80 * X ^ 3 - 64 * X ^ 4 - 160 * X ^ 5) * hD + (4 * X ^ 4
      - 8 * X ^ 5 - 12 * X ^ 6 + 16 * X ^ 7 + 16 * X ^ 8) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_X, coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
