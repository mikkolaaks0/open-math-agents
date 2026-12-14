import OMAStatements.S_oeis_a097331

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a097331.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a097331.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD :
      (4 * X ^ 2) * G =
      2 * X + 4 * X ^ 2 + (-2 * X) * S := by
    linear_combination (1 - 1 * S) * h2 + (-1 + G) * h1
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (X - 4 * X ^ 3) + G * (1) =
      1 + 2 * X := by
    refine mul_left_cancel₀ (a := (X ^ 2 * (-16) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-4 * X + 16 * X ^ 3) * e2 - (-4 + 32 * X ^ 2) * hD
      + (4 * X ^ 2) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have h :
      d⁄dX ℚ G * (X + X ^ 2 - 4 * X ^ 3 - 4 * X ^ 4) + G * (1 + X) =
      1 + 3 * X + 2 * X ^ 2 := by
    linear_combination (1 + X) * h
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+3)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
