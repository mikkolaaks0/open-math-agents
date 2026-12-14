import OMAStatements.S_oeis_a104625

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a104625.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a104625.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD :
      (-1 + 4 * X + X ^ 4) * G =
      -X ^ 2 + (-1) * S := by
    linear_combination (-X ^ 2 - 1 * S) * h2 + (G) * h1
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (1 - 8 * X + 16 * X ^ 2 - X ^ 4 + 4 * X ^ 5) + G * (-2 + 8 * X - 4 * X ^ 3
        + 14 * X ^ 4) =
      2 * X - 6 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-2 + 8 * X) * e2 - (4) * hD + (1) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have h :
      d⁄dX ℚ G * (X + X ^ 2 - 56 * X ^ 3 + 144 * X ^ 4 - X ^ 5 - 5 * X ^ 6 + 36 * X ^ 7)
        + G * (-2 * X - 10 * X ^ 2 + 72 * X ^ 3 - 4 * X ^ 4 - 22 * X ^ 5 + 126 * X ^ 6) =
      2 * X ^ 2 + 12 * X ^ 3 - 54 * X ^ 4 := by
    linear_combination (X + 9 * X ^ 2) * h
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+6)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
