import OMAStatements.S_oeis_a102879

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a102879.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a102879.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD :
      (-1 + 4 * X - 2 * X ^ 2 + 4 * X ^ 3 - X ^ 4) * G =
      0 + (-1 + X ^ 2) * S := by
    linear_combination (-1 * S) * h2 + (G) * h1
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (-1 + 4 * X - X ^ 2 + X ^ 4 - 4 * X ^ 5 + X ^ 6) + G * (2 - 4 * X + 12 * X ^ 2
        - 4 * X ^ 3 + 2 * X ^ 4) =
      0 := by
    refine mul_left_cancel₀ (a := (-2 + 8 * X - 4 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-2 + 8 * X - 2 * X ^ 2 + 2 * X ^ 4 - 8 * X ^ 5 + 2 * X ^ 6) * e2 - (4
      - 8 * X ^ 2 + 8 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) * hD + (1 - 2 * X ^ 2
      + X ^ 4) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h :
      (d⁄dX ℚ) (d⁄dX ℚ G) * (X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 - 4 * X ^ 5 + X ^ 6)
        + d⁄dX ℚ G * (-2 * X + 2 * X ^ 2 + 2 * X ^ 3 - 10 * X ^ 4 + 4 * X ^ 5) + G * (4 * X
        - 4 * X ^ 2 + 4 * X ^ 3) =
      0 := by
    refine mul_left_cancel₀ (a := (-1 + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp)) ?_
    linear_combination (-2 * X) * h + (X ^ 2) * d1
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
