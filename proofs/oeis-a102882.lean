import OMAStatements.S_oeis_a102882

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a102882.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a102882.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD :
      (-1 - 4 * X - 2 * X ^ 2 + 12 * X ^ 3 + 15 * X ^ 4) * G =
      0 + (-1 - 2 * X) * S := by
    linear_combination (-1 * S) * h2 + (G) * h1
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (-1 - 6 * X - 10 * X ^ 2 + 8 * X ^ 3 + 39 * X ^ 4 + 30 * X ^ 5) + G * (2 * X
        + 18 * X ^ 2 + 42 * X ^ 3 + 30 * X ^ 4) =
      0 := by
    refine mul_left_cancel₀ (a := (-2 - 8 * X - 4 * X ^ 2 + 24 * X ^ 3 + 30 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-2 - 12 * X - 20 * X ^ 2 + 16 * X ^ 3 + 78 * X ^ 4 + 60 * X ^ 5) * e2
      - (-8 - 28 * X + 20 * X ^ 2 + 180 * X ^ 3 + 180 * X ^ 4) * hD + (1 + 4 * X
      + 4 * X ^ 2) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h :
      (d⁄dX ℚ) (d⁄dX ℚ G) * (X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4 - 12 * X ^ 5 - 15 * X ^ 6)
        + d⁄dX ℚ G * (2 * X + 14 * X ^ 2 + 10 * X ^ 3 - 78 * X ^ 4 - 120 * X ^ 5)
        + G * (-6 * X ^ 2 - 60 * X ^ 3 - 90 * X ^ 4) =
      0 := by
    refine mul_left_cancel₀ (a := (1 + 2 * X : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-2 * X) * h + (-X ^ 2) * d1
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
