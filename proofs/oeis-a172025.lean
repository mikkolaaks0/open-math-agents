import OMAStatements.S_oeis_a172025

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a172025.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a172025.main := by
  intro S c G h1 _ h2 h3 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  have hD : (-512*X^6 + 1792*X^7 + 1024*X^8)*G = 128*X^3 - 512*X^4 + (-128*X^3 + 256*X^4 + 256*X^5)*S := by grind
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (2 * X - 11 * X ^ 2 + 6 * X ^ 3 + 22 * X ^ 4 + 8 * X ^ 5) + G * (6 - 32 * X
        + 12 * X ^ 2 + 48 * X ^ 3 + 20 * X ^ 4) =
      6 := by
    refine mul_left_cancel₀ (a := (X ^ 8 * (65536 - 262144 * X) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-256 * X ^ 3 + 1536 * X ^ 4 - 1536 * X ^ 5 - 2048 * X ^ 6) * e2
      - (-768 * X ^ 2 + 5632 * X ^ 3 - 6656 * X ^ 4 - 11264 * X ^ 5) * hD + (16384 * X ^ 6
      - 65536 * X ^ 7 + 131072 * X ^ 9 + 65536 * X ^ 10) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  have d1 := congrArg (d⁄dX ℚ) h
  simp [← map_ofNat C] at d1
  simp only [map_ofNat] at d1
  have h :
      (d⁄dX ℚ) (d⁄dX ℚ G) * (2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + d⁄dX ℚ G * (8 * X
        - 38 * X ^ 2 - 30 * X ^ 3) + G * (-32 * X - 40 * X ^ 2) =
      0 := by
    refine mul_left_cancel₀ (a := (-1 + 2 * X + 2 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-X) * d1
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+2)) h
  rcases m with _ | _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
