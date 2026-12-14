import OMAStatements.S_oeis_a184120

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a184120.lean (via LTS Wiki)
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a184120.main := by
  intro T G t1 _ t2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- First obtain an equation linear in the square root S.
  obtain ⟨S, hs⟩ : ∃ S, S = (1 + 4*X + 2*X^2)*T := ⟨_, rfl⟩
  have h1 : S^2 = 1 + 4*X + 4*X^2 + 8*X^3 + 4*X^4 := by rw [hs]; linear_combination (1 + 4*X + 2*X^2)*t1
  have h2 : -1 - 4*X - 2*X^2 + (2*X + 8*X^2 + 4*X^3)*G + S = 0 := by rw [hs]; linear_combination (1 + 4*X + 2*X^2)*t2
  have hD :
      (4 * X ^ 2 + 32 * X ^ 3 + 80 * X ^ 4 + 64 * X ^ 5 + 16 * X ^ 6) * G =
      2 * X + 16 * X ^ 2 + 40 * X ^ 3 + 32 * X ^ 4 + 8 * X ^ 5 + (-2 * X - 8 * X ^ 2
        - 4 * X ^ 3) * S := by
    linear_combination (2 * X + 8 * X ^ 2 + 4 * X ^ 3) * h2
  -- Differentiate the root and series equations with constants in the image of C.
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h :
      d⁄dX ℚ G * (-X - 4 * X ^ 2 - 4 * X ^ 3 - 8 * X ^ 4 - 4 * X ^ 5) + G * (-1 - 6 * X
        - 4 * X ^ 2 - 4 * X ^ 3 - 4 * X ^ 4) =
      -1 + 2 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (X ^ 2 * (16 + 192 * X + 864 * X ^ 2 + 1792 * X ^ 3 + 1728 * X ^ 4 + 768 * X ^ 5 + 128 * X ^ 6) : ℚ⟦X⟧))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (ne_of_apply_ne constantCoeff (by simp [map_ofNat]))) ?_
    linear_combination (-4 * X - 32 * X ^ 2 - 88 * X ^ 3 - 128 * X ^ 4 - 176 * X ^ 5
      - 128 * X ^ 6 - 32 * X ^ 7) * e2 - (-4 - 56 * X - 216 * X ^ 2 - 384 * X ^ 3 - 624 * X ^ 4
      - 544 * X ^ 5 - 160 * X ^ 6) * hD + (4 * X ^ 2 + 32 * X ^ 3 + 80 * X ^ 4 + 64 * X ^ 5
      + 16 * X ^ 6) * (S * e1 - 2 * d⁄dX ℚ S * h1)
  -- Read the recurrence at the shifted coefficient.
  have h := congrArg (coeff (m+4)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X,
    coeff_derivative, ← map_ofNat C] at h ⊢ <;>
  linarith
