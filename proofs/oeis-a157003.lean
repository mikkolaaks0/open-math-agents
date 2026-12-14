import OMAStatements.S_oeis_a157003

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a157003.lean (via LTS Wiki)

open OMA.S_oeis_a157003 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a157003.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  -- Prove the square identity in the substitution algebra, for the whole radicand.
  have hS : S ^ 2 = R := by
    rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
      ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  unfold R at hS
  unfold a
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  -- Eliminate the square root and its derivative before extracting coefficients.
  have key :
      (4 * X + 4 * X ^ 2 - 84 * X ^ 3 + 12 * X ^ 4 + 160 * X ^ 5 - 16 * X ^ 6
        - 80 * X ^ 7) * d⁄dX ℚ G + (8 * X + 32 * X ^ 2 - 40 * X ^ 3 - 8 * X ^ 5
        - 40 * X ^ 6) * G =
      4 * X + 20 * X ^ 2 - 12 * X ^ 3 - 60 * X ^ 4 := by
    linear_combination -(X + 5 * X ^ 2) * ((-2 + 8 * X - 8 * X ^ 3) * h2 - (4
      - 12 * X ^ 2) * hG + (S * h1 - 2 * d⁄dX ℚ S * hS))
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul,
    coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
