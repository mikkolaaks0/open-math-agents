import OMAStatements.S_oeis_a257300

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a257300.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The numerator differs from the polynomial part by just -S.
open PowerSeries OMA.S_oeis_a257300

theorem OMA.solution : type_of% @OMA.S_oeis_a257300.main := by
  let D := d⁄dX ℚ
  have ode (T : ℚ⟦X⟧) (q : T = -S) :
      2 * S ^ 2 * D T = D (S ^ 2) * T := by
    rw [q]; simp [D]; ring
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q : -C 4 * D A + C 20 * D A * X - C 24 * D A * X ^ 2 - C 8 * D A * X ^ 3 + C 24 * D A * X ^ 4 - C 4 * D A * X ^ 5 + C 12 * D A * X ^ 6 + C 8 * A - C 48 * A * X + C 48 * A * X ^ 2 + C 4 * A * X ^ 4 + C 36 * A * X ^ 5 =
      C 4 - C 36 * X + C 24 * X ^ 2 - C 8 * X ^ 3 - C 24 * X ^ 4 := by
    have h := ode (A * (2 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4) - (3 - 5 * X + 2 * X ^ 2 - 2 * X ^ 3)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [D, s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination -h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;> simp [D, coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination -1 / 4 * c
