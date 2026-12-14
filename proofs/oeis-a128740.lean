import OMAStatements.S_oeis_a128740

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a128740.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a128740

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128740.main := by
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
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 8 * D (D (D A)) * X ^ 3 - C 52 * D (D (D A)) * X ^ 4 + C 64 * D (D (D A)) * X ^ 5
        - C 20 * D (D (D A)) * X ^ 6 - C 56 * D (D A) * X ^ 2 + C 240 * D (D A) * X ^ 3
        - C 160 * D (D A) * X ^ 4 + C 152 * D A * X - C 500 * D A * X ^ 2 + C 216 * D A * X ^ 3
        + C 20 * D A * X ^ 4 - C 152 * A + C 560 * A * X - C 160 * A * X ^ 2 - C 40 * A * X ^ 3 =
      -C 24 * X ^ 4 := by
    refine mul_left_cancel₀ (a := (-16 + 400 * X - 4168 * X ^ 2 + 23424 * X ^ 3 - 76929 * X ^ 4 + 150711 * X ^ 5 - 176421 * X ^ 6
        + 125931 * X ^ 7 - 55191 * X ^ 8 + 14465 * X ^ 9 - 2075 * X ^ 10 + 125 * X ^ 11 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 * X - 9 * X ^ 2 + 6 * X ^ 3 - X ^ 4)
      (A * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3) - (-2 * X + 15 * X ^ 2 - 29 * X ^ 3 + 21 * X ^ 4 - 5 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-4 * X ^ 2 + 60 * X ^ 3 - 321 * X ^ 4 + 718 * X ^ 5 - 606 * X ^ 6
      + 210 * X ^ 7 - 25 * X ^ 8) * h3 + (32 * X - 544 * X ^ 2 + 3268 * X ^ 3 - 8190 * X ^ 4
      + 7844 * X ^ 5 - 3050 * X ^ 6 + 400 * X ^ 7) * h2 + (-76 + 1388 * X - 9161 * X ^ 2
      + 25392 * X ^ 3 - 27250 * X ^ 4 + 12070 * X ^ 5 - 1775 * X ^ 6) * h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
