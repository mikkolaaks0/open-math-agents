import OMAStatements.S_oeis_a128734

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a128734.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a128734

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128734.main := by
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
      C 24 * D (D (D A)) * X ^ 3 - C 156 * D (D (D A)) * X ^ 4 + C 192 * D (D (D A)) * X ^ 5
        - C 60 * D (D (D A)) * X ^ 6 - C 280 * D (D A) * X ^ 2 + C 1448 * D (D A) * X ^ 3
        - C 1376 * D (D A) * X ^ 4 + C 280 * D (D A) * X ^ 5 + C 1040 * D A * X
        - C 4560 * D A * X ^ 2 + C 3776 * D A * X ^ 3 - C 560 * D A * X ^ 4 - C 1040 * A
        + C 5760 * A * X - C 4800 * A * X ^ 2 + C 560 * A * X ^ 3 =
      0 := by
    refine mul_left_cancel₀ (a := (-16 + 432 * X - 4920 * X ^ 2 + 30720 * X ^ 3 - 114729 * X ^ 4 + 264201 * X ^ 5 - 379152 * X ^ 6
        + 343482 * X ^ 7 - 196314 * X ^ 8 + 68660 * X ^ 9 - 13425 * X ^ 10 + 1125 * X ^ 11 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 * X - 11 * X ^ 2 + 11 * X ^ 3 - 3 * X ^ 4)
      (A * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3) - (-2 * X + 17 * X ^ 2 - 40 * X ^ 3 + 26 * X ^ 4 - 5 * X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-12 * X ^ 2 + 192 * X ^ 3 - 1119 * X ^ 4 + 2841 * X ^ 5 - 2994 * X ^ 6
      + 1365 * X ^ 7 - 225 * X ^ 8) * h3 + (152 * X - 2636 * X ^ 2 + 16598 * X ^ 3
      - 45535 * X ^ 4 + 52228 * X ^ 5 - 25945 * X ^ 6 + 4650 * X ^ 7) * h2 + (-520 + 9560 * X
      - 64440 * X ^ 2 + 190538 * X ^ 3 - 238045 * X ^ 4 + 129615 * X ^ 5 - 25650 * X ^ 6) * h
  have c := congrArg (coeff (k + 5)) q
  rcases k with _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
