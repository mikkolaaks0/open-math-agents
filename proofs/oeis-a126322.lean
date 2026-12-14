import OMAStatements.S_oeis_a126322

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a126322.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a126322

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main := by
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
      C 900 * D (D (D A)) * X ^ 2 - C 5400 * D (D (D A)) * X ^ 3 + C 8100 * D (D (D A)) * X ^ 4
        - C 32400 * D (D (D A)) * X ^ 6 + C 3780 * D (D A) * X - C 30780 * D (D A) * X ^ 2
        + C 58320 * D (D A) * X ^ 3 - C 330480 * D (D A) * X ^ 5 + C 24192 * D A
        - C 128952 * D A * X + C 110808 * D A * X ^ 2 - C 618192 * D A * X ^ 4 + C 145152 * A
        - C 909792 * A * X + C 1061424 * A * X ^ 2 + C 7216128 * A * X ^ 3 =
      C 163728 * X ^ 3 - C 869616 * X ^ 4 + C 3726648 * X ^ 5 - C 4776408 * X ^ 6 := by
    refine mul_left_cancel₀ (a := (1 - 6 * X + 27 * X ^ 2 - 54 * X ^ 3 + 81 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-1 + 3 * X - 9 * X ^ 2)
      (A * (18) - (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (-25 * X ^ 2 + 75 * X ^ 3 - 225 * X ^ 4) * h3 + (-105 * X + 240 * X ^ 2
      - 495 * X ^ 3) * h2 + (-672 + 1251 * X - 5553 * X ^ 2) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 36 * c
