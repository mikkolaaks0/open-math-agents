import OMAStatements.S_oeis_a128726

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a128726.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a128726

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a128726.main := by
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
      C 8 * D (D (D A)) * X ^ 2 - C 52 * D (D (D A)) * X ^ 3 + C 64 * D (D (D A)) * X ^ 4
        - C 20 * D (D (D A)) * X ^ 5 - C 24 * D (D A) * X + C 24 * D (D A) * X ^ 2
        + C 140 * D (D A) * X ^ 3 - C 100 * D (D A) * X ^ 4 + C 32 * D A - C 24 * D A * X
        - C 8 * D A * X ^ 2 - C 80 * D A * X ^ 3 + C 16 * A =
      0 := by
    refine mul_left_cancel₀ (a := (16 - 448 * X + 5416 * X ^ 2 - 37144 * X ^ 3 + 160105 * X ^ 4 - 455938 * X ^ 5 + 882765 * X ^ 6
        - 1184256 * X ^ 7 + 1112958 * X ^ 8 - 734252 * X ^ 9 + 336974 * X ^ 10
        - 104936 * X ^ 11 + 21065 * X ^ 12 - 2450 * X ^ 13 + 125 * X ^ 14 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 9 * X + 6 * X ^ 2 - X ^ 3)
      (A * (8 - 56 * X + 90 * X ^ 2 - 52 * X ^ 3 + 10 * X ^ 4) - (-2 + 15 * X - 29 * X ^ 2 + 21 * X ^ 3 - 5 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    have h3 := congrArg D h2
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2 h3
    simp only [map_ofNat] at h h2 h3 ⊢
    linear_combination (4 * X ^ 2 - 68 * X ^ 3 + 445 * X ^ 4 - 1420 * X ^ 5 + 2363 * X ^ 6
      - 2140 * X ^ 7 + 1051 * X ^ 8 - 260 * X ^ 9 + 25 * X ^ 10) * h3 + (-12 * X + 276 * X ^ 2
      - 2291 * X ^ 3 + 8932 * X ^ 4 - 17755 * X ^ 5 + 18876 * X ^ 6 - 10721 * X ^ 7
      + 3020 * X ^ 8 - 325 * X ^ 9) * h2 + (16 - 384 * X + 3688 * X ^ 2 - 16753 * X ^ 3
      + 38493 * X ^ 4 - 47350 * X ^ 5 + 31066 * X ^ 6 - 10065 * X ^ 7 + 1225 * X ^ 8) * h
  have c := congrArg (coeff (k + 2)) q
  rcases k with _ | _ | _ | k <;>
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c
