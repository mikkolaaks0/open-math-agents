import OMAStatements.S_oeis_a166290

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a166290.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a166290

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a166290.main := by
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
      -C 241132 * D (D A) * X - C 241132 * D (D A) * X ^ 2 + C 2354840 * D (D A) * X ^ 3
        - C 128172 * D (D A) * X ^ 4 + C 538744 * D (D A) * X ^ 5 - C 2057228 * D (D A) * X ^ 6
        + C 666916 * D (D A) * X ^ 7 + C 1517352 * D A + C 188772 * D A * X
        - C 9077828 * D A * X ^ 2 + C 7712644 * D A * X ^ 3 + C 5034116 * D A * X ^ 4
        + C 3065260 * D A * X ^ 5 - C 1452404 * D A * X ^ 6 + C 758676 * A + C 1749944 * A * X
        - C 3336964 * A * X ^ 2 - C 6836000 * A * X ^ 3 - C 1897492 * A * X ^ 4
        + C 1570976 * A * X ^ 5 =
      C 3175824 * X ^ 3 + C 6912540 * X ^ 4 + C 1167768 * X ^ 5 + C 118572 * X ^ 6 := by
    refine mul_left_cancel₀ (a := (2 - 11 * X + 14 * X ^ 2 + 27 * X ^ 4 - 41 * X ^ 5 - 16 * X ^ 6 - 36 * X ^ 7 + 21 * X ^ 8
        + X ^ 9 + 8 * X ^ 10 - 6 * X ^ 11 + X ^ 12 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4)
      (A * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) - (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-60283 * X - 60283 * X ^ 2 + 588710 * X ^ 3 - 32043 * X ^ 4
      + 134686 * X ^ 5 - 514307 * X ^ 6 + 166729 * X ^ 7) * h2 + (379338 - 254222 * X
      - 3475117 * X ^ 2 + 953316 * X ^ 3 - 17731 * X ^ 4 + 5075740 * X ^ 5
      - 2030391 * X ^ 6) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
