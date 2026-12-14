import OMAStatements.S_oeis_a228770

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a228770.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)
-- The logarithmic derivative identity avoids division by S or V.
open PowerSeries OMA.S_oeis_a228770

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a228770.main := by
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
      -C 159844 * D (D A) * X - C 159844 * D (D A) * X ^ 2 + C 17529732 * D (D A) * X ^ 3
        - C 103847052 * D (D A) * X ^ 4 + C 240091408 * D (D A) * X ^ 5
        - C 237002304 * D (D A) * X ^ 6 + C 83547904 * D (D A) * X ^ 7 + C 9898392 * D A
        - C 104060648 * D A * X + C 381738456 * D A * X ^ 2 - C 576235608 * D A * X ^ 3
        + C 360939728 * D A * X ^ 4 - C 178143744 * D A * X ^ 5 + C 105863424 * D A * X ^ 6
        + C 19796784 * A - C 149050632 * A * X + C 362939784 * A * X ^ 2
        - C 468761376 * A * X ^ 3 + C 515996592 * A * X ^ 4 - C 221456064 * A * X ^ 5 =
      C 19477096 * X - C 159908088 * X ^ 2 + C 469167840 * X ^ 3 - C 535433256 * X ^ 4
        + C 249138072 * X ^ 5 := by
    refine mul_left_cancel₀ (a := (1 - 6 * X + 10 * X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (1 - 6 * X + 10 * X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4)
      (A * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) - (-1 + 8 * X - 18 * X ^ 2 + 9 * X ^ 3))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate the identity before expanding its polynomial coefficients.
    have h2 := congrArg D h
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (-39961 * X - 439571 * X ^ 2 + 1305436 * X ^ 3) * h2 + (2474598
      - 1828636 * X - 6831218 * X ^ 2) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
