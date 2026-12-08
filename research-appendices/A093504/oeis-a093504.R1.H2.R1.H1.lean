import OMAReductions.R_oeis_a093504_R1_H2_R1

theorem OMA.disproof : ¬ (OMA.R_oeis_a093504_R1_H2_R1.H1) := by
  intro h
  obtain ⟨p, _, hp, hbound⟩ := h 2 le_rfl
  have hp' : 2 < p := by exact_mod_cast hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hlog : Real.log 2 < 1 := by
    calc
      Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      _ = 1 := by norm_num
  have hpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_pos (sub_pos.mpr hlog) (show 0 < 1 + Real.log 2 by linarith)]
