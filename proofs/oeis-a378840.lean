import OMAStatements.S_oeis_a378840

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a378840.lean (via LTS Wiki)
-- Equal cubes with these constant terms give the same series.
-- Divisibility of power differences then suffices for uniqueness.
open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a378840.main := by
  rintro A C B rfl h0 hA hB
  have hc : constantCoeff C = 1 := by simpa using h0
  set D := 1 + X * C ^ 4 * (1 + C) with hd
  have eq : C = D := by
    have e : (C - D) * (C ^ 2 + C * D + D ^ 2) = 0 := by linear_combination hA
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp e).resolve_right
    intro h
    have := congrArg constantCoeff h
    norm_num [hd, hc] at this
  obtain ⟨G, hg⟩ := dvd_add (sub_dvd_pow_sub_pow C B 4) (sub_dvd_pow_sub_pow C B 5)
  have e : (C - B) * (1 - X * G) = 0 := by
    rw [hd] at eq
    linear_combination eq - hB + X * hg
  have h : 1 - X * G ≠ 0 := fun h => by simpa using congrArg constantCoeff h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h)]
