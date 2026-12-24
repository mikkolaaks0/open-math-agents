import OMAStatements.S_oeis_a123167

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a123167.lean (via LTS Wiki)

open OMA.S_oeis_a123167 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123167.main := by
  have R (N D u v : ℤ) (hD : 0 < D) (hc : u*N + v*D = 1) (x : ℚ) (hx : x = N / D) :
      x.num = N := by
    rw [hx, Rat.num_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.1 ⟨u, v, hc⟩)]
  intro n hn
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain _|j := m
    · omega
    rw [show a (2*(j+1)) = 4*j+3 by simp [a]; omega]
    exact R _ (2*(j+1)^2) (-(4*j+5)) 8 (by positivity) (by push_cast; ring) _ (by
      push_cast
      field_simp
      ring)
  · rw [show a (2*m+1) = 8*m+2 by simp [a]; omega]
    exact R _ ((2*m+1)^2) (-2*(m+1)^2) (4*m+5) (by positivity) (by push_cast; ring) _ (by
      push_cast
      field_simp
      ring)
