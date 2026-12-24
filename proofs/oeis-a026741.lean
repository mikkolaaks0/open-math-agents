import OMAStatements.S_oeis_a026741

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a026741.lean (via LTS Wiki)

open OMA.S_oeis_a026741 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026741.main := by
  intro p n hp hn
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [a, hp.pos, show m ≠ 0 by grind]
  · have c := (hp.coprime_iff_not_dvd.mpr h).symm
    simp [a, ← Nat.dvd_iff_mod_eq_zero, h, c.lcm_eq_mul, c.gcd_eq_one, Nat.div_self hn, mul_comm]
