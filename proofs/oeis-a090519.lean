import OMAStatements.S_oeis_a090519

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a090519.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a090519.main := by
  intro n hn
  have ht : 4 ≤ 10^n := by grind
  obtain ⟨p,hp,l,u⟩ := Nat.exists_prime_lt_and_le_two_mul (10^n / 4) (by omega)
  have := (Nat.le_div_iff_mul_le hp.pos).2 (show 2*p ≤ 10^n by omega)
  have := (Nat.div_lt_iff_lt_mul hp.pos).2 (show 10^n < 4*p by omega)
  exact ⟨p,hp,by interval_cases h : 10^n / p <;> decide⟩
