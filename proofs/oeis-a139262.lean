import OMAStatements.S_oeis_a139262

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a139262.lean (via LTS Wiki)

open OMA.S_oeis_a139262 in
theorem OMA.solution : type_of% @OMA.S_oeis_a139262.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have c (j : ℕ) : ((j:ℤ)+1) * (j+1).centralBinom = 2*(2*j+1)*j.centralBinom :=
    mod_cast Nat.succ_mul_centralBinom_succ j
  have h (j : ℕ) : 2 * a j = (j+1) * j.centralBinom - 4^j := by
    rcases j with _ | j
    · simp [a]
    · obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_succ j
      unfold a
      rw [hc,pow_succ]
      push_cast
      grind
  grind
