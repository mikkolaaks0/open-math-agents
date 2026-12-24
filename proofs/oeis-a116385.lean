import OMAStatements.S_oeis_a116385

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a116385.lean (via LTS Wiki)

open OMA.S_oeis_a116385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a116385.main := by
  intro n hn
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> decide +kernel
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← Int.cast_inj (α := ℚ)]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp (disch := omega) [a, besselCoeff, mul_add, add_assoc, Nat.mul_add_div,
    Nat.mul_add_mod, show ∀ c d, d ≤ c → d ≤ 2*i+c by omega, Nat.cast_choose ℚ,
    show ∀ m c, m ≤ c → 2*i+c-(i+m) = i+(c-m) by omega, show ∀ c, 2*i+c-i = i+c by omega,
    Nat.factorial_succ] <;>
  field_simp <;> ring
