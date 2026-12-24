import OMAStatements.S_oeis_a026021

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a026021.lean (via LTS Wiki)

open OMA.S_oeis_a026021 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026021.main := by
  intro n hn
  obtain h | h := lt_or_ge n 10
  · interval_cases n <;> decide +kernel
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨j,rfl | rfl⟩ := Nat.even_or_odd' k <;>
    simp (disch := omega) [a,T,add_assoc,Nat.mul_add_div,
      Nat.cast_choose ℚ,show ∀ m c, m≤c → 2*j+c-(j+m) = j+(c-m) by omega,
      show ∀ c, 2*j+c-j = j+c by omega,Nat.factorial_succ] <;> field_simp <;> ring
