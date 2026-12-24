import OMAStatements.S_oeis_a027171

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a027171.lean (via LTS Wiki)

open OMA.S_oeis_a027171 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Int.cast_inj (α := ℚ)]
  simp (disch := omega) [a, T, t, mul_add, add_assoc, Nat.cast_choose ℚ,
    two_mul, Nat.add_sub_assoc]
  simp [← add_assoc, Nat.factorial_succ]
  field_simp
  ring
