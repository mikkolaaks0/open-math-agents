import OMAStatements.S_oeis_a112849

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a112849.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a112849.main := by
  intro a _ h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [h _ (by omega), h _ (by omega), h _ (by omega)]
  simp (disch := omega) [mul_add, add_assoc, Nat.cast_choose ℚ,
    two_mul, Nat.add_sub_assoc]
  simp [← add_assoc, Nat.factorial_succ]
  field_simp
  ring
