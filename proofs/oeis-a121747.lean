import OMAStatements.S_oeis_a121747

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a121747.lean (via LTS Wiki)

open OMA.S_oeis_a121747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121747.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd' <;> cases i <;>
    simp [a, d, Nat.factorial_succ, mul_add, add_assoc, Nat.mul_add_div (by decide : 2 > 0)] <;> ring
