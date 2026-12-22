import OMAStatements.S_oeis_a261681

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a261681.lean (via LTS Wiki)

open Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a261681.main := by
  intro n h
  rcases Nat.exists_eq_add_of_le' h with ⟨k,rfl⟩
  have u (i : ℕ) : ((2*i+1) * (2*i).choose i : ℤ) = (2*i+1).choose i * (i+1) := by
    rw [← choose_symm_half]
    exact_mod_cast add_one_mul_choose_eq (2*i) i
  have q (i : ℕ) : ((2*i+2).choose (i+1) : ℤ) = 2 * (2*i+1).choose i := by
    rw [choose_succ_succ', choose_symm_half]
    push_cast; ring
  have := u (k/2+1)
  have := q (k/2)
  have := q (k/2+1)
  rcases even_or_odd' k with ⟨i,rfl|rfl⟩
  all_goals
    have := u i
    have := u (i+2)
    simp [OMA.S_oeis_a261681.a, mul_add, add_assoc, pow_succ,
      mul_add_div two_pos] at *
    grind
