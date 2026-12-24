import OMAStatements.S_oeis_a229616

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a229616.lean (via LTS Wiki)

open OMA.S_oeis_a229616 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a229616.main := fun n => by
  unfold A122858 A229616 A282031
  split_ifs
  · norm_num
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro d _
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ d = 6*q+r := ⟨d/6,d%6,by omega,by omega⟩
  interval_cases r <;> simp [weight229616, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod] <;> ring
