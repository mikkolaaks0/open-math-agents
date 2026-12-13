import OMAStatements.S_oeis_a282031

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a282031.lean (via LTS Wiki)
-- Thomas Baruchel's identity, formalized by @krezojh.
open OMA.S_oeis_a282031 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a282031.main := by
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [A122858, A229616, A282031]
  -- All three weights depend only on the same residue modulo six.
  simp only [A122858, A229616, A282031, hn, if_false, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro d _
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  rw [← Nat.mod_mod_of_dvd d (by decide : 2 ∣ 6),
    ← Nat.mod_mod_of_dvd d (by decide : 3 ∣ 6)]
  unfold weight229616
  have := Nat.mod_lt d (by decide : 0 < 6)
  interval_cases d % 6 <;> norm_num <;> ring
