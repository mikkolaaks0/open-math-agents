import OMAStatements.S_oeis_a187916

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a187916.lean (via LTS Wiki)

open OMA.S_oeis_a187916

theorem s (j : ℕ) : (catalan (j + 1) : ℚ) = (4 * j + 2) / (j + 2) * catalan j := by
  have h := Nat.succ_mul_centralBinom_succ j
  simp only [← succ_mul_catalan_eq_centralBinom] at h
  qify at h
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a187916.main := by
  intro n hn
  obtain ⟨p, rfl | rfl⟩ : ∃ p, n = 2*p+5 ∨ n = 2*p+6 := ⟨(n-5)/2, by omega⟩ <;>
  simp [a, Nat.mul_add_div] <;> qify [s] <;> field_simp <;> ring
