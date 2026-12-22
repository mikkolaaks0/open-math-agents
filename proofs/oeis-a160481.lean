import OMAStatements.S_oeis_a160481

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a160481.lean (via LTS Wiki)

open OMA.S_oeis_a160481 Finset

lemma E (n : ℕ) : a n = ∑ i ∈ range (n - 1), beta n (i + 1) := by
  simp only [a, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Nat.add_comm 1]

lemma R (k : ℕ) : a (k + 2) = 4 * ((k : ℤ) + 1) * k * a (k + 1) - (2 * k).factorial := by
  have A : ∑ i ∈ range k, beta (k + 2) (i + 1 + 1) = (2 * ((k + 1 : ℕ) : ℤ) - 1) ^ 2 *
      ∑ i ∈ range k, beta (k + 1) (i + 1 + 1) - ∑ i ∈ range k, beta (k + 1) (i + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by rw [beta, if_neg (by simp at hi; omega), if_neg (by omega)]
  have B := sum_range_succ' (fun i => beta (k + 1) (i + 1)) k
  rw [sum_range_succ, show beta (k + 1) (k + 1) = 0 by rw [beta, if_pos le_rfl], add_zero, zero_add] at B
  rw [E, E, show k + 2 - 1 = k + 1 by rfl, Nat.add_sub_cancel, sum_range_succ', zero_add,
    beta, if_neg (by omega), if_pos rfl, show 2 * (k + 1) - 2 = 2 * k by omega]
  push_cast at A ⊢; linear_combination A - (2 * ((k : ℤ) + 1) - 1) ^ 2 * B

lemma K (k : ℕ) : a (k + 2) = (2 * k + 1).factorial - 2 ^ (2 * k + 1) * (k + 1).factorial * k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [R, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp [Nat.factorial_succ, pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a160481.main := by
  rintro (_|_|k) hn <;> try omega
  rw [K, show 2 * (k + 2) - 3 = 2 * k + 1 by omega]; simp
