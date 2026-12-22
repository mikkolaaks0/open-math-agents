import OMAStatements.S_oeis_a039692

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a039692.lean (via LTS Wiki)

/- R. J. Mathar's row-sum conjecture for A039692, using Vladimir Kruchinin's entry
formula. First Lean proof in PR #25469. Its exchange of sums and Fibonacci diagonal
are retained here. Summing the Stirling recurrence directly gives the factorial. -/

open Finset OMA.S_oeis_a039692 Nat

private lemma r (n k : ℕ) (h : k ≤ n) :
    ∑ m ∈ range (n + 1), stirlingFirst k m = k.factorial := by
  induction k with
  | zero => simp [sum_range_succ', stirlingFirst]
  | succ k i =>
    have p := i (by omega)
    have q := p
    rw [sum_range_succ', factorial_succ]
    rw [sum_range_succ, stirlingFirst_eq_zero_of_lt (by omega), add_zero] at p
    rw [sum_range_succ'] at q
    simp [stirlingFirst_succ_succ, sum_add_distrib, ← mul_sum, p, Nat.add_mul]
    cases k <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a039692.main := by
  intro n _
  unfold entry
  rw [← mul_sum, sum_comm, fib_succ_eq_sum_choose,
    sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun k h => ?_
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, r n k (by simpa using h)]
  field_simp

