import OMAStatements.S_oeis_a305314

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a305314.lean#L3-L24 (via LTS Wiki)
-- Cassini at the even index 2n+2 gives the Markoff equation after one Fibonacci recurrence.
theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_pos.2 (by omega), Nat.fib_mono (by omega), ?_⟩
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2*n+2 : ℕ) : ℤ)
  rw [show ((2*n+2 : ℕ) : ℤ) + 1 = ((2*n+3 : ℕ) : ℤ) by omega,
      show ((2*n+2 : ℕ) : ℤ) - 1 = ((2*n+1 : ℕ) : ℤ) by omega,
      Int.natAbs_natCast, (show Even (2*n+2) from ⟨n+1, by omega⟩).neg_one_pow] at h
  simp only [Int.fib_natCast] at h
  rw [show 2*n+3 = 2*n+1+2 by omega, @Nat.fib_add_two (2*n+1)] at h ⊢
  zify at h ⊢
  linear_combination -h
