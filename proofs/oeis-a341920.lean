import OMAStatements.S_oeis_a341920

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a341920.lean#L11-L32 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a341920.lean#L36-L54 (via LTS Wiki)
-- Upstream: https://oeis.org/A341920
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- The factorial quotients cancel after advancing 3n by three and 2n by two.
open OMA.S_oeis_a341920

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h : 5 * (n : ℚ) - 3 ≠ 0 := by linarith
  rw [a, a, Nat.cast_choose ℚ (by omega : n + 1 ≤ 3 * (n + 1)),
    Nat.cast_choose ℚ (by omega : n ≤ 3 * n),
    show 3 * (n+1) = 3*n+1+1+1 by omega,
    show 3*n+1+1+1-(n+1) = 2*n+1+1 by omega,
    show 3*n-n = 2*n by omega]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring
