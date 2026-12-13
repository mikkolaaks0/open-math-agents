import OMAStatements.S_oeis_a299741

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a299741.lean#L3-L13 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a299741.lean#L15-L16 (via LTS Wiki)
-- Evaluation preserves both initial values and the two-step recurrence.
open OMA.S_oeis_a299741 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a299741.main := by
  intro i j
  induction j using Nat.twoStepInduction <;> simp [a, p, *, mul_comm]
