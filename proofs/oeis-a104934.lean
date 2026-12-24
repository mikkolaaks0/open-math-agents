import OMAStatements.S_oeis_a104934

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a104934.lean (via LTS Wiki)

open OMA.S_oeis_a104934

theorem OMA.solution : type_of% @OMA.S_oeis_a104934.main := by
  refine ⟨rfl, ?_⟩
  rintro (_|n) h
  · omega
  change 2 * a (n+1) = b (n+1) + c n
  clear h
  induction n using Nat.twoStepInduction <;> simp only [a, b, c] at *
  omega
