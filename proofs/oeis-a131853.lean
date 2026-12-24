import OMAStatements.S_oeis_a131853

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a131853.lean (via LTS Wiki)

open OMA.S_oeis_a131853

theorem OMA.solution : type_of% @OMA.S_oeis_a131853.main := by
  intro n h
  suffices ((z n).re + 2 * (z n).im - n) % 5 = 0 by simp [h] at this; omega
  clear h
  induction n using z.induct <;> rw [z] <;> simp_all <;> omega
