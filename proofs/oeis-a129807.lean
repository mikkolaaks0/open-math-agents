import OMAStatements.S_oeis_a129807

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a129807.lean (via LTS Wiki)

open OMA.S_oeis_a129807 in
theorem OMA.solution : type_of% @OMA.S_oeis_a129807.main := by
  intro p
  by_cases h : p.Prime <;> simp [IsTerm, InA061241, InA061238, h]
  have := h.eq_two_or_odd
  omega
