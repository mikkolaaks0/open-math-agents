import OMAStatements.S_oeis_a121584

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a121584.lean (via LTS Wiki)

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121584.main := fun
  | n + 6, _ => by
    simp [OMA.S_oeis_a121584.a, Nat.factorial_succ]
    ring_nf
    field_simp
    ring
