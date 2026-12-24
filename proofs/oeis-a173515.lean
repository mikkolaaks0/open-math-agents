import OMAStatements.S_oeis_a173515

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a173515.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a173515.main := by
  intro N
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (N + 2)
  exact ⟨(N + 2)^3 - 2, by omega, 1, 1, N + 2, by decide, by decide, by omega, by omega⟩
