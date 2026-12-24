import OMAStatements.S_oeis_a124598

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a124598.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a124598.main := by
  rintro p ⟨_, k, s, hk, hs, _, rfl, h, h'⟩
  exact ⟨k, s, hk, hs, by simp [List.map_replicate, h, h']⟩
