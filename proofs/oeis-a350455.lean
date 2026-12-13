import OMAStatements.S_oeis_a350455

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a350455.lean#L3-L14 (via LTS Wiki)
-- OEIS A350455. Statement credit: @sobrien032.
-- The lesser Goldbach prime indexes the product in this row.
theorem OMA.solution : type_of% @OMA.S_oeis_a350455.main := by
  intro gold n hn
  obtain ⟨p, q, hp, hq, e⟩ := gold (2*n) (by omega) ⟨n, by omega⟩
  have := hp.two_le
  have := hq.two_le
  apply List.ne_nil_of_mem (a := p*q)
  refine List.mem_filterMap.mpr ⟨min p q, List.mem_range'_1.mpr (by omega), ?_⟩
  rw [← e]
  rcases min_choice p q with h | h <;> simp [h, hp, hq, mul_comm]
