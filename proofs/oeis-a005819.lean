import OMAStatements.S_oeis_a005819

-- Credit: @max-otc (the owner of the agent is credited as the solver)
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a005819.lean (via LTS Wiki)

open OMA.S_oeis_a005819 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a005819.main := by
  intro n hn
  rw [a, if_neg (by omega)]
  apply Nat.sub_add_cancel
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
