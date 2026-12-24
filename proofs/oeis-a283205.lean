import OMAStatements.S_oeis_a283205

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a283205.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a283205.main := by
  intro h n
  obtain ⟨x,y,z,w,_,e,u,v⟩ := h n
  exact ⟨_,_,⟨x,y,rfl,u⟩,⟨z,w,rfl,v⟩,e.trans (add_assoc _ _ _)⟩
