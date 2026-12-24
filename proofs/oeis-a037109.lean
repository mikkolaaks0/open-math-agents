import OMAStatements.S_oeis_a037109

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a037109.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨Nat.rec 3 (fun _ => OMA.S_oeis_a037109.a037109Step), ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro b ⟨h, s⟩
  funext n
  exact Nat.rec h (fun i ih => by rw [s, ih]) n
