import OMAStatements.S_oeis_a316679

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a316679.lean (via LTS Wiki)
-- @sobrien032's five-cycle is a finite invariant of the decimal map.
open OMA.S_oeis_a316679 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316679.main) := by
  intro h
  let C := [1376, 8016, 5346, 2970, 1650]
  have F : ∀ x ∈ C, step x ∈ C ∧ step x ≠ x ∧ ¬ 8016 < x := by decide
  have mem : ∀ k, orbit 1376 k ∈ C :=
    Nat.rec (by decide) fun _ ih => (F _ ih).1
  have A k := (F _ (mem k)).2
  rcases h 1376 (by decide) with ⟨k, e⟩ | grows
  · exact (A k).1 e
  · obtain ⟨k, hk⟩ := grows 8016
    exact (A k).2 (hk k le_rfl)
