import OMAStatements.S_oeis_a308355

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a308355.lean (via LTS Wiki)
-- The first row has just one entry, while both partitions of 2 are palindromic.
open OMA.S_oeis_a308355 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308355.main) := by
  intro h
  obtain ⟨m, hm⟩ := h 1 le_rfl
  suffices ∀ l, common [1] l ≠ 2 from this _ (hm m le_rfl)
  intro l
  cases l <;> simp [common, ite_eq_iff]
