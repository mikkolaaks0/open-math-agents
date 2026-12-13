import OMAStatements.S_oeis_a205535

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a205535.lean (via LTS Wiki)
-- At the prime 2 every residue is a square, so the first test always fails.
open OMA.S_oeis_a205535 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a205535.main) := by
  intro h
  refine (h 2 le_rfl).mp ?_ Nat.prime_two
  unfold a
  rw [dif_neg]
  rintro ⟨y, -, hy, -⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym 2, legendreSym.eq_neg_one_iff] at hy
  exact hy (FiniteField.isSquare_of_char_two (ZMod.ringChar_zmod_n 2) _)
