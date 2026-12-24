import OMAStatements.S_oeis_a181270

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a181270.lean (via LTS Wiki)

open OMA.S_oeis_a181270 in
theorem OMA.solution : type_of% @OMA.S_oeis_a181270.main := by
  have G : ∀ k a b c, afterFirst (k+4) a b c = 4 * afterFirst (k+3) a b c +
      4 * afterFirst (k+2) a b c - 16 * afterFirst (k+1) a b c := by
    intro k a b c
    simp only [afterFirst, Bool.not_not]
    ring
  have H : ∀ k p, beforeFirst (k+5) p = 4 * beforeFirst (k+4) p + 4 * beforeFirst (k+3) p -
      16 * beforeFirst (k+2) p := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      intro p
      have := ih p
      have := ih !p
      have := G (k+1) p p !p
      simp only [beforeFirst, Bool.not_not] at *
      linarith
  refine ⟨fun n => ?_, fun k => H k false⟩
  rcases n with _|_|_|_|_|n
  iterate 5 decide
  simp [lag, numerator, OMA.S_oeis_a181270.sequence, H]
  ring
