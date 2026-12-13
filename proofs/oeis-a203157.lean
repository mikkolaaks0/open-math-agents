import OMAStatements.S_oeis_a203157

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/af39900b16c20a9422a6fc881aba465cd0f0cf6a/proofs/oeis-a203157.lean (via LTS Wiki)
-- Based on the product identity in the proofs of Stefano299 (#28304) and
-- JustinPP142857 (receipt 21977). Prove the two identities in a single local induction.
open OMA.S_oeis_a203157 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203157.main := by
  have rows (n : ℕ) : 2 * tri n = (n : ℤ) * (n + 1) ∧
      ((n : ℤ) + 1) * a n = 2 * n * (products n).1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      simp only [a, products, tri, Int.natCast_succ] at ih ⊢
      constructor <;> grind
  rintro (_ | n) hn
  · omega
  have := rows n
  simp only [a, products, tri, Int.natCast_succ, Nat.add_one_sub_one] at this ⊢
  grind
