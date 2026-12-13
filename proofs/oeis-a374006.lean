import OMAStatements.S_oeis_a374006

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a374006.lean (via LTS Wiki)
-- The count/nth Galois connection identifies the offset directly.
-- Split the product there and cancel the positive initial product.
open Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a374006.main := by
  intro n c
  constructor
  · intro i
    simp only [c, ← count_eq_card_filter_range, count_le_iff_le_nth infinite_setOfPred_prime]
  · rw [prod_range_add, Nat.mul_div_cancel_left]
    exact prod_pos fun i _ => (prime_nth_prime i).pos
