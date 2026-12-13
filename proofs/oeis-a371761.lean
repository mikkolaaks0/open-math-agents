import OMAStatements.S_oeis_a371761

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a371761.lean (via LTS Wiki)
-- Credit: Peter Luschny for the conjecture and @schulzee for the statement.
-- Write the dyadic row as a sum of two equal halves. The block index
-- and predecessor then simplify together in the defining recurrence.
open OMA.S_oeis_a371761 in
theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [A, B]
  | succ n ih =>
    have h : 0 < 2 ^ n := pow_pos (by decide) _
    have l : Nat.log2 (2 ^ n + 2 ^ n - 1) = n := by
      apply (Nat.log2_eq_iff (by omega)).2
      rw [pow_succ, Nat.mul_two]
      constructor <;> omega
    intro k
    rw [B, pow_succ, Nat.mul_two]
    simp only [if_neg (by omega : ¬ 2 ^ n + 2 ^ n ≤ 1), l, Nat.add_sub_cancel,
      show n + 1 + k - n - 1 = k by omega, ih]
    cases k <;> simp [A]
