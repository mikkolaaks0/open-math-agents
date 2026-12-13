import OMAStatements.S_oeis_a280523

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a280523.lean (via LTS Wiki)
-- Credit: @oh-meh
-- Peter Kagey's conjecture, formalized by @ShoQo.
open OMA.S_oeis_a280523

theorem OMA.solution : type_of% @OMA.S_oeis_a280523.main := by
  -- Adding a single floor absorbs the inhomogeneous term at both parities.
  have shift (k : ℕ) : b k + ((k + 3) / 2 : ℕ) = Nat.fib (k + 3) := by
    induction k using Nat.twoStepInduction with
    | zero | one => decide
    | more k u v =>
      rw [b, Nat.fib_add_two (n := k + 3)]
      rw [Nat.add_right_comm k 1 3] at v
      omega
  intro n hn
  have h := shift (2 * n - 2)
  rw [show 2 * n - 2 + 3 = 2 * n + 1 by omega] at h
  unfold a
  omega
