import OMAStatements.S_oeis_a293013

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a293013.lean#L14-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a293013.lean#L18-L22 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a293013.lean#L26-L45 (via LTS Wiki)
-- Peter Bala's conjecture. Move the factorial between the two binomial factors
-- so that either argument can be reduced as a polynomial modulo k.
open Finset OMA.S_oeis_a293013

theorem OMA.solution : type_of% @OMA.S_oeis_a293013.main := by
  intro n k _
  have exchange (x y i : ℕ) :
      (x.choose i * y.descFactorial i : ZMod k) =
        (descPochhammer (ZMod k) i).eval (x : ZMod k) * y.choose i := by
    rw [descPochhammer_eval_eq_descFactorial]
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  rw [sum_subset (range_mono (by omega : n + 1 ≤ n + k + 1)) fun i _ h => ?_]
  swap
  · simp [Nat.choose_eq_zero_of_lt (by simpa using h : n < i)]
  refine sum_congr rfl fun i _ => ?_
  rw [exchange, show ((n+k : ℕ) : ZMod k) = n by simp, ← exchange]
  rcases lt_or_ge n i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  cases i with
  | zero => simp
  | succ i =>
    simp [← descPochhammer_eval_eq_descFactorial, Nat.add_sub_assoc (Nat.succ_pos i),
      Nat.cast_sub h, Nat.cast_sub (show i + 1 ≤ n + k by omega)]
