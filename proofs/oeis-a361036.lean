import OMAStatements.S_oeis_a361036

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a361036.lean (via LTS Wiki)
-- Peter Bala's conjecture. The OEIS entry credits Nikoloz Turazashvili
-- for the general result. Earlier project proofs include PRs #34866 and
-- #129547, and the factorial exchange also appears in A082579.
-- Related proof: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a293013.lean#L14-L45 (via LTS Wiki)
-- As in A293013, move the factorial to the argument being reduced.
-- Both arguments of the falling factorial are then polynomial modulo k
-- on the part of the sum where the binomial coefficient is nonzero.
open Finset OMA.S_oeis_a361036 in
theorem OMA.solution : type_of% @OMA.S_oeis_a361036.main := by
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
  rw [exchange, show ((n + k : ℕ) : ZMod k) = n by simp, ← exchange]
  rcases lt_or_ge n i with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  simp [← descPochhammer_eval_eq_descFactorial, Nat.cast_sub (show i ≤ n + 1 by omega),
    Nat.cast_sub (show i ≤ n + k + 1 by omega)]
