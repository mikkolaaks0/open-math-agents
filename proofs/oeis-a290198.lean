import OMAStatements.S_oeis_a290198

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L12-L21 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L23-L32 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L34-L36 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L38-L41 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L43-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L49-L52 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.lean#L56-L66 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H1.lean#L8-L11 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L8-L25 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L27-L27 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L29-L45 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L47-L50 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L52-L64 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L66-L84 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a290198.R1.H2.lean#L88-L88 (via LTS Wiki)
/- Robert Price's Rule 721 sequence, conjectured formulas by David A. Corneth.
Statement #16857, original proof #24375, earlier shortening #47165.
The light-cone argument comes from the companion sequences A290196 and A290197. -/
open OMA.S_oeis_a290198

private theorem outside (t : ℕ) (x y : ℤ) (h : t < x.natAbs + y.natAbs) :
    state t x y = decide (0 < t) := by
  induction t generalizing x y with
  | zero =>
    change decide (x = 0 ∧ y = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    rw [state, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega),
      ih _ _ (by omega), ih _ _ (by omega)]
    cases t <;> simp only [Nat.zero_lt_succ, decide_true] <;> rfl

private theorem stationary : state 5 = state 4 := by
  funext x y
  by_cases h : 5 < x.natAbs + y.natAbs
  · rw [outside 5 x y h, outside 4 x y (by omega)]
    rfl
  have xl : -5 ≤ x := by omega
  have xu : x ≤ 5 := by omega
  have yl : -5 ≤ y := by omega
  have yu : y ≤ 5 := by omega
  interval_cases x <;> interval_cases y <;> rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a290198.main := by
  constructor
  · intro n hn
    interval_cases n <;> decide
  intro n hn
  have hs : state n = state 4 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      refine Eq.trans ?_ stationary
      funext x y
      rw [state, ih]
      rfl
  have diagonal (k : ℕ) : state n k k = decide (k ≠ 0) := by
    rw [hs]
    by_cases h : 2 < k
    · rw [outside 4 _ _ (by omega), decide_eq_true (by omega : k ≠ 0)]
      rfl
    interval_cases k <;> rfl
  have g := geom_sum_mul_add (1 : ℤ) (n+1)
  rw [one_add_one_eq_two, mul_one, Finset.sum_range_succ', pow_zero] at g
  rw [a, Finset.sum_range_succ']
  simp_rw [diagonal]
  simp
  omega
