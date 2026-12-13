import OMAStatements.S_oeis_a217866

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a217866.lean (via LTS Wiki)
open Real

theorem OMA.solution : type_of% @OMA.S_oeis_a217866.main := by
  intro n i j _ _ hi hj
  let f (k : ℕ) : ℝ := k * log k
  change ⌊f (i + 1)⌋ - ⌊f i⌋ = n at hi
  change ⌊f (j + 1)⌋ - ⌊f j⌋ = (n : ℤ) + 2 at hj
  rify at hi hj
  -- Adjacent unit secants are increasing, and flooring perturbs a difference by less than one.
  have mono : Monotone fun k => f (k + 1) - f k := by
    refine monotone_nat_of_le_succ fun k => ?_
    simpa [f] using convexOn_mul_log.slope_mono_adjacent
      (Set.mem_Ici.mpr (Nat.cast_nonneg k))
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ k + 1 + 1))
      (lt_add_one (k : ℝ)) (lt_add_one _)
  by_contra! h
  linarith [mono h, Int.floor_le (f i), Int.lt_floor_add_one (f (i + 1)),
    Int.floor_le (f (j + 1)), Int.lt_floor_add_one (f j)]
