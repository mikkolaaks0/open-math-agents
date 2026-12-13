import OMAStatements.S_oeis_a381238

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a381238.lean (via LTS Wiki)
-- Source: https://oeis.org/A381238
open OMA.S_oeis_a381238 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a381238.main) := by
  intro h
  obtain ⟨_ | n, hn⟩ := h 0
  · simp [a, b] at hn
  have hz : Real.cos (b n) = 0 := by
    by_contra hc
    have : (1 : ℤ) ≤ a (n + 1) := Int.le_floor.mpr (by
      rw [Int.cast_one, b]
      exact (one_le_div₀ (sq_pos_of_ne_zero hc)).mpr (Real.cos_sq_le_one _))
    omega
  -- With division by zero defined as zero, the next two iterates are 0 and 1.
  have per : Function.Periodic b (n + 2) := by
    intro k
    induction k with
    | zero => simp [b, hz]
    | succ k ih =>
      rw [Nat.succ_add]
      exact congrArg (fun t => 1 / Real.cos t ^ 2) ih
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))
  refine ((Set.finite_le_nat (n + 2)).image a).subset ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := h k
  exact ⟨j % (n + 2), (Nat.mod_lt j (Nat.succ_pos (n + 1))).le,
    (congrArg Int.floor (per.map_mod_nat j)).trans hj⟩
