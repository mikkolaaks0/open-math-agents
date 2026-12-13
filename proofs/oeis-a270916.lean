import OMAStatements.S_oeis_a270916

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a270916.lean (via LTS Wiki)
-- Compare the two algorithms after scaling the remainder by √2.
-- The threshold is irrational at every step, so its ceiling satisfies the
-- strict greedy inequality. Each update subtracts a rational number.
open OMA.S_oeis_a270916 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270916.main := by
  have hp : 0 < Real.sqrt 2 := by positivity
  let w (k : ℕ) : ℝ := 1 / (((k+1 : ℕ) : ℝ) + 1)
  have scale (k : ℕ) (m : ℝ) : r (k+2) / m = w k / m / Real.sqrt 2 := by
    unfold r w
    rw [Nat.cast_succ (k+1), ← div_div, div_right_comm]
  have step (k : ℕ) (hs : 1 - S (k+1) = f k / Real.sqrt 2)
      (hf : 0 < f k) (hi : Irrational (f k)) :
      (choice (S (k+1)) (k+2) : ℤ) = ⌈w k / f k⌉ ∧ S (k+2) < 1 := by
    have hx : 0 < w k / f k := by unfold w; positivity
    have irr : Irrational (w k / f k) := by
      simpa [w] using hi.ratCast_div (q := 1 / (((k+1 : ℕ) : ℚ) + 1)) (by positivity)
    have test (m : ℕ) (hm : 0 < m) :
        S (k+1) + r (k+2) / m < 1 ↔ w k / f k < m := by
      rw [add_comm, ← lt_sub_iff_add_lt, hs, scale, div_lt_div_iff_of_pos_right hp,
        div_lt_comm₀ (by exact_mod_cast hm : (0 : ℝ) < m) hf]
    have pos := Nat.ceil_pos.mpr hx
    have hit := (test _ pos).mpr (lt_of_le_of_ne (Nat.le_ceil _) (irr.ne_nat _))
    have ce : choice (S (k+1)) (k+2) = ⌈w k / f k⌉₊ := by
      unfold choice
      exact IsLeast.csInf_eq ⟨⟨pos, hit⟩,
        fun m hm => Nat.ceil_le.mpr ((test m hm.1).mp hm.2).le⟩
    refine ⟨by rw [ce, Int.natCast_ceil_eq_ceil hx.le], ?_⟩
    change S (k+1) + r (k+2) / (choice (S (k+1)) (k+2) : ℝ) < 1
    rwa [ce]
  have inv (k : ℕ) : 1 - S (k+1) = f k / Real.sqrt 2 ∧ 0 < f k ∧ Irrational (f k) := by
    induction k with
    | zero =>
      have first : choice 0 1 = 1 := by
        unfold choice
        apply IsLeast.csInf_eq
        refine ⟨⟨by decide, ?_⟩, fun _ h => h.1⟩
        simpa [r] using (div_lt_one hp).mpr Real.one_lt_sqrt_two
      simp only [S, f, first, r, Nat.cast_one, one_mul, div_one, zero_add]
      exact ⟨by rw [sub_div, div_self hp.ne'], sub_pos.mpr Real.one_lt_sqrt_two,
        by simpa using irrational_sqrt_two.sub_natCast 1⟩
    | succ k ih =>
      obtain ⟨hs,hf,hi⟩ := ih
      obtain ⟨ce,lt⟩ := step k hs hf hi
      let c := choice (S (k+1)) (k+2)
      have cast : (c : ℝ) = (⌈w k / f k⌉ : ℝ) := by exact_mod_cast ce
      have rest : f (k+1) = f k - w k / c := by rw [cast] <;> rfl
      have eq : 1 - S (k+2) = f (k+1) / Real.sqrt 2 := by
        change 1 - (S (k+1) + r (k+2) / c) = _
        rw [sub_add_eq_sub_sub, hs, scale, rest, sub_div]
      refine ⟨eq, ?_, ?_⟩
      · rw [← div_pos_iff_of_pos_right hp, ← eq]
        exact sub_pos.mpr lt
      · rw [rest]
        simpa [w] using hi.sub_ratCast (1 / (((k+1 : ℕ) : ℚ) + 1) / c)
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hs,hf,hi⟩ := inv k
  exact (step k hs hf hi).1
