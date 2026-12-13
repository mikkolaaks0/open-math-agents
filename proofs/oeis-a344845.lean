import OMAStatements.S_oeis_a344845

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a344845.lean#L7-L49 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a344845.lean#L51-L62 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a344845.lean#L64-L69 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a344845.lean#L73-L102 (via LTS Wiki)
-- Related use of irrationality: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a344710.lean#L51-L68
-- OEIS A344845. Statement credit: @joaonevess.
-- Keep the previous proof's right triangle for existence. For each side,
-- multiply its excess squared length by twice the opposite dot product
-- plus the minimum squared length. The three terms sum to 4D² - 3m².
open OMA.S_oeis_a344845

theorem OMA.solution : type_of% @OMA.S_oeis_a344845.main := by
  intro n hn
  have inf : {k | IsSumTwoSq k}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => k ^ 2)
      (Nat.pow_left_injective (by decide)) fun k => ⟨k, 0, by simp⟩
  have pos : 0 < m n :=
    lt_of_le_of_lt (Nat.zero_le _) (Nat.nth_strictMono inf (show 0 < n by omega))
  obtain ⟨x, y, hxy⟩ : IsSumTwoSq (m n) := Nat.nth_mem_of_infinite inf n
  have ne : {t : ℕ | ∃ A B C : ℤ × ℤ, NonObtuse A B C ∧ shortest A B C = (m n : ℤ) ∧
      t = twiceArea A B C}.Nonempty := by
    refine ⟨_, (0, 0), ((x : ℤ), (y : ℤ)), (-(y : ℤ), (x : ℤ)), ?_, ?_, rfl⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp only [dotAt] <;> nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
    · rw [← hxy]
      simp only [shortest, sqd, Nat.cast_add, Nat.cast_pow]
      rw [min_eq_right]
      · ring
      · rw [le_min_iff]
        constructor <;> nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
  obtain ⟨A, B, C, ⟨p, q, r⟩, h, e⟩ := Nat.sInf_mem ne
  have sides := le_of_eq h.symm
  simp only [shortest, le_min_iff, sqd] at sides
  obtain ⟨⟨u, v⟩, w⟩ := sides
  unfold dotAt at p q r
  have weight {s d : ℤ} (hs : (m n : ℤ) ≤ s) (hd : 0 ≤ d) :=
    mul_nonneg (sub_nonneg.mpr hs) (add_nonneg (mul_nonneg zero_le_two hd) (Int.natCast_nonneg (m n)))
  have key : 3 * (m n : ℤ) ^ 2 ≤ 4 * (a n : ℤ) ^ 2 := by
    change a n = twiceArea A B C at e
    rw [e, twiceArea, Int.natAbs_sq]
    linarith only [weight u r, weight v p, weight w q]
  apply lt_of_le_of_ne
  · have bound : 3 * (m n : ℝ) ^ 2 ≤ 4 * (a n : ℝ) ^ 2 := by exact_mod_cast key
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [bound]
  · have irr : Irrational (Real.sqrt (3 / 4)) := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa using Nat.prime_three.irrational_sqrt.div_natCast (show (2 : ℕ) ≠ 0 by decide)
    exact (irr.mul_natCast pos.ne').ne_nat _
