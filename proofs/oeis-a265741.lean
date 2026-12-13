import OMAStatements.S_oeis_a265741

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a265741.lean#L16-L48 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a265741.lean#L52-L63 (via LTS Wiki)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- The finite minimum argument in the original proof builds on @AkiRA-COM-FP.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a265739.lean#L4-L14

theorem OMA.solution : type_of% @OMA.S_oeis_a265741.main := by
  have approx (x : ℝ) (N : ℕ) : ∃ k : ℕ, N < k ∧ ∃ m : ℤ,
      x * k - 1 / (k : ℝ) ≤ m ∧ (m : ℝ) ≤ x * k + 1 / (k : ℝ) := by
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (Set.Icc 1 (N + 1))
      (fun j : ℕ => |(j : ℝ) * x - round ((j : ℝ) * x)|) (Set.finite_Icc _ _) ⟨1, by simp⟩
    -- Either an exact multiple scales, or Dirichlet improves the finite minimum.
    by_cases e : (j : ℝ) * x = round ((j : ℝ) * x)
    · have hj' := hj.1
      have h : 0 ≤ 1 / ((j : ℝ) * (N + 1)) := by positivity
      have eq := congrArg (· * ((N : ℝ) + 1)) e
      refine ⟨j * (N + 1), by nlinarith, round ((j : ℝ) * x) * ((N : ℤ) + 1), ?_, ?_⟩ <;>
        push_cast <;> linarith
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 e))
    obtain ⟨k, hk, hkM, h⟩ := Real.exists_nat_abs_mul_sub_round_le x M.succ_pos
    have b := abs_le.mp (h.trans
      (one_div_le_one_div_of_le (Nat.cast_pos.2 hk) (by norm_cast; omega)))
    refine ⟨k, ?_, round (k * x), by linarith [b.2], by linarith [b.1]⟩
    by_contra! hkN
    exact not_lt_of_ge (hmin k ⟨hk, by omega⟩)
      ((h.trans (one_div_le_one_div_of_le (by positivity) (by norm_num))).trans_lt hM)
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨k, hk, m, hl, hu⟩ := approx (Real.exp 1) N.toNat
  have hN : (N : ℝ) < k := by exact_mod_cast (show N < (k : ℤ) by omega)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have := (div_le_one (by linarith : (0 : ℝ) < k)).2 hk'
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Nat.cast_nonneg (α := ℝ) k)
  exact ⟨m, ⟨k, by omega, hl, hu⟩, by exact_mod_cast (show (N : ℝ) < m by linarith)⟩
