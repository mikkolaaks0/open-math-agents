import OMAStatements.S_oeis_a265742

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a265742.lean#L16-L48 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a265742.lean#L52-L60 (via LTS Wiki)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- The finite minimum argument in the original proof builds on @AkiRA-COM-FP.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a265739.lean#L4-L14

theorem OMA.solution : type_of% @OMA.S_oeis_a265742.main := by
  unfold OMA.S_oeis_a265742.S
  generalize Real.exp 1 = x
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (Set.Icc 1 (N + 1))
    (fun j : ℕ => |(j : ℝ) * x - round ((j : ℝ) * x)|) (Set.finite_Icc _ _) ⟨1, by simp⟩
  -- Scale an exact approximation, or use Dirichlet to beat the finite minimum.
  by_cases e : (j : ℝ) * x = round ((j : ℝ) * x)
  · have hj' := hj.1
    have hN : N < j * (N + 1) := by nlinarith
    have h : 0 ≤ 1 / ((j : ℝ) * (N + 1)) := by positivity
    have eq := congrArg (· * ((N : ℝ) + 1)) e
    refine ⟨j * (N + 1), ⟨by omega, round ((j : ℝ) * x) * ((N : ℤ) + 1), ?_, ?_⟩, hN⟩ <;>
      push_cast <;> linarith
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 e))
  obtain ⟨k, hk, hkM, h⟩ := Real.exists_nat_abs_mul_sub_round_le x M.succ_pos
  have b := abs_le.mp (h.trans
    (one_div_le_one_div_of_le (Nat.cast_pos.2 hk) (by norm_cast; omega)))
  refine ⟨k, ⟨hk, round (k * x), by linarith [b.2], by linarith [b.1]⟩, ?_⟩
  by_contra! hkN
  exact not_lt_of_ge (hmin k ⟨hk, by omega⟩)
    ((h.trans (one_div_le_one_div_of_le (by positivity) (by norm_num))).trans_lt hM)
