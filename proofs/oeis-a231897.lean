import OMAStatements.S_oeis_a231897

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a231897.lean (via LTS Wiki)

open OMA.S_oeis_a231897

-- Credit: @mikkolaaks0
theorem W (x : ℕ) : wt (1 + 2 * x) = 1 + wt x := by
  unfold wt
  rw [Nat.digits_add 2 (by decide) 1 x (by decide) (by simp), List.sum_cons]

theorem P (k y : ℕ) : wt (2 ^ k * y) = wt y := by
  rcases y.eq_zero_or_pos with rfl | h
  · simp
  simp [wt, Nat.digits_base_pow_mul (by decide : 1 < 2) h]

theorem M (j : ℕ) : wt (2 ^ j - 1) = j := by
  induction j with
  | zero => simp [wt]
  | succ j ih =>
    rw [show 2 ^ (j + 1) - 1 = 1 + 2 * (2 ^ j - 1) by have := @Nat.one_le_two_pow j; rw [pow_succ]; omega, W, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a231897.main := fun n => by
  rcases n with _ | k
  · exact ⟨0, by simp [wt]⟩
  refine ⟨2 ^ (k + 1) - 1, ?_⟩
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ k ≠ 0 by positivity)
  rw [show (2 ^ (k + 1) - 1) ^ 2 = 1 + 2 * (2 ^ (k + 1) * s) by
    rw [show 2 ^ (k + 1) = (s + 1) * 2 by rw [pow_succ, hs], show (s + 1) * 2 - 1 = 2 * s + 1 by omega]; ring,
    W, P, show s = 2 ^ k - 1 by omega, M]
  ring
