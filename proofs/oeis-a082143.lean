import OMAStatements.S_oeis_a082143

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a082143.lean (via LTS Wiki)

open OMA.S_oeis_a082143

theorem OMA.solution : type_of% @OMA.S_oeis_a082143.main := by
  refine fun | m + 2, _ => ?_
  have h1 := Nat.add_one_mul_choose_eq (2*m+4) (m+1)
  have h2 := Nat.choose_mul_succ_eq (2*m+3) (m+1)
  rw [show 2*m+3+1-(m+1) = m+3 by omega] at h2
  qify at h1 h2
  simp only [a, T, show m+2-1=m+1 by omega]
  rw [show ((m+2:ℕ):ℤ)-1 = (m+1:ℕ) by omega, show ((m+1:ℕ):ℤ)-1 = m by omega, zpow_natCast, zpow_natCast]
  simp
  refine mul_left_cancel₀ (show (m:ℚ)+2 ≠ 0 by positivity) ?_
  grind
