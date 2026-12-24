import OMAStatements.S_oeis_a393336

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a393336.lean (via LTS Wiki)

open OMA.S_oeis_a393336 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a393336.main := by
  intro z
  suffices ∃ n ≠ 0, ∀ p, weight (digits 2 n) p = z by
    obtain ⟨n,hn,h⟩ := this
    exact ⟨n, by simpa [a,hn] using h 1⟩
  induction z using Int.induction_on
  · refine ⟨9, by decide, fun p => ?_⟩
    rw [show digits 2 9 = [1,0,0,1] by decide +kernel]
    simp [weight] <;> omega
  case' succ i h =>
    obtain ⟨n,hn,H⟩ := h
    refine ⟨0 + 2*(1 + 2*n), by omega, fun p => ?_⟩
  case' pred i h =>
    obtain ⟨n,hn,H⟩ := h
    refine ⟨1 + 2*(0 + 2*n), by omega, fun p => ?_⟩
  all_goals
    simp (disch := omega) only [digits_add, weight, H]
    simp <;> omega
