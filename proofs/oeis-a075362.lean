import OMAStatements.S_oeis_a075362

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a075362.lean (via LTS Wiki)

open OMA.S_oeis_a075362 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a075362.main := by
  intro n _
  have h (q : ℕ) (hq : q ≤ n + 1) :
      6 * ∑ k ∈ range (q+1), (n+1-k)*k + q*(q+1)*(2*q+1) = 3*(n+1)*q*(q+1) := by
    induction' q with q ih
    · simp
    rw [sum_range_succ]
    have := ih (by omega)
    zify [hq] at *
    linarith
  have := h ((n+1)/2) (by omega)
  unfold antidiag tri
  rw [← sum_filter]
  convert_to ∑ k ∈ range ((n+1)/2+1), (n+1-k)*k = _
  · congr 2; ext; simp; omega
  obtain ⟨t, rfl | rfl⟩ := n.even_or_odd' <;>
    simp [a023855, Nat.mul_add_div, add_assoc] at this ⊢ <;>
    symm <;> apply Nat.div_eq_of_eq_mul_left <;> linarith
