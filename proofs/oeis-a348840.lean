import OMAStatements.S_oeis_a348840

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a348840.lean (via LTS Wiki)
open OMA.S_oeis_a348840 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348840.main := by
  -- With at most three steps above the axis, removing the last step closes
  -- the recurrence on these four counts, including the constant first one.
  have rows (h : ℕ) :
      walks (h + 1) 0 0 = 1 ∧ walks (h + 1) 1 0 = h + 1 ∧
      2 * walks (h + 1) 2 0 = (h + 1) * (h + 2) + 2 ∧
      6 * walks (h + 1) 3 0 = (h + 1)^3 + 3*(h + 1)^2 + 14*(h + 1) + 6 := by
    induction h with
    | zero => norm_num [walks]
    | succ h ih =>
      obtain ⟨u, v, w, z⟩ := ih
      simp [walks] at u v w z ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨?_, ?_, ?_⟩ <;> intro n hn <;>
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hn <;> rw [T, if_pos (by omega)]
  · rw [show h + 3 - 1 - (h + 3 - 2) = 1 by omega]
    exact (rows h).2.1
  · rw [show h + 4 - 1 - (h + 4 - 3) = 2 by omega, show h + 4 - 3 = h + 1 by omega]
    have hw : 2 * walks (h + 1) 2 0 = (h + 1) * (h + 1 + 1) + 2 := (rows h).2.2.1
    generalize (h + 1) * (h + 1 + 1) = x at hw ⊢
    omega
  · rw [show h + 5 - 1 - (h + 5 - 4) = 3 by omega, show h + 5 - 4 = h + 1 by omega]
    have eq := congrArg (Nat.cast : ℕ → ℚ) (rows h).2.2.2
    push_cast at eq ⊢
    linarith
