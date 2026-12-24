import OMAStatements.S_oeis_a295287

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a295287.lean (via LTS Wiki)

open OMA.S_oeis_a295287 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295287.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 14 ≤ n from hn)
  have s (n m : ℕ) (hm : m ≤ n) : ((∑ i ∈ Finset.Icc 1 m, i * (n - i) * ((i + 1) % 2) : ℕ) : ℚ) =
      n * (m/2 : ℕ) * ((m/2 : ℕ) + 1) - 2 * (m/2 : ℕ) * ((m/2 : ℕ) + 1) * (2 * (m/2 : ℕ) + 1) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
      push_cast [Nat.cast_sub hm]
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;> simp [add_assoc, Nat.mul_add_div, Nat.mul_add_mod] <;> ring
  have g : ∀ x, (x+4)/2/2 = x/2/2 + 1 := by omega
  qify
  simp (disch := omega) only [a, s, g, Nat.reduceSubDiff]
  push_cast
  ring
