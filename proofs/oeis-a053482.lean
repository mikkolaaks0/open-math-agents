import OMAStatements.S_oeis_a053482

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a053482.lean (via LTS Wiki)

open OMA.S_oeis_a053482

/-- `b c n = ∑ C(n,k) k! c^k`, which satisfies `b c (n+1) = c (n+1) b c n + 1`. -/
def OMA.b (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ) * c ^ k

theorem OMA.s (c : ℤ) (n : ℕ) :
    OMA.b c (n + 1) = c * ((n : ℤ) + 1) * OMA.b c n + 1 := by
  unfold OMA.b
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.factorial_zero, pow_zero, Nat.cast_one, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.factorial_succ, pow_succ, ← Nat.cast_mul,
    ← mul_assoc _ (k+1) k.factorial, ← Nat.add_one_mul_choose_eq]
  push_cast
  ring

theorem OMA.e (n : ℕ) : a n = 2 * OMA.b 2 n - OMA.b 1 n := by
  unfold a OMA.b
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a053482.main := by
  intro n h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have x : m + 3 - 1 = m + 2 := rfl
  have y : m + 3 - 2 = m + 1 := rfl
  simp only [x, y, Nat.add_sub_cancel, OMA.e, OMA.s]
  push_cast
  ring
