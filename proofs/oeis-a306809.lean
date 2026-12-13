import OMAStatements.S_oeis_a306809

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a306809.lean (via LTS Wiki)
-- Colin Barker's recurrence, formalized by @JeremyDevs.
-- Pascal's identity turns a shift of b into a forward difference of a.
-- Starting the three-step second difference at k+1 avoids the exceptional b 0.
open OMA.S_oeis_a306809 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a306809.main := by
  let S (j n : ℕ) := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * b (k + j)
  have step (j n : ℕ) : S (j + 1) n = S j (n + 1) - S j n := by
    have e : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * b (k + 1 + j) + b j = S j n := by
      unfold S
      rw [sum_range_succ, sum_range_succ' (fun k => (n.choose k : ℤ) * b (k + j))]
      simp
    rw [← e]
    unfold S
    rw [sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib,
      Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.zero_add,
      show ∀ k, k + 1 + j = k + (j + 1) from fun k => by omega]
    ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have rel : S 7 m + S 1 m = 2 * S 4 m := by
    unfold S
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h : b (k + 7) + b (k + 1) = 2 * b (k + 4) := by
      simp only [b]
      split_ifs <;> omega
    rw [← mul_add, mul_left_comm]
    exact congrArg ((m.choose k : ℤ) * ·) (by exact_mod_cast h)
  simp only [step, show ∀ i, S 0 i = a i from fun _ => rfl] at rel
  simp only [Nat.reduceSubDiff]
  linear_combination rel
