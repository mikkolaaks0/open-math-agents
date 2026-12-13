import OMAStatements.S_oeis_a307872

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a307872.lean (via LTS Wiki)
-- Wesley Ivan Hurt's partition sum, formalized by @ivillar.
-- Raising the total by two contributes one new summand for each
-- possible smallest part. Two further differences of step three
-- turn that triangular sum into a constant.
open OMA.S_oeis_a307872 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a307872.main := by
  let t (n : ℕ) := ∑ k ∈ Icc 1 ((n + 2) / 3), k
  have step (n : ℕ) : a (n + 2) = a n + t n := by
    have pad : a n = ∑ k ∈ Icc 1 ((n + 2) / 3), ∑ _i ∈ Icc k ((n - k) / 2), k := by
      unfold a
      apply sum_subset (Icc_subset_Icc le_rfl (by omega))
      intro k hk h
      simp only [mem_Icc] at hk h
      rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    rw [pad, a]
    unfold t
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have := mem_Icc.mp hk
    have e : (n + 2 - k) / 2 + 1 - k = (n - k) / 2 + 1 - k + 1 := by omega
    simp only [sum_const, Nat.card_Icc, e, add_nsmul, one_nsmul]
  have shift (n : ℕ) : t (n + 3) = t n + ((n + 2) / 3 + 1) := by
    unfold t
    rw [show (n + 3 + 2) / 3 = (n + 2) / 3 + 1 by omega, sum_Icc_succ_top (by omega)]
  have diff (n : ℕ) : (a (n + 8) : ℤ) - a (n + 6) - 2 * a (n + 5) +
      2 * a (n + 3) + a (n + 2) - a n = 1 := by
    have := step n
    have h3 := step (n + 3)
    have h6 := step (n + 6)
    have := shift n
    have s3 := shift (n + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h6 s3
    omega
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have := diff m
  have hnext := diff (m + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hnext
  simp only [Nat.reduceSubDiff]
  omega
