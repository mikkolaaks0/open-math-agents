import OMAStatements.S_oeis_a275148

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a275148.lean (via LTS Wiki)
-- Previous proof: @timlantin, AI-assisted (Claude).
-- Charles R Greathouse IV's conditional argument from the OEIS entry.
-- Use a single factorial F. For 2 ≤ k ≤ K the divisor k itself suffices
-- to rule out primality of F(F+2)+k², and adding one gives a square.
open OMA.S_oeis_a275148 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := by
  classical
  intro hB
  have exists_prime (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime := by
    have mon : (X ^ 2 + C (n : ℤ)).Monic := monic_X_pow_add_C _ (by decide)
    have deg : (X ^ 2 + C (n : ℤ)).natDegree = 2 := natDegree_X_pow_add_C
    have irr : Irreducible (X ^ 2 + C (n : ℤ)) := by
      rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
        Multiset.eq_zero_iff_forall_notMem]
      intro x
      rw [mem_roots mon.ne_zero, IsRoot.def, eval_add, eval_pow, eval_X, eval_C]
      have : 0 < (n : ℤ) := by omega
      nlinarith [sq_nonneg x]
    have inf := hB _ irr (by rw [mon.leadingCoeff]; decide) (by
      intro p hp
      by_cases d : (p : ℤ) ∣ (n : ℤ)
      · refine ⟨1, ?_⟩
        rw [eval_add, eval_pow, eval_X, eval_C, one_pow, dvd_add_left d]
        exact_mod_cast hp.not_dvd_one
      · exact ⟨0, by simpa using d⟩)
    obtain ⟨k, hk, pos⟩ := inf.exists_gt 0
    refine ⟨k, pos, ?_⟩
    change Prime ((X ^ 2 + C (n : ℤ)).eval (k : ℤ)) at hk
    rw [Nat.prime_iff_prime_int]
    simpa [add_comm] using hk
  refine ⟨exists_prime, ?_⟩
  intro fin
  obtain ⟨K, bound⟩ := (fin.image A085099).bddAbove
  have large : ∃ m, 1 ≤ m ∧ K < A085099 m := by
    let F := K.factorial
    let m := F * (F+2)
    have hF : 0 < F := K.factorial_pos
    have hm : 1 ≤ m := Nat.mul_pos hF (by omega)
    refine ⟨m, hm, ?_⟩
    obtain ⟨pos, pr⟩ : 1 ≤ A085099 m ∧ (m + A085099 m ^ 2).Prime :=
      Nat.sInf_mem (exists_prime m hm)
    by_contra! h
    rcases pos.eq_or_lt with e | e
    · rw [← e, show m + 1 ^ 2 = (F+1)*(F+1) by unfold m; ring] at pr
      exact Nat.not_prime_mul (by omega) (by omega) pr
    · have d : A085099 m ∣ m := dvd_mul_of_dvd_left (Nat.dvd_factorial pos h) (F+2)
      exact Nat.not_prime_of_dvd_of_lt (dvd_add d (dvd_pow_self _ (by decide : 2 ≠ 0)))
        e (by nlinarith) pr
  obtain ⟨pos, gt⟩ := Nat.find_spec large
  have recd : IsRecord (Nat.find large) := by
    refine ⟨pos, fun j hj lt => lt_of_le_of_lt ?_ gt⟩
    exact le_of_not_gt fun h => Nat.find_min large lt ⟨hj, h⟩
  exact gt.not_ge (bound ⟨_, recd, rfl⟩)
