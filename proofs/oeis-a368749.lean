import OMAStatements.S_oeis_a368749

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a368749.lean (via LTS Wiki)

-- Credit: @mikkolaaks0
/-- A factorial prime gap contains a prescribed number of multiples of six. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a368749.main := by
  intro bound
  let M := (6 * bound).factorial
  have hm : 0 < M := Nat.factorial_pos _
  let p := Nat.findGreatest Nat.Prime (6 * M + 1)
  have ple : p ≤ 6 * M + 1 := Nat.findGreatest_le _
  have pp : p.Prime := Nat.findGreatest_spec (m := 2) (by omega) Nat.prime_two
  have ex := Nat.exists_infinite_primes (6 * M + 2)
  let q := Nat.find ex
  obtain ⟨qlo, qp⟩ : 6 * M + 2 ≤ q ∧ q.Prime := Nat.find_spec ex
  have past : 6 * (M + bound) < q := by
    by_contra! near
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 6*M ≤ q by omega)
    have d : j ∣ 6 * M :=
      (Nat.dvd_factorial (by omega) (show j ≤ 6*bound by omega)).trans (dvd_mul_left _ _)
    have := qp.eq_one_or_self_of_dvd j (e.symm ▸ dvd_add d (dvd_refl j))
    omega
  refine ⟨p, q, pp, qp, by omega, ?_, ?_⟩
  · intro r hr hs prime
    by_cases small : r ≤ 6 * M + 1
    · exact Nat.findGreatest_is_greatest hr small prime
    · exact (Nat.find_min' ex ⟨by omega, prime⟩).not_gt hs
  · rw [← Finset.card_range bound]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => 6 * (M + i + 1))
    · intro i hi
      have := Finset.mem_range.mp hi
      dsimp only
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩,
        fun h => (by decide : ¬ IsPrimePow (6 : ℕ)) (h.dvd (dvd_mul_right ..) (by decide))⟩
    · intro i _ j _ eq
      dsimp only at eq
      omega
