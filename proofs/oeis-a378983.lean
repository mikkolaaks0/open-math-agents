import OMAStatements.S_oeis_a378983

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a378983.lean (via LTS Wiki)
-- Antti Karttunen's conjecture. The linked proof supplies the
-- counterexample 985². Its prime factors are paired with twin primes,
-- and the two short geometric sums determine the divisor sum.
open OMA.S_oeis_a378983 ArithmeticFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378983.main) := by
  intro h
  have twin (p : ℕ) (u : ¬ (p + 1).Prime) (v : (p + 2).Prime) :
      nextPrime p = p + 2 := by
    unfold nextPrime
    refine IsLeast.csInf_eq ⟨⟨by omega, v⟩, ?_⟩
    rintro r ⟨hr, hq⟩
    have : r ≠ p + 1 := fun e => u (e ▸ hq)
    omega
  have s : sigma 1 970225 = 1209217 := by
    rw [show 970225 = 5 ^ 2 * 197 ^ 2 from rfl,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) (197 ^ 2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
      sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197)]
    decide
  have v : A003961 970225 = 1940449 := by
    have f := Nat.primeFactorsList_unique (show [5, 5, 197, 197].prod = 970225 from rfl)
      (by simp <;> norm_num)
    rw [A003961, ← (f.map nextPrime).prod_eq]
    norm_num [twin 5 (by decide) (by decide), twin 197 (by norm_num) (by norm_num)]
  have d : InA378983 970225 := by
    rw [InA378983, v, s]
    decide
  obtain ⟨_, m, hm⟩ := (h 970225).mp ⟨⟨by decide, .inl ⟨985, rfl⟩⟩, d⟩
  rw [s] at hm
  rcases m with _ | _ | m <;> simp only [pow_succ, pow_zero] at hm <;> omega
