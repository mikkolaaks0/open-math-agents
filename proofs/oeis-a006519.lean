import OMAStatements.S_oeis_a006519

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a006519.lean (via LTS Wiki)

open Nat ArithmeticFunction OMA.S_oeis_a006519

theorem OMA.solution : type_of% @OMA.S_oeis_a006519.main := by
  intro n hn
  obtain ⟨k, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd (Nat.ne_of_gt hn)
  have hs (j) : (sigma 1 (2 ^ j * m) : ℚ) = (2 ^ (j + 1) - 1) * sigma 1 m := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((coprime_two_left.2 hm).pow_left j),
      sigma_one_apply_prime_pow prime_two]
    push_cast
    norm_num [geom_sum_eq]
  have := (cast_ne_zero (R := ℚ)).2 (sigma_pos 1 m hm.pos.ne').ne'
  have := one_lt_pow₀ (one_lt_two (α := ℚ)) k.succ_ne_zero
  rw [← mul_assoc, ← pow_succ', hs, hs, a]
  simp [factorization_mul, hm.pos.ne', prime_two.factorization_self,
    factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
  grind
