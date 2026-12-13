import OMAStatements.S_oeis_a281627

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a281627.lean (via LTS Wiki)
-- OEIS A281627, formalized by @LordMike.
open Nat ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a281627.main := by
  have s (e : ℕ) : sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
    rw [sigma_one_apply_prime_pow prime_two, geomSum_eq le_rfl, Nat.div_one]
  ext q
  constructor
  · rintro ⟨hp, k, rfl⟩
    refine ⟨hp, ?_⟩
    rcases Nat.lt_or_ge 2 k with h | h
    · obtain ⟨e, m, hm, he⟩ := exists_eq_two_pow_mul_odd (totient_pos.2 (by omega : 0 < k)).ne'
      have := totient_even h
      rw [he, isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left e),
        Nat.prime_mul_iff, sigma_eq_one_iff, sigma_eq_one_iff] at hp
      rcases hp with ⟨-, rfl⟩ | ⟨-, h1⟩
      · exact ⟨e + 1, by simp [he, s]⟩
      · rw [h1, one_mul] at he
        exact (Nat.not_even_iff_odd.mpr hm (he ▸ this)).elim
    · interval_cases k <;> simp at hp <;> exact absurd hp (by decide)
  · rintro ⟨hp, (_ | e), rfl⟩
    · exact absurd hp (by decide)
    · exact ⟨hp, 2 ^ (e + 1), by simp [totient_prime_pow_succ prime_two, s]⟩
