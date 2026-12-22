import OMAStatements.S_oeis_a213382

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a213382.lean (via LTS Wiki)

-- Credit: @mikkolaaks0
open Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a213382.main := by
  rintro k (rfl | hk)
  · norm_num
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num at *
  have cop : (3*k-2).Coprime k := by
    rw [show 3*k-2 = k-2+2*k by omega, coprime_add_mul_right_left,
      coprime_self_sub_left (by omega), coprime_primes prime_two hk]
    omega
  have a := ((ModEq.pow_card_sub_one_eq_one hk cop).pow 3).mul_right (3*k-2)
  rw [← pow_mul, ← pow_succ, one_pow, one_mul, show (k-1)*3+1=3*k-2 by omega] at a
  have b : (3 * k - 2) ^ (3 * k - 2) ≡ 3 * k - 2 [MOD 3] := by
    simp [ModEq, pow_mod, show (3 * k - 2) % 3 = 1 by omega]
  rw [(modEq_and_modEq_iff_modEq_mul ((coprime_primes prime_three hk).2 (by omega))).1 ⟨b, a⟩]
  exact mod_eq_of_lt (by omega)
