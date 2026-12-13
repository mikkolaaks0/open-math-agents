import OMAStatements.S_oeis_a283107
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a283107.lean (via LTS Wiki)
-- Conjecture of Charles R Greathouse IV, OEIS A283107.
open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a283107.main := by
  intro k hk hp
  obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (show k - 1 ≠ 0 by omega)
  rw [show 4 * (k - 1) = 2 ^ (e + 2) * m by rw [he, pow_add]; ring] at hp ⊢
  -- The factor from the power of two is already larger than one.
  rw [isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left _),
    sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, Nat.div_one,
    ← mersenne, Nat.prime_mul_iff, sigma_eq_one_iff] at hp
  rcases hp with ⟨h, rfl⟩ | ⟨-, h⟩
  · rw [mul_one, sigma_zero_apply_prime_pow Nat.prime_two]
    exact h.of_mersenne
  · exact ((one_lt_mersenne.2 (show 1 < e + 3 by omega)).ne' h).elim
