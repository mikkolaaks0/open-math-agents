import OMAStatements.S_oeis_a260147

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a260147.lean#L7-L46 (via LTS Wiki)
-- After removing the largest divisor, reflection pairs the two binomial
-- sums. Each remaining quotient is even, giving opposite signs.
open Finset OMA.S_oeis_a260147

theorem OMA.solution : type_of% @OMA.S_oeis_a260147.main := by
  constructor
  · intro n hn
    have h := Nat.one_lt_two_pow hn.ne'
    rw [a, if_neg (by positivity), Nat.sum_divisors_prime_pow Nat.prime_two,
      sum_range_succ, Nat.div_self (by positivity),
      Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * 2 ^ n - 1)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_zero, add_zero, add_eq_right]
    rw [sum_add_distrib, ← sum_range_reflect _ n, ← sum_add_distrib]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [Nat.pow_div (by omega : n - 1 - j ≤ n) Nat.zero_lt_two,
      Nat.pow_div hj'.le Nat.zero_lt_two, show n - (n - 1 - j) = j + 1 by omega,
      show n - j = n - 1 - j + 1 by omega, pow_succ' 2 j, pow_succ' 2 (n - 1 - j),
      (odd_two_mul_add_one _).neg_one_pow, neg_one_mul, add_neg_cancel]
  · intro p hp h3
    have ho := hp.odd_of_ne_two (by omega)
    have := Nat.odd_iff.mp ho
    rw [a, if_neg hp.ne_zero, hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one,
      Nat.choose_eq_zero_of_lt (by omega : 2 * 1 < p - 1),
      Nat.choose_eq_zero_of_lt (by omega : 1 < 2 * p - 1), ho.add_one.neg_one_pow]
    simp [add_comm]
