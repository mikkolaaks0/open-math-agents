import OMAStatements.S_oeis_a302333

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a302333.lean#L13-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a302333.lean#L18-L31 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a302333.lean#L35-L50 (via LTS Wiki)
-- Upstream: formal-conjectures statements/oeis-a302333.lean:0 (declaration OMA.S_oeis_a302333.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Apply Euclid's divisor sum argument directly to 2^k times the odd prime 3p−2.
open OMA.S_oeis_a302333 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a302333.main := by
  rintro p (_ | k) _ e hp
  · exact (Nat.not_prime_zero hp).elim
  rw [pow_succ] at hp e
  have hk : 0 < 2 ^ k := pow_pos two_pos _
  rw [show 2 ^ k * 2 - 1 = 3*p - 2 by omega] at hp
  refine ⟨by rw [c9, mul_comm (3*p-1)], ?_⟩
  rw [show 3*p-1 = 2^k * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ two_pos, mul_comm]
  have hc : Nat.Coprime (2^k) (3*p-2) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr ⟨2^k-1, by omega⟩)
  have hg := geom_sum_mul_add (1 : ℕ) (k+1)
  rw [one_add_one_eq_two, mul_one, pow_succ] at hg
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hk hp.pos), ← sigma_one_apply,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc,
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply, hp.sum_divisors,
    show ∑ i ∈ Finset.range (k+1), 2^i = 3*p-2 by omega,
    show 3*p-2+1 = 2*2^k by omega]
  ring
