import OMAStatements.S_oeis_a342957

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342957.lean#L5-L7 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342957.lean#L9-L18 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342957.lean#L20-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342957.lean#L25-L52 (via LTS Wiki)
-- The given semiprime is itself the witness for the infimum.
-- For positive exponents its two prime factors have average 2^(n−1).
open OMA.S_oeis_a342957

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  constructor
  · intro n p q hp hq e
    have h : A342956 (p * q) = n := by
      have s : (p * q).primeFactorsList.sum = p + q := by
        simpa [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] using
          (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq
      rw [A342956, s, ← e, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    unfold a
    refine ⟨h, Nat.sInf_le ⟨mul_pos hp.pos hq.pos, h⟩, ?_⟩
    cases n with
    | zero => have := hp.two_le; rw [pow_zero] at e; omega
    | succ n =>
      have b := four_mul_le_sq_add p q
      rw [mul_assoc, ← e, pow_succ' (2 : ℕ) n, mul_pow, ← pow_mul,
        show (2 : ℕ)^2 = 4 by decide] at b
      rw [show 2 * (n + 1) - 2 = n * 2 by omega]
      omega
  · intro goldbach n hn
    have := Nat.pow_le_pow_right Nat.zero_lt_two hn
    exact goldbach (2 ^ n) (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
