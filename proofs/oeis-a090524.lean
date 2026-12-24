import OMAStatements.S_oeis_a090524

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a090524.lean (via LTS Wiki)

open Nat OMA.S_oeis_a090524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090524.main := fun n hn => by
  have := (factorial_le hn).trans' (show 4 ≤ factorial 3 by decide)
  let m := n.factorial
  obtain ⟨p, hp, _, _⟩ := exists_prime_lt_and_le_two_mul (m / 4) (by omega)
  have := (Nat.le_div_iff_mul_le hp.pos).2 (by omega : 2 * p ≤ m)
  have := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega : m < 4 * p)
  have h := Nat.sInf_mem (s := {p | p.Prime ∧ (m / p).Prime})
    ⟨p, hp, by interval_cases m / p <;> decide⟩
  rw [a, a090523, if_neg h.1.ne_zero]
  exact h.2.ne_zero
