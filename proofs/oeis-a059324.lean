import OMAStatements.S_oeis_a059324

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a059324.lean (via LTS Wiki)

open Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a059324.main := by
  rintro n ⟨-, c⟩ ⟨p, q, hp, hq, l, h⟩
  have : q + 4 = p ^ 2 + 6 * n := by zify; linarith
  by_cases g : 3 ∣ p
  · obtain rfl := (prime_dvd_prime_iff_eq prime_three hp).1 g
    exact c (by rwa [show 6 * n + 5 = q by omega])
  have d : 3 ∣ q := by
    have m := pow_mod p 2 3
    have := mod_lt p (by decide : 0<3)
    interval_cases r : p%3 <;> norm_num at m <;> omega
  have := hq.eq_one_or_self_of_dvd 3 d
  have := Nat.pow_le_pow_left hp.two_le 2
  omega
