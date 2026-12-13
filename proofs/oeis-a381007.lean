import OMAStatements.S_oeis_a381007

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a381007.lean (via LTS Wiki)
-- The sum and parity argument also comes from the proof of A381005 in PR #20766.
open OMA.S_oeis_a381007 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381007.main := by
  rintro (_ | n) hn
  · omega
  have := Nat.pow_le_pow_right two_pos (show 2 * n ≤ 4 * n by omega)
  have := Nat.two_pow_pos (2 * n)
  apply Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right _ _)
  rw [← Nat.coprime_add_self_left,
    show legB (n + 1) + hyp (n + 1) = 2 ^ (4 * n + 5) from ?_,
    Nat.coprime_pow_left_iff (by omega), Nat.coprime_two_left, Nat.odd_iff]
  -- At index n+1 all three powers have an explicit even factor.
  all_goals norm_num [legB, hyp, Nat.mul_succ, mul_add, show 4*n + 4 - 2 = 4*n + 2 by omega,
    pow_add] <;> omega
