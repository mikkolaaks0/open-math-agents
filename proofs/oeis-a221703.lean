import OMAStatements.S_oeis_a221703

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a221703.lean (via LTS Wiki)

open OMA.S_oeis_a221703 in
theorem OMA.solution : type_of% @OMA.S_oeis_a221703.main := fun
  | k + 5, _ => by
    simp (disch := omega) [a, f, mul_add, add_assoc, pow_succ, Nat.cast_choose ℚ,
      show ∀ m c, m ≤ c → 2*k+c-(k+m) = k+(c-m) by omega, show ∀ c, 2*k+c-k = k+c by omega,
    Nat.factorial_succ]
    field_simp
    ring
