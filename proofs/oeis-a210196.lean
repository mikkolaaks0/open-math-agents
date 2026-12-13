import OMAStatements.S_oeis_a210196

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a210196.lean (via LTS Wiki)
open Polynomial OMA.S_oeis_a210196

theorem OMA.solution : type_of% @OMA.S_oeis_a210196.main := by
  rintro (_ | r) hn
  · omega
  -- Eliminate u to make v + 1 a geometric progression.
  have closed (m : ℕ) : v (m + 1) + 1 = 2 * (1 + 2 * X) ^ m := by
    induction m with
    | zero => norm_num [v]
    | succ m ih =>
      have e : 2 * X * u (m + 1) + 1 = v (m + 1) + 2 * X := by
        cases m <;> rw [u, v] <;> ring
      rw [v, pow_succ]
      linear_combination e + (1 + 2 * X) * ih
  have co (k : ℕ) : T (r + 1) k + (1 : ℤ[X]).coeff k = 2 ^ (k + 1) * (r.choose k : ℤ) := by
    have h := comp_C_mul_X_coeff (p := (1 + X : ℤ[X]) ^ r) (r := 2) (n := k)
    rw [pow_comp, Polynomial.add_comp, one_comp, X_comp, coeff_one_add_X_pow, C_ofNat] at h
    rw [T, ← coeff_add, closed, coeff_ofNat_mul, h, pow_succ]
    ring
  constructor
  · have := co 0
    simp at this
    omega
  · intro k hk _
    simpa [Polynomial.coeff_one, hk.ne'] using co k
