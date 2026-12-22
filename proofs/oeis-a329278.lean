import OMAStatements.S_oeis_a329278

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a329278.lean (via LTS Wiki)

/-!
With N = 2^n and t(j) = j(j+1)/2, T(j+1) = (T(j) + j + 1) mod N, so each descent is one wrap past N and
T(j) + N·(descents before j) = t(j). At j = N − 1, T = N/2, which gives N/2 − 1 descents.
Divide the invariant by N at the final index. Its remainder vanishes under division,
so no explicit computation of the last triangular residue is needed.
-/

open OMA.S_oeis_a329278 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a329278.main := fun n hn => by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr; omega
  have key : ∀ j < 2 ^ n, T n j + 2 ^ n * ∑ k ∈ range j, (if T n (k + 1) < T n k then 1 else 0) = j * (j + 1) / 2 := by
    intro j; induction j with
    | zero => simp [T]
    | succ j ih =>
      intro hj
      have e : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
        rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]
      have hr : T n j < 2 ^ n := Nat.mod_lt _ (by positivity)
      have h1 : T n (j + 1) = (T n j + (j + 1)) % 2 ^ n := by simp only [T, e, Nat.mod_add_mod]
      rw [sum_range_succ, mul_add, e, ← ih (by omega), h1, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj]
      split_ifs <;> omega
  have hp := Nat.one_le_two_pow (n := n)
  have he : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  have d := congrArg (· / 2^n) (key (2^n-1) (by omega))
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt
    (show T n (2^n-1) < 2^n from Nat.mod_lt _ (by positivity)), zero_add, he,
    Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ (by positivity)] at d
  rw [descents, card_filter, d]
  omega
