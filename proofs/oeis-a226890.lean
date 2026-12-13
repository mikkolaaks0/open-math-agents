import OMAStatements.S_oeis_a226890

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/655be299b587d44ecfbdf8ff4c8cf5b1a047daac/proofs/oeis-a226890.lean#L5-L47 (via LTS Wiki)
-- After m blocks of length k = m + 2, the spare length k² - 1 - mk is 2m + 3.
-- Thus 5! is available for every k ≥ 3. At k = 2 use 3! and sigmaSelf 2 = 5.
open OMA.S_oeis_a226890 Nat

private lemma blocks (k m b : ℕ) (hk : 0 < k) : k ^ m * b ! ∣ (m * k + b)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_right_comm, Nat.succ_mul, add_right_comm]
    exact (mul_dvd_mul ih (dvd_factorial hk le_rfl)).trans
      (factorial_mul_factorial_dvd_factorial_add _ _)

private lemma term (n m : ℕ) (h : (m + 2) ^ 2 ≤ n + 1) :
    30 ∣ sigmaSelf (m + 2) * (n ! / ((n + 1 - (m + 2) ^ 2)! * (m + 2) ^ m)) := by
  have spare (b : ℕ) (hb : b ≤ 2 * m + 3) :
      b ! ∣ n ! / ((n + 1 - (m + 2) ^ 2)! * (m + 2) ^ m) := by
    apply dvd_div_of_mul_dvd
    rw [mul_assoc]
    refine (mul_dvd_mul_left _ (blocks (m + 2) m b (by omega))).trans
      ((factorial_mul_factorial_dvd_factorial_add _ _).trans (factorial_dvd_factorial ?_))
    nlinarith [Nat.sub_add_cancel h]
  cases m with
  | zero =>
    rw [show 30 = 5 * 6 from rfl]
    exact mul_dvd_mul (by decide) (spare 3 (by decide))
  | succ m =>
    exact dvd_mul_of_dvd_right ((show 30 ∣ (5)! by decide).trans (spare 5 (by omega))) _

theorem OMA.solution : type_of% @OMA.S_oeis_a226890.main := by
  intro n
  induction n with
  | zero => rw [a]
  | succ n ih =>
    rw [a, Fin.sum_univ_succ]
    refine ((modEq_zero_iff_dvd.2 (Finset.dvd_sum fun i _ => ?_)).add_left _).trans ?_
    · split_ifs with h
      · apply dvd_mul_of_dvd_left
        simpa [Nat.add_assoc] using term n i.1 (by simpa [Nat.add_assoc] using h)
      exact dvd_zero _
    simpa [sigmaSelf, Nat.div_self (factorial_pos n)] using ih
