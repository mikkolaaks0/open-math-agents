import OMAStatements.S_oeis_a226838

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a226838.lean#L5-L24 (via LTS Wiki)
-- Each block of k factors supplies a multiple of k. Reserve the first three factors for 6.
open OMA.S_oeis_a226838 Nat

private lemma blocks (k m : ℕ) (hk : 0 < k) : k ^ m * 6 ∣ (m * k + 3)! := by
  induction m with
  | zero => simp <;> decide
  | succ m ih =>
    rw [pow_succ, mul_right_comm, Nat.succ_mul, add_right_comm]
    exact (mul_dvd_mul ih (dvd_factorial hk le_rfl)).trans
      (factorial_mul_factorial_dvd_factorial_add _ _)

theorem OMA.solution : type_of% @OMA.S_oeis_a226838.main := by
  intro n
  induction n with
  | zero => rw [a]
  | succ n ih =>
    rw [a, Fin.sum_univ_succ]
    refine ((modEq_zero_iff_dvd.2 (Finset.dvd_sum fun i _ => ?_)).add_left _).trans ?_
    · split_ifs with h
      · apply dvd_mul_of_dvd_left
        apply dvd_div_of_mul_dvd
        rw [mul_assoc]
        refine (mul_dvd_mul_left _ (blocks (i.1 + 2) i.1 (by omega))).trans
          ((factorial_mul_factorial_dvd_factorial_add _ _).trans (factorial_dvd_factorial ?_))
        simp only [Fin.val_succ] at h ⊢
        nlinarith [Nat.sub_add_cancel h]
      exact dvd_zero _
    simpa [Nat.div_self (factorial_pos n)] using ih
