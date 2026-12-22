import OMAStatements.S_oeis_a127800

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a127800.lean (via LTS Wiki)

-- Credit: @mikkolaaks0
open OMA.S_oeis_a127800

theorem OMA.solution : type_of% @OMA.S_oeis_a127800.main := by
  intro r h
  have Q (t : ℕ) : prefixSum r (t + 1) = 2 * Nat.log 2 (t + 1) + 1 := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have := h t
      rcases t with _ | t
      · simp [prefixSum] at this ⊢
        linarith
      · have d : (t + 2) / 2 = t / 2 + 1 := by omega
        rw [d, ih (t / 2) (by omega), if_neg (by omega)] at this
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), d]
        push_cast
        linarith
  refine ⟨by simpa [prefixSum] using Q 0, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr : r (m + 1) = 2 * ((Nat.log 2 (m + 2) : ℚ) - Nat.log 2 (m + 1)) := by
    have := Q (m + 1)
    rw [prefixSum, Q] at this
    linarith
  constructor
  · rintro ⟨_ | k, hk⟩
    · omega
    rw [hr, hk, Nat.log_pow (by norm_num), Nat.log_eq_of_pow_le_of_lt_pow (m := k)] <;> rw [pow_succ] at * <;>
      norm_num <;> omega
  · intro hk
    have := (Nat.log_eq_log_succ_iff (by decide : 1 < 2) m.succ_ne_zero).2
      (fun e => hk ⟨_,e.symm⟩)
    rw [hr, ← this]
    simp
