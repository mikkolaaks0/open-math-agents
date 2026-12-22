import OMAStatements.S_oeis_a226661

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a226661.lean (via LTS Wiki)

-- Credit: ＠zanperko (Žan Perko), shorter proof

-- Credit: @mikkolaaks0
open OMA.S_oeis_a226661 Function Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a226661.main := by
  rintro (_|n) h
  · omega
  obtain ⟨a, ha⟩ : ∃ a, a + 2*2^n = 3*3^n := ⟨_, Nat.sub_add_cancel (by gcongr <;> omega)⟩
  have : 3^n % 2 = 1 := by simp [pow_mod]
  have hm := Nat.one_lt_two_pow (totient_pos.2 (by omega : 0 < a)).ne'
  obtain ⟨c, hc⟩ := (modEq_iff_dvd' hm.le).1
    (ModEq.pow_totient (coprime_two_left.2 (odd_iff.2 (by omega)))).symm
  generalize a.totient = m at *
  have : 0 < c := by cases c <;> omega
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 2*(2^n*c) := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  have e : a*c + 2*(2^n*c) = 3*(3^n*c) := by linear_combination c * ha
  have o i j (h : i + j = n) : (T k)^[i] 1 + k = 2*(3^i*2^j*c) ∧ i < (T k)^[i] 1 := by
    induction i generalizing j with
    | zero => simp [show j = n by omega]; omega
    | succ i ih =>
      have := ih (j+1) (by omega)
      simp only [iterate_succ_apply', T, even_iff]
      split <;> ring_nf at this ⊢ <;> omega
  have v j : ∀ l, (T k)^[j] (2^j*l) = l := by
    induction j <;> simp [iterate_succ_apply', pow_succ, mul_assoc, T, *]
  have y : (T k)^[n+1] 1 = 2^m := by
    have := (o n 0 rfl).1
    simp at this
    simp only [iterate_succ_apply', T, even_iff]
    split <;> omega
  have s i (hi : i < m+(n+1)) :
      ((T k)^[i] 1 % 2 = 1 ↔ i ≤ n) ∧ ((T k)^[i] 1 = 1 → i = 0) := by
    rcases le_or_gt i n with h|h
    · have := o i (n-i) (by omega); omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_lt (show j < m by omega)
    rw [iterate_add_apply, y, hl, add_assoc, pow_add, v, pow_succ]
    omega
  have hP : IsPeriodicPt (T k) (m+(n+1)) 1 := by
    rw [IsPeriodicPt, IsFixedPt, iterate_add_apply, y]; simpa using v m 1
  have hp : minimalPeriod (T k) 1 = m + (n+1) := by
    have := hP.minimalPeriod_le (by omega)
    have := hP.minimalPeriod_pos (by omega)
    have := s (minimalPeriod (T k) 1)
    rw [iterate_minimalPeriod] at this
    omega
  refine ⟨k, by omega, odd_iff.2 (by omega), 1, one_pos, mk_mem_periodicPts (by omega) hP,
    fun d h => dvd_one.1 (h 0), ?_⟩
  rw [oddCount, hp]
  convert Finset.card_range (n+1)
  ext i
  simp [odd_iff]
  have := s i
  omega
