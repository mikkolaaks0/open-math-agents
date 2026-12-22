import OMAStatements.S_oeis_a339210

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a339210.lean (via LTS Wiki)

-- Credit: ＠zanperko (Žan Perko), shorter proof

-- Credit: @mikkolaaks0
open Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a339210.main := by
  intro p r _
  have := r.eq_two_or_odd
  have := r.eq_one_or_self_of_dvd 3
  let c := (p+1)/6
  let t : ℤ := if p%3=2 then c else -(c:ℤ)
  have u : 6*t-1=p ∧ t=c ∨ 6*t-1= -p ∧ t= -c := by unfold t; split <;> omega
  refine (sum_sigma' ..).trans ((sum_eq_add_of_mem ⟨0, 0⟩ ⟨c, 2 * t⟩ (by simp) ?_ (by simp; omega) ?_).trans ?_)
  · simp; rcases u with h|h <;> refine ⟨by omega, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨k, j⟩ m n
    simp at m n
    refine if_neg fun e => ?_
    push_cast at e
    have : 2 * (k : ℤ) ≤ p + 1 := by omega
    have : -2*(p:ℤ) < 3*j-1 := by nlinarith
    have : 3*j-1 < 2*p := by nlinarith
    obtain h | ⟨q,w⟩ := Int.Prime.dvd_mul' r (m:=j) (n:=3*j-1) ⟨2*k,by linarith⟩
    · obtain rfl := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 (by omega))
      simp at e; omega
    · have : -2 < q := by nlinarith
      have : q < 2 := by nlinarith
      have : q*j = 2*k := mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0) (by linear_combination e-j*w)
      interval_cases q <;> omega
  · simp [Int.natAbs_mul, pow_mul]
    split
    · rfl
    · rename_i h; exfalso; apply h
      rcases u with a|a <;> nlinarith
