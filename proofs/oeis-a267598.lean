import OMAStatements.S_oeis_a267598

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a267598.lean (via LTS Wiki)

namespace OMA.S_oeis_a267598

lemma ruleOut177 (l c r : Bool) : ruleOut 177 l c r = ((!c && !r) || (l && r)) := by
  decide +revert

/-- Closed form of Rule 177 from step 1 on. -/
lemma cell_eq (t : ℕ) (ht : 1 ≤ t) (i : ℤ) :
    cell 177 t i = decide (i < -(t : ℤ) ∨ (t : ℤ) ≤ i ∨ (i ≠ (t : ℤ) - 1 ∧ (i + t) % 2 = 1)) := by
  induction t, ht using Nat.le_induction generalizing i <;>
  · simp only [cell, ruleOut177, *]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    push_cast
    omega

end OMA.S_oeis_a267598

open OMA.S_oeis_a267598 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267598.main := by
  intro n
  set r := Nat.sqrt n with hr
  set s := Nat.sqrt (n + 2) with hs
  have h1 : r * r ≤ n := Nat.sqrt_le n
  have h2 : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  have h3 : r ≤ s := Nat.sqrt_le_sqrt (by omega)
  have h4 : s < r + 2 := by
    rw [hs, Nat.sqrt_lt']
    nlinarith
  have h5 : s = r + 1 ↔ (r + 1) * (r + 1) ≤ n + 2 := by
    rw [← Nat.le_sqrt]
    omega
  have hpar : (r * r + r) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self r)
  have key : (if cell 177 r (((n - r * r : ℕ) : ℤ) - (r : ℤ)) then (1 : ℤ) else 0) =
      if (n + s) % 2 = 1 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · have hn : n = 0 := by rw [h0] at h2; omega
      have hs0 : s = 1 := by rw [h0, hn] at h5; omega
      rw [h0, hn, hs0]
      decide
    · rw [cell_eq r h0]
      have e : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by ring
      rw [e] at h2 h5
      generalize r * r = R at *
      split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega
  show (if cell 177 r (((n - r * r : ℕ) : ℤ) - (r : ℤ)) then 1 else 0) = _
  rw [key]
  rcases Nat.even_or_odd (n + s) with h | h
  · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]
    norm_num
  · rw [h.neg_one_pow, if_pos (Nat.odd_iff.mp h)]
    norm_num

