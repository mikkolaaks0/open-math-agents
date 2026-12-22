import OMAStatements.S_oeis_a118109

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a118109.lean (via LTS Wiki)

/-! OEIS A118109 (Rule 54): closed form of each row, the two-step recurrence a(n+2) = 10000 a(n) + (1 or 111), then the three conjectured formulas. -/

open OMA.S_oeis_a118109 Finset PowerSeries

lemma p1 (l c r : Bool) : ruleOut 54 l c r ↔ c ∧ ¬l ∧ ¬r ∨ ¬c ∧ (l ∨ r) := by
  decide +revert

lemma row (t : ℕ) (i : ℤ) : cell 54 t i ↔ -(t : ℤ) ≤ i ∧ i ≤ t ∧ (i + t) % 4 ≤ 2 * (t % 2) := by
  induction t generalizing i with
  | zero => simp [cell]; omega
  | succ t ih => simp only [cell, p1, ih, Nat.cast_succ]; omega

lemma p5 (n : ℕ) : a (n + 2) = 10000 * a n + (1 + 110 * (n % 2)) := by
  simp only [a, row]
  rw [show 2 * (n + 2) + 1 = 2 * n + 1 + 4 by omega, sum_range_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    simp at hj
    rw [show 2 * (n + 2) - j = 2 * n - j + 4 by omega, pow_add]
    split_ifs <;> omega
  · simp [sum_range_succ, Nat.mul_add, Nat.add_assoc]
    split_ifs <;> omega

lemma p10 (n : ℕ) : 9999 * a n + (1 + 110 * (n % 2)) = (10000 + 1100 * (n % 2)) * 100 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n ih _ =>
    simp [p5, pow_add]
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a118109.main := by
  have h : a 0 = 1 ∧ a 1 = 111 := by decide
  refine ⟨fun n hn => ?_, ?_, fun n => ?_⟩
  · rcases n with _|_|_|_|n <;> simp [p5] at hn ⊢
    ring
  · rw [show ∀ F : ℚ⟦X⟧, F * ((1-X)*(1+X)*(1-100*X)*(1+100*X)) =
        F - 10001 • (F*X^2) + 10000 • (F*X^4) by intro; ring,
        ← Nat.ofNat_nsmul_eq_mul]
    ext n
    rcases n with _|_|_|_|n <;> simp [-nsmul_eq_mul, coeff_mul_X_pow', coeff_X, coeff_one, p5, h] <;> ring
  · have h := p10 n
    have r : 0 ≤ (n : ℤ) % 2 ∧ (n : ℤ) % 2 ≤ 1 := by omega
    qify at h r
    rw [zpow_natCast, Int.cast_inj, eq_comm, Int.floor_eq_iff]
    constructor <;> linarith
