import Mathlib

namespace RisingFactorialComparison

open scoped BigOperators

private theorem log_rising (m n : ℕ) :
    Real.log ((m + 1).ascFactorial n : ℝ) =
      ∑ i ∈ Finset.range n, Real.log ((m : ℝ) + 1 + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.ascFactorial_succ, Nat.cast_mul, Real.log_mul, ih, Finset.sum_range_succ]
      · push_cast
        exact add_comm _ _
      · positivity
      · exact_mod_cast (Nat.ascFactorial_pos m n).ne'

private theorem term_ratio (x d : ℝ) (hx : 0 < x) (hd : 0 ≤ d) :
    Real.log (x + d) - Real.log x = Real.log (1 + d / x) := by
  rw [← Real.log_div (by positivity) hx.ne', add_div, div_self hx.ne']

private theorem logarithmic_balance {m d k l : ℕ} (hlk : l ≤ k)
    (heq : (m + 1).ascFactorial k = (m + d + 1).ascFactorial l) :
    (∑ i ∈ Finset.range l, Real.log (1 + (d : ℝ) / ((m : ℝ) + 1 + i))) =
      ∑ i ∈ Finset.range (k - l), Real.log ((m : ℝ) + 1 + l + i) := by
  have hsplit : (m + 1).ascFactorial l * (m + l + 1).ascFactorial (k - l) =
      (m + d + 1).ascFactorial l := by
    rw [show m + l + 1 = m + 1 + l by omega, Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_of_le hlk, heq]
  have hlog := congrArg (fun n : ℕ => Real.log (n : ℝ)) hsplit
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Nat.ascFactorial_pos m l).ne')
    (by exact_mod_cast (Nat.ascFactorial_pos (m + l) (k - l)).ne'),
    log_rising, log_rising, log_rising] at hlog
  push_cast at hlog
  have hterms (i : ℕ) :
      Real.log (1 + (d : ℝ) / ((m : ℝ) + 1 + i)) =
        Real.log ((m : ℝ) + d + 1 + i) - Real.log ((m : ℝ) + 1 + i) := by
    rw [show (m : ℝ) + d + 1 + i = ((m : ℝ) + 1 + i) + d by ring]
    exact (term_ratio _ _ (by positivity) (by positivity)).symm
  simp_rw [hterms, Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range (k - l), Real.log (((m : ℝ) + l) + 1 + i) := by linarith
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring

/-- Necessary lower and upper estimates from the two ends of the rising products. -/
theorem log_ratio_bounds {m d k l : ℕ} (hl : 0 < l) (hlk : l ≤ k)
    (heq : (m + 1).ascFactorial k = (m + d + 1).ascFactorial l) :
    ((k - l : ℕ) : ℝ) * Real.log (m + l + 1) ≤
        (l : ℝ) * Real.log (1 + (d : ℝ) / (m + 1)) ∧
      (l : ℝ) * Real.log (1 + (d : ℝ) / (m + l)) ≤
        ((k - l : ℕ) : ℝ) * Real.log (m + k) := by
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hml : 0 < (m : ℝ) + l := by positivity
  have ratioBounds (i : ℕ) (hi : i ∈ Finset.range l) :
      Real.log (1 + (d : ℝ) / (m + l)) ≤
        Real.log (1 + (d : ℝ) / ((m : ℝ) + 1 + i)) ∧
      Real.log (1 + (d : ℝ) / ((m : ℝ) + 1 + i)) ≤
        Real.log (1 + (d : ℝ) / (m + 1)) := by
    have hlo : (m : ℝ) + 1 + i ≤ (m : ℝ) + l := by
      exact_mod_cast (show m + 1 + i ≤ m + l by
        have := Finset.mem_range.mp hi
        omega)
    constructor
    · apply Real.log_le_log (by positivity)
      exact add_le_add_right (div_le_div_of_nonneg_left hd (by positivity) hlo) 1
    · apply Real.log_le_log (by positivity)
      exact add_le_add_right
        (div_le_div_of_nonneg_left hd hm (le_add_of_nonneg_right (Nat.cast_nonneg i))) 1
  have tailBounds (i : ℕ) (hi : i ∈ Finset.range (k - l)) :
      Real.log ((m : ℝ) + l + 1) ≤ Real.log ((m : ℝ) + 1 + l + i) ∧
        Real.log ((m : ℝ) + 1 + l + i) ≤ Real.log ((m : ℝ) + k) := by
    constructor
    · apply Real.log_le_log (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    · apply Real.log_le_log (by positivity)
      exact_mod_cast (show m + 1 + l + i ≤ m + k by
        have := Finset.mem_range.mp hi
        omega)
  have hRatioLow := Finset.sum_le_sum (fun i hi => (ratioBounds i hi).1)
  have hRatioHigh := Finset.sum_le_sum (fun i hi => (ratioBounds i hi).2)
  have hTailLow := Finset.sum_le_sum (fun i hi => (tailBounds i hi).1)
  have hTailHigh := Finset.sum_le_sum (fun i hi => (tailBounds i hi).2)
  have hbalance := logarithmic_balance hlk heq
  rw [hbalance] at hRatioLow
  rw [← hbalance] at hTailLow
  constructor
  · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hTailLow.trans hRatioHigh
  · simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hRatioLow.trans hTailHigh

end RisingFactorialComparison
