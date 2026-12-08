import Mathlib

namespace RisingFactorialBound

private theorem shifted_product_le (m d l : ℕ) :
    ((m + d + 1).ascFactorial l : ℝ) ≤
      ((m + 1).ascFactorial l : ℝ) * (1 + (d : ℝ) / (m + 1)) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, pow_succ]
      push_cast
      have hm : 0 < (m : ℝ) + 1 := by positivity
      have hfactor :
          (m : ℝ) + d + 1 + l ≤ ((m : ℝ) + 1 + l) * (1 + (d : ℝ) / (m + 1)) := by
        calc
          (m : ℝ) + d + 1 + l = ((m : ℝ) + 1 + l) + d := by ring
          _ ≤ ((m : ℝ) + 1 + l) +
              ((m : ℝ) + 1 + l) * ((d : ℝ) / (m + 1)) := by
            apply add_le_add_right
            calc
              (d : ℝ) = ((m : ℝ) + 1) * ((d : ℝ) / (m + 1)) := by
                rw [mul_comm, div_mul_cancel₀ _ hm.ne']
              _ ≤ ((m : ℝ) + 1 + l) * ((d : ℝ) / (m + 1)) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg l)) (by positivity)
          _ = _ := by ring
      calc
        (((m : ℝ) + d + 1) + l) * ((m + d + 1).ascFactorial l : ℝ) ≤
            (((m : ℝ) + 1 + l) * (1 + (d : ℝ) / (m + 1))) *
              (((m + 1).ascFactorial l : ℝ) * (1 + (d : ℝ) / (m + 1)) ^ l) := by
                gcongr
        _ = _ := by ring

theorem logarithmic_bound {m d k l : ℕ} (hlk : l < k)
    (heq : (m + 1).ascFactorial k = (m + d + 1).ascFactorial l) :
    ((m : ℝ) + 1) * Real.log (m + l + 1) ≤ (l : ℝ) * d := by
  have hpow : m + 1 + l ≤ (m + 1 + l) ^ (k - l) := by
    calc
      _ = (m + 1 + l) ^ 1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hpart : (m + 1).ascFactorial l * (m + 1 + l) ≤ (m + 1).ascFactorial k := by
    calc
      _ ≤ (m + 1).ascFactorial l * (m + 1 + l).ascFactorial (k - l) := by
        gcongr
        exact hpow.trans (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := by rw [Nat.ascFactorial_mul_ascFactorial, Nat.add_sub_of_le hlk.le]
  have hpartR : ((m + 1).ascFactorial l : ℝ) * ((m : ℝ) + 1 + l) ≤
      ((m + 1).ascFactorial k : ℝ) := by exact_mod_cast hpart
  have hpos : 0 < ((m + 1).ascFactorial l : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos m l
  rw [heq] at hpartR
  have hratio := le_of_mul_le_mul_left (hpartR.trans (shifted_product_le m d l)) hpos
  let x : ℝ := (d : ℝ) / (m + 1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hbase : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hle : (m : ℝ) + l + 1 ≤ Real.exp ((l : ℝ) * x) := calc
    _ = (m : ℝ) + 1 + l := by ring
    _ ≤ (1 + x) ^ l := hratio
    _ ≤ Real.exp x ^ l := by gcongr
    _ = _ := (Real.exp_nat_mul x l).symm
  have hlog := (Real.log_le_iff_le_exp (by positivity : 0 < (m : ℝ) + l + 1)).2 hle
  calc
    _ ≤ ((m : ℝ) + 1) * ((l : ℝ) * x) := by gcongr
    _ = _ := by dsimp [x]; field_simp

theorem twice_start_lt {m d k l : ℕ} (hl : 3 < l) (hlk : l < k) (hkd : k ≤ d)
    (heq : (m + 1).ascFactorial k = (m + d + 1).ascFactorial l) : 2 * m < l * d := by
  by_contra! h
  have hl' : 4 ≤ (l : ℝ) := by exact_mod_cast (show 4 ≤ l by omega)
  have hd' : 5 ≤ (d : ℝ) := by exact_mod_cast (show 5 ≤ d by omega)
  have h' : (l : ℝ) * d ≤ 2 * m := by exact_mod_cast h
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hlarge : 9 ≤ (m : ℝ) + l + 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hd')]
  have hlog : Real.log ((m : ℝ) + l + 1) ≤ 2 := by
    apply le_of_mul_le_mul_left _ hm
    exact (logarithmic_bound hlk heq).trans (by linarith)
  have hsmall : (m : ℝ) + l + 1 ≤ Real.exp 2 :=
    (Real.log_le_iff_le_exp (by positivity)).1 hlog
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [mul_pos (sub_pos.mpr Real.exp_one_lt_three) (show 0 < 3 + Real.exp 1 by positivity)]
  exact (not_lt_of_ge hlarge) (hsmall.trans_lt he2)

end RisingFactorialBound
