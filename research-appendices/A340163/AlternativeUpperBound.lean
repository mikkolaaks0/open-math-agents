import OMAStatements.S_oeis_a340163

/-!
The AM–GM bound is due to Andrzej Kukla (MathOverflow, 25 December 2020).
https://mathoverflow.net/questions/337758/
-/

open OMA.S_oeis_a340163

private theorem root_amgm (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (Real.sqrt (x * y)) ^ r ≤ x ^ r + y ^ r := by
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hcomm : (Real.sqrt (x * y)) ^ r = Real.sqrt (x ^ r * y ^ r) := by
    rw [← Real.mul_rpow hx hy, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hxy, ← Real.rpow_mul hxy, mul_comm (1 / 2 : ℝ) r]
  rw [hcomm, Real.sqrt_mul (Real.rpow_nonneg hx _)]
  nlinarith only [sq_nonneg (Real.sqrt (x ^ r) - Real.sqrt (y ^ r)),
    Real.sq_sqrt (Real.rpow_nonneg hx r), Real.sq_sqrt (Real.rpow_nonneg hy r)]

private theorem scaled_geom (t x : ℝ) (ht : 1 ≤ t) (hx : t ≤ 4 * x) :
    2 * t * x + t - 1 ≤ (2 * t) * Real.sqrt (x * (x + 1)) := by
  have h := Real.le_sqrt_of_sq_le (x := 2 * t * x + t - 1)
    (y := (2 * t) ^ 2 * (x * (x + 1))) (by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr hx), ht])
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h

theorem OMA.solution : type_of% @OMA.S_oeis_a340163.main := by
  intro n hn
  apply Nat.sInf_le
  intro m hm
  have hk : (2 : ℝ) ^ ((n : ℤ) - 3) = 2 ^ n / 8 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
  have hsz : (2 : ℝ) ^ n / 8 ≤ m := by
    rw [← hk]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    calc
      (2 : ℝ) ^ n = 2 ^ (n - 1 + 1) := by congr 1; omega
      _ = _ := by rw [pow_succ]; ring
  have hscale := scaled_geom (2 ^ (n - 1)) m (one_le_pow₀ (by norm_num))
    (by rw [hpow] at hsz; linarith)
  rw [← hpow] at hscale
  have ht : 1 ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have hbase : 0 ≤ (2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1 := by
    have hx : 0 ≤ (2 : ℝ) ^ n * m := by positivity
    linarith
  unfold Ineq
  calc
    _ ≤ ((2 : ℝ) ^ n * Real.sqrt (m * ((m : ℝ) + 1))) ^ ((1 : ℝ) / n) :=
      Real.rpow_le_rpow hbase hscale (by positivity)
    _ = 2 * Real.sqrt (m * ((m : ℝ) + 1)) ^ ((1 : ℝ) / n) := by
      rw [Real.mul_rpow (by positivity) (by positivity), one_div,
        Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
    _ ≤ _ := root_amgm _ _ _ (by positivity) (by positivity)

