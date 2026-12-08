import OMAReductions.R_oeis_a093504_R1_H2_R1

/-! The recurrence for A093503 yields a quadratic prime-counting bound. The
Chebyshev estimate then gives a cubic bound on each term for indices above 500. -/

namespace PrimeRecordDensity
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a246780.R3.lean#L254-L266 (via LTS Wiki)
theorem log_bound (p : ℝ) (hp : 16384≤p) : log p ≤ sqrt p / 8 := by
  have hp0 : 0<p := by linarith
  have hs : 128 ≤ sqrt p := by
    have he := sq_sqrt hp0.le
    nlinarith only [he,hp,sqrt_nonneg p]
  have h32 : log 32 < 5 := by
    have h : (32:ℝ) = 2^5 := by norm_num
    rw [h,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < sqrt p / 32 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hp0.le] at h
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7e73687e21068d06e29d14dc44c3076158811360/reductions/oeis-a246780.R3.lean#L268-L285 (via LTS Wiki)
theorem count_density (p : ℕ) (hp : 16384≤p) : (p:ℝ) ≤ 3*(p.primeCounting:ℝ)*log p := by
  have hpr : (16384:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hs : 128 ≤ sqrt p := by
    have he := sq_sqrt hp0.le
    nlinarith only [he,hpr,sqrt_nonneg (p:ℝ)]
  have hl := log_bound (p:ℝ) hpr
  have hb : 2*sqrt p * log p ≤ (p:ℝ)/4 := by
    nlinarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg (p:ℝ)),sq_sqrt hp0.le]
  have h1 := log_le_sub_one_of_pos (show 0 < ((p:ℝ)+1)/(p:ℝ) by positivity)
  rw [log_div (by positivity) hp0.ne'] at h1
  have h2 : ((p:ℝ)+1)/(p:ℝ)≤2 := (div_le_iff₀ hp0).2 (by linarith)
  have hadd : log ((p:ℝ)+1) ≤ (p:ℝ)/16 := by
    nlinarith only [h1,h2,hl,hs,sq_sqrt hp0.le,sq_nonneg (sqrt p - 2)]
  have hθ := Chebyshev.theta_ge p
  have hπ := Chebyshev.theta_le_pi_mul_log p
  have h69 : (69/100:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [hθ,hπ,mul_le_mul_of_nonneg_right h69 hp0.le,hadd,hb]
end PrimeRecordDensity

open OMA.S_oeis_a093504

namespace A093504Growth

private theorem rank_step (k : ℕ) :
    (b (k + 1)).primeCounting ≤ (b k).primeCounting + k + 1 := by
  have hr : b (k + 1) = Nat.nth Nat.Prime (Nat.count Nat.Prime (b k + (k + 1))) :=
    (Nat.nth_count_eq_sInf Nat.Prime (b k + (k + 1))).symm
  rw [hr]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime _ + 1) ≤ Nat.count Nat.Prime (b k + 1) + k + 1
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  rw [show b k + (k + 1) = (b k + 1) + k by omega,
    Nat.count_add Nat.Prime (b k + 1) k]
  have h := Nat.count_le (fun j => Nat.Prime (b k + 1 + j)) (n := k)
  omega

theorem rank_bound (k : ℕ) : (b k).primeCounting ≤ (k + 1) ^ 2 := by
  induction k with
  | zero =>
    change Nat.count Nat.Prime 3 ≤ 1
    decide
  | succ k ih => nlinarith only [ih, rank_step k]

private theorem sqrt_bound (k : ℕ) (hk : 500 < k) : (22 : ℝ) ≤ Real.sqrt k := by
  have hkr : (500 : ℝ) < k := by exact_mod_cast hk
  have hsq := Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  nlinarith only [hsq, hkr, Real.sqrt_nonneg (k : ℝ)]

private theorem log_bound (k : ℕ) (hk : 500 < k) : 3 * Real.log (k : ℝ) ≤ Real.sqrt k := by
  have hkr : (500 : ℝ) < k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hs := sqrt_bound k hk
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (k : ℝ) / 16 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hkpos.le, h16] at h
  linarith only [h, hs, Real.log_two_lt_d9]

theorem cubic_bound (k : ℕ) (hk : 500 < k) : b k < k ^ 3 := by
  have hkr : (500 : ℝ) < k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hs := sqrt_bound k hk
  have hsq := Real.sq_sqrt hkpos.le
  have hroot : Real.sqrt (k : ℝ) ≤ k / 20 := by
    nlinarith only [hsq, mul_le_mul_of_nonneg_right
      (show (20 : ℝ) ≤ Real.sqrt k by linarith) (Real.sqrt_nonneg (k : ℝ))]
  by_contra! hle
  have hπ : ((k ^ 3).primeCounting : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.monotone_primeCounting hle).trans (rank_bound k)
  have hk3 : 16384 ≤ k ^ 3 := calc
    16384 ≤ 500 ^ 3 := by decide
    _ ≤ k ^ 3 := Nat.pow_le_pow_left hk.le 3
  have hd := PrimeRecordDensity.count_density (k ^ 3) hk3
  rw [Nat.cast_pow, Real.log_pow] at hd
  norm_num only [Nat.cast_ofNat] at hd
  have hl := log_bound k hk
  have hcontr : (k : ℝ) ^ 3 ≤ 3 / 5 * (k : ℝ) ^ 3 := calc
    (k : ℝ) ^ 3 ≤ 3 * ((k ^ 3).primeCounting : ℝ) * (3 * Real.log (k : ℝ)) := hd
    _ ≤ 3 * (((k : ℝ) + 1) ^ 2) * Real.sqrt k := by
      apply mul_le_mul
      · gcongr
      · exact hl
      · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
      · positivity
    _ ≤ 3 * ((2 * (k : ℝ)) ^ 2) * (k / 20) := by
      gcongr
      linarith
    _ = _ := by ring
  nlinarith only [hcontr, pow_pos hkpos 3]

end A093504Growth

namespace A093504Growth

private theorem increase (k : ℕ) : b k + (k + 1) ≤ b (k + 1) := by
  change b k + (k + 1) ≤ sInf {p : ℕ | p.Prime ∧ b k + (k + 1) ≤ p}
  rw [← Nat.nth_count_eq_sInf]
  exact Nat.le_nth_count Nat.infinite_setOfPred_prime _

private theorem lower_twice (k : ℕ) : 4 + k * (k + 1) ≤ 2 * b k := by
  induction k with
  | zero => change 4 + 0 * 1 ≤ 2 * 2; decide
  | succ k ih => nlinarith only [ih, increase k]

theorem triangular_lower (k : ℕ) : 2 + k * (k + 1) / 2 ≤ b k := by
  have h := lower_twice k
  omega

private theorem rank_twice (k : ℕ) : 2 * (b k).primeCounting ≤ 2 + k * (k + 1) := by
  induction k with
  | zero => change 2 * Nat.count Nat.Prime 3 ≤ 2 + 0 * 1; decide
  | succ k ih => nlinarith only [ih, rank_step k]

theorem triangular_rank (k : ℕ) : (b k).primeCounting ≤ 1 + k * (k + 1) / 2 := by
  have h := rank_twice k
  omega

theorem log_quadratic_upper (k : ℕ) (hk : 500 < k) :
    (b k : ℝ) ≤ 9 * (1 + (k : ℝ) * (k + 1) / 2) * Real.log (k : ℝ) := by
  have hlarge : 16384 ≤ b k := by
    have hprod : 500 * (500 + 1) ≤ k * (k + 1) :=
      Nat.mul_le_mul hk.le (Nat.succ_le_succ hk.le)
    have h := lower_twice k
    omega
  have hπ : ((b k).primeCounting : ℝ) ≤ 1 + (k : ℝ) * (k + 1) / 2 := by
    have h : 2 * ((b k).primeCounting : ℝ) ≤ 2 + (k : ℝ) * (k + 1) := by
      exact_mod_cast rank_twice k
    linarith
  have hb : (1 : ℝ) ≤ b k := by exact_mod_cast (show 1 ≤ b k by omega)
  have hc : (b k : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast (cubic_bound k hk).le
  have hl := Real.log_le_log (by linarith : 0 < (b k : ℝ)) hc
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  calc
    (b k : ℝ) ≤ 3 * ((b k).primeCounting : ℝ) * Real.log (b k : ℝ) :=
      PrimeRecordDensity.count_density (b k) hlarge
    _ ≤ (3 * (1 + (k : ℝ) * (k + 1) / 2)) * (3 * Real.log (k : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hπ (by norm_num)) hl (Real.log_nonneg hb)
        (by positivity)
    _ = _ := by ring

end A093504Growth
