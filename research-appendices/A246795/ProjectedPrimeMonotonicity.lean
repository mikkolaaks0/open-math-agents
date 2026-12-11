import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace A246795Input
noncomputable def nthPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j-1)
end A246795Input

namespace A246795Density

open Real

/- The Chebyshev argument adapts PrimeRecordDensity.count_density from the
accepted A246780 R3 reduction, source blob db5aad6d390730fb87c502f3094c64cbf2ffde3f.
The numerical comparison below lowers its threshold from 16384 to 3275. -/
theorem count_density (p : ℕ) (hp : 3275 ≤ p) :
    (p:ℝ) ≤ 3*(p.primeCounting:ℝ)*log p := by
  have hpr : (3275:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hs : 57 ≤ sqrt p := by
    nlinarith only [sq_sqrt hp0.le,hpr,sqrt_nonneg (p:ℝ)]
  have h32 : log 32 < 7/2 := by
    rw [show (32:ℝ) = 2^5 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have hslog := log_le_sub_one_of_pos (show 0 < sqrt p / 32 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt hp0.le] at hslog
  have hl : log p ≤ sqrt p/6 := by linarith only [hslog,h32,hs]
  have hb : 2*sqrt p*log p ≤ (p:ℝ)/3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg (p:ℝ)),sq_sqrt hp0.le]
  have h1 := log_le_sub_one_of_pos (show 0 < ((p:ℝ)+1)/(p:ℝ) by positivity)
  rw [log_div (by positivity) hp0.ne'] at h1
  have h2 : ((p:ℝ)+1)/(p:ℝ) ≤ 2 := (div_le_iff₀ hp0).2 (by linarith)
  have hadd : log ((p:ℝ)+1) ≤ (p:ℝ)/64 := by
    nlinarith only [h1,h2,hl,hs,sq_sqrt hp0.le,sq_nonneg (sqrt p-16)]
  have hθ := Chebyshev.theta_ge p
  have hπ := Chebyshev.theta_le_pi_mul_log p
  have h69 : (69/100:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  nlinarith only [hθ,hπ,mul_le_mul_of_nonneg_right h69 hp0.le,hadd,hb,hpr]

end A246795Density

namespace A246795Monotone

open A246795Input

noncomputable def endpoint (j : ℕ) : ℝ := (nthPrime j:ℝ)^(1+1/(j:ℝ))

private theorem increase_of_log {j p q d : ℝ} (hj : 0 < j) (hp : 0 < p) (hd : 0 < d)
    (hq : p+d ≤ q) (h : (p+d)*Real.log p < d*j*(j+2)) :
    p^(1+1/j) < q^(1+1/(j+1)) := by
  have hpd : 0 < p+d := by linarith
  have hq0 : 0 < q := hpd.trans_le hq
  have hj1 : 0 < j+1 := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hpd)
  rw [Real.log_div hp.ne' hpd.ne'] at hl
  have h1 : d/(p+d) ≤ Real.log q-Real.log p := by
    rw [show d/(p+d) = 1-p/(p+d) by field_simp [hpd.ne'] <;> ring]
    linarith [Real.log_le_log hpd hq]
  have h2 := (div_le_iff₀ hpd).1 h1
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ j*(j+2) by positivity)
  have hk : Real.log p < (Real.log q-Real.log p)*j*(j+2) := by
    apply (lt_of_mul_lt_mul_left (a:=p+d) ?_ hpd.le)
    nlinarith only [h,h3]
  rw [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hq0]
  apply Real.exp_lt_exp.mpr
  calc
    Real.log p*(1+1/j) = (Real.log p*(j+1)^2)/(j*(j+1)) := by
      field_simp [hj.ne',hj1.ne'] <;> ring
    _ < (Real.log q*j*(j+2))/(j*(j+1)) :=
      (div_lt_div_iff_of_pos_right (mul_pos hj hj1)).2 (by nlinarith only [hk])
    _ = Real.log q*(1+1/(j+1)) := by field_simp [hj.ne',hj1.ne'] <;> ring

private theorem small_row {p j low high n k : ℕ} (hp : 0 < p) (hlo : low ≤ p) (hhi : p ≤ high)
    (hrank : Nat.count Nat.Prime p + 1 = j)
    (hn : n ≤ Nat.count Nat.Prime low + 1) (hk : (high:ℝ) ≤ (8/3:ℝ)^k)
    (hcut : (high+2)*k < 2*n*(n+2)) :
    ((p:ℝ)+2)*Real.log p < 2*(j:ℝ)*(j+2) := by
  have hn' : n ≤ j := by have := Nat.count_monotone Nat.Prime hlo; omega
  have hnj : (n:ℝ) ≤ j := by exact_mod_cast hn'
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  have hlog : Real.log p ≤ (k:ℝ) := by
    apply (Real.log_le_iff_le_exp hp0).2
    calc
      (p:ℝ) ≤ high := by exact_mod_cast hhi
      _ ≤ (8/3:ℝ)^k := hk
      _ ≤ Real.exp 1 ^ k := by gcongr; linarith only [Real.exp_one_gt_d9]
      _ = Real.exp (k:ℝ) := by simpa using (Real.exp_nat_mul 1 k).symm
  calc
    ((p:ℝ)+2)*Real.log p ≤ ((high:ℝ)+2)*k := by
      apply mul_le_mul _ hlog (Real.log_nonneg (by exact_mod_cast hp)) (by positivity)
      exact_mod_cast Nat.add_le_add_right hhi 2
    _ < 2*(n:ℝ)*(n+2) := by exact_mod_cast hcut
    _ ≤ 2*(j:ℝ)*(j+2) := by gcongr

private theorem count0 : Nat.count Nat.Prime 0 = 0 := rfl

private theorem count3 : Nat.count Nat.Prime 3 = 1 := by
  have hd : Nat.count (fun t => (0+t).Prime) 3 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 0 3
  rw [count0,hd] at h
  exact h

private theorem count6 : Nat.count Nat.Prime 6 = 3 := by
  have hd : Nat.count (fun t => (3+t).Prime) 3 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 3 3
  rw [count3,hd] at h
  exact h

private theorem count14 : Nat.count Nat.Prime 14 = 6 := by
  have hd : Nat.count (fun t => (6+t).Prime) 8 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 6 8
  rw [count6,hd] at h
  exact h

private theorem count16 : Nat.count Nat.Prime 16 = 6 := by
  have hd : Nat.count (fun t => (14+t).Prime) 2 = 0 := by decide +kernel
  have h := Nat.count_add Nat.Prime 14 2
  rw [count14,hd] at h
  exact h

private theorem count30 : Nat.count Nat.Prime 30 = 10 := by
  have hd : Nat.count (fun t => (16+t).Prime) 14 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 16 14
  rw [count16,hd] at h
  exact h

private theorem count32 : Nat.count Nat.Prime 32 = 11 := by
  have hd : Nat.count (fun t => (30+t).Prime) 2 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 30 2
  rw [count30,hd] at h
  exact h

private theorem count48 : Nat.count Nat.Prime 48 = 15 := by
  have hd : Nat.count (fun t => (32+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 32 16
  rw [count32,hd] at h
  exact h

private theorem count56 : Nat.count Nat.Prime 56 = 16 := by
  have hd : Nat.count (fun t => (48+t).Prime) 8 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 48 8
  rw [count48,hd] at h
  exact h

private theorem count64 : Nat.count Nat.Prime 64 = 18 := by
  have hd : Nat.count (fun t => (56+t).Prime) 8 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 56 8
  rw [count56,hd] at h
  exact h

private theorem count80 : Nat.count Nat.Prime 80 = 22 := by
  have hd : Nat.count (fun t => (64+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 64 16
  rw [count64,hd] at h
  exact h

private theorem count96 : Nat.count Nat.Prime 96 = 24 := by
  have hd : Nat.count (fun t => (80+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 80 16
  rw [count80,hd] at h
  exact h

private theorem count112 : Nat.count Nat.Prime 112 = 29 := by
  have hd : Nat.count (fun t => (96+t).Prime) 16 = 5 := by decide +kernel
  have h := Nat.count_add Nat.Prime 96 16
  rw [count96,hd] at h
  exact h

private theorem count128 : Nat.count Nat.Prime 128 = 31 := by
  have hd : Nat.count (fun t => (112+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 112 16
  rw [count112,hd] at h
  exact h

private theorem count144 : Nat.count Nat.Prime 144 = 34 := by
  have hd : Nat.count (fun t => (128+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 128 16
  rw [count128,hd] at h
  exact h

private theorem count160 : Nat.count Nat.Prime 160 = 37 := by
  have hd : Nat.count (fun t => (144+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 144 16
  rw [count144,hd] at h
  exact h

private theorem count176 : Nat.count Nat.Prime 176 = 40 := by
  have hd : Nat.count (fun t => (160+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 160 16
  rw [count160,hd] at h
  exact h

private theorem count192 : Nat.count Nat.Prime 192 = 43 := by
  have hd : Nat.count (fun t => (176+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 176 16
  rw [count176,hd] at h
  exact h

private theorem count208 : Nat.count Nat.Prime 208 = 46 := by
  have hd : Nat.count (fun t => (192+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 192 16
  rw [count192,hd] at h
  exact h

private theorem count224 : Nat.count Nat.Prime 224 = 48 := by
  have hd : Nat.count (fun t => (208+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 208 16
  rw [count208,hd] at h
  exact h

private theorem count240 : Nat.count Nat.Prime 240 = 52 := by
  have hd : Nat.count (fun t => (224+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 224 16
  rw [count224,hd] at h
  exact h

private theorem count256 : Nat.count Nat.Prime 256 = 54 := by
  have hd : Nat.count (fun t => (240+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 240 16
  rw [count240,hd] at h
  exact h

private theorem count272 : Nat.count Nat.Prime 272 = 58 := by
  have hd : Nat.count (fun t => (256+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 256 16
  rw [count256,hd] at h
  exact h

private theorem count288 : Nat.count Nat.Prime 288 = 61 := by
  have hd : Nat.count (fun t => (272+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 272 16
  rw [count272,hd] at h
  exact h

private theorem count304 : Nat.count Nat.Prime 304 = 62 := by
  have hd : Nat.count (fun t => (288+t).Prime) 16 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 288 16
  rw [count288,hd] at h
  exact h

private theorem count320 : Nat.count Nat.Prime 320 = 66 := by
  have hd : Nat.count (fun t => (304+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 304 16
  rw [count304,hd] at h
  exact h

private theorem count336 : Nat.count Nat.Prime 336 = 67 := by
  have hd : Nat.count (fun t => (320+t).Prime) 16 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 320 16
  rw [count320,hd] at h
  exact h

private theorem count352 : Nat.count Nat.Prime 352 = 70 := by
  have hd : Nat.count (fun t => (336+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 336 16
  rw [count336,hd] at h
  exact h

private theorem count360 : Nat.count Nat.Prime 360 = 72 := by
  have hd : Nat.count (fun t => (352+t).Prime) 8 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 352 8
  rw [count352,hd] at h
  exact h

private theorem count368 : Nat.count Nat.Prime 368 = 73 := by
  have hd : Nat.count (fun t => (360+t).Prime) 8 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 360 8
  rw [count360,hd] at h
  exact h

private theorem count384 : Nat.count Nat.Prime 384 = 76 := by
  have hd : Nat.count (fun t => (368+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 368 16
  rw [count368,hd] at h
  exact h

private theorem count400 : Nat.count Nat.Prime 400 = 78 := by
  have hd : Nat.count (fun t => (384+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 384 16
  rw [count384,hd] at h
  exact h

private theorem count416 : Nat.count Nat.Prime 416 = 80 := by
  have hd : Nat.count (fun t => (400+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 400 16
  rw [count400,hd] at h
  exact h

private theorem count432 : Nat.count Nat.Prime 432 = 83 := by
  have hd : Nat.count (fun t => (416+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 416 16
  rw [count416,hd] at h
  exact h

private theorem count448 : Nat.count Nat.Prime 448 = 86 := by
  have hd : Nat.count (fun t => (432+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 432 16
  rw [count432,hd] at h
  exact h

private theorem count464 : Nat.count Nat.Prime 464 = 90 := by
  have hd : Nat.count (fun t => (448+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 448 16
  rw [count448,hd] at h
  exact h

private theorem count480 : Nat.count Nat.Prime 480 = 92 := by
  have hd : Nat.count (fun t => (464+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 464 16
  rw [count464,hd] at h
  exact h

private theorem count496 : Nat.count Nat.Prime 496 = 94 := by
  have hd : Nat.count (fun t => (480+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 480 16
  rw [count480,hd] at h
  exact h

private theorem count512 : Nat.count Nat.Prime 512 = 97 := by
  have hd : Nat.count (fun t => (496+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 496 16
  rw [count496,hd] at h
  exact h

private theorem count528 : Nat.count Nat.Prime 528 = 99 := by
  have hd : Nat.count (fun t => (512+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 512 16
  rw [count512,hd] at h
  exact h

private theorem count544 : Nat.count Nat.Prime 544 = 100 := by
  have hd : Nat.count (fun t => (528+t).Prime) 16 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 528 16
  rw [count528,hd] at h
  exact h

private theorem count560 : Nat.count Nat.Prime 560 = 102 := by
  have hd : Nat.count (fun t => (544+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 544 16
  rw [count544,hd] at h
  exact h

private theorem count576 : Nat.count Nat.Prime 576 = 105 := by
  have hd : Nat.count (fun t => (560+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 560 16
  rw [count560,hd] at h
  exact h

private theorem count592 : Nat.count Nat.Prime 592 = 107 := by
  have hd : Nat.count (fun t => (576+t).Prime) 16 = 2 := by decide +kernel
  have h := Nat.count_add Nat.Prime 576 16
  rw [count576,hd] at h
  exact h

private theorem count608 : Nat.count Nat.Prime 608 = 111 := by
  have hd : Nat.count (fun t => (592+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 592 16
  rw [count592,hd] at h
  exact h

private theorem count624 : Nat.count Nat.Prime 624 = 114 := by
  have hd : Nat.count (fun t => (608+t).Prime) 16 = 3 := by decide +kernel
  have h := Nat.count_add Nat.Prime 608 16
  rw [count608,hd] at h
  exact h

private theorem count640 : Nat.count Nat.Prime 640 = 115 := by
  have hd : Nat.count (fun t => (624+t).Prime) 16 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 624 16
  rw [count624,hd] at h
  exact h

private theorem count656 : Nat.count Nat.Prime 656 = 119 := by
  have hd : Nat.count (fun t => (640+t).Prime) 16 = 4 := by decide +kernel
  have h := Nat.count_add Nat.Prime 640 16
  rw [count640,hd] at h
  exact h

private theorem count661 : Nat.count Nat.Prime 661 = 120 := by
  have hd : Nat.count (fun t => (656+t).Prime) 5 = 1 := by decide +kernel
  have h := Nat.count_add Nat.Prime 656 5
  rw [count656,hd] at h
  exact h

private theorem small {p j : ℕ} (hp : 3 ≤ p) (hb : p < 3275)
    (hrank : Nat.count Nat.Prime p + 1 = j) :
    ((p:ℝ)+2)*Real.log p < 2*(j:ℝ)*(j+2) := by
  by_cases h5 : p ≤ 5
  · apply small_row (low:=3) (high:=5) (n:=2) (k:=2) (by omega) (by omega) (by omega) hrank
    · rw [count3] <;> decide
    · norm_num
    · decide
  by_cases h13 : p ≤ 13
  · apply small_row (low:=6) (high:=13) (n:=4) (k:=3) (by omega) (by omega) (by omega) hrank
    · rw [count6] <;> decide
    · norm_num
    · decide
  by_cases h29 : p ≤ 29
  · apply small_row (low:=14) (high:=29) (n:=7) (k:=4) (by omega) (by omega) (by omega) hrank
    · rw [count14] <;> decide
    · norm_num
    · decide
  by_cases h55 : p ≤ 55
  · apply small_row (low:=30) (high:=55) (n:=11) (k:=5) (by omega) (by omega) (by omega) hrank
    · rw [count30] <;> decide
    · norm_num
    · decide
  by_cases h127 : p ≤ 127
  · apply small_row (low:=56) (high:=127) (n:=17) (k:=5) (by omega) (by omega) (by omega) hrank
    · rw [count56] <;> decide
    · norm_num
    · decide
  by_cases h359 : p ≤ 359
  · apply small_row (low:=128) (high:=359) (n:=32) (k:=6) (by omega) (by omega) (by omega) hrank
    · rw [count128] <;> decide
    · norm_num
    · decide
  by_cases h660 : p ≤ 660
  · apply small_row (low:=360) (high:=660) (n:=73) (k:=7) (by omega) (by omega) (by omega) hrank
    · rw [count360] <;> decide
    · norm_num
    · decide
  apply small_row (low:=661) (high:=3274) (n:=121) (k:=9) (by omega) (by omega) (by omega) hrank
  · rw [count661] <;> decide
  · norm_num
  · decide

private theorem large {p j : ℕ} (hp : 3275 ≤ p) (hc : p.primeCounting = j) :
    ((p:ℝ)+2)*Real.log p < 2*(j:ℝ)*(j+2) := by
  let L := Real.log p
  have hp' : (3275:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hL : 8 ≤ L := by
    apply (Real.le_log_iff_exp_le hp0).2
    calc
      Real.exp 8 = Real.exp 1 ^ 8 := by simpa using Real.exp_nat_mul 1 8
      _ ≤ (11/4:ℝ)^8 := by gcongr; linarith only [Real.exp_one_lt_d9]
      _ ≤ p := by norm_num; linarith
  have hL0 : 0 < L := by linarith
  have htay : 5*L^3 ≤ Real.exp L := by
    have hbase : 5*(8:ℝ)^3 ≤ Real.exp 8 := by
      calc
        _ ≤ (27/10:ℝ)^8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := by gcongr; linarith only [Real.exp_one_gt_d9]
        _ = Real.exp 8 := by simpa using (Real.exp_nat_mul 1 8).symm
    have hlin : L ≤ 8*Real.exp ((L-8)/3) := by
      linarith only [Real.add_one_le_exp ((L-8)/3),hL]
    calc
      5*L^3 ≤ 5*(8*Real.exp ((L-8)/3))^3 := by gcongr
      _ = (5*8^3)*Real.exp ((L-8)/3)^3 := by ring
      _ ≤ Real.exp 8 * Real.exp ((L-8)/3)^3 := by gcongr
      _ = Real.exp L := by
        rw [← Real.exp_nat_mul,← Real.exp_add]
        congr 1; push_cast; ring
  rw [show Real.exp L = p from Real.exp_log hp0] at htay
  have hden := A246795Density.count_density p hp
  rw [hc] at hden
  change (p:ℝ) ≤ 3*(j:ℝ)*L at hden
  have hs : (p:ℝ)^2 ≤ (3*(j:ℝ)*L)^2 := by gcongr
  have hx : 9*((p:ℝ)+2)*L^3 < 2*(p:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left htay (show 0 ≤ (p:ℝ)+2 by positivity),
      mul_pos (show 0 < (p:ℝ)-18 by linarith) hp0]
  change ((p:ℝ)+2)*L < 2*(j:ℝ)*(j+2)
  by_contra! h
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg L),hx,hs,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg L)]

theorem increasing {j : ℕ} (hj : 1 ≤ j) : endpoint j < endpoint (j+1) := by
  by_cases h1 : j = 1
  · subst j
    have hh := increase_of_log (j:=1) (p:=2) (q:=3) (d:=1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [Real.log_two_lt_d9])
    norm_num [endpoint,nthPrime] at hh ⊢ <;> exact hh
  let p := nthPrime j
  let q := nthPrime (j+1)
  have hpq : p < q :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : j-1 < j+1-1)
  have hj2 : 2 ≤ j := by omega
  have hp3 : 3 ≤ p := by
    have h := Nat.add_two_le_nth_prime (j-1)
    change 3 ≤ Nat.nth Nat.Prime (j-1)
    omega
  have h₁ := (show p.Prime from Nat.prime_nth_prime _).odd_of_ne_two (by omega)
  have h₂ := (show q.Prime from Nat.prime_nth_prime _).odd_of_ne_two (by omega)
  have sep : p+2 ≤ q := by obtain ⟨a,ha⟩ := h₁; obtain ⟨b,hb⟩ := h₂; omega
  have hrank : Nat.count Nat.Prime p + 1 = j := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (j-1)) + 1 = j
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hc : p.primeCounting = j := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (j-1)+1) = j
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hr : ((p:ℝ)+2)*Real.log p < 2*(j:ℝ)*(j+2) := by
    by_cases h : p < 3275
    · exact small hp3 h hrank
    · exact large (by omega) hc
  have hx := increase_of_log (j:=(j:ℝ)) (p:=(p:ℝ)) (q:=(q:ℝ)) (d:=2)
    (by exact_mod_cast (show 0 < j by omega)) (by exact_mod_cast (show 0 < p by omega))
    (by norm_num) (by exact_mod_cast sep) hr
  simpa only [endpoint,Nat.cast_add,Nat.cast_one,p,q] using hx

#print axioms increasing

end A246795Monotone
