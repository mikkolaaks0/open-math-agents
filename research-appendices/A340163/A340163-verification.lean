import Mathlib

/-!
# Exact values of OEIS A340163

`RamanujanThreshold.exact_threshold` proves the closed formula for every
positive index. The definitions of `Ineq` and `a` below are copied from
the Left to Solve catalogue, which credits the statement to @luciusacarr.

Sources:
* https://oeis.org/A340163
* https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a340163.lean
-/

namespace OMA.S_oeis_a340163

/-- The inequality m^(1/n) + (m+1)^(1/n) ≥ (2^n*m + 2^(n-1) - 1)^(1/n). -/
def Ineq (n m : ℕ) : Prop :=
  (m : ℝ) ^ ((1 : ℝ) / n) + ((m : ℝ) + 1) ^ ((1 : ℝ) / n) ≥
    ((2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1) ^ ((1 : ℝ) / n)

/-- a(n): the smallest k such that the inequality holds for all m ≥ k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | ∀ m : ℕ, k ≤ m → Ineq n m}

end OMA.S_oeis_a340163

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

theorem RamanujanThreshold.coarse_tail (n : ℕ) (hn : 1 < n) : ∀ m : ℕ, ⌈(2:ℝ)^((n:ℤ)-3)⌉₊ ≤ m → Ineq n m := by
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

namespace RamanujanThreshold

private noncomputable def ratio (r : ℝ) (k : ℕ) := ((k : ℝ) - r) / (k + 1)

private theorem choose_step (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = -Ring.choose r k * ratio r k := by
  have h := Ring.choose_smul_choose r (n := k + 1) (k := k) (by omega)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  unfold ratio
  field_simp
  linarith

private noncomputable def evenCoeff (r : ℝ) (j : ℕ) := -Ring.choose r (2 * j + 2)

private theorem evenCoeff_zero (r : ℝ) : evenCoeff r 0 = r * (1 - r) / 2 := by
  unfold evenCoeff
  change -Ring.choose r (1 + 1) = _
  rw [choose_step, Ring.choose_one_right]
  unfold ratio
  push_cast
  ring

private theorem evenCoeff_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    0 ≤ evenCoeff r j ∧ evenCoeff r j ≤ r * (1 - r) / 2 := by
  have hb (k : ℕ) (hk : 1 ≤ k) : 0 ≤ ratio r k ∧ ratio r k ≤ 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold ratio
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith
  induction j with
  | zero => rw [evenCoeff_zero]; exact ⟨by positivity, le_rfl⟩
  | succ j ih =>
    have he : evenCoeff r (j + 1) =
        evenCoeff r j * (ratio r (2 * j + 2) * ratio r (2 * j + 3)) := by
      unfold evenCoeff
      rw [show 2 * (j + 1) + 2 = (2 * j + 2 + 1) + 1 by omega, choose_step, choose_step]
      ring
    rw [he]
    obtain ⟨ha,ha'⟩ := hb (2 * j + 2) (by omega)
    obtain ⟨hb,hb'⟩ := hb (2 * j + 3) (by omega)
    exact ⟨mul_nonneg ih.1 (mul_nonneg ha hb),
      (mul_le_of_le_one_right ih.1 ((mul_le_of_le_one_right ha hb').trans ha')).trans ih.2⟩

private theorem binomial_sum (r t : ℝ) (ht : |t| < 1) :
    HasSum (fun k : ℕ => Ring.choose r k * t ^ k) ((1+t)^r) := by
  have h : t ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using (ENNReal.ofReal_lt_one.mpr ht)
  simpa [binomialSeries, mul_comm] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).hasSum_sub h

theorem symmetric_root_bounds {r t : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    let c := r * (1-r)/2
    let b := 1 - ((1-t)^r + (1+t)^r)/2
    c * t^2 ≤ b ∧ b ≤ c * t^2 / (1-t^2) := by
  dsimp only
  let c := r * (1-r)/2
  let f (j : ℕ) := evenCoeff r j * t^2 * (t^2)^j
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg t)
    (by nlinarith : t^2 < 1)).mul_left (c*t^2)
  have hf0 (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (mul_nonneg (evenCoeff_bounds hr hr1 j).1 (sq_nonneg t)) (by positivity)
  have hfle (j : ℕ) : f j ≤ (c*t^2)*(t^2)^j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (evenCoeff_bounds hr hr1 j).2 (sq_nonneg _)) (by positivity)
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfle hgeom.summable
  let s := ∑' j, f j
  have hsum : HasSum (fun k : ℕ => Ring.choose r k * ((-t)^k+t^k)/2) (1-s) := by
    rw [show 1-s=1-s+0 by ring]
    apply HasSum.even_add_odd
    · rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, mul_zero, Ring.choose_zero_right, pow_zero,
        one_mul, show (1+1:ℝ)/2=1 by norm_num]
      convert! hfs.hasSum.neg using 1
      · ext j
        rw [(show Even (2*(j+1)) from ⟨j+1, by omega⟩).neg_pow]
        simp only [f, evenCoeff, show 2*(j+1)=2*j+2 by omega, pow_add, pow_mul]
        ring
      · dsimp [s]; ring
    · apply hasSum_zero.congr_fun
      intro j
      rw [(show Odd (2*j+1) from ⟨j, rfl⟩).neg_pow]
      ring
  have ha := ((binomial_sum r (-t) (by simpa [abs_of_nonneg ht] using ht1)).add
    (binomial_sum r t (by simpa [abs_of_nonneg ht] using ht1))).div_const 2
  have ha' := ha.congr_fun (g := fun k : ℕ => Ring.choose r k * ((-t)^k+t^k)/2)
    (fun k => by ring)
  have he := hsum.unique ha'
  rw [← sub_eq_add_neg] at he
  have hl := hfs.le_tsum 0 (fun j _ => hf0 j)
  have hu := hfs.tsum_le_tsum hfle hgeom.summable
  rw [hgeom.tsum_eq] at hu
  change f 0 ≤ s at hl
  change s ≤ _ at hu
  simp only [f, evenCoeff_zero, pow_zero, mul_one] at hl
  dsimp [c] at hu
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith

private theorem one_sub_pow_bounds {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : ℕ) :
    (n:ℝ)*b*(1-((n:ℝ)-1)*b/2) ≤ 1-(1-b)^n ∧ 1-(1-b)^n ≤ n*b := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    obtain ⟨hl,hu⟩ := ih
    have hl' := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hb1)
    have hu' := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hb1)
    have hnn : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => norm_num
      | succ n => push_cast; nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    constructor
    · nlinarith only [hl', mul_nonneg hnn (pow_nonneg hb 3)]
    · nlinarith only [hu', mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg b)]

theorem normalized_deficit_bounds {n : ℕ} (hn : 2 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/3) :
    let r := (1:ℝ)/n
    let A := (1-r)/2
    let v := ((1-t)^r + (1+t)^r)/2
    A*t^2*(1-t^2) ≤ 1-v^n ∧ (1-v^n)*(1-t^2) ≤ A*t^2 := by
  let r := (1:ℝ)/n
  let A := (1-r)/2
  let v := ((1-t)^r+(1+t)^r)/2
  let b := 1-v
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]; exact (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  have hnr : (n:ℝ)*r=1 := by dsimp [r]; field_simp
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hA1 : A ≤ 1/2 := by dsimp [A]; linarith
  have hts : t^2 ≤ 1/9 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 1/3+t)]
  have hpos : 0 < 1-t^2 := by linarith
  obtain ⟨hl,hu⟩ := symmetric_root_bounds hr hr1 ht (by linarith : t<1)
  change r*(1-r)/2*t^2 ≤ b at hl
  change b ≤ r*(1-r)/2*t^2/(1-t^2) at hu
  replace hu := (le_div_iff₀ hpos).mp hu
  have hcoef : (n:ℝ)*(r*(1-r)/2)=A := by
    calc
      _ = ((n:ℝ)*r)*((1-r)/2) := by ring
      _ = A := by rw [hnr,one_mul]
  have hlow : A*t^2 ≤ (n:ℝ)*b := by
    rw [← hcoef, mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hupp : (n:ℝ)*b*(1-t^2) ≤ A*t^2 := by
    rw [← hcoef, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hb : 0 ≤ b := le_trans (by positivity) hl
  have hbt : (n:ℝ)*b ≤ 2*t^2 := by
    apply (le_of_mul_le_mul_right ?_ hpos)
    refine hupp.trans ?_
    have ha := mul_le_mul_of_nonneg_right hA1 (sq_nonneg t)
    nlinarith only [ha, mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1/9-t^2)]
  have hb1 : b ≤ 1 := by nlinarith only [hbt, hts, mul_nonneg (sub_nonneg.mpr hn') hb]
  obtain ⟨hbl,hbu⟩ := one_sub_pow_bounds hb hb1 n
  change A*t^2*(1-t^2) ≤ 1-v^n ∧ (1-v^n)*(1-t^2) ≤ A*t^2
  rw [show v=1-b by dsimp [b]; ring]
  constructor
  · calc
      _ ≤ (n:ℝ)*b*(1-t^2) := mul_le_mul_of_nonneg_right hlow hpos.le
      _ ≤ (n:ℝ)*b*(1-((n:ℝ)-1)*b/2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hbt,hb]) (mul_nonneg (by positivity) hb)
      _ ≤ _ := hbl
  · exact (mul_le_mul_of_nonneg_right hbu hpos.le).trans hupp

end RamanujanThreshold

namespace RamanujanThreshold

noncomputable def rootLevel (n : ℕ) : ℝ := (2 : ℝ)^n * (1 - 1/(n : ℝ))/8

noncomputable def rounded (n : ℕ) : ℕ := ⌊rootLevel n + 1/2⌋₊

private theorem exp_growth {n : ℕ} (hn : 7 ≤ n) :
    4*(n+1) ≤ 2^(n-2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = (n-2)+1 by omega, pow_succ]
    omega

private theorem scaled_level {n : ℕ} (hn : 7 ≤ n) :
    2*(n:ℝ)*rootLevel n = ((2^(n-2)*(n-1) : ℕ) : ℝ) := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : (2:ℝ)^n = (2:ℝ)^(n-2) * 4 := by
    calc
      (2:ℝ)^n = (2:ℝ)^((n-2)+2) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  unfold rootLevel
  rw [hpow]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  field_simp
  ring

private theorem level_bound {n : ℕ} (hn : 7 ≤ n) : (n : ℝ) + 1 ≤ rootLevel n := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h := scaled_level hn
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
  have hp : 4*((n:ℝ)+1) ≤ (2:ℝ)^(n-2) := by exact_mod_cast exp_growth hn
  have hmul := mul_le_mul_of_nonneg_right hp (show 0 ≤ (n:ℝ)-1 by linarith)
  apply le_of_not_gt
  intro hbad
  have hh := mul_lt_mul_of_pos_left hbad (show 0<2*(n:ℝ) by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem rounded_bound {n : ℕ} (hn : 7 ≤ n) : n+1 ≤ rounded n := by
  apply Nat.le_floor
  push_cast
  linarith [level_bound hn]

private theorem half_separation {n : ℕ} (hn : 7 ≤ n) (m : ℕ) :
    (m:ℝ)+1/2 + 1/(2*n) ≤ rootLevel n ∨ rootLevel n + 1/(2*n) ≤ (m:ℝ)+1/2 := by
  let a := n*(2*m+1)
  let b := 2^(n-2)*(n-1)
  have hab : a ≠ b := by
    intro hh
    have hd : 2^(n-2) ∣ n*(2*m+1) := ⟨n-1,hh⟩
    have hc : Nat.Coprime (2^(n-2)) (2*m+1) :=
      (Nat.coprime_two_left.mpr ⟨m,rfl⟩).pow_left _
    have hd' := hc.dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (by omega : 0 < n) hd'
    have hg := exp_growth hn
    omega
  have hx : 2*(n:ℝ)*((m:ℝ)+1/2) = (a:ℝ) := by dsimp [a]; push_cast; ring
  have hl : 2*(n:ℝ)*rootLevel n = (b:ℝ) := scaled_level hn
  have hpos : 0 < 2*(n:ℝ) := by
    have : 0 < n := by omega
    positivity
  rcases lt_or_gt_of_ne hab with h | h
  · left
    have h' : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have v : 1/(2*(n:ℝ)) ≤ rootLevel n - ((m:ℝ)+1/2) := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  · right
    have h' : (b:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have v : 1/(2*(n:ℝ)) ≤ ((m:ℝ)+1/2) - rootLevel n := (div_le_iff₀ hpos).mpr (by linarith)
    linarith

theorem rounding_upper {n m : ℕ} (hn : 7 ≤ n) (hm : rounded n ≤ m) :
    rootLevel n ≤ ((m:ℝ)+1/2) - 1/(4*((m:ℝ)+1/2)) := by
  have hfloor : rootLevel n + 1/2 < (rounded n : ℝ)+1 := Nat.lt_floor_add_one _
  have hmr : (rounded n : ℝ) ≤ m := by exact_mod_cast hm
  have hx : rootLevel n < (m:ℝ)+1/2 := by linarith
  have hnreal : (0:ℝ)< n := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < 1/(2*(n:ℝ)) := by positivity
  rcases half_separation hn m with hh | hh
  · linarith
  · have hden : 2*(n:ℝ) ≤ 4*((m:ℝ)+1/2) := by linarith [level_bound hn]
    have hdiv : 1/(4*((m:ℝ)+1/2)) ≤ 1/(2*(n:ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith

theorem rounding_lower {n : ℕ} (hn : 7 ≤ n) :
    (((rounded n-1:ℕ):ℝ)+1/2) <
      rootLevel n*(1-1/(4*(((rounded n-1:ℕ):ℝ)+1/2)^2)) := by
  let x : ℝ := ((rounded n-1:ℕ):ℝ)+1/2
  change x < rootLevel n*(1-1/(4*x^2))
  have hnreal : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hround := rounded_bound hn
  have hxp : x = (rounded n : ℝ)-1/2 := by
    dsimp [x]
    rw [Nat.cast_sub (show 1 ≤ rounded n by omega)]
    norm_num
    ring
  have hxlarge : (n:ℝ) ≤ x := by
    have : (n:ℝ)+1 ≤ (rounded n:ℝ) := by exact_mod_cast hround
    linarith
  have hxpos : 0 < x := by linarith
  have hfloor : (rounded n:ℝ) ≤ rootLevel n+1/2 := Nat.floor_le (by linarith [level_bound hn])
  have hceil : rootLevel n+1/2 < (rounded n:ℝ)+1 := Nat.lt_floor_add_one _
  have hL : rootLevel n ≤ x+1 := by linarith
  have hgap : x + 1/(2*(n:ℝ)) ≤ rootLevel n := by
    rcases half_separation hn (rounded n-1) with h | h
    · exact h
    · change rootLevel n + 1/(2*(n:ℝ)) ≤ x at h
      have : 0 < 1/(2*(n:ℝ)) := by
        have : (0:ℝ)<n := by linarith
        positivity
      linarith
  have hfrac : rootLevel n/(4*x^2) < 1/(2*(n:ℝ)) := calc
    rootLevel n/(4*x^2) ≤ (x+1)/(4*x^2) := by gcongr
    _ < (2*x)/(4*x^2) := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    _ = 1/(2*x) := by field_simp; ring
    _ ≤ 1/(2*(n:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
  calc
    x < rootLevel n - rootLevel n/(4*x^2) := by linarith
    _ = _ := by ring

end RamanujanThreshold

namespace RamanujanThreshold

open OMA.S_oeis_a340163

noncomputable def center (m : ℕ) : ℝ := (m:ℝ)+1/2
noncomputable def leading (n : ℕ) : ℝ := (2:ℝ)^n*(1-1/(n:ℝ))/8

theorem root_boundary {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (leading n ≤ center m - 1/(4*center m) → Ineq n m) ∧
    (center m < leading n * (1-1/(4*(center m)^2)) → ¬ Ineq n m) := by
  let x := center m
  let t := 1/(2*x)
  let r := (1:ℝ)/n
  let A := (1-r)/2
  let v := ((1-t)^r+(1+t)^r)/2
  let d := (2:ℝ)^n*x*(1-v^n)
  let L := leading n
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : (3:ℝ)/2 ≤ x := by dsimp [x,center]; linarith
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/3 := by
    dsimp [t]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hp : 0 < 1-t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 1/3+t)]
  have hleft : (m:ℝ) = x*(1-t) := by dsimp [t]; field_simp; dsimp [x,center]; ring
  have hright : (m:ℝ)+1 = x*(1+t) := by dsimp [t]; field_simp; dsimp [x,center]; ring
  have hmean : (m:ℝ)^r+((m:ℝ)+1)^r = 2*(x^r*v) := by
    rw [hleft] at hright ⊢
    rw [hright,Real.mul_rpow hx0.le (by linarith : 0 ≤ 1-t),
      Real.mul_rpow hx0.le (by linarith : 0 ≤ 1+t)]
    dsimp [v]; ring
  have hnn : (n:ℝ) ≠ 0 := by linarith
  have hmean_pow : ((m:ℝ)^r+((m:ℝ)+1)^r)^n = 2^n*x*v^n := by
    rw [hmean,mul_pow,mul_pow,← Real.rpow_natCast (x^r),
      ← Real.rpow_mul hx0.le, show r*(n:ℝ)=1 by dsimp [r]; field_simp, Real.rpow_one]
    ring
  have htwo : (2:ℝ)^n=2*2^(n-1) := by
    calc
      (2:ℝ)^n=2^(n-1+1) := by congr 1; omega
      _=_ := by rw [pow_succ]; ring
  have hcenter : (2:ℝ)^n*x=2^n*m+2^(n-1) := by
    dsimp [x,center]; rw [htwo]; ring
  have hbase : 0 ≤ (2:ℝ)^n*m+2^(n-1)-1 := by
    have h₂ : (1:ℝ) ≤ 2^(n-1) := one_le_pow₀ (by norm_num)
    have h₁ : 0 ≤ (2:ℝ)^n*m := by positivity
    linarith
  have hiff : Ineq n m ↔ d ≤ 1 := by
    unfold Ineq
    change ((2:ℝ)^n*m+2^(n-1)-1)^r ≤ (m:ℝ)^r+((m:ℝ)+1)^r ↔ _
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hbase r) (by positivity) (by linarith : 0 < (n:ℝ)),
      ← Real.rpow_mul hbase, show r*(n:ℝ)=1 by dsimp [r]; field_simp,
      Real.rpow_one, Real.rpow_natCast, hmean_pow]
    dsimp only [d]
    rw [mul_sub, mul_one]
    constructor <;> intro h <;> linarith only [hcenter,h]
  obtain ⟨hl,hu⟩ := normalized_deficit_bounds hn ht0 ht1
  change A*t^2*(1-t^2) ≤ 1-v^n at hl
  change (1-v^n)*(1-t^2) ≤ A*t^2 at hu
  have hfactor : (2:ℝ)^n*x*(A*t^2) = L/x := by
    dsimp [t,A,r,L,leading]; field_simp; ring
  have hdl : L/x*(1-t^2) ≤ d := by
    rw [← hfactor,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hdu : d*(1-t^2) ≤ L/x := by
    rw [← hfactor]
    dsimp only [d]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hxt : x*(1-t^2)=x-1/(4*x) := by dsimp [t]; field_simp; ring
  have ht2 : t^2=1/(4*x^2) := by dsimp [t]; field_simp; ring
  constructor
  · intro h
    apply hiff.mpr
    change L ≤ x-1/(4*x) at h
    rw [← hxt] at h
    have hdiv : L/x ≤ 1-t^2 := (div_le_iff₀ hx0).mpr (by linarith)
    apply le_of_mul_le_mul_right _ hp
    simpa using hdu.trans hdiv
  · intro h hi
    have hd1 := hiff.mp hi
    change x < L*(1-1/(4*x^2)) at h
    rw [← ht2] at h
    have hs : 1 < L/x*(1-t^2) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hx0]
      simpa using h
    linarith only [hs,hdl,hd1]

end RamanujanThreshold

namespace RamanujanThreshold

open OMA.S_oeis_a340163

theorem threshold_eq (n k : ℕ) (upper : ∀ m ≥ k, Ineq n m)
    (lower : k = 0 ∨ ¬ Ineq n (k-1)) : a n = k := by
  unfold a
  apply le_antisymm
  · apply Nat.sInf_le; exact upper
  apply le_csInf (Set.nonempty_of_mem (s := {j : ℕ | ∀ m ≥ j, Ineq n m}) (x := k) upper)
  intro j hj
  by_contra! h
  exact lower.elim (by omega) (fun bad => bad (hj (k-1) (by omega)))

private theorem root_pow_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1:ℝ)/n)) ^ n = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0), Real.rpow_one]

private theorem certificate (n m : ℕ) (hn : 0<n) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) :
    ((p^n ≤ m ∧ q^n ≤ (m:ℝ)+1 ∧
       (2:ℝ)^n*m+2^(n-1)-1 ≤ (p+q)^n) → Ineq n m) ∧
    (((m:ℝ) ≤ p^n ∧ (m:ℝ)+1 ≤ q^n ∧
       (p+q)^n < (2:ℝ)^n*m+2^(n-1)-1) → ¬ Ineq n m) := by
  let r := (1:ℝ)/n
  let x := (m:ℝ)^r
  let y := ((m:ℝ)+1)^r
  let z := ((2:ℝ)^n*m+2^(n-1)-1)^r
  have hx : 0≤x := by dsimp [x]; positivity
  have hy : 0≤y := by dsimp [y]; positivity
  have hB : 0 ≤ (2:ℝ)^n*m+2^(n-1)-1 := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := n-1),
      (by positivity : 0 ≤ (2:ℝ)^n*m)]
  have hz : 0 ≤ z := Real.rpow_nonneg hB _
  have hex : x^n = m := root_pow_eq hn (by positivity)
  have hey : y^n = (m:ℝ)+1 := root_pow_eq hn (by positivity)
  have hez : z^n = (2:ℝ)^n*m+2^(n-1)-1 := root_pow_eq hn hB
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    change z ≤ x+y
    have hp' : p≤x := le_of_pow_le_pow_left₀ hn.ne' hx (hex ▸ h₁)
    have hq' : q≤y := le_of_pow_le_pow_left₀ hn.ne' hy (hey ▸ h₂)
    refine (le_of_pow_le_pow_left₀ hn.ne' (add_nonneg hp hq) (hez ▸ h₃)).trans (add_le_add hp' hq')
  · rintro ⟨h₁,h₂,h₃⟩ hi
    change z≤x+y at hi
    have hp' : x≤p := le_of_pow_le_pow_left₀ hn.ne' hp (hex ▸ h₁)
    have hq' : y≤q := le_of_pow_le_pow_left₀ hn.ne' hq (hey ▸ h₂)
    have h := pow_le_pow_left₀ hz (hi.trans (add_le_add hp' hq')) n
    linarith only [h₃,hez,h]

def smallValue : ℕ → ℕ
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 7
  | _ => 0

theorem small_threshold {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 6) : a n = smallValue n := by
  interval_cases n
  · apply threshold_eq _ _ _ (Or.inl rfl)
    intro m _
    norm_num [Ineq]; linarith
  · apply threshold_eq _ _ _ (Or.inl rfl)
    intro m _
    by_cases h : 1 ≤ m
    · apply coarse_tail 2 (by decide) m; norm_num; exact h
    · have : m=0 := by omega
      subst m; norm_num [Ineq]
  · apply threshold_eq 3 1
    · intro m h; apply coarse_tail 3 (by decide) m; norm_num; exact h
    · right; norm_num; apply (certificate 3 0 (by decide) 0 1 (by norm_num) (by norm_num)).2; norm_num
  · apply threshold_eq 4 2
    · intro m h; apply coarse_tail 4 (by decide) m; norm_num; exact h
    · right; norm_num; apply (certificate 4 1 (by decide) 1 (118921/100000) (by norm_num) (by norm_num)).2; norm_num
  · apply threshold_eq 5 3
    · intro m h
      by_cases h' : 4 ≤ m
      · apply coarse_tail 5 (by decide) m; norm_num; exact h'
      · have : m=3 := by omega
        subst m; apply (certificate 5 3 (by decide) (124573/100000) (131950/100000) (by norm_num) (by norm_num)).1; norm_num
    · right; norm_num; apply (certificate 5 2 (by decide) (114870/100000) (124574/100000) (by norm_num) (by norm_num)).2; norm_num
  · apply threshold_eq 6 7
    · intro m h
      by_cases h' : 8 ≤ m
      · apply coarse_tail 6 (by decide) m; norm_num; exact h'
      · have : m=7 := by omega
        subst m; apply (certificate 6 7 (by decide) (138308/100000) (141421/100000) (by norm_num) (by norm_num)).1; norm_num
    · right; norm_num; apply (certificate 6 6 (by decide) (134801/100000) (138309/100000) (by norm_num) (by norm_num)).2; norm_num

end RamanujanThreshold

namespace RamanujanThreshold

open OMA.S_oeis_a340163

/-- Closed formula for every term of OEIS A340163, with ties rounded upward. -/
theorem exact_threshold (n : ℕ) (hn : 1 ≤ n) :
    a n = ⌊(2:ℝ)^n*(1-1/(n:ℝ))/8+1/2⌋₊ := by
  change a n = rounded n
  by_cases hs : n ≤ 6
  · rw [small_threshold hn hs]
    interval_cases n <;> norm_num [smallValue, rounded, rootLevel]
  · have hn7 : 7 ≤ n := by omega
    apply threshold_eq
    · intro m hm
      have hb := rounded_bound hn7
      exact (root_boundary (by omega) (by omega)).1 (rounding_upper hn7 hm)
    · right
      have hb := rounded_bound hn7
      exact (root_boundary (by omega) (by omega)).2 (rounding_lower hn7)

theorem term_26 : a 26 = 8065969 := by
  rw [exact_threshold 26 (by decide)]
  norm_num

end RamanujanThreshold
