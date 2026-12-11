import OMAReductions.R_arxiv_2212_04444_R1_H1_R2_H2_R1

open scoped BigOperators

namespace FrameCompetitor

theorem exp_gain_le {t : ℝ} (ht : t < 1) :
    Real.exp t - 1 ≤ t / (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hexp : Real.exp t ≤ Real.exp (-Real.log (1 - t)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hpos] at hexp
  calc
    _ ≤ (1 - t)⁻¹ - 1 := sub_le_sub_right hexp _
    _ = _ := by field_simp [hpos.ne'] <;> ring

theorem log_hundred_lt_five : Real.log 100 < 5 := by
  have hlog2 : Real.log 2 < 7 / 10 := by
    linarith only [Real.log_two_lt_d9]
  have hx : Real.log (100 : ℝ) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hx
  norm_num at hx
  linarith

theorem scaled_log_lt {n : ℝ} (hn : 101 ≤ n) : Real.log (n - 1) / n < 5 / 101 := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n - 1) / 100 by positivity)
  have heq : n - 1 = 100 * ((n - 1) / 100) := by ring
  have hlog' : Real.log (n - 1) = Real.log 100 + Real.log ((n - 1) / 100) := by
    conv_lhs => rw [heq]
    rw [Real.log_mul (by norm_num) (by positivity)]
  rw [div_lt_iff₀ hn₀]
  linarith [log_hundred_lt_five]

theorem log_cross_term {n : ℝ} (hn : 101 ≤ n) :
    -Real.log ((1 - 1 / (n - 1)) / 2) < 711 / 1000 := by
  have hn₁ : 0 < n - 1 := by linarith
  have hn₂ : 0 < n - 2 := by linarith
  have hlog2 : Real.log 2 < 7 / 10 := by
    linarith only [Real.log_two_lt_d9]
  have hrsmall : 1 / (n - 1) < 1 := (div_lt_iff₀ hn₁).mpr (by linarith)
  have hb₀ : 0 < (1 - 1 / (n - 1)) / 2 := by linarith
  have hb_inv : 1 / ((1 - 1 / (n - 1)) / 2) = 2 * (1 + 1 / (n - 2)) := by
    apply (div_eq_iff hb₀.ne').mpr
    field_simp [hn₁.ne', hn₂.ne']
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 1 / (n - 2) by positivity)
  have hfrac : 1 / (n - 2) ≤ 1 / 99 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  calc
    -Real.log ((1 - 1 / (n - 1)) / 2) =
        Real.log (1 / ((1 - 1 / (n - 1)) / 2)) := by
          simpa only [one_div] using (Real.log_inv ((1-1/(n-1))/2)).symm
    _ = Real.log 2 + Real.log (1 + 1 / (n - 2)) := by
      rw [hb_inv, Real.log_mul (by norm_num) (by positivity)]
    _ < 711 / 1000 := by linarith

theorem first_correction {n x : ℝ} (hn : 101 ≤ n) (hx₀ : 0 ≤ x)
    (hx : x < (13 / 20) * (711 / 1000) / n) :
    (n - 2) * (Real.exp x - 1) < 465 / 1000 := by
  have hn₀ : 0 < n := by linarith
  have hn₂ : 0 < n - 2 := by linarith
  have hx_small : x < 46 / 10000 := by
    apply hx.trans_le
    rw [div_le_iff₀ hn₀]
    linarith
  have hx_lt_one : x < 1 := by linarith
  have hx_denom : (1 - 46 / 10000 : ℝ) ≤ 1 - x := by linarith
  have hx_ratio : x / (1 - x) ≤ x / (1 - 46 / 10000) :=
    div_le_div_of_nonneg_left hx₀ (by norm_num) hx_denom
  have hx_prod : (n - 2) * x ≤ (13 / 20) * (711 / 1000) := by
    have hx_mul : x * n < (13 / 20) * (711 / 1000) := (lt_div_iff₀ hn₀).mp hx
    linarith
  calc
    _ ≤ (n - 2) * (x / (1 - x)) :=
      mul_le_mul_of_nonneg_left (exp_gain_le hx_lt_one) hn₂.le
    _ ≤ (n - 2) * (x / (1 - 46 / 10000)) := mul_le_mul_of_nonneg_left hx_ratio hn₂.le
    _ = ((n - 2) * x) / (1 - 46 / 10000) := by ring
    _ ≤ ((13 / 20) * (711 / 1000)) / (1 - 46 / 10000) :=
      div_le_div_of_nonneg_right hx_prod (by norm_num)
    _ < _ := by norm_num

theorem second_correction {y : ℝ} (hy : y < 65 / 1000) :
    (Real.exp y - 1) / 2 < 35 / 1000 := by
  have hy_one : y < 1 := by linarith
  have hy_ratio : y / (1 - y) < (65 / 1000) / (1 - 65 / 1000) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith only [exp_gain_le hy_one, hy_ratio]

theorem threeDirection_inequality {n : ℝ} (hn : 101 ≤ n) :
    let r : ℝ := 1 / (n - 1)
    let b := (1 - r) / 2
    let q := 1 - (13 / 20) / n
    2 * b ^ q + (n - 1) / 2 * r ^ (2 * q) < 1 := by
  let r : ℝ := 1 / (n - 1)
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (13 / 20) / n
  change 2 * b ^ q + (n - 1) / 2 * r ^ (2 * q) < 1
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; rw [div_lt_iff₀ hn₁]; linarith
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith
  have hr_cancel : (n - 1) * r = 1 := by dsimp [r]; field_simp [hn₁.ne']
  have hb_cancel : (n - 1) * (2 * b) = n - 2 := by
    dsimp [b]
    nlinarith only [hr_cancel]
  let x : ℝ := (13 / 20) * (-Real.log b) / n
  let y : ℝ := (13 / 10) * Real.log (n - 1) / n
  have hx₀ : 0 ≤ x := by
    have hlog := Real.log_nonpos hb₀.le hb₁
    exact div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog)) hn₀.le
  have hx_bound : x < (13 / 20) * (711 / 1000) / n := by
    dsimp [x]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (log_cross_term hn) (by norm_num)) hn₀
  have hy_small : y < 65 / 1000 := by
    have hy := mul_lt_mul_of_pos_left (scaled_log_lt hn) (show (0 : ℝ) < 13 / 10 by norm_num)
    calc
      y = (13/10)*(Real.log (n-1)/n) := by dsimp [y]; ring
      _ < (13/10)*(5/101) := hy
      _ < 65/1000 := by norm_num
  have hfirst := first_correction hn hx₀ hx_bound
  have hsecond := second_correction hy_small
  have hbp : b ^ q = b * Real.exp x := by
    rw [Real.rpow_def_of_pos hb₀]
    have heq : Real.log b * q = Real.log b + x := by dsimp [q, x]; ring
    rw [heq, Real.exp_add, Real.exp_log hb₀]
  have hrp : r ^ (2 * q) = r ^ (2 : ℕ) * Real.exp y := by
    have hsq : r ^ (2 : ℕ) = Real.exp (Real.log r * 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr₀] <;> norm_num
    have hrl : Real.log r = -Real.log (n - 1) := by dsimp [r]; simp [one_div, Real.log_inv]
    have heq : Real.log r * (2 * q) = Real.log r * (2 : ℝ) + y := by
      rw [hrl]
      dsimp [q, y]
      ring
    rw [hsq, Real.rpow_def_of_pos hr₀, heq, Real.exp_add]
  apply (mul_lt_mul_iff_right₀ hn₁).mp
  rw [mul_one, hbp, hrp]
  have hcross : (n - 1) * ((n - 1) / 2 * r ^ (2 : ℕ)) = 1 / 2 := by
    calc
      _ = ((n - 1) * r) ^ 2 / 2 := by ring
      _ = 1 / 2 := by rw [hr_cancel]; norm_num
  calc
    _ = (n - 2) * Real.exp x + Real.exp y / 2 := by
      calc
        _ = ((n - 1) * (2 * b)) * Real.exp x +
             ((n - 1) * ((n - 1) / 2 * r ^ (2 : ℕ))) * Real.exp y := by ring
        _ = _ := by rw [hb_cancel, hcross]; ring
    _ < n - 1 := by nlinarith only [hfirst, hsecond]

end FrameCompetitor

namespace FrameTransition

open OMA.S_arxiv_2212_04444

private noncomputable def momentX {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ((X i 0)^2 - (X i 1)^2)

private noncomputable def momentY {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, 2 * X i 0 * X i 1

namespace FrameCore

private def x₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  (X i 0)^2 - (X i 1)^2

private def y₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  2 * X i 0 * X i 1

private def dot {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  X i 0 * X j 0 + X i 1 * X j 1

private def dot₂ {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  x₂ X i * x₂ X j + y₂ X i * y₂ X j

private theorem unit {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (X i 0)^2 + (X i 1)^2 = 1 := by
  simpa only [Fin.sum_univ_two] using hX i

private theorem unit₂ {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (x₂ X i)^2 + (y₂ X i)^2 = 1 := by
  calc
    _ = ((X i 0)^2 + (X i 1)^2)^2 := by unfold x₂ y₂; ring
    _ = _ := by rw [unit hX i]; norm_num

private theorem dot_sq_le_one {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot X i j ^ 2 ≤ 1 := by
  let c := X i 0 * X j 1 - X i 1 * X j 0
  calc
    _ ≤ dot X i j ^ 2 + c^2 := le_add_of_nonneg_right (sq_nonneg c)
    _ = ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by unfold dot c; ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private theorem dot₂_eq {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j = 2 * dot X i j ^ 2 - 1 := by
  calc
    _ = 2 * dot X i j ^ 2 - ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by
      unfold dot₂ dot x₂ y₂
      ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private noncomputable def momentSq {N : ℕ} (X : Configuration N) : ℝ :=
  momentX X ^ 2 + momentY X ^ 2

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

private noncomputable def total (p : ℝ) {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, Real.rpow |dot X i j| p

private theorem potential_add_card (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) : framePotential p X + (N : ℝ) = total p X := by
  have hc : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
  unfold framePotential total
  simp only [Fin.sum_univ_two]
  change (∑ i, ∑ j ∈ Finset.univ.erase i, Real.rpow |dot X i j| p) + (N : ℝ) =
    ∑ i, ∑ j, Real.rpow |dot X i j| p
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : Real.rpow |dot X i i| p = 1 := by
    have h : dot X i i = 1 := by
      unfold dot
      rw [← pow_two, ← pow_two, unit hX i]
    rw [h, abs_one]
    exact Real.one_rpow _
  rw [← hdiag]
  exact Finset.sum_erase_add _ _ hi

private theorem dot_rpow_two {N : ℕ} (X : Configuration N) (i j : Fin N) :
    Real.rpow |dot X i j| 2 = dot X i j ^ 2 := by
  calc
    _ = |dot X i j| ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ = _ := sq_abs _

private theorem total_two {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    total 2 X = ((N : ℝ)^2 + momentSq X) / 2 := by
  have hpow (i j : Fin N) : Real.rpow |dot X i j| 2 = (1 + dot₂ X i j) / 2 := by
    rw [dot_rpow_two, dot₂_eq hX]
    ring
  have hterm (i : Fin N) :
      (∑ j, Real.rpow |dot X i j| 2) = ((N : ℝ) + ∑ j, dot₂ X i j) / 2 := by
    simp only [hpow, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [total, hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sum_dot₂]
  simp [nsmul_eq_mul, pow_two]

end FrameCore

private theorem axis_pointX (k : ℕ) (i : Fin (2*k+1)) :
    (repeatedAxes k i 0)^2 - (repeatedAxes k i 1)^2 =
      (if i.val ≤ k then (1:ℝ) else -1) := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_pointY (k : ℕ) (i : Fin (2*k+1)) :
    2 * repeatedAxes k i 0 * repeatedAxes k i 1 = 0 := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_unit (k : ℕ) : UnitConfiguration (repeatedAxes k) := by
  intro i
  by_cases h : i.val ≤ k <;> simp [repeatedAxes, h]

private theorem axis_momentX (k : ℕ) : momentX (repeatedAxes k) = 1 := by
  unfold momentX
  simp_rw [axis_pointX]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ k then (1:ℝ) else -1)]
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add]
  have hl (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (if i ≤ k then (1:ℝ) else -1) = 1 :=
    if_pos (by have := Finset.mem_range.mp hi; omega)
  have hr (i : ℕ) : ¬ k+1+i ≤ k := by omega
  rw [Finset.sum_congr rfl hl]
  simp [hr, nsmul_eq_mul]

private theorem axis_momentY (k : ℕ) : momentY (repeatedAxes k) = 0 := by
  simp [momentY,axis_pointY]

private theorem axis_power (k : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes k) = framePotential 2 (repeatedAxes k) := by
  unfold framePotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;>
    simp [repeatedAxes, hi, hj, Real.zero_rpow hp.ne']

private abbrev CompetitorIndex (m : ℕ) := Fin 1 ⊕ (Fin m ⊕ Fin m)

private def competitorIndexEquiv (m : ℕ) : Fin (2 * m + 1) ≃ CompetitorIndex m :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1))
    (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin (m + m) ≃ Fin (1 + (m + m))).trans
        (finCongr (by omega)))).symm

private def competitorRow {m : ℕ} (a c : ℝ) : CompetitorIndex m → Fin 2 → ℝ
  | Sum.inl _ => ![1, 0]
  | Sum.inr (Sum.inl _) => ![a, c]
  | Sum.inr (Sum.inr _) => ![a, -c]

private def competitorDot {m : ℕ} (a c : ℝ) (i j : CompetitorIndex m) : ℝ :=
  competitorRow a c i 0 * competitorRow a c j 0 +
  competitorRow a c i 1 * competitorRow a c j 1

private theorem competitor_axes (m : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes m) = 2 * (m : ℝ) ^ 2 := by
  rw [axis_power m hp]
  have h := (FrameCore.potential_add_card 2 (axis_unit m)).trans
    (FrameCore.total_two (axis_unit m))
  simp [FrameCore.momentSq, axis_momentX, axis_momentY, Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

private theorem competitor_total {m : ℕ} {a c r p : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ha2 : a ^ 2 = (1 - r) / 2)
    (hc2 : c ^ 2 = (1 + r) / 2) :
    (∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
      Real.rpow |competitorDot a c i j| p) =
    1 + 2 * (m : ℝ) ^ 2 + 4 * (m : ℝ) * a ^ p + 2 * (m : ℝ) ^ 2 * r ^ p := by
  have hn : a * a + c * c = 1 := by nlinarith only [ha2, hc2]
  have hm : a * a + -c * -c = 1 := by nlinarith only [ha2, hc2]
  have hcross₁ : a * a + c * -c = -r := by nlinarith only [ha2, hc2]
  have hcross₂ : a * a + -c * c = -r := by nlinarith only [ha2, hc2]
  have hcrossSq : a ^ 2 - c ^ 2 = -r := by linarith only [ha2, hc2]
  have hcrossVal : |a ^ 2 - c ^ 2| = r := by rw [hcrossSq, abs_neg, abs_of_nonneg hr]
  simp only [Fintype.sum_sum_type, competitorDot, competitorRow]
  simp [hn, hm, hcross₁, hcross₂, abs_of_nonneg ha, abs_of_nonneg hr,
    hcrossVal, nsmul_eq_mul, Real.one_rpow]
  <;> ring_nf <;> rw [hcrossVal]

set_option maxHeartbeats 1000000 in
private theorem configuration_energy (m : ℕ) {p r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ X : Configuration (2 * m + 1), UnitConfiguration X ∧
      framePotential p X = 2 * (m : ℝ) * ((m : ℝ) - 1) +
        4 * (m : ℝ) * ((1 - r) / 2) ^ (p / 2) + 2 * (m : ℝ) ^ 2 * r ^ p := by
  let a := Real.sqrt ((1 - r) / 2)
  let c := Real.sqrt ((1 + r) / 2)
  let e := competitorIndexEquiv m
  let X : Configuration (2 * m + 1) := fun i => competitorRow a c (e i)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hunit : UnitConfiguration X := by
    intro i
    change (∑ j, (competitorRow a c (e i) j) ^ 2) = 1
    rw [Fin.sum_univ_two]
    rcases e i with _ | (_ | _) <;>
      simp [competitorRow] <;> nlinarith only [ha2, hc2]
  have hb : a ^ p = ((1 - r) / 2) ^ (p / 2) := by
    calc
      _ = a ^ (2 * (p / 2)) := by rw [show (2 : ℝ) * (p / 2) = p by ring]
      _ = (a ^ (2 : ℕ)) ^ (p / 2) := by rw [Real.rpow_mul ha, show (2 : ℝ) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      _ = _ := by rw [ha2]
  have hunfold : FrameCore.total p X =
      ∑ i : CompetitorIndex m, ∑ j : CompetitorIndex m,
        Real.rpow |competitorDot a c i j| p := by
    change (∑ i, ∑ j, Real.rpow |competitorDot a c (e i) (e j)| p) = _
    calc
      _ = ∑ i, ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c (e i) j| p := by
        exact Finset.sum_congr rfl fun i _ =>
          e.sum_comp (fun j : CompetitorIndex m => Real.rpow |competitorDot a c (e i) j| p)
      _ = _ := e.sum_comp (fun i : CompetitorIndex m =>
        ∑ j : CompetitorIndex m, Real.rpow |competitorDot a c i j| p)
  refine ⟨X, hunit, ?_⟩
  have h := (FrameCore.potential_add_card p hunit).trans
    (hunfold.trans (competitor_total ha hr ha2 hc2))
  rw [hb] at h
  simp [Nat.cast_add, Nat.cast_mul] at h
  nlinarith only [h]

theorem explicit_competitor : OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H3 := by
  intro k hk
  let m := k + 1
  let n : ℝ := 2 * (k : ℝ) + 3
  let r : ℝ := 1 / (n - 1)
  let b : ℝ := (1 - r) / 2
  let q : ℝ := 1 - (13 / 20) / n
  let p : ℝ := 2 - (13 / 10) / n
  have hn : 101 ≤ n := by
    have hk' : (49 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [n]
    linarith
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; rw [div_le_iff₀ hn₁]; linarith
  have hp : 0 < p := by
    dsimp [p]
    rw [sub_pos, div_lt_iff₀ hn₀]
    linarith
  have hm : (m : ℝ) = (n - 1) / 2 := by
    dsimp [m, n]
    push_cast
    ring
  have hhalf : p / 2 = q := by dsimp [p, q]; ring
  have hq : p = 2 * q := by linarith only [hhalf]
  have hgain : 2 * b ^ q + (m : ℝ) * r ^ (2 * q) < 1 := by
    rw [hm]
    exact FrameCompetitor.threeDirection_inequality hn
  obtain ⟨X, hX, hE⟩ := configuration_energy m (p := p) hr₀ hr₁
  refine ⟨X, hX, ?_⟩
  change framePotential p X < framePotential p (repeatedAxes m)
  rw [hE, competitor_axes m hp, hhalf, hq]
  change 2 * (m : ℝ) * ((m : ℝ) - 1) + 4 * (m : ℝ) * b ^ q +
    2 * (m : ℝ) ^ 2 * r ^ (2 * q) < 2 * (m : ℝ) ^ 2
  have hm₀ : (0 : ℝ) < 2 * (m : ℝ) := by dsimp [m]; positivity
  nlinarith only [mul_lt_mul_of_pos_left hgain hm₀]

end FrameTransition

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H3 := FrameTransition.explicit_competitor
