import PrimeRecurrence
import PowerSaving

/-! Least-prime rounding after a quadratic increment. The sole analytical
hypothesis is the prime-gap second moment from Stadlmann, Theorem 1. -/

open Filter A093504Gaps A093504Asymptotics OMA.S_oeis_a093504
open scoped Topology

namespace QuadraticGaps

def increment (i : ℕ) := (i + 1) ^ 2
noncomputable abbrev q (i : ℕ) := PrimeRecurrence.term increment i
abbrev S (i : ℕ) := PrimeRecurrence.baseline increment i
noncomputable abbrev E (i : ℕ) := PrimeRecurrence.excess increment i

private theorem inc_pos (i : ℕ) : 0 < increment i := by unfold increment; positivity

theorem baseline_formula (n : ℕ) : 6 * (S n) = 12 + n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp [S, PrimeRecurrence.baseline]
  | succ n ih =>
    simp only [S, PrimeRecurrence.baseline, Finset.sum_range_succ, increment] at ih ⊢
    nlinarith only [ih]

private theorem baseline_lower (n : ℕ) : n ^ 2 ≤ S n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [S, PrimeRecurrence.baseline, Finset.sum_range_succ, increment]
    omega

private theorem baseline_upper (n : ℕ) : S n ≤ 2 + n ^ 3 := by
  have h : ∑ i ∈ Finset.range n, increment i ≤ ∑ _i ∈ Finset.range n, n ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact Nat.pow_le_pow_left (Finset.mem_range.mp hi) 2
  simpa [S, PrimeRecurrence.baseline, pow_succ, Nat.mul_comm, Nat.mul_assoc] using Nat.add_le_add_left h 2

private theorem q_tendsto : Tendsto q atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  calc
    n ≤ n ^ 2 := by simpa [pow_two] using Nat.le_mul_self n
    _ ≤ S n := baseline_lower n
    _ ≤ q n := PrimeRecurrence.baseline_le increment n

theorem quartic_moment_at {v : ℕ → ℕ} (h : MeanSquareGaps) (hv : Tendsto v atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (gapMoment (v n) : ℝ) ^ 4 ≤ C * (v n : ℝ) ^ 5 := by
  obtain ⟨C, hC, hc⟩ := h (1 / 50) (by norm_num)
  refine ⟨C ^ 4, pow_pos hC 4, ?_⟩
  filter_upwards [hv.eventually hc] with n hn
  calc
    (gapMoment (v n) : ℝ) ^ 4 ≤ (C * (v n : ℝ) ^ (123 / 100 + 1 / 50 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast ((v n : ℝ) ^ (123 / 100 + 1 / 50 : ℝ)) 4,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num

theorem below_double_of_moment {n y s e m C : ℝ} (hn : 1 ≤ n) (hC : 256 * C < n)
    (hy : 0 < y) (_he : 0 ≤ e) (hys : y = s + e) (hns : n ^ 2 ≤ s)
    (he2 : e ^ 2 ≤ n * m) (hm4 : m ^ 4 ≤ C * y ^ 5) : y < 2 * s := by
  by_contra! h
  have hy2 : y ≤ 2 * e := by linarith
  have he8 : e ^ 8 ≤ n ^ 4 * m ^ 4 := calc
    e ^ 8 = (e ^ 2) ^ 4 := by ring
    _ ≤ (n * m) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) he2 4
    _ = _ := by ring
  have hy8 : y ^ 5 * y ^ 3 ≤ y ^ 5 * (256 * C * n ^ 4) := calc
    y ^ 5 * y ^ 3 = y ^ 8 := by ring
    _ ≤ (2 * e) ^ 8 := pow_le_pow_left₀ hy.le hy2 8
    _ = 256 * e ^ 8 := by ring
    _ ≤ 256 * (n ^ 4 * m ^ 4) := mul_le_mul_of_nonneg_left he8 (by norm_num)
    _ ≤ 256 * (n ^ 4 * (C * y ^ 5)) := by gcongr
    _ = _ := by ring
  have hy3 := (mul_le_mul_iff_right₀ (pow_pos hy 5)).mp hy8
  have hn6 : n ^ 4 * n ^ 2 ≤ n ^ 4 * (256 * C) := calc
    n ^ 4 * n ^ 2 = (n ^ 2) ^ 3 := by ring
    _ ≤ y ^ 3 := pow_le_pow_left₀ (sq_nonneg n) (by linarith) 3
    _ ≤ _ := by linarith only [hy3]
  have hn2 := (mul_le_mul_iff_right₀ (pow_pos (by linarith : 0 < n) 4)).mp hn6
  nlinarith only [hn2, hC, mul_nonneg (show 0 ≤ n by linarith) (sub_nonneg.mpr hn)]

theorem eventually_below_twice_baseline (h : MeanSquareGaps) :
    ∀ᶠ n : ℕ in atTop, q n < 2 * S n := by
  obtain ⟨C, _, hc⟩ := quartic_moment_at h q_tendsto
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (256 * C))
  filter_upwards [hc, hlarge, eventually_gt_atTop 0] with n hn hnC hn0
  have hs : (q n : ℝ) = (S n : ℝ) + (E n : ℝ) := by
    exact_mod_cast PrimeRecurrence.term_eq_baseline_add_excess increment n
  have hnS : (n : ℝ) ^ 2 ≤ (S n : ℝ) := by exact_mod_cast baseline_lower n
  have he2 : (E n : ℝ) ^ 2 ≤ (n : ℝ) * (gapMoment (q n) : ℝ) := by
    exact_mod_cast PrimeRecurrence.squared_excess_le increment inc_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hy : (0 : ℝ) < q n := Nat.cast_pos.mpr (PrimeRecurrence.term_prime increment n).pos
  exact_mod_cast below_double_of_moment hn1 hnC hy (Nat.cast_nonneg _) hs hnS he2 hn

private theorem cubic_bound (h : MeanSquareGaps) :
    ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by
  filter_upwards [eventually_below_twice_baseline h, eventually_gt_atTop 0] with n hn hn0
  have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn0
  have hS := baseline_upper n
  exact_mod_cast (show q n ≤ 6 * n ^ 3 by omega)

/-- Every sufficiently late step skips at least one ordinary prime. -/
theorem eventually_not_successive (h : MeanSquareGaps) :
    ∀ᶠ n : ℕ in atTop, ¬ Successive (q n) (q (n + 1)) := by
  obtain ⟨C, hC, hM⟩ := quartic_moment_at h q_tendsto
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (C * 6 ^ 5))
  filter_upwards [hM, cubic_bound h, hlarge, eventually_gt_atTop 0] with n hm hc hnC hn0
  intro hs
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hinc : ((n + 1 : ℝ) ^ 2) ^ 2 ≤ (gapMoment (q n) : ℝ) := by
    exact_mod_cast PrimeRecurrence.increment_sq_le_of_successive increment n hs
  have h4 : (n : ℝ) ^ 4 ≤ (gapMoment (q n) : ℝ) := calc
    (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ ((n + 1 : ℝ) ^ 2) ^ 2 := by gcongr; linarith
    _ ≤ _ := hinc
  have h16 : (n : ℝ) ^ 15 * (n : ℝ) ≤ (n : ℝ) ^ 15 * (C * 6 ^ 5) := calc
    (n : ℝ) ^ 15 * (n : ℝ) = ((n : ℝ) ^ 4) ^ 4 := by ring
    _ ≤ (gapMoment (q n) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
    _ ≤ C * (q n : ℝ) ^ 5 := hm
    _ ≤ C * (6 * (n : ℝ) ^ 3) ^ 5 := by gcongr
    _ = _ := by ring
  exact hnC.not_ge ((mul_le_mul_iff_right₀ (pow_pos hnr 15)).mp h16)

theorem finite_successive_indices (h : MeanSquareGaps) : {n : ℕ | Successive (q n) (q (n + 1))}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_not_successive h)
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra! hge
  exact hN n hge hn

private theorem moment_at_terms (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound (fun n => gapMoment (q n)) (369 / 100 + ε) := by
  let a := 123 / 100 + ε / 3
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, hc⟩ := h (ε / 3) (by positivity)
  refine ⟨C * (6 : ℝ) ^ a, by positivity, ?_⟩
  filter_upwards [q_tendsto.eventually hc, cubic_bound h] with n hn hb
  calc
    (gapMoment (q n) : ℝ) ≤ C * (q n : ℝ) ^ a := hn
    _ ≤ C * (6 * (n : ℝ) ^ 3) ^ a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hb ha.le) hC.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have he : ((n : ℝ) ^ 3) ^ a = (n : ℝ) ^ (369 / 100 + ε) := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        dsimp [a]
        ring
      rw [he]; ring

/-- Quantitative power saving for the cumulative error introduced by rounding to primes. -/
theorem excess_power_bound (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound E (469 / 200 + ε) := by
  obtain ⟨C, hC, hc⟩ := moment_at_terms h (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have he2 : (E n : ℝ) ^ 2 ≤ (n : ℝ) * (gapMoment (q n) : ℝ) := by
    exact_mod_cast PrimeRecurrence.squared_excess_le increment inc_pos n
  have heq : (Real.sqrt C * (n : ℝ) ^ (469 / 200 + ε)) ^ 2 =
      (n : ℝ) * (C * (n : ℝ) ^ (369 / 100 + 2 * ε)) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_two, ← Real.rpow_mul hnr.le,
      show (469 / 200 + ε) * 2 = 1 + (369 / 100 + 2 * ε) by ring, Real.rpow_add hnr, Real.rpow_one]
    ring
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  rw [heq]
  exact he2.trans (mul_le_mul_of_nonneg_left hn hnr.le)

theorem normalized_excess_tendsto_zero (h : MeanSquareGaps) :
    Tendsto (fun n : ℕ => (E n : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) := by
  let a : ℝ := 469 / 200 + 1 / 10
  have ha : a < 3 := by norm_num [a]
  obtain ⟨C, _, hc⟩ := excess_power_bound h (1 / 10) (by norm_num)
  have hh : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(3 - a))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  apply squeeze_zero' _ _ hh
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [hc, eventually_gt_atTop 0] with n hn hn0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    calc
      (E n : ℝ) / (n : ℝ) ^ 3 ≤ C * (n : ℝ) ^ a / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(3 - a)) := by
        rw [neg_sub, Real.rpow_sub hnr]
        norm_num
        ring

theorem cubic_asymptotic (h : MeanSquareGaps) :
    Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 (1 / 3 : ℝ)) := by
  have he := normalized_excess_tendsto_zero h
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (E n : ℝ) / (n : ℝ) ^ 3 + 2 * ((n : ℝ)⁻¹) ^ 3 +
      ((n : ℝ)⁻¹) ^ 2 / 6 + (n : ℝ)⁻¹ / 2 + 1 / 3) atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa using ((((he.add ((hi.pow 3).const_mul 2)).add ((hi.pow 2).div_const 6)).add
      (hi.div_const 2)).add_const (1 / 3 : ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hde : (q n : ℝ) = (S n : ℝ) + (E n : ℝ) := by
    exact_mod_cast PrimeRecurrence.term_eq_baseline_add_excess increment n
  have hf : 6 * (S n : ℝ) = 12 + (n : ℝ) * (n + 1) * (2 * n + 1) := by exact_mod_cast baseline_formula n
  rw [hde]
  field_simp [hnr.ne']
  nlinarith only [hf]

end QuadraticGaps
