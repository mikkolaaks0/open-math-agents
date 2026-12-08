import QuadraticGaps

/-! Finiteness of consecutive-prime transitions for polynomial increments. -/

open Filter A093504Gaps A093504Asymptotics OMA.S_oeis_a093504 PrimeRecurrence

namespace PolynomialGaps

private theorem term_atTop (w : ℕ → ℕ)
    (hs : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ baseline w n) : Tendsto (term w) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [hs] with n hn
  exact (show n ≤ n ^ 2 by simpa [pow_two] using Nat.le_mul_self n).trans (hn.trans (baseline_le w n))

theorem eventually_twice (h : MeanSquareGaps) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i)
    (hs : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ baseline w n) :
    ∀ᶠ n : ℕ in atTop, term w n < 2 * baseline w n := by
  obtain ⟨C, _, hc⟩ := QuadraticGaps.quartic_moment_at h (term_atTop w hs)
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (256 * C))
  filter_upwards [hc, hlarge, hs, eventually_gt_atTop 0] with n hn hnC hbase hn0
  have hq : (term w n : ℝ) = (baseline w n : ℝ) + (PrimeRecurrence.excess w n : ℝ) := by
    exact_mod_cast term_eq_baseline_add_excess w n
  have he2 : (PrimeRecurrence.excess w n : ℝ) ^ 2 ≤ (n : ℝ) * (gapMoment (term w n) : ℝ) := by
    exact_mod_cast squared_excess_le w hw n
  have hy : (0 : ℝ) < term w n := Nat.cast_pos.mpr (term_prime w n).pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hns : (n : ℝ) ^ 2 ≤ (baseline w n : ℝ) := by exact_mod_cast hbase
  exact_mod_cast QuadraticGaps.below_double_of_moment hn1 hnC hy (Nat.cast_nonneg _) hq hns he2 hn

/-- General moment criterion. The baseline grows at least quadratically and at
most like n^s, while individual increments are bounded below by a multiple of
n^d. A strict exponent inequality forces finitely many consecutive transitions. -/
theorem finite_of_power_bounds (h : MeanSquareGaps) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i)
    {d s : ℝ} (hspos : 0 < s) (hcomp : (123 / 100 : ℝ) * s < 2 * d)
    (hb2 : ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ baseline w n) (hb : PowerBound (baseline w) s)
    (hlo : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ d ≤ (w n : ℝ)) :
    {n : ℕ | Successive (term w n) (term w (n + 1))}.Finite := by
  let δ : ℝ := (2 * d - (123 / 100) * s) / (2 * s)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hcomp) (by positivity)
  let a := 123 / 100 + δ
  have ha : 0 < a := by dsimp [a]; positivity
  have hdiff : 0 < 2 * d - s * a := by
    have ht : δ * (2 * s) = 2 * d - (123 / 100) * s :=
      div_mul_cancel₀ _ (by positivity)
    dsimp only [a]
    nlinarith only [ht, hcomp]
  obtain ⟨B, hB, hbase⟩ := hb
  obtain ⟨c, hc, hlow⟩ := hlo
  obtain ⟨C, hC, hM⟩ := h δ hδ
  let D := C * (2 * B) ^ a
  have hbig := ((tendsto_rpow_atTop hdiff).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop (D / c ^ 2))
  have hevent : ∀ᶠ n : ℕ in atTop, ¬ Successive (term w n) (term w (n + 1)) := by
    filter_upwards [hbig, (term_atTop w hb2).eventually hM, hlow, hbase,
      eventually_twice h w hw hb2, eventually_gt_atTop 0] with n hlarge hm hl hU hq hn
    intro hsuc
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hqR : (term w n : ℝ) ≤ 2 * (baseline w n : ℝ) := by exact_mod_cast hq.le
    have hqB : (term w n : ℝ) ≤ (2 * B) * (n : ℝ) ^ s := by linarith only [hqR, hU]
    have hGap : (w n : ℝ) ^ 2 ≤ (gapMoment (term w n) : ℝ) := by
      exact_mod_cast increment_sq_le_of_successive w n hsuc
    have hpow : c ^ 2 * (n : ℝ) ^ (2 * d) ≤ D * (n : ℝ) ^ (s * a) := calc
      c ^ 2 * (n : ℝ) ^ (2 * d) = (c * (n : ℝ) ^ d) ^ 2 := by
        rw [mul_pow, mul_comm 2 d, Real.rpow_mul hn0.le, Real.rpow_two]
      _ ≤ (w n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
      _ ≤ (gapMoment (term w n) : ℝ) := hGap
      _ ≤ C * (term w n : ℝ) ^ a := hm
      _ ≤ C * ((2 * B) * (n : ℝ) ^ s) ^ a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hqB ha.le) hC.le
      _ = _ := by dsimp only [D]; rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hn0.le]; ring
    have hr : D < c ^ 2 * (n : ℝ) ^ (2 * d - s * a) := by
      have h' := (div_lt_iff₀ (pow_pos hc 2)).mp hlarge
      simpa only [Function.comp_apply, mul_comm] using h'
    have hrev := mul_lt_mul_of_pos_right hr (Real.rpow_pos_of_pos hn0 (s * a))
    rw [mul_assoc (c ^ 2) _ _, ← Real.rpow_add hn0, sub_add_cancel] at hrev
    exact hrev.not_ge hpow
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  apply (Set.finite_Iio N).subset
  intro n hn
  change n < N
  by_contra! hge
  exact hN n hge hn

private theorem baseline_eventually_square (w : ℕ → ℕ)
    (hw : ∀ᶠ n : ℕ in atTop, 3 * (n + 1) ≤ w n) :
    ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ baseline w n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hw
  have hg (n : ℕ) (hn : N ≤ n) : 3 * n ^ 2 ≤ 2 * baseline w n + 3 * N ^ 2 := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      have h := hN n hn
      simp only [baseline, Finset.sum_range_succ] at ih ⊢
      nlinarith only [ih, h]
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  have hg' := hg n (by omega)
  have hs : 3 * N ^ 2 ≤ n ^ 2 := calc
    3 * N ^ 2 ≤ (2 * N) ^ 2 := by nlinarith only [Nat.zero_le (N ^ 2)]
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

/-- Local power comparisons for every increment suffice. Finite initial values
can be included in the comparison constants since every increment is positive. -/
theorem finite_comparable_increments (h : MeanSquareGaps) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i)
    (d : ℝ) (hd : 123 / 77 < d) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ n : ℕ, c * ((n : ℝ) + 1) ^ d ≤ w n)
    (hu : ∀ n : ℕ, (w n : ℝ) ≤ C * ((n : ℝ) + 1) ^ d) :
    {n : ℕ | Successive (term w n) (term w (n + 1))}.Finite := by
  have hd1 : 1 < d := by linarith
  have hd0 : 0 < d := by linarith
  apply finite_of_power_bounds h w hw (d := d) (s := d + 1) (by linarith) (by linarith)
  · apply baseline_eventually_square
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by change (n : ℝ) ≤ n + 1; linarith) tendsto_natCast_atTop_atTop
    have hlarge := ((tendsto_rpow_atTop (sub_pos.mpr hd1)).comp ht).eventually
      (eventually_gt_atTop (3 / c))
    filter_upwards [hlarge] with n hn
    have h3 : 3 ≤ c * ((n : ℝ) + 1) ^ (d - 1) := by
      have hr := (div_lt_iff₀ hc).mp hn
      simpa only [Function.comp_apply, mul_comm] using hr.le
    have hnr : 0 < (n : ℝ) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3 hnr.le
    have hcalc : 3 * ((n : ℝ) + 1) ≤ (w n : ℝ) := calc
      3 * ((n : ℝ) + 1) ≤ (c * ((n : ℝ) + 1) ^ (d - 1)) * ((n : ℝ) + 1) := hmul
      _ = c * ((n : ℝ) + 1) ^ d := by
        have he := Real.rpow_add hnr (d - 1) 1
        rw [sub_add_cancel, Real.rpow_one] at he
        rw [mul_assoc, ← he]
      _ ≤ _ := hl n
    exact_mod_cast hcalc
  · refine ⟨2 + C, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsum : ∑ i ∈ Finset.range n, (w i : ℝ) ≤ ∑ _i ∈ Finset.range n, C * (n : ℝ) ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      refine (hu i).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hd0.le) hC.le)
      exact_mod_cast (Finset.mem_range.mp hi)
    have hterm : ((baseline w n : ℕ) : ℝ) ≤ 2 + C * (n : ℝ) ^ (d + 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      unfold baseline
      push_cast
      rw [Real.rpow_add hn0, Real.rpow_one]
      linarith only [hsum]
    have h1 := Real.one_le_rpow hn1 (show 0 ≤ d + 1 by linarith)
    exact hterm.trans (by nlinarith only [h1])
  · refine ⟨c, hc, Filter.Eventually.of_forall fun n => ?_⟩
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) ?_ hd0.le) hc.le).trans (hl n)
    linarith

/-- Every power increment (i+1)^d of integral degree d ≥ 2 has only finitely
many consecutive-prime transitions. -/
theorem finite_power_increment_indices (h : MeanSquareGaps) (d : ℕ) (hd : 2 ≤ d) :
    {n : ℕ | Successive (term (fun i => (i + 1) ^ d) n) (term (fun i => (i + 1) ^ d) (n + 1))}.Finite := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine finite_comparable_increments h _ (fun i => by positivity) (d : ℝ) (by linarith)
    (c := 1) (C := 1) (by norm_num) (by norm_num) ?_ ?_
  · intro n
    simp [Real.rpow_natCast]
  · intro n
    simp [Real.rpow_natCast]

end PolynomialGaps
