import GrowthBounds
import GapTransfer

/-! Conditional consequences of Julia Stadlmann's Theorem 1 for A093503/4.
The only additional hypothesis is the second moment bound for prime gaps. -/

open Filter OMA.S_oeis_a093504 A093504Gaps
open scoped Topology

namespace A093504Asymptotics

/-- An eventual upper power bound for a natural-valued function. -/
def PowerBound (f : ℕ → ℕ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C * (n : ℝ) ^ a

open scoped Asymptotics in
theorem powerBound_iff_isBigO (f : ℕ → ℕ) (a : ℝ) :
    PowerBound f a ↔ (fun n : ℕ => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ a) := by
  rw [Asymptotics.isBigO_iff']
  simp only [PowerBound, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- Stadlmann, "On the mean square gap between primes", Theorem 1,
https://arxiv.org/html/2212.10867v2#S1 . -/
def MeanSquareGaps : Prop :=
  ∀ δ : ℝ, 0 < δ → PowerBound gapMoment (123 / 100 + δ)

private theorem index_le_term (n : ℕ) : n ≤ b n := by
  have hl := A093504Growth.triangular_lower n
  have ht : n ≤ n * (n + 1) / 2 := by
    by_cases h : n = 0
    · simp [h]
    have h' := Nat.mul_le_mul_left n (show 2 ≤ n + 1 by omega)
    omega
  omega

private theorem term_tendsto : Tendsto b atTop atTop :=
  tendsto_atTop_mono index_le_term tendsto_id

private theorem term_power (d : ℝ) (hd : 0 < d) {n : ℕ} (hn : 500 < n) :
    (b n : ℝ) ≤ (18 / d) * (n : ℝ) ^ (2 + d) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have ht : 1 + (n : ℝ) * (n + 1) / 2 ≤ 2 * (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (show 0 ≤ 3 * (n : ℝ) + 2 by positivity)]
  calc
    (b n : ℝ) ≤ 9 * (1 + (n : ℝ) * (n + 1) / 2) * Real.log (n : ℝ) :=
      A093504Growth.log_quadratic_upper n hn
    _ ≤ (9 * (2 * (n : ℝ) ^ 2)) * ((n : ℝ) ^ d / d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (Real.log_le_rpow_div hn0.le hd)
        (Real.log_nonneg hn1) (by positivity)
    _ = _ := by rw [Real.rpow_add hn0, Real.rpow_two]; ring

theorem moment_at_terms (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound (fun n => gapMoment (b n)) (246 / 100 + ε) := by
  let d : ℝ := min (ε / 8) 1
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdε : d ≤ ε / 8 := min_le_left _ _
  let a : ℝ := 123 / 100 + d
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, hbound⟩ := h d hd
  refine ⟨C * (18 / d) ^ a, by positivity, ?_⟩
  filter_upwards [term_tendsto.eventually hbound, eventually_gt_atTop 500] with n hn hn500
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : (2 + d) * a ≤ 246 / 100 + ε := by
    dsimp [a]
    nlinarith only [hd.le, hd1, hdε, mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  calc
    (gapMoment (b n) : ℝ) ≤ C * (b n : ℝ) ^ a := hn
    _ ≤ C * ((18 / d) * (n : ℝ) ^ (2 + d)) ^ a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (term_power d hd hn500) ha.le) hC.le
    _ = (C * (18 / d) ^ a) * (n : ℝ) ^ ((2 + d) * a) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul (Nat.cast_nonneg n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 he) (by positivity)

noncomputable def excess (n : ℕ) : ℕ := b n - (2 + n * (n + 1) / 2)

theorem excess_power_bound (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound excess (173 / 100 + ε) := by
  obtain ⟨C, hC, hb⟩ := moment_at_terms h (2 * ε) (by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : (excess n : ℝ) ^ 2 ≤ (n : ℝ) * (gapMoment (b n) : ℝ) := by
    exact_mod_cast squared_excess_le_moment n
  have heq : (Real.sqrt C * (n : ℝ) ^ (173 / 100 + ε)) ^ 2 =
      (n : ℝ) * (C * (n : ℝ) ^ (246 / 100 + 2 * ε)) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_two, ← Real.rpow_mul hnr.le,
      show (173 / 100 + ε) * 2 = 1 + (246 / 100 + 2 * ε) by ring,
      Real.rpow_add hnr, Real.rpow_one]
    ring
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  rw [heq]
  exact hs.trans (mul_le_mul_of_nonneg_left hn hnr.le)

theorem exceptional_block_bound (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound (fun n => (exceptions n).card) (46 / 100 + ε) := by
  obtain ⟨C, hC, hb⟩ := moment_at_terms h ε hε
  have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => by change n ≤ 2 * n; omega) tendsto_id
  refine ⟨C * (2 : ℝ) ^ (246 / 100 + ε), by positivity, ?_⟩
  filter_upwards [hd.eventually hb, eventually_gt_atTop 0] with n hn hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : (n : ℝ) ^ 2 * ((exceptions n).card : ℝ) ≤ (gapMoment (b (2 * n)) : ℝ) := by
    exact_mod_cast exceptional_count_mul_sq_le_moment n
  apply (mul_le_mul_iff_right₀ (pow_pos hnr 2)).mp
  calc
    (n : ℝ) ^ 2 * ((exceptions n).card : ℝ) ≤ (gapMoment (b (2 * n)) : ℝ) := hs
    _ ≤ C * ((2 * n : ℕ) : ℝ) ^ (246 / 100 + ε) := hn
    _ = _ := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hnr.le]
      have he : (n : ℝ) ^ (246 / 100 + ε) =
          (n : ℝ) ^ 2 * (n : ℝ) ^ (46 / 100 + ε) := by
        rw [show (246 / 100 + ε) = 2 + (46 / 100 + ε) by ring, Real.rpow_add hnr, Real.rpow_two]
      rw [he]
      ring

private theorem uniform_power_bound {f : ℕ → ℕ} {a : ℝ} (ha : 0 ≤ a) (h : PowerBound f a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (f n : ℝ) ≤ C * (n : ℝ) ^ a := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let S : ℝ := ∑ j ∈ Finset.range N, (f j : ℝ)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨C + S, by positivity, ?_⟩
  intro n hn
  by_cases hnN : N ≤ n
  · exact (hN n hnN).trans <| mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hf : (f n : ℝ) ≤ S := Finset.single_le_sum (f := fun j => (f j : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have h1 := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) ha
  exact hf.trans <| (show S ≤ C + S by linarith).trans (le_mul_of_one_le_right (by positivity) h1)

/-- Number of consecutive-prime transitions with index strictly below N. -/
noncomputable def exceptionalPrefix (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter fun i => Successive (b i) (b (i + 1))).card

private theorem prefix_mono : Monotone exceptionalPrefix := by
  classical
  intro i j hij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hij))

private theorem prefix_twice (n : ℕ) :
    exceptionalPrefix (2 * n) ≤ exceptionalPrefix n + (exceptions n).card := by
  classical
  let P := fun i => Successive (b i) (b (i + 1))
  have hs : (Finset.range (2 * n)).filter P ⊆ (Finset.range n).filter P ∪ exceptions n := by
    intro i hi
    obtain ⟨hiN, hp⟩ := Finset.mem_filter.mp hi
    by_cases h : i < n
    · exact Finset.mem_union.mpr <| Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hp⟩)
    · exact Finset.mem_union.mpr <| Or.inr (mem_exceptions.mpr ⟨⟨by omega, Finset.mem_range.mp hiN⟩, hp⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem exceptional_count_bound (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound exceptionalPrefix (46 / 100 + ε) := by
  let a := 46 / 100 + ε
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, hblock⟩ := uniform_power_bound ha.le (exceptional_block_bound h ε hε)
  let r := (3 / 4 : ℝ) ^ a
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  let D := max (exceptionalPrefix 1 : ℝ) (C / (1 - r)) + 1
  have hD1 : (exceptionalPrefix 1 : ℝ) ≤ D := by
    dsimp only [D]; linarith [le_max_left (exceptionalPrefix 1 : ℝ) (C / (1 - r))]
  have hDC : C / (1 - r) ≤ D := by
    dsimp only [D]; linarith [le_max_right (exceptionalPrefix 1 : ℝ) (C / (1 - r))]
  have hD : 0 < D := (div_pos hC (by linarith)).trans_le hDC
  have hDr : (D + C) * r ≤ D := by
    have hc := (div_le_iff₀ (show 0 < 1 - r by linarith)).mp hDC
    have hcr := mul_le_mul_of_nonneg_left hr1.le hC.le
    nlinarith only [hc, hcr]
  have htotal : ∀ n : ℕ, 0 < n → (exceptionalPrefix n : ℝ) ≤ D * (n : ℝ) ^ a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hD1
      let m := (n + 1) / 2
      have hm : 0 < m := by dsimp [m]; omega
      have hmn : m < n := by dsimp [m]; omega
      have hcover : n ≤ 2 * m := by dsimp [m]; omega
      have hratioNat : 4 * m ≤ 3 * n := by dsimp [m]; omega
      have hratio : (m : ℝ) ≤ (3 / 4) * n := by
        have hr : 4 * (m : ℝ) ≤ 3 * n := by exact_mod_cast hratioNat
        linarith
      have hp : (m : ℝ) ^ a ≤ r * (n : ℝ) ^ a := by
        have hr := Real.rpow_le_rpow (Nat.cast_nonneg m) hratio ha.le
        rwa [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)] at hr
      have hcount : (exceptionalPrefix n : ℝ) ≤ exceptionalPrefix m + ((exceptions m).card : ℝ) := by
        exact_mod_cast (prefix_mono hcover).trans (prefix_twice m)
      calc
        (exceptionalPrefix n : ℝ) ≤ exceptionalPrefix m + ((exceptions m).card : ℝ) := hcount
        _ ≤ D * (m : ℝ) ^ a + C * (m : ℝ) ^ a := add_le_add (ih m hmn hm) (hblock m hm)
        _ = (D + C) * (m : ℝ) ^ a := by ring
        _ ≤ (D + C) * (r * (n : ℝ) ^ a) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ D * (n : ℝ) ^ a := by rw [← mul_assoc]; gcongr
  exact ⟨D, hD, (eventually_gt_atTop 0).mono htotal⟩

private theorem normalized_tendsto_zero {f : ℕ → ℕ} {a q : ℝ} (haq : a < q)
    (hf : PowerBound f a) : Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ) ^ q) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hf
  have hh : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(q - a))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr haq)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  apply squeeze_zero' _ _ hh
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    calc
      (f n : ℝ) / (n : ℝ) ^ q ≤ C * (n : ℝ) ^ a / (n : ℝ) ^ q :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (n : ℝ) ^ (-(q - a)) := by rw [neg_sub, Real.rpow_sub hnr]; ring

theorem exceptional_density_zero (h : MeanSquareGaps) :
    Tendsto (fun n : ℕ => (exceptionalPrefix n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using normalized_tendsto_zero
    (q := 1) (by norm_num : (46 / 100 : ℝ) + 1 / 10 < 1)
    (exceptional_count_bound h (1 / 10) (by norm_num))

/-- Number of elements of the value set appearing in the original A093504
statement that are strictly below X. -/
noncomputable def exceptionalValues (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter fun x =>
    ∃ i : ℕ, b i = x ∧ Successive (b i) (b (i + 1))).card

theorem values_le_prefix (X : ℕ) : exceptionalValues X ≤ exceptionalPrefix ((2 * X).sqrt + 1) := by
  classical
  let indices := (Finset.range ((2 * X).sqrt + 1)).filter fun i => Successive (b i) (b (i + 1))
  let values := (Finset.range X).filter fun x => ∃ i : ℕ, b i = x ∧ Successive (b i) (b (i + 1))
  have hsub : values ⊆ indices.image b := by
    intro p hp
    obtain ⟨hpX, i, rfl, hs⟩ := Finset.mem_filter.mp hp
    have hX := Finset.mem_range.mp hpX
    have hl := A093504Growth.triangular_lower i
    have hd := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one i)
    have hi : i ≤ (2 * X).sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hX, hl, hd])
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem value_count_bound (h : MeanSquareGaps) (ε : ℝ) (hε : 0 < ε) :
    PowerBound exceptionalValues (23 / 100 + ε) := by
  let a := 46 / 100 + 2 * ε
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, hprefix⟩ := uniform_power_bound ha.le (exceptional_count_bound h (2 * ε) (by positivity))
  refine ⟨C * (3 : ℝ) ^ a, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hs : (1 : ℝ) ≤ Real.sqrt X := by simpa using Real.sqrt_le_sqrt hX1
  have hf : (((2 * X).sqrt : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.sqrt_le' (2 * X)
  have hr : (((2 * X).sqrt : ℕ) : ℝ) ≤ 2 * Real.sqrt X := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
    nlinarith only [hf, hX0, Real.sq_sqrt hX0]
  have hi : (((2 * X).sqrt + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; push_cast; linarith
  calc
    (exceptionalValues X : ℝ) ≤ exceptionalPrefix ((2 * X).sqrt + 1) := by exact_mod_cast values_le_prefix X
    _ ≤ C * (((2 * X).sqrt + 1 : ℕ) : ℝ) ^ a := hprefix _ (by omega)
    _ ≤ C * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hi ha.le) hC.le
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX0]
      have he : (1 / 2 : ℝ) * a = 23 / 100 + ε := by dsimp [a]; ring
      rw [he]; ring

theorem quadratic_asymptotic (h : MeanSquareGaps) :
    Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have he : Tendsto (fun n : ℕ => (excess n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [Real.rpow_two] using normalized_tendsto_zero
      (q := 2) (by norm_num : (173 / 100 : ℝ) + 1 / 10 < 2)
      (excess_power_bound h (1 / 10) (by norm_num))
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (excess n : ℝ) / (n : ℝ) ^ 2 +
      2 * ((n : ℝ)⁻¹) ^ 2 + (n : ℝ)⁻¹ / 2 + 1 / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using (((he.add ((hi.pow 2).const_mul 2)).add (hi.div_const 2)).add_const (1 / 2 : ℝ))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : b n = excess n + (2 + n * (n + 1) / 2) :=
    (Nat.sub_add_cancel (A093504Growth.triangular_lower n)).symm
  have hx' := congrArg (fun z : ℕ => (z : ℝ)) hx
  push_cast at hx'
  rw [Nat.cast_div_charZero (Nat.two_dvd_mul_add_one n)] at hx'
  push_cast at hx'
  rw [hx']
  field_simp [hnr.ne']
  ring

end A093504Asymptotics
