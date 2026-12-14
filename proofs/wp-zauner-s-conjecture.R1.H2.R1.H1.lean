import OMAReductions.R_wp_zauner_s_conjecture_R1_H2_R1

-- Step wp-zauner-s-conjecture.R1.H2.R1.H1
-- Credit: @mikkolaaks0
-- Hesse fiducial (0, 1, -1) / sqrt 2, as in the parent reduction by @Inous2018.
-- Source: https://arxiv.org/abs/1605.01426
-- With a nonzero translation the two supports overlap at just one point.
-- At zero translation the two nontrivial cubic roots sum to -1.

open Complex OMA.S_wp_zauner_s_conjecture

private lemma sum3 (f : ZMod 3 → ℂ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1_H2_R1.H1 := by
  let a : ℂ := ↑(Real.sqrt (1/2 : ℝ))
  have ha : starRingEnd ℂ a = a := by simp [a]
  have aa : a ^ 2 = 1/2 := by
    unfold a
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let v : ZMod 3 → ℂ := fun i => if i = 0 then 0 else if i = 1 then a else -a
  have v0 : v 0 = 0 := if_pos rfl
  have v1 : v 1 = a := by simp [v]
  have v2 : v 2 = -a := by
    unfold v
    rw [if_neg (by decide), if_neg (by decide)]
  let ζ := Complex.exp (2 * Real.pi * I / (3 : ℂ))
  have hroot : IsPrimitiveRoot ζ 3 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz : ζ + ζ ^ 2 = -1 := by
    have h := hroot.geom_sum_eq_zero (by decide)
    norm_num [Finset.sum_range_succ] at h
    linear_combination h
  have scaled (m : ℕ) : ‖-(1/2 : ℂ) * ζ ^ m‖ ^ 2 = 1 / ((3 : ℝ) + 1) := by
    rw [_root_.norm_mul, norm_neg, norm_div, norm_one, norm_pow,
      hroot.norm'_eq_one (by decide)]
    norm_num
  have phase (j k t : ZMod 3) :
      displace 3 j k v t = ζ ^ (j * (t - k)).val * v (t - k) := by
    unfold displace
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  refine ⟨v, ?_, ?_⟩
  · rw [herm, sum3]
    simp only [v0, v1, v2, map_neg, map_zero, ha]
    linear_combination 2 * aa
  rintro ⟨j,k⟩ h
  change ‖herm 3 v (displace 3 j k v)‖ ^ 2 = _
  rw [herm, sum3]
  simp only [v0, v1, v2, map_neg, map_zero, ha, zero_mul, zero_add, phase]
  have cases3 : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 k with rfl | rfl | rfl
  · have hs : ζ ^ (j * 1).val + ζ ^ (j * 2).val = -1 := by
      rcases cases3 j with rfl | rfl | rfl
      · exact (h rfl).elim
      · rw [show ((1 : ZMod 3) * 1).val = 1 by decide, show ((1 : ZMod 3) * 2).val = 2 by decide, pow_one]
        exact hz
      · rw [show ((2 : ZMod 3) * 1).val = 2 by decide, show ((2 : ZMod 3) * 2).val = 1 by decide, pow_one, add_comm]
        exact hz
    rw [sub_zero, sub_zero, v1, v2]
    have eq : a * (ζ ^ (j * 1).val * a) + -a * (ζ ^ (j * 2).val * -a) =
        -(1/2 : ℂ) * ζ ^ 0 := by
      calc
        _ = a ^ 2 * (ζ ^ (j * 1).val + ζ ^ (j * 2).val) := by ring
        _ = _ := by rw [aa, hs]; ring
    rw [eq]
    exact scaled 0
  · rw [sub_self, show (2 : ZMod 3) - 1 = 1 by decide, v0, v1, mul_zero,
      mul_zero, zero_add]
    convert scaled (j * 1).val using 3
    linear_combination -ζ ^ (j * 1).val * aa
  · rw [show (1 : ZMod 3) - 2 = 2 by decide, sub_self, v2, v0, mul_zero,
      mul_zero, add_zero]
    convert scaled (j * 2).val using 3
    linear_combination -ζ ^ (j * 2).val * aa
