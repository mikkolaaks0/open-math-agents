import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Scalar power modulars on a one-point space

The global estimate in MathOverflow question 253990 is available for
the modulars `|x| ^ p` and `|x| ^ q` and the scalar map `x ↦ c * x`
exactly when the operator is zero or the two exponents agree.
-/

namespace OrliczPowerBound

theorem exists_bound_iff (p q c : ℝ) (hq : 0 < q) :
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |c * x| ^ q ≤ C * |x| ^ p) ↔ c = 0 ∨ p = q := by
  constructor
  · rintro ⟨C, hC, h⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    by_cases hpq : p = q
    · exact Or.inr hpq
    exfalso
    let a : ℝ := |c| ^ q
    have ha : 0 < a := Real.rpow_pos_of_pos (abs_pos.mpr hc) _
    let u : ℝ := C / a + 1
    have hu : 0 < u := by
      dsimp [u]
      positivity
    let x : ℝ := u ^ (q - p)⁻¹
    have hx : 0 < x := Real.rpow_pos_of_pos hu _
    have hxsub : x ^ (q - p) = u := by
      dsimp [x]
      rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hpq)),
        Real.rpow_one]
    have hxsplit : x ^ q = x ^ (q - p) * x ^ p := by
      rw [← Real.rpow_add hx, sub_add_cancel]
    have hb := h x
    rw [abs_mul, abs_of_pos hx, Real.mul_rpow (abs_nonneg c) hx.le, hxsplit,
      hxsub, ← mul_assoc] at hb
    have hcancel : a * u ≤ C := le_of_mul_le_mul_right hb (Real.rpow_pos_of_pos hx _)
    have hcalc : a * u = C + a := by
      dsimp only [u]
      field_simp [ha.ne']
    rw [hcalc] at hcancel
    linarith
  · rintro (rfl | rfl)
    · refine ⟨1, zero_lt_one, fun x => ?_⟩
      rw [zero_mul, abs_zero, Real.zero_rpow hq.ne', one_mul]
      exact Real.rpow_nonneg (abs_nonneg x) _
    · refine ⟨|c| ^ p + 1, by positivity, fun x => ?_⟩
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg x) _)

end OrliczPowerBound
