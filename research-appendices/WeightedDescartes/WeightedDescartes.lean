import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Adjugate form of the weighted Descartes identity

The contact geometry uses the null-coordinate factorization from the weighted
Descartes formula. The identity here applies to the adjugate even when the
inversive-distance matrix is singular, and to an arbitrary finite coordinate type.
-/

open Matrix

namespace WeightedDescartes

section Algebra

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem adjugate_congruence (B J : Matrix ι ι R) :
    Bᵀ * (B * J * Bᵀ).adjugate * B = (B.det * B.det) • J.adjugate := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  calc
    _ = (Bᵀ * Bᵀ.adjugate) * J.adjugate * (B.adjugate * B) := by simp only [mul_assoc]
    _ = (B.det • (1 : Matrix ι ι R)) * J.adjugate * (B.det • (1 : Matrix ι ι R)) := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.det_transpose]
    _ = (B.det * B.det) • J.adjugate := by
      rw [Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul]

/-- A column of `B` has the same adjugate quadratic value as its coordinate
direction in `J`, scaled by the squared determinant of `B`. -/
theorem adjugate_column (B J : Matrix ι ι R) (i : ι) :
    let b := fun a => B a i
    dotProduct b ((B * J * Bᵀ).adjugate *ᵥ b) = (B.det * B.det) * J.adjugate i i := by
  have h := congrArg (fun M : Matrix ι ι R => M i i) (adjugate_congruence B J)
  rw [Matrix.mul_assoc] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct] using h

private theorem adjugate_of_involution (J : Matrix ι ι R) (h : J * J = 1) :
    J.adjugate = J.det • J := by
  calc
    J.adjugate = (J * J) * J.adjugate := by rw [h, one_mul]
    _ = J * (J.det • (1 : Matrix ι ι R)) := by rw [mul_assoc, Matrix.mul_adjugate]
    _ = J.det • J := by rw [Matrix.mul_smul, mul_one]

end Algebra

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate index with one ordinary coordinate for each element of `ι`
and two null coordinates. The same index type enumerates the spheres. -/
abbrev FrameIndex (ι : Type*) := Option (Option ι)

private def poleSwap : FrameIndex ι → FrameIndex ι
  | none => some none
  | some none => none
  | some (some a) => some (some a)

omit [Fintype ι] [DecidableEq ι] in
private theorem poleSwap_involution : Function.Involutive (poleSwap (ι := ι)) := by
  rintro (_ | (_ | a)) <;> rfl

private def polarForm : Matrix (FrameIndex ι) (FrameIndex ι) ℝ :=
  fun i j => if poleSwap i = j then 1 else 0

private theorem mul_polarForm (B : Matrix (FrameIndex ι) (FrameIndex ι) ℝ) (i j : FrameIndex ι) :
    (B * (polarForm (ι := ι))) i j = B i (poleSwap j) := by
  rw [Matrix.mul_apply]
  simp only [polarForm, mul_ite, mul_one, mul_zero]
  have h (a : FrameIndex ι) : poleSwap a = j ↔ a = poleSwap j := by
    constructor
    · intro he
      simpa only [poleSwap_involution a] using congrArg poleSwap he
    · intro he
      simpa only [poleSwap_involution j] using congrArg poleSwap he
  simp_rw [h]
  simp

private theorem polarForm_square : (polarForm (ι := ι)) * polarForm = 1 := by
  ext i j
  rw [mul_polarForm]
  simp [polarForm, Matrix.one_apply, poleSwap_involution.injective.eq_iff]

/-- The vector of signed curvatures, using nonzero oriented radii. -/
noncomputable def curvature (r : FrameIndex ι → ℝ) (i : FrameIndex ι) : ℝ := (r i)⁻¹

private def sphereCoordinates (x : FrameIndex ι → ι → ℝ) (r : FrameIndex ι → ℝ) :
    Matrix (FrameIndex ι) (FrameIndex ι) ℝ :=
  fun i j => match j with
  | none => curvature r i
  | some none => (r i ^ 2 - ∑ a, (x i a) ^ 2) / (2 * r i)
  | some (some a) => x i a / r i

/-- The sign convention has diagonal `1` and weight `-1` at external tangency. -/
def weight (x : FrameIndex ι → ι → ℝ) (r : FrameIndex ι → ℝ) :
    Matrix (FrameIndex ι) (FrameIndex ι) ℝ :=
  fun i j => (r i ^ 2 + r j ^ 2 - ∑ a, (x i a - x j a) ^ 2) / (2 * r i * r j)

private theorem weight_factor (x : FrameIndex ι → ι → ℝ) (r : FrameIndex ι → ℝ)
    (hr : ∀ i, r i ≠ 0) : weight x r = sphereCoordinates x r * polarForm * (sphereCoordinates x r)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_polarForm, Matrix.transpose_apply, Fintype.sum_option, sphereCoordinates, poleSwap]
  have hdist : ∑ a, (x i a - x j a) ^ 2 =
      (∑ a, (x i a)^2) + (∑ a, (x j a)^2) - 2 * ∑ a, x i a * x j a := by
    calc
      _ = ∑ a, ((x i a)^2 + (x j a)^2 - 2 * (x i a * x j a)) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hscaled : ∑ a, (x i a / r i) * (x j a / r j) = (∑ a, x i a * x j a) / (r i * r j) := by
    simp only [div_mul_div_comm, Finset.sum_div]
  rw [hscaled]
  unfold weight curvature
  rw [hdist]
  field_simp [hr i, hr j]
  ring

/-- The weighted curvature identity holds for exactly `card ι + 2` spheres,
including configurations with singular weight matrix. -/
theorem sphere_adjugate (x : FrameIndex ι → ι → ℝ) (r : FrameIndex ι → ℝ)
    (hr : ∀ i, r i ≠ 0) :
    dotProduct (curvature r) ((weight x r).adjugate *ᵥ curvature r) = 0 := by
  rw [weight_factor x r hr]
  have h := adjugate_column (sphereCoordinates x r) (polarForm (ι := ι)) none
  have hz : (polarForm (ι := ι)).adjugate none none = 0 := by
    rw [adjugate_of_involution polarForm polarForm_square]
    simp [polarForm, poleSwap, Matrix.smul_apply]
  rw [hz, mul_zero] at h
  exact h

end

end WeightedDescartes

#print axioms WeightedDescartes.adjugate_congruence
#print axioms WeightedDescartes.sphere_adjugate
