import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

section

/-!
# Does the four-sphere admit a symplectohomeomorphic structure?

Source: Chris Gerig, https://mathoverflow.net/questions/179898
Credit: @Ho2ru

The charts have open sources and targets. We interpret the question's
`C⁰` convergence as uniform convergence on compact subsets of the
transition domain. The approximating symplectomorphisms have that same
domain and can have varying open images.
-/

open scoped ContDiff

namespace OMA.S_mo_179898

abbrev Model := EuclideanSpace ℝ (Fin 4)

abbrev FourSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- The standard symplectic form in coordinates `(q₁, q₂, p₁, p₂)`. -/
noncomputable def standardForm (u v : Model) : ℝ :=
  u 0 * v 2 - u 2 * v 0 + (u 1 * v 3 - u 3 * v 1)

/-- A smooth diffeomorphism between open subsets preserving the standard form. -/
def IsSymplectomorphism (e : OpenPartialHomeomorph Model Model) : Prop :=
  ContDiffOn ℝ ∞ (e : Model → Model) e.source ∧
  ContDiffOn ℝ ∞ (e.symm : Model → Model) e.target ∧
  ∀ x ∈ e.source, ∀ u v : Model,
    let D := fderivWithin ℝ (e : Model → Model) e.source x
    standardForm (D u) (D v) = standardForm u v

/-- A transition homeomorphism approximated on its open domain by symplectomorphisms. -/
def IsSymplecticLimit (e : OpenPartialHomeomorph Model Model) : Prop :=
  ∃ approx : ℕ → OpenPartialHomeomorph Model Model,
    (∀ n, (approx n).source = e.source ∧ IsSymplectomorphism (approx n)) ∧
    TendstoLocallyUniformlyOn (fun n x => approx n x) (fun x => e x)
      Filter.atTop e.source

end OMA.S_mo_179898

end

section

-- Reduction mo-179898.R1 of Does $S^4$ have a "symplecto-homeomorphic" structure?
-- Credit: @EN1AK

/-!
# A two-chart reduction of the symplectohomeomorphic four-sphere problem

`H1` isolates the elementary topological input: two Euclidean charts covering the
four-sphere. `H2` is the analytic heart of the question, namely symplectic
approximation of the two cross transitions. The diagonal transitions are proved
below by constant sequences of identity partial homeomorphisms, so they do not
remain as additional hypotheses.
-/

open Filter Set Topology Uniformity
open scoped ContDiff
open OMA.S_mo_179898

namespace OMA.R_mo_179898_R1

/-- Two Euclidean charts cover the four-sphere. -/
def H1 : Prop :=
  ∃ e₀ e₁ : OpenPartialHomeomorph FourSphere Model,
    ∀ x : FourSphere, x ∈ e₀.source ∨ x ∈ e₁.source

/-- Both cross transitions of any two charts admit symplectic approximations. -/
def H2 : Prop :=
  ∀ e₀ e₁ : OpenPartialHomeomorph FourSphere Model,
    IsSymplecticLimit (e₀.symm.trans e₁) ∧
      IsSymplecticLimit (e₁.symm.trans e₀)

end OMA.R_mo_179898_R1

end
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Credit: @mikkolaaks0
/-!
The proposed H2 quantifies over *all* pairs of charts. Rescaling the
coordinates of a stereographic chart gives a counterexample, since every
symplectic diffeomorphism preserves four-dimensional volume. This leaves
open the existence of some atlas as asked in the original problem.
-/

open OMA.S_mo_179898

-- The Pfaffian of the standard form in the order (q₁,q₂,p₁,p₂) is -1.
set_option maxHeartbeats 800000 in
private theorem det_four_pairings (A : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 4 → Fin 4 → ℝ)
    (hw : ∀ i j, w i j =
      A 0 i * A 2 j - A 2 i * A 0 j + (A 1 i * A 3 j - A 3 i * A 1 j)) :
    A.det = w 0 2 * w 1 3 - w 0 1 * w 2 3 - w 0 3 * w 1 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [hw, Matrix.det_fin_three, Matrix.submatrix_apply,
    show (0 : Fin 4).val = 0 from rfl,
    show (1 : Fin 4).val = 1 from rfl,
    show (2 : Fin 4).val = 2 from rfl,
    show (3 : Fin 4).val = 3 from rfl,
    show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl,
    show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private theorem sympl_abs_det (D : Model →L[ℝ] Model)
    (h : ∀ u v : Model, standardForm (D u) (D v) = standardForm u v) :
    |LinearMap.det D.toLinearMap| = 1 := by
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let A := LinearMap.toMatrix B.toBasis B.toBasis D.toLinearMap
  have ha (i j : Fin 4) : A i j = D (B j) i := by
    simp only [A, B, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr] <;> rfl
  have hw (i j : Fin 4) : standardForm (B i) (B j) =
      A 0 i * A 2 j - A 2 i * A 0 j + (A 1 i * A 3 j - A 3 i * A 1 j) := by
    simpa only [ha, standardForm] using (h (B i) (B j)).symm
  rw [← LinearMap.det_toMatrix B.toBasis]
  change |A.det| = 1
  rw [det_four_pairings A (fun i j => standardForm (B i) (B j)) hw]
  simp +decide [B, standardForm, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    PiLp.single_apply]

open MeasureTheory

private theorem no_shrink (e : OpenPartialHomeomorph Model Model) (hs : e.source = Set.univ)
    (he : IsSymplectomorphism e)
    (hf : Set.MapsTo e (Metric.closedBall (0 : Model) 2) (Metric.closedBall (0 : Model) 1)) :
    False := by
  let S := Metric.closedBall (0 : Model) 2
  let D := fderivWithin ℝ (e : Model → Model) e.source
  have hmem (x : Model) : x ∈ e.source := hs.symm ▸ Set.mem_univ x
  have hsub : S ⊆ e.source := fun x _ => hmem x
  have hder : ∀ x ∈ S, HasFDerivWithinAt (e : Model → Model) (D x) S x := by
    intro x _
    exact (he.1.differentiableOn (by simp) x (hmem x)).hasFDerivWithinAt.mono hsub
  have hdet (x : Model) : |(D x).det| = 1 :=
    sympl_abs_det (D x) (he.2.2 x (hmem x))
  have hvol : volume S = volume (e '' S) := by
    have h := lintegral_abs_det_fderiv_eq_addHaar_image volume
      (show MeasurableSet S from measurableSet_closedBall) hder (e.injOn.mono hsub)
    simpa only [hdet, ENNReal.ofReal_one, setLIntegral_one] using h
  have hle : volume.real S ≤ volume.real (Metric.closedBall (0 : Model) 1) := by
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (hvol.le.trans (measure_mono hf.image_subset))
  have hpos : 0 < volume.real (Metric.closedBall (0 : Model) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Model)
      (by norm_num : (0 : ℝ) < 1)).ne' measure_closedBall_lt_top.ne
  have hdim : Module.finrank ℝ Model = 4 := finrank_euclideanSpace_fin
  dsimp only [S] at hle
  rw [Measure.addHaar_real_closedBall' volume (0 : Model) (by norm_num : (0 : ℝ) ≤ 2),
      hdim] at hle
  linarith only [hle,hpos]

/-- The universal quantifier in H2 permits rescaling a single chart.
Uniform approximation on a closed ball would then shrink its volume. -/
theorem OMA.disproof : ¬ (OMA.R_mo_179898_R1.H2) := by
  intro hall
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ 5)
  let v : FourSphere :=
    ⟨EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by simp⟩
  let e : OpenPartialHomeomorph FourSphere Model := stereographic' 4 v
  let h : Model ≃ₜ Model := Homeomorph.smulOfNeZero (1/4 : ℝ) (by norm_num)
  let f := e.trans h.toOpenPartialHomeomorph
  let t := e.symm.trans f
  have htarget : e.target = Set.univ := stereographic'_target (n := 4) v
  have ht (x : Model) : x ∈ e.target := htarget.symm ▸ Set.mem_univ x
  have hs : t.source = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    change x ∈ (e.symm.trans (e.trans h.toOpenPartialHomeomorph)).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨ht x, e.map_target (ht x), Set.mem_univ _⟩
  have heq (x : Model) : t x = (1/4 : ℝ) • x := by
    change h (e (e.symm x)) = _
    rw [e.right_inv (ht x)]
    rfl
  have htlim : IsSymplecticLimit t := (hall e f).1
  obtain ⟨a, ha, hlim⟩ := htlim
  have hsub : Metric.closedBall (0 : Model) 2 ⊆ t.source := by
    rw [hs]
    exact Set.subset_univ _
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : Model) 2)).mp (hlim.mono hsub)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (1/2) (by norm_num)).exists
  apply no_shrink (a n) ((ha n).1.trans hs) (ha n).2
  intro x hx
  have hdist : dist (t x) (a n x) < 1/2 := hn x hx
  have hx' : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have htx : dist (t x) 0 ≤ 1/2 := by
    rw [dist_zero_right, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)]
    linarith only [hx']
  rw [Metric.mem_closedBall]
  calc
    dist (a n x) 0 ≤ dist (a n x) (t x) + dist (t x) 0 := dist_triangle _ _ _
    _ ≤ 1 := by rw [dist_comm (a n x)]; linarith only [hdist, htx]

example : ¬ _root_.OMA.R_mo_179898_R1.H2 := _root_.OMA.disproof
#print axioms OMA.disproof
