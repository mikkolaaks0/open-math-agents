import Mathlib.Data.ENNReal.Inv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# The modular inequality and the F-gauge inequality

The criterion uses the same positive constant in both inequalities. The final theorem
covers real subspaces of measurable functions modulo almost-everywhere equality.
It applies to the generalized Orlicz-space question at
https://mathoverflow.net/questions/253990.
-/

namespace OrliczGauge

open scoped ENNReal

/-- The F-gauge of a modular, with infinite values allowed. -/
noncomputable def gauge {E : Type*} [SMul ℝ E] (ρ : E → ℝ≥0∞) (f : E) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | 0 < a ∧ a ≠ ⊤ ∧ ρ (a.toReal⁻¹ • f) ≤ a}

/-- The positive sublevels of the modular are read off the gauge after rescaling. -/
def HasThreshold {E : Type*} [SMul ℝ E] (ρ : E → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ) (f : E), 0 < t → (gauge ρ (t • f) ≤ ENNReal.ofReal t ↔ ρ f ≤ ENNReal.ofReal t)

private theorem le_scaled_of_sublevels {u v : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → v ≤ ENNReal.ofReal t → u ≤ ENNReal.ofReal (C * t)) :
    u ≤ ENNReal.ofReal C * v := by
  have hC₀ : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  apply (ENNReal.div_le_iff' hC₀ ENNReal.ofReal_ne_top).mp
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  by_cases hbTop : b = ⊤
  · rw [hbTop]
    exact le_top
  have hb₀ : 0 < b := bot_le.trans_lt hb
  apply (ENNReal.div_le_iff' hC₀ ENNReal.ofReal_ne_top).mpr
  simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hbTop] using
    h b.toReal (ENNReal.toReal_pos hb₀.ne' hbTop) (by simpa only [ENNReal.ofReal_toReal hbTop] using hb.le)

/-- For a fixed positive constant, modular domination is equivalent to an estimate in the two
F-gauges. The same constant multiplies the output vector and the input gauge. -/
theorem modular_iff_metric {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] (ρ : E → ℝ≥0∞) (σ : F → ℝ≥0∞) (L : E →ₗ[ℝ] F)
    (C : ℝ) (hC : 0 < C) (hρ : HasThreshold ρ) (hσ : HasThreshold σ) :
    (∀ f, σ (L f) ≤ ENNReal.ofReal C * ρ f) ↔
      ∀ f, gauge σ (C • L f) ≤ ENNReal.ofReal C * gauge ρ f := by
  constructor
  · intro h f
    apply le_scaled_of_sublevels hC
    intro t ht htGauge
    have hρt : ρ (t⁻¹ • f) ≤ ENNReal.ofReal t := (hρ t _ ht).mp (by
      simpa only [smul_inv_smul₀ ht.ne'] using htGauge)
    have hσt : σ (L (t⁻¹ • f)) ≤ ENNReal.ofReal (C * t) := by
      rw [ENNReal.ofReal_mul hC.le]
      exact (h _).trans (mul_le_mul_right hρt _)
    have hg := (hσ (C * t) _ (mul_pos hC ht)).mpr hσt
    simpa only [map_smul, mul_smul, smul_inv_smul₀ ht.ne'] using hg
  · intro h f
    apply le_scaled_of_sublevels hC
    intro t ht htMod
    have hρt := (hρ t f ht).mpr htMod
    apply (hσ (C * t) (L f) (mul_pos hC ht)).mp
    rw [ENNReal.ofReal_mul hC.le, mul_smul]
    simpa only [map_smul] using (h (t • f)).trans (mul_le_mul_right hρt _)

end OrliczGauge

open scoped ENNReal

namespace OrliczGauge

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Monotonicity and a radial limit property turn the infimum in the gauge
definition into an exact statement about its positive finite sublevel sets. -/
theorem hasThreshold_of_radial (ρ : E → ℝ≥0∞)
    (hmono : ∀ (f : E) {r s : ℝ}, 0 ≤ r → r ≤ s → ρ (r • f) ≤ ρ (s • f))
    (hclosed : ∀ (f : E) (t : ℝ), 0 < t →
      (∀ r : ℝ, t < r → ρ ((t / r) • f) ≤ ENNReal.ofReal r) →
      ρ f ≤ ENNReal.ofReal t) : HasThreshold ρ := by
  intro t f ht
  constructor
  · intro h
    apply hclosed f t ht
    intro r hr
    have hrpos : 0 < r := ht.trans hr
    let admissible : Set ℝ≥0∞ :=
      {a | 0 < a ∧ a ≠ ⊤ ∧ ρ (a.toReal⁻¹ • (t • f)) ≤ a}
    have hlt : sInf admissible < ENNReal.ofReal r :=
      h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hrpos).2 hr)
    obtain ⟨a, ha, har⟩ : ∃ a ∈ admissible, a < ENNReal.ofReal r := by
      by_contra! hnone
      exact (not_lt_of_ge (le_sInf hnone)) hlt
    obtain ⟨ha_pos, ha_ne_top, ha_bound⟩ := ha
    have har_real : a.toReal < r := by
      have h := (ENNReal.toReal_lt_toReal ha_ne_top ENNReal.ofReal_ne_top).2 har
      rwa [ENNReal.toReal_ofReal hrpos.le] at h
    have ha_real_pos := ENNReal.toReal_pos ha_pos.ne' ha_ne_top
    have hs : t / r ≤ t / a.toReal :=
      div_le_div_of_nonneg_left ht.le ha_real_pos har_real.le
    have ha_mod : ρ ((t / a.toReal) • f) ≤ a := by
      simpa only [smul_smul, div_eq_mul_inv, mul_comm t] using ha_bound
    exact (hmono f (div_nonneg ht.le hrpos.le) hs).trans (ha_mod.trans har.le)
  · intro h
    unfold gauge
    apply sInf_le
    refine ⟨ENNReal.ofReal_pos.2 ht, ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact h

end OrliczGauge

namespace OrliczGaugeMeasure

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended-valued integral modular of a real-valued function. -/
noncomputable def modular (μ : Measure Ω) (φ : ℝ → ℝ≥0∞) (f : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, φ |f x| ∂μ

theorem radial_mono (μ : Measure Ω) {φ : ℝ → ℝ≥0∞}
    (hφ : MonotoneOn φ (Ici 0)) (f : Ω → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    modular μ φ (r • f) ≤ modular μ φ (s • f) := by
  apply lintegral_mono
  intro x
  change φ |r * f x| ≤ φ |s * f x|
  apply hφ (show 0 ≤ |r * f x| from abs_nonneg _) (show 0 ≤ |s * f x| from abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (hr.trans hrs)]
  exact mul_le_mul_of_nonneg_right hrs (abs_nonneg _)

/-- Closure of the radial sublevels follows from Fatou's lemma along the right-hand
neighborhood filter at the positive threshold. The measure and integral may be infinite. -/
theorem radial_fatou (μ : Measure Ω) {φ : ℝ → ℝ≥0∞}
    (hφ : ContinuousOn φ (Ici 0)) {f : Ω → ℝ} (hf : AEMeasurable f μ)
    {t : ℝ} (ht : 0 < t)
    (hbound : ∀ r : ℝ, t < r → modular μ φ ((t / r) • f) ≤ ENNReal.ofReal r) :
    modular μ φ f ≤ ENNReal.ofReal t := by
  let F : ℝ → Ω → ℝ≥0∞ := fun r x => φ |(t / r) * f x|
  have hc : Continuous (fun z : ℝ => φ |z|) :=
    hφ.comp_continuous continuous_abs (fun z => abs_nonneg z)
  have hm (r : ℝ) : AEMeasurable (F r) μ :=
    hc.measurable.comp_aemeasurable (hf.const_mul (t / r))
  have hp (x : Ω) : Tendsto (fun r => F r x) (𝓝[>] t) (𝓝 (φ |f x|)) := by
    have hd : Tendsto (fun r : ℝ => (t / r) * f x) (𝓝 t) (𝓝 ((t / t) * f x)) :=
      (tendsto_const_nhds.div tendsto_id ht.ne').mul_const _
    have h := ((hc.tendsto ((t / t) * f x)).comp hd).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa only [F, Function.comp_def, div_self ht.ne', one_mul] using h
  calc
    modular μ φ f = ∫⁻ x, liminf (fun r => F r x) (𝓝[>] t) ∂μ :=
      lintegral_congr fun x => (hp x).liminf_eq.symm
    _ ≤ liminf (fun r => ∫⁻ x, F r x ∂μ) (𝓝[>] t) := lintegral_liminf_le' hm
    _ ≤ liminf ENNReal.ofReal (𝓝[>] t) :=
      liminf_le_liminf (eventually_nhdsWithin_of_forall (fun r hr => hbound r hr))
    _ = ENNReal.ofReal t :=
      ((ENNReal.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds).liminf_eq

end OrliczGaugeMeasure

namespace OrliczGaugeMeasure

open Filter MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The integral modular on real-valued functions modulo almost-everywhere equality. -/
noncomputable def modularL0 (μ : Measure Ω) (φ : ℝ → ℝ≥0∞) (f : Ω →ₘ[μ] ℝ) : ℝ≥0∞ :=
  modular μ φ f

private theorem modularL0_smul (μ : Measure Ω) (φ : ℝ → ℝ≥0∞) (a : ℝ)
    (f : Ω →ₘ[μ] ℝ) : modularL0 μ φ (a • f) = modular μ φ (a • (f : Ω → ℝ)) := by
  apply lintegral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul a f] with x hx
  rw [hx]

/-- The integral modular has the exact positive-threshold property on the usual space
`L⁰(μ; ℝ)` for every measure, including when its value is infinite. -/
theorem hasThreshold_modularL0 (μ : Measure Ω) {φ : ℝ → ℝ≥0∞}
    (hmono : MonotoneOn φ (Ici 0)) (hcont : ContinuousOn φ (Ici 0)) :
    OrliczGauge.HasThreshold (modularL0 μ φ) := by
  apply OrliczGauge.hasThreshold_of_radial
  · intro f r s hr hrs
    rw [modularL0_smul, modularL0_smul]
    exact radial_mono μ hmono f hr hrs
  · intro f t ht hbound
    apply radial_fatou μ hcont f.aemeasurable ht
    intro r hr
    rw [← modularL0_smul]
    exact hbound r hr

end OrliczGaugeMeasure

namespace OrliczGauge

open MeasureTheory
open scoped ENNReal

/-- Restricting a modular along a linear map commutes with forming its gauge. -/
private theorem gauge_comp_linear {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] (ρ : F → ℝ≥0∞) (T : E →ₗ[ℝ] F) (f : E) :
    gauge (ρ ∘ T) f = gauge ρ (T f) := by
  simp [gauge, map_smul]

private theorem HasThreshold.comp_linear {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℝ E] [Module ℝ F] {ρ : F → ℝ≥0∞} (h : HasThreshold ρ) (T : E →ₗ[ℝ] F) :
    HasThreshold (ρ ∘ T) := by
  intro t f ht
  change (gauge (ρ ∘ T) (t • f) ≤ _) ↔ ρ (T f) ≤ _
  rw [gauge_comp_linear, map_smul]
  exact h t (T f) ht

/-- On real subspaces of measurable functions modulo a.e. equality, a modular inequality
for a linear map is equivalent to an F-gauge inequality with the same positive constant.
The constant also scales the output vector inside the target gauge. -/
theorem orlicz_modular_bound_iff {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω')
    (φ ψ : ℝ → ℝ≥0∞) (hφm : MonotoneOn φ (Set.Ici 0))
    (hφc : ContinuousOn φ (Set.Ici 0)) (hψm : MonotoneOn ψ (Set.Ici 0))
    (hψc : ContinuousOn ψ (Set.Ici 0))
    (X : Submodule ℝ (Ω →ₘ[μ] ℝ)) (Y : Submodule ℝ (Ω' →ₘ[ν] ℝ))
    (L : X →ₗ[ℝ] Y) (C : ℝ) (hC : 0 < C) :
    let ρ := OrliczGaugeMeasure.modularL0 μ φ ∘ X.subtype
    let σ := OrliczGaugeMeasure.modularL0 ν ψ ∘ Y.subtype
    (∀ f, σ (L f) ≤ ENNReal.ofReal C * ρ f) ↔
      ∀ f, gauge σ (C • L f) ≤ ENNReal.ofReal C * gauge ρ f := by
  exact modular_iff_metric _ _ L C hC
    ((OrliczGaugeMeasure.hasThreshold_modularL0 μ hφm hφc).comp_linear X.subtype)
    ((OrliczGaugeMeasure.hasThreshold_modularL0 ν hψm hψc).comp_linear Y.subtype)

end OrliczGauge
