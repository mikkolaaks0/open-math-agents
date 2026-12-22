import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R2

-- Step wp-fujita-conjecture.R2.H1.R1.H1.R2.H2: local Taylor division in dimension one.
-- Credit: @mikkolaaks0
open OMA.S_wp_fujita_conjecture

/- Restrict to the scalar coordinate. Each application of dslope removes
one zero while preserving analyticity at the centre. The two prescribed
jets are precisely the values needed at the intermediate steps. -/
theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R2.H2 := by
  intro f p d hf hd h0 h1
  let E : ℂ → Coordinates 1 := fun w _ => w
  have coord (z : Coordinates 1) : E (z 0) = z := by
    funext i
    exact congrArg z (Subsingleton.elim 0 i)
  have he : AnalyticAt ℂ E (p 0) :=
    AnalyticAt.pi (f := fun _ : Fin 1 => (id : ℂ → ℂ)) (fun _ => analyticAt_id)
  have de : HasDerivAt E (fun _ => 1) (p 0) :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id' _
  let g := f ∘ E
  have dg : HasDerivAt g (fderiv ℂ f p (fun _ => 1)) (p 0) :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (p 0) de (coord p).symm
  obtain ⟨P, hP⟩ := hf.comp_of_eq he (coord p)
  let h := (Function.swap dslope (p 0))^[d] g
  have hh : AnalyticAt ℂ h (p 0) := (hP.has_fpower_series_iterate_dslope_fslope d).analyticAt
  have hz : ∀ k < d, (Function.swap dslope (p 0))^[k] g (p 0) = 0 := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · change f (E (p 0)) = 0
      rw [coord]
      exact h0 (by omega)
    · change dslope g (p 0) (p 0) = 0
      rw [dslope_same, dg.deriv]
      exact h1 (by omega)
  have hp : AnalyticAt ℂ (fun z : Coordinates 1 => z 0) p :=
    (ContinuousLinearMap.proj (0 : Fin 1) : Coordinates 1 →L[ℂ] ℂ).analyticAt p
  refine ⟨fun z => h (z 0), hh.comp_of_eq hp rfl, Filter.Eventually.of_forall ?_⟩
  intro z
  have hw := (pow_sub_smul_iterate_dslope_of_zero d hz (z 0)).symm
  change f (E (z 0)) = (z 0 - p 0) ^ d • h (z 0) at hw
  rw [coord, smul_eq_mul] at hw
  exact hw
