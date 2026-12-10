import OMAStatements.S_arxiv_2212_04444

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology
open Filter

namespace FrameComparison

private theorem sum_five (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  <;> ring

private theorem erase_five (i : Fin 5) (f : Fin 5 → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j = (∑ j, f j) - f i :=
  eq_sub_iff_add_eq.mpr (Finset.sum_erase_add _ _ (Finset.mem_univ i))

private theorem power_lt_ninth (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (n : ℕ)
    (h : x^n < u^9) : x ^ ((n:ℝ)/9) < u := by
  by_contra! hle
  have hp := pow_le_pow_left₀ hu hle 9
  have h9 : (x ^ ((n:ℝ)/9))^9 = x^n := by
    rw [← Real.rpow_natCast (x ^ ((n:ℝ)/9)) 9, ← Real.rpow_mul hx]
    rw [show (n:ℝ)/9*((9:ℕ):ℝ) = (n:ℝ) by push_cast; ring, Real.rpow_natCast]
  linarith only [h, hp, h9]

theorem five_competitor_roots :
    (19/47:ℝ)^(8/9:ℝ) + (9/47:ℝ)^(16/9:ℝ) < 1/2 := by
  have h₁ := power_lt_ninth (19/47) (44705470/100000000) (by norm_num) (by norm_num) 8
    (by norm_num)
  have h₂ := power_lt_ninth (9/47) (5294351/100000000) (by norm_num) (by norm_num) 16
    (by norm_num)
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂]

theorem five_strict_upper : transition 2 < (16:ℝ)/9 := by
  let a : ℝ := Real.sqrt (19/47)
  let b : ℝ := Real.sqrt (28/47)
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have aa : a^2 = 19/47 := Real.sq_sqrt (by norm_num)
  have bb : b^2 = 28/47 := Real.sq_sqrt (by norm_num)
  let Y : Configuration 5 := ![![1,0], ![a,b], ![a,b], ![a,-b], ![a,-b]]
  have hY : UnitConfiguration Y := by
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_two,Y] <;> linarith only [aa,bb]
  have h₁ : a*a + b*b = 1 := by nlinarith only [aa,bb]
  have h₂ : a*a + -(b*b) = -(9/47:ℝ) := by nlinarith only [aa,bb]
  let E (p : ℝ) := 8*a^p + 8*(9/47:ℝ)^p + 4
  have hE (p : ℝ) : framePotential p Y = E p := by
    simp only [framePotential,erase_five,sum_five,Fin.sum_univ_two]
    simp [Y,E,neg_mul,mul_neg,h₁,h₂,abs_of_pos ha]
    <;> ring
  have hAx (p : ℝ) (hp : 0 < p) : framePotential p (repeatedAxes 2) = 8 := by
    change (∑ i : Fin 5, ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
      Real.rpow |∑ c : Fin 2, repeatedAxes 2 i c * repeatedAxes 2 j c| p) = 8
    simp only [framePotential,erase_five,sum_five,Fin.sum_univ_two]
    norm_num [repeatedAxes,Real.zero_rpow hp.ne']
  have h₃ : a^(16/9:ℝ) = (19/47:ℝ)^(8/9:ℝ) := by
    rw [← aa, ← Real.rpow_natCast_mul ha.le 2]
    congr 1 <;> push_cast <;> ring
  have hwin : E (16/9) < 8 := by
    dsimp [E]
    rw [h₃]
    linarith only [five_competitor_roots]
  have hcont : Continuous E := by
    unfold E
    fun_prop (disch := positivity)
  have hloc : ∀ᶠ t in 𝓝 ((16:ℝ)/9), E t < 8 :=
    hcont.continuousAt.eventually_lt continuousAt_const hwin
  have hpos : ∀ᶠ t in 𝓝 ((16:ℝ)/9), 0 < t := eventually_gt_nhds (by norm_num)
  have hleft : ∀ᶠ t in 𝓝[<] ((16:ℝ)/9), E t < 8 ∧ 0 < t :=
    (hloc.and hpos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨hEt,ht⟩, htp⟩ := (hleft.and self_mem_nhdsWithin).exists
  apply lt_of_le_of_lt ?_ (show t < (16:ℝ)/9 from htp)
  unfold transition
  apply csSup_le
  · refine ⟨0, ?_⟩
    intro p hp hlt
    exact (not_lt_of_ge hp.le hlt).elim
  · intro p hp
    by_contra! bad
    have h := hp t ht bad Y hY
    rw [hAx t ht,hE] at h
    linarith only [h,hEt]

end FrameComparison

#print axioms FrameComparison.five_competitor_roots
#print axioms FrameComparison.five_strict_upper
