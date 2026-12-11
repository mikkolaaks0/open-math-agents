import DeletionAndHermiteAudit
import UniformGeometryAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace FrameDeletion

open OMA.S_arxiv_2212_04444

/-- The squared length of the vector sum is the sum of all Gram entries. -/
theorem sum_norm_gram {n : ℕ} (u : Fin n → ℝ × ℝ) :
    dot (vectorSum u) (vectorSum u)=∑ i,∑ j,dot (u i) (u j) := by
  simp only [dot,vectorSum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

/-- The strict correction and moment inequalities after an arbitrary orthogonal
change of coordinates on the doubled vectors. -/
theorem strict_competitor_gram (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k))
    (V : Fin (2*k+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) :
    let s := vectorSum V
    let c := ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))
    0 ≤ c ∧ c<1-dot s s ∧ dot s s<1 := by
  simpa only [sum_norm_gram,gram] using
    (strict_competitor_correction k hp hp2 X hX hbad)

private theorem correction_on_unit {e u : ℝ × ℝ} {h : ℝ}
    (he : dot e e=1) (hu : dot u u=1) (h0 : 0 ≤ h) (h1 : h<1) :
    0 ≤ correction h (dot e u) := by
  have hlo : -1 ≤ dot e u := by
    unfold dot at he hu ⊢
    nlinarith only [he,hu,sq_nonneg (e.1+u.1),sq_nonneg (e.2+u.2)]
  have hhi : dot e u ≤ 1 := by
    unfold dot at he hu ⊢
    nlinarith only [he,hu,sq_nonneg (e.1-u.1),sq_nonneg (e.2-u.2)]
  let t := (1+dot e u)/2
  have h := Real.rpow_le_rpow_of_exponent_ge' (show 0 ≤ t by dsimp [t]; linarith)
    (show t ≤ 1 by dsimp [t]; linarith) (show 0 ≤ 1-h by linarith) (show 1-h ≤ 1 by linarith)
  rw [Real.rpow_one] at h
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

/-- Convert the normalized rational deletion test to the exact strict
averaging inequality. The positive part handles boxes with negative row bound. -/
theorem uniform_margin {m h s2 ρ D t μ H : ℝ} (hm : 50 ≤ m) (hh : 0 ≤ h)
    (hn : 16/25 ≤ (2*m+1)*h) (hρ : ρ ≤ 1)
    (hH : H ≤ (2*m+1)*(1-t+μ/101))
    (hbox : D+ρ-s2+max 0 (1+s2-2*ρ)/100+1/10000 ≤ 
      (16/25)*((693/1000)*(1-1/101)-(1-t+μ/101))) :
    m*(D+ρ-s2)+(1+s2-2*ρ)/2 <
      max 0 (m*(h*(2*m*Real.log 2-H+(1-Real.log 2)*(1-ρ)))) := by
  let n := 2*m+1
  let B := (693/1000)*(1-1/101)-(1-t+μ/101)
  let G := 2*m*Real.log 2-H+(1-Real.log 2)*(1-ρ)
  have hm₀ : 0 < m := by linarith
  have hLB : n*B ≤ G := by
    dsimp [n,B,G]
    nlinarith only [hH,hm,
      mul_nonneg hm₀.le (show 0 ≤ Real.log 2-693/1000 by linarith only [Real.log_two_gt_d9]),
      mul_nonneg (show 0 ≤ 1-Real.log 2 by linarith only [Real.log_two_lt_d9]) (sub_nonneg.mpr hρ)]
  have hquad : (1+s2-2*ρ)/2 ≤ m*(max 0 (1+s2-2*ρ)/100) := by
    by_cases hx : 0 ≤ 1+s2-2*ρ
    · rw [max_eq_right hx]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hx]
    · rw [max_eq_left (le_of_not_ge hx)]
      linarith
  have hmB : m*(D+ρ-s2)+(1+s2-2*ρ)/2 < m*((16/25)*B) := by
    dsimp [B]
    nlinarith only [hquad,mul_le_mul_of_nonneg_left hbox hm₀.le,hm₀]
  by_cases hB : 0 ≤ B
  · apply hmB.trans_le
    apply le_trans _ (le_max_right _ _)
    apply mul_le_mul_of_nonneg_left _ hm₀.le
    change (16/25)*B ≤ h*G
    have hn' : 16/25 ≤ n*h := hn
    nlinarith only [mul_nonneg hB (sub_nonneg.mpr hn'),mul_nonneg hh (sub_nonneg.mpr hLB)]
  · apply hmB.trans_le
    apply le_trans _ (le_max_left _ _)
    exact mul_nonpos_of_nonneg_of_nonpos hm₀.le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hB))

/-- Rotate the doubled vectors, group their directions into two blocks of
equal size and a remaining point, then remove a pair supplied by the
averaged entropy margin. Only pairwise Gram values need to be preserved. -/
theorem transport_entropy_groups (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (σ : ((Fin (k+1) ⊕ Fin (k+1)) ⊕ Unit) ≃ Fin (2*(k+1)+1))
    (D ρ : ℝ) :
    let s := vectorSum V
    let e := V (σ (.inr ()))
    let u : Fin (k+1) → ℝ × ℝ := fun i => V (σ (.inl (.inl i)))
    let v : Fin (k+1) → ℝ × ℝ := fun j => V (σ (.inl (.inr j)))
    let m : ℝ := k+1
    dot s e ≤ ρ →
    2*m^2-2*m*D ≤ dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) →
    m*(D+ρ-dot s s)+(1+dot s s-2*ρ)/2 <
      max 0 (m*((1-p/2)*(2*m*Real.log 2-((∑ i,(dot e (u i))^2)+(∑ j,(dot e (v j))^2))
          +(1-Real.log 2)*(1-ρ)))) →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y < framePotential p (repeatedAxes k) := by
  intro s e u v m hρ hD hm
  have hunit (i : Fin (2*(k+1)+1)) : dot (V i) (V i)=1 :=
    (gram i i).trans (doubled_unit hX i)
  have coord (f : Fin (2*(k+1)+1) → ℝ) :
      (∑ i,f i)=(∑ i : Fin (k+1),f (σ (.inl (.inl i))))+
        (∑ j : Fin (k+1),f (σ (.inl (.inr j))))+f (σ (.inr ())) := by
    calc
      _ = ∑ z,f (σ z) := (σ.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_sum_type]
  have hs₁ : s.1=(vectorSum u).1+(vectorSum v).1+e.1 := coord (fun i => (V i).1)
  have hs₂ : s.2=(vectorSum u).2+(vectorSum v).2+e.2 := coord (fun i => (V i).2)
  have hcast : ((k+1:ℕ):ℝ)=m := by simp [m]
  have hD' : 2*((k+1:ℕ):ℝ)^2-2*((k+1:ℕ):ℝ)*D ≤ 
      dot (vectorSum u) (vectorSum u)+dot (vectorSum v) (vectorSum v) := by rw [hcast]; exact hD
  let row := m*((1-p/2)*(2*m*Real.log 2-((∑ i,(dot e (u i))^2)+(∑ j,(dot e (v j))^2))
          +(1-Real.log 2)*(1-ρ)))
  change _ < max 0 row at hm
  have hh₀ : 0 ≤ 1-p/2 := by linarith
  have hh₁ : 1-p/2<1 := by linarith
  have exists_pair : ∃ i j,quadraticChange s (u i) (v j) <
      correction (1-p/2) (dot e (u i))+correction (1-p/2) (dot e (v j)) := by
    by_cases hr : 0 ≤ row
    · rw [max_eq_right hr] at hm
      exact exists_pair_from_entropy (k:=k+1) (by omega) u v
        (fun i => hunit _) (fun j => hunit _) (hunit _) hh₀ hh₁
        hs₁ hs₂ hρ hD' (by rw [hcast]; exact hm)
    · rw [max_eq_left (le_of_not_ge hr)] at hm
      have hquad := sum_change_upper (k:=k+1) (by omega) u v
        (fun i => hunit _) (fun j => hunit _) (hunit _) hs₁ hs₂ hρ hD'
      rw [hcast] at hquad
      apply pair_from_total u v (fun i => correction (1-p/2) (dot e (u i)))
        (fun j => correction (1-p/2) (dot e (v j)))
      apply (hquad.trans_lt hm).trans_le
      exact mul_nonneg (by positivity) (add_nonneg
        (Finset.sum_nonneg fun i _ => correction_on_unit (hunit _) (hunit _) hh₀ hh₁)
        (Finset.sum_nonneg fun j _ => correction_on_unit (hunit _) (hunit _) hh₀ hh₁))
  obtain ⟨i,j,hij⟩ := exists_pair
  let a := σ (Sum.inl (Sum.inl i))
  let b := σ (Sum.inl (Sum.inr j))
  let c := σ (Sum.inr ())
  have hab : a≠b := fun h => by simpa [a,b] using σ.injective h
  have hca : c≠a := fun h => by simpa [c,a] using σ.injective h
  have hcb : c≠b := fun h => by simpa [c,b] using σ.injective h
  apply transport_chosen k hp hp2 X hX c a b hab hca hcb hbad
  change quadraticChange (vectorSum V) (V a) (V b) <
    correction (1-p/2) (dot (V c) (V a))+correction (1-p/2) (dot (V c) (V b)) at hij
  simpa only [quadraticChange_congr V (doubled X) gram,gram] using hij

end FrameDeletion

#print axioms FrameDeletion.strict_competitor_gram
#print axioms FrameDeletion.transport_entropy_groups

namespace FramePowerFive

open Set

def gram {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i*a j+b i*b j

private theorem gram_abs {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1)
    (i j : Fin n) : |gram a b i j| ≤ 1 := by
  have he : (gram a b i j)^2+(a i*b j-b i*a j)^2=1 := by
    calc
      _ = ((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  nlinarith only [he,sq_nonneg (a i*b j-b i*a j), sq_abs (gram a b i j),
    abs_nonneg (gram a b i j)]

private theorem gram_first {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, gram a b i j := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, a i), sq_nonneg (∑ i, b i)]

private theorem gram_cubic {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    3*(∑ i,∑ j,gram a b i j) ≤ 4*(∑ i,∑ j,(gram a b i j)^3) := by
  let x (i : Fin n) := (a i)^3-3*a i*(b i)^2
  let y (i : Fin n) := 3*(a i)^2*b i-(b i)^3
  have hp (i j : Fin n) : 4*(gram a b i j)^3-3*gram a b i j=gram x y i j := by
    calc
      _ = 4*(gram a b i j)^3-3*gram a b i j*((a i)^2+(b i)^2)*((a j)^2+(b j)^2) := by simp [h]
      _ = _ := by dsimp [gram,x,y]; ring
  have hh : 0 ≤ ∑ i, ∑ j, (4*(gram a b i j)^3-3*gram a b i j) := by
    simpa only [hp] using (gram_first x y)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  linarith only [hh]



private noncomputable def second (q : ℝ) : ℝ := q*(q-1)/2
private noncomputable def third (q : ℝ) : ℝ := q*(q-1)*(q-2)/6

noncomputable def scale (q : ℝ) : ℝ := 2/(2:ℝ)^q
noncomputable def alpha0 (q : ℝ) : ℝ := scale q-1
noncomputable def alpha1 (q : ℝ) : ℝ := scale q-1+scale q*second q
noncomputable def beta (q : ℝ) : ℝ := 1-scale q*(q+3*third q/4)

private noncomputable def model (q : ℝ) : Polynomial ℝ :=
  Polynomial.monomial 0 1 + Polynomial.monomial 1 q +
  Polynomial.monomial 2 (second q) + Polynomial.monomial 3 (third q) +
  Polynomial.monomial 4 ((2:ℝ)^q/2-1-second q) +
  Polynomial.monomial 5 ((2:ℝ)^q/2-q-third q)

private theorem model_data (q : ℝ) :
    (model q).natDegree ≤ 5 ∧ (model q).eval (-1)=0 ∧ (model q).eval 1=(2:ℝ)^q ∧
      ∀ j ≤ 3,(j.factorial:ℝ)*(model q).coeff j=FrameHermite.falling q j := by
  refine ⟨?_,?_,?_,?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have h (i : ℕ) (hi : i ≤ 5) : i≠j := by omega
    have hj0 : j ≠ 0 := by omega
    simp [model,Polynomial.coeff_monomial,Polynomial.coeff_one,hj0,h 1 (by decide),
      h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide)]
  · norm_num [model,Polynomial.eval_monomial] <;> ring
  · norm_num [model,Polynomial.eval_monomial] <;> ring
  · intro j hj
    interval_cases j <;> norm_num [model,second,third,Polynomial.coeff_monomial,Polynomial.coeff_one,
      FrameHermite.falling,Nat.factorial] <;> ring

private theorem leading_pos (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    0 < (2:ℝ)^q/2-q-third q := by
  obtain ⟨hd,hl,hr,hc⟩ := model_data q
  have h := FrameHermite.top_coefficient_pos 1 q hq hq1 (model q) hd hl hr (by
    intro j hj
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
    simpa only [zero_add,Nat.descFactorial_self,nsmul_eq_mul] using hc j hj)
  norm_num [model,Polynomial.coeff_monomial,Polynomial.coeff_one] at h
  linarith only [h]

private theorem gain_bound (q : ℝ) (hq : 0<q) (hq1 : q<1) (d : ℝ) (hd : d∈Icc (-1) 1) :
    alpha0 q*(1-d^2)+alpha1 q*(d^2*(1-d^2))+
      (scale q*q-1)*d+(scale q*third q)*d^3+
      (scale q*((2:ℝ)^q/2-q-third q))*d^5 ≤ 
      2*(((1+d)/2)^q-(1+d)/2) := by
  obtain ⟨hdeg,hl,hr,hc⟩ := model_data q
  have hh := FrameHermite.power_interpolant 1 q hq hq1 (model q) hdeg hl hr hc d hd
  have hz : 0<scale q := by unfold scale; positivity
  have hz2 : scale q*(2:ℝ)^q=2 := by
    dsimp [scale]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hv : (model q).eval d = 1+q*d+second q*d^2+third q*d^3+
      ((2:ℝ)^q/2-1-second q)*d^4+((2:ℝ)^q/2-q-third q)*d^5 := by
    simp [model,Polynomial.eval_monomial] <;> ring
  have hd0 : 0 ≤ 1+d := by linarith only [hd.1]
  have hgain : 2*(((1+d)/2)^q-(1+d)/2)=scale q*(1+d)^q-1-d := by
    rw [Real.div_rpow hd0 (by norm_num)]
    dsimp [scale]
    ring
  rw [hgain]
  have hid : alpha0 q*(1-d^2)+alpha1 q*(d^2*(1-d^2))+
      (scale q*q-1)*d+(scale q*third q)*d^3+
      (scale q*((2:ℝ)^q/2-q-third q))*d^5=scale q*(model q).eval d-1-d := by
    rw [hv]
    dsimp [alpha0,alpha1]
    linear_combination -(d^4/2)*hz2
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_left hh hz.le]

/-- For every real exponent 0<q<1, the first two even moments and the
resultant give a quantitative lower bound for the energy correction. -/
theorem two_moment_lower {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i,(a i)^2+(b i)^2=1) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    let d (i j : Fin n) := a i*a j+b i*b j
    alpha0 q*(∑ i,∑ j,(1-(d i j)^2))+
      alpha1 q*(∑ i,∑ j,((d i j)^2*(1-(d i j)^2)))-
      beta q*(∑ i,∑ j,d i j) ≤ 2*(∑ i,∑ j,(((1+d i j)/2)^q-(1+d i j)/2)) := by
  intro d
  have hc : 0 ≤ scale q*third q := by
    have hm : 0<(q-1)*(q-2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht : 0<third q := by dsimp [third]; nlinarith only [mul_pos hq hm]
    exact mul_nonneg (by dsimp [scale]; positivity) ht.le
  have hf : 0 ≤ scale q*((2:ℝ)^q/2-q-third q) :=
    mul_nonneg (by dsimp [scale]; positivity) (leading_pos q hq hq1).le
  have h₃ : 3*(∑ i,∑ j,d i j) ≤ 4*(∑ i,∑ j,(d i j)^3) := gram_cubic a b h
  have h₅ : 0 ≤ ∑ i,∑ j,(d i j)^5 := FrameHermite.planar_gram_power_sum a b 5
  have H := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      gain_bound q hq hq1 (d i j) (abs_le.mp (gram_abs a b h i j))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at H ⊢
  unfold beta
  nlinarith only [H,mul_le_mul_of_nonneg_left h₃ hc,mul_nonneg hf h₅]

end FramePowerFive

#print axioms FramePowerFive.two_moment_lower

namespace FramePowerFive

open Set

private noncomputable def tailWeight : ℝ := 319/420-Real.log 2
private noncomputable def logTaylor (x : ℝ) : ℝ := x-x^2/2+x^3/3-x^4/4+x^5/5-x^6/6+x^7/7
private noncomputable def logGap (x : ℝ) := logTaylor x-tailWeight*x^8-Real.log (1+x)
private noncomputable def gapSlope (x : ℝ) := x^7*(1-8*tailWeight*(1+x))/(1+x)

private theorem tail_pos : 0<tailWeight := by
  dsimp [tailWeight]; linarith only [Real.log_two_lt_d9]

private theorem tail_small : 8*tailWeight<1 := by
  dsimp [tailWeight]; linarith only [Real.log_two_gt_d9]

private theorem logGap_deriv {x : ℝ} (hx : -1<x) : HasDerivAt logGap (gapSlope x) x := by
  have h2 := ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2))
  have h3 := h2.add ((hasDerivAt_pow 3 x).div_const 3)
  have h4 := h3.sub ((hasDerivAt_pow 4 x).div_const 4)
  have h5 := h4.add ((hasDerivAt_pow 5 x).div_const 5)
  have h6 := h5.sub ((hasDerivAt_pow 6 x).div_const 6)
  have h7 := h6.add ((hasDerivAt_pow 7 x).div_const 7)
  have h8 := h7.sub ((hasDerivAt_pow 8 x).const_mul tailWeight)
  have hlin : HasDerivAt (fun y : ℝ => 1+y) 1 x := (hasDerivAt_id x).const_add 1
  have hn : (1+x:ℝ)≠0 := by linarith
  have ht := h8.sub ((Real.hasDerivAt_log hn).comp x hlin)
  convert! ht using 1 <;> try rfl
  dsimp [gapSlope]
  field_simp [hn] <;> ring

private theorem logGap_between {a b : ℝ} (ha : -1<a) (hab : a<b) :
    ∃ c∈Ioo a b,logGap b-logGap a=gapSlope c*(b-a) := by
  have hc : ContinuousOn logGap (Icc a b) := fun x hx =>
    (logGap_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',h⟩ := exists_hasDerivAt_eq_slope logGap gapSlope hab hc
    (fun x hx => logGap_deriv (ha.trans hx.1))
  exact ⟨c,hc',(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h |>.symm⟩

/-- A degree-eight upper bound for the logarithm anchored at both 0 and 1.
Its error derivative has at most one zero in (0,1). -/
theorem log_minorant_gap {x : ℝ} (hx : -1<x) (hx1 : x ≤ 1) : 0 ≤ logGap x := by
  have h₀ : logGap 0=0 := by norm_num [logGap,logTaylor]
  have h₁ : logGap 1=0 := by norm_num [logGap,logTaylor,tailWeight] <;> ring
  rcases lt_trichotomy x 0 with hn|hz|hp
  · obtain ⟨c,hc,he⟩ := logGap_between hx hn
    have hpow : c^7 ≤ 0 := by
      rw [show c^7=(c^3)^2*c by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.2.le
    have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
      nlinarith only [tail_small,mul_nonpos_of_nonneg_of_nonpos tail_pos.le hc.2.le]
    have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hpow hbr) (by linarith only [hx,hc.1])
    linarith only [he,h₀,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hn.le)]
  · rw [hz,h₀]
  · rcases hx1.eq_or_lt with he|hl
    · rw [he,h₁]
    by_cases h : 0 ≤ 1-8*tailWeight*(1+x)
    · obtain ⟨c,hc,he⟩ := logGap_between (by norm_num : (-1:ℝ)<0) hp
      have hbr : 0 ≤ 1-8*tailWeight*(1+c) := by
        nlinarith only [h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.2.le)]
      have hs : 0 ≤ gapSlope c := div_nonneg
        (mul_nonneg (pow_nonneg hc.1.le _) hbr) (by linarith only [hc.1])
      linarith only [he,h₀,mul_nonneg hs (sub_nonneg.mpr hp.le)]
    · obtain ⟨c,hc,he⟩ := logGap_between hx hl
      have hbr : 1-8*tailWeight*(1+c) ≤ 0 := by
        nlinarith only [le_of_not_ge h,mul_nonneg tail_pos.le (sub_nonneg.mpr hc.1.le)]
      have hs : gapSlope c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (hp.trans hc.1).le _) hbr)
        (by linarith only [hp,hc.1])
      linarith only [he,h₁,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr hl.le)]

private noncomputable def entropyPoly (d : ℝ) : ℝ :=
  Real.log 2*(1-d^2)+(Real.log 2-1/2)*(d^2*(1-d^2))+
  (Real.log 2-7/12)*(d^4*(1-d^2))+(Real.log 2-37/60)*(d^6*(1-d^2))+
  (Real.log 2-1)*d+(1/6)*d^3+(1/20)*d^5+(1/42)*d^7+tailWeight*d^9

theorem entropy_pointwise {d : ℝ} (hd : d∈Icc (-1) 1) :
    entropyPoly d ≤ FrameDeletion.entropy d := by
  rcases hd.1.eq_or_lt with he|hl
  · rw [← he]
    norm_num [entropyPoly,FrameDeletion.entropy,tailWeight] <;> ring_nf <;> norm_num
  · have hh := log_minorant_gap hl hd.2
    dsimp [logGap] at hh
    have hpos : 0<1+d := by linarith only [hl]
    have heq : entropyPoly d=(1+d)*(Real.log 2-logTaylor d+tailWeight*d^8) := by
      dsimp [entropyPoly,logTaylor,tailWeight]; ring
    rw [heq,FrameDeletion.entropy,Real.log_div hpos.ne' (by norm_num)]
    nlinarith only [mul_nonneg hpos.le hh]

noncomputable def evenMoment {n : ℕ} (a b : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i,∑ k,(gram a b i k)^(2*j)*(1-(gram a b i k)^2)

/-- Four entropy moments with the rational constants in the uniform deletion
certificate, valid for every size and planar unit configuration. -/
theorem uniform_entropy_lower {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i,(a i)^2+(b i)^2=1) :
    (693/1000)*evenMoment a b 0+(193/1000)*evenMoment a b 1+
      (109/1000)*evenMoment a b 2+(76/1000)*evenMoment a b 3-
      (182/1000)*(∑ i,∑ j,gram a b i j) ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j) := by
  let M := evenMoment a b
  let S := ∑ i,∑ j,gram a b i j
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  have hM (j : ℕ) : 0 ≤ M j := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    have ha := abs_le.mp (gram_abs a b h i k)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+gram a b i k by linarith only [ha.1])]
  have hS : 0 ≤ S := gram_first a b
  let T (m : ℕ) := ∑ i,∑ j,(gram a b i j)^m
  have h₃ : 3*S ≤ 4*T 3 := gram_cubic a b h
  have h₅ : 0 ≤ T 5 := FrameHermite.planar_gram_power_sum a b 5
  have h₇ : 0 ≤ T 7 := FrameHermite.planar_gram_power_sum a b 7
  have h₉ : 0 ≤ T 9 := FrameHermite.planar_gram_power_sum a b 9
  have hsum : (∑ i,∑ j,entropyPoly (gram a b i j)) ≤ E := Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => entropy_pointwise (abs_le.mp (gram_abs a b h i j))
  have hdec : Real.log 2*M 0+(Real.log 2-1/2)*M 1+
      (Real.log 2-7/12)*M 2+(Real.log 2-37/60)*M 3+
      (Real.log 2-1)*S+(1/6)*T 3+(1/20)*T 5+(1/42)*T 7+tailWeight*T 9 ≤ E := by
    simpa only [entropyPoly,Finset.sum_add_distrib,← Finset.mul_sum,M,evenMoment,S,T,
      Nat.reduceMul,pow_zero,one_mul] using hsum
  change (693/1000)*M 0+(193/1000)*M 1+(109/1000)*M 2+(76/1000)*M 3-(182/1000)*S ≤ E
  have w (i : ℕ) (u v : ℝ) (hu : u ≤ v) : u*M i ≤ v*M i := mul_le_mul_of_nonneg_right hu (hM i)
  nlinarith only [hdec,h₃,h₅,h₇,mul_nonneg tail_pos.le h₉,
    w 0 (693/1000) (Real.log 2) (by linarith only [Real.log_two_gt_d9]),
    w 1 (193/1000) (Real.log 2-1/2) (by linarith only [Real.log_two_gt_d9]),
    w 2 (109/1000) (Real.log 2-7/12) (by linarith only [Real.log_two_gt_d9]),
    w 3 (76/1000) (Real.log 2-37/60) (by linarith only [Real.log_two_gt_d9]),
    mul_nonneg (show 0 ≤ Real.log 2-7/8+182/1000 by linarith only [Real.log_two_gt_d9]) hS]

end FramePowerFive

#print axioms FramePowerFive.uniform_entropy_lower

namespace FrameDeletion

/-- Once the exceptional row is removed, an even number of regular vectors
with rounded horizontal sum of absolute value below two split equally. -/
theorem regular_partition (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (hbalance : |∑ i,x i|+u<2) :
    ∃ σ : (Fin m ⊕ Fin m) ≃ Fin (2*m),
      (∀ i,0 ≤ x (σ (.inl i))) ∧ (∀ j,x (σ (.inr j)) ≤ 0) := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let sign (i : Fin (2*m)) : ℝ := if i∈A then 1 else -1
  have mem (i : Fin (2*m)) : i∈A ↔ 0 ≤ x i := by simp [A]
  have point (i : Fin (2*m)) : |sign i-x i| ≤ (y i)^2 := by
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hl := abs_le.mp hab
    have hs : |sign i-x i|=1-|x i| := by
      by_cases hi : i∈A
      · simp [sign,hi,abs_of_nonneg ((mem i).mp hi),abs_of_nonneg (sub_nonneg.mpr hl.2)]
      · have hn : x i<0 := lt_of_not_ge (fun h => hi ((mem i).mpr h))
        simp [sign,hi,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [hs]
    nlinarith only [unit i,sq_abs (x i),mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr hab)]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => sign i-x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i)
  rw [Finset.sum_sub_distrib,hu] at herr
  have hsign : |∑ i,sign i|<2 := by
    have h := abs_add_le ((∑ i,sign i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at h
    linarith only [h,herr,hbalance]
  have he : (∑ i,sign i)=(A.card:ℝ)-Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A sign]
    have hp (i : Fin (2*m)) (hi : i∈A) : sign i=1 := if_pos hi
    have hn (i : Fin (2*m)) (hi : i∈Aᶜ) : sign i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl hp,Finset.sum_congr rfl hn] <;> ring
  rw [he,abs_lt] at hsign
  have ha : A.card<Aᶜ.card+2 := by
    exact_mod_cast (show (A.card:ℝ)<Aᶜ.card+2 by linarith only [hsign.2])
  have hb : Aᶜ.card<A.card+2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ)<A.card+2 by linarith only [hsign.1])
  have hc : A.card+Aᶜ.card=2*m := by simp
  have hA : A.card=m := by omega
  let L : Fin m ≃ {i : Fin (2*m) // i∈A} := Fintype.equivOfCardEq (by simp [hA])
  let R : Fin m ≃ {i : Fin (2*m) // i∉A} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,hA,Fintype.card_fin,Fintype.card_fin]
    omega)
  let σ := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i => i∈A))
  refine ⟨σ,fun i => (mem (L i).val).mp (L i).property,?_⟩
  intro j
  exact le_of_not_ge (fun h => (R j).property ((mem (R j).val).mpr h))

/-- Uniform displacement bound supplied by the total squared transverse coordinate. -/
theorem regular_displacement {n : ℕ} (x y : Fin n → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u) :
    (∑ i,(1-|x i|)) ≤ u/(1+Real.sqrt (1-u)) := by
  let b := Real.sqrt (1-u)
  have hb : 0<b+1 := by dsimp [b]; positivity
  have h (i : Fin n) : (1-|x i|)*(1+b) ≤ (y i)^2 := by
    have hiy : (y i)^2 ≤ u := by
      rw [← hu]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    have hab : |x i| ≤ 1 := abs_le_of_sq_le_sq
      (by nlinarith only [unit i,sq_nonneg (y i)]) (by norm_num)
    have hmin : b ≤ |x i| := (Real.sqrt_le_left (abs_nonneg _)).mpr
      (by nlinarith only [unit i,hiy,sq_abs (x i)])
    nlinarith only [unit i,sq_abs (x i),
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hmin)]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [← Finset.sum_mul,hu] at hsum
  exact (le_div_iff₀ (by dsimp [b] at hb; linarith : 0<1+Real.sqrt (1-u))).mpr hsum

/-- Sum of squared group resultants, with the exact displacement input
consumed by the deletion averaging theorem. -/
theorem regular_group_projection (m : ℕ) (x y : Fin (2*m) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (u : ℝ) (hu : (∑ i,(y i)^2)=u)
    (σ : (Fin m ⊕ Fin m) ≃ Fin (2*m))
    (hP : ∀ i,0 ≤ x (σ (.inl i))) (hQ : ∀ j,x (σ (.inr j)) ≤ 0) :
    let P (i : Fin m) := (x (σ (.inl i)),y (σ (.inl i)))
    let Q (j : Fin m) := (x (σ (.inr j)),y (σ (.inr j)))
    2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤ 
      dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  intro P Q
  have he : (∑ i,(1-|x i|))=((m:ℝ)-(vectorSum P).1)+((m:ℝ)+(vectorSum Q).1) := by
    rw [← σ.sum_comp (fun i => 1-|x i|),Fintype.sum_sum_type]
    simp only [abs_of_nonneg (hP _),abs_of_nonpos (hQ _),Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_neg_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,P,Q,vectorSum,sub_neg_eq_add]
  have hdis := regular_displacement x y unit u hu
  rw [he] at hdis
  have hm := mul_le_mul_of_nonneg_left hdis (show 0 ≤ 2*(m:ℝ) by positivity)
  unfold dot
  nlinarith only [hm,sq_nonneg ((m:ℝ)-(vectorSum P).1),sq_nonneg ((m:ℝ)+(vectorSum Q).1),
    sq_nonneg (vectorSum P).2,sq_nonneg (vectorSum Q).2]

/-- Keep a chosen exceptional index fixed, partition the remaining original
indices, and furnish the squared resultants used by the averaging proof. -/
theorem exceptional_partition (m : ℕ) (V : Fin (2*m+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (e : Fin (2*m+1)) (u : ℝ)
    (hu : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u)
    (hbalance : |(vectorSum V).1|+|(V e).1|+u<2) :
    ∃ π : ((Fin m ⊕ Fin m) ⊕ Unit) ≃ Fin (2*m+1),
      π (.inr ())=e ∧
      let P (i : Fin m) := V (π (.inl (.inl i)))
      let Q (j : Fin m) := V (π (.inl (.inr j)))
      2*(m:ℝ)^2-2*(m:ℝ)*(u/(1+Real.sqrt (1-u))) ≤ 
        dot (vectorSum P) (vectorSum P)+dot (vectorSum Q) (vectorSum Q) := by
  let x (i : Fin (2*m)) := (V (e.succAbove i)).1
  let y (i : Fin (2*m)) := (V (e.succAbove i)).2
  have hr (i : Fin (2*m)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit (e.succAbove i)
  have hsum : (vectorSum V).1=(V e).1+∑ i,x i := by
    change (∑ i,(V i).1)=_
    calc
      _ = ∑ z : Option (Fin (2*m)),(V ((finSuccEquiv' e).symm z)).1 :=
        ((finSuccEquiv' e).symm.sum_comp (fun i => (V i).1)).symm
      _ = _ := by simp [Fintype.sum_option,x] <;> ring
  have hab : |∑ i,x i|+u<2 := by
    have ht := abs_sub (vectorSum V).1 (V e).1
    rw [show (vectorSum V).1-(V e).1=(∑ i,x i) by linarith only [hsum]] at ht
    linarith only [ht,hbalance]
  obtain ⟨σ,hP,hQ⟩ := regular_partition m x y hr u hu hab
  let π := ((Equiv.sumCongr σ (Equiv.refl Unit)).trans
    (Equiv.optionEquivSumPUnit (Fin (2*m))).symm).trans (finSuccEquiv' e).symm
  refine ⟨π,by simp [π],?_⟩
  simpa only [π,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    Equiv.optionEquivSumPUnit_symm_inl,finSuccEquiv'_symm_some,x,y,Prod.mk.eta] using
    regular_group_projection m x y hr u hu σ hP hQ

end FrameDeletion

#print axioms FrameDeletion.exceptional_partition


namespace FramePowerFive
private theorem cross_unit_bound {u v w z : ℝ} (hu : u^2+v^2=1)
    (hw : w^2+z^2=1) (hs : u*w ≤ 0) (hh : v^2+z^2 ≤ 1) :
    1+u*w+v*z ≤ v^2+z^2 := by
  have hid : (u*w)^2-(v*z)^2 = 1-v^2-z^2 := by
    calc
      _ = (u^2)*(w^2) - (v*z)^2 := by ring
      _ = _ := by rw [show u^2=1-v^2 by linarith, show w^2=1-z^2 by linarith]; ring
  have h₁ : v*z ≤ -(u*w) := by
    by_contra! bad
    have hpos : 0 < (v*z - (-(u*w))) * (v*z + (-(u*w))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hpos,hid,hh]
  have h₂ : -(u*w)+v*z ≤ 1 := by
    nlinarith only [hu,hw,sq_nonneg (u+w),sq_nonneg (v-z)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),hid]


private theorem generic_partition (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) < 1) :
    ∃ A : Finset (Fin (2*m+1)), A.card=m ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ, x i*x j ≤ 0 := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let σ (i : Fin (2*m+1)) : ℝ := if i ∈ A then 1 else -1
  have mem (i : Fin (2*m+1)) : i ∈ A ↔ 0 ≤ x i := by simp [A]
  have mem' (i : Fin (2*m+1)) : i ∈ Aᶜ ↔ x i < 0 := by simp [A]
  have hx (i : Fin (2*m+1)) : |x i| ≤ 1 := by
    exact abs_le_of_sq_le_sq (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hm (i : Fin (2*m+1)) : |σ i - x i| ≤ (y i)^2 := by
    have hb := abs_le.mp (hx i)
    have he : |σ i - x i| = 1 - |x i| := by
      by_cases hp : i ∈ A
      · simp [σ,hp,abs_of_nonneg ((mem i).mp hp), abs_of_nonneg (sub_nonneg.mpr hb.2)]
      · have hn := (mem' i).mp (Finset.mem_compl.mpr hp)
        simp [σ,hp,abs_of_neg hn,abs_of_nonpos (show -1-x i ≤ 0 by linarith),add_comm]
    rw [he]
    nlinarith only [h i,sq_abs (x i),
      mul_nonneg (abs_nonneg (x i)) (sub_nonneg.mpr (hx i))]
  have herr := (Finset.abs_sum_le_sum_abs (fun i => σ i - x i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i)
  rw [Finset.sum_sub_distrib] at herr
  have hb : |∑ i, x i| ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hs2,sq_nonneg (∑ i,y i)]) hs
  have ha : |∑ i, σ i| < 2 := by
    have ht := abs_add_le ((∑ i,σ i)-(∑ i,x i)) (∑ i,x i)
    rw [sub_add_cancel] at ht
    linarith only [ht,herr,hμ,hb,hs1]
  have e : (∑ i,σ i) = (A.card:ℝ) - Aᶜ.card := by
    rw [← Finset.sum_add_sum_compl A σ]
    have ep (i : Fin (2*m+1)) (hi : i ∈ A) : σ i=1 := if_pos hi
    have en (i : Fin (2*m+1)) (hi : i ∈ Aᶜ) : σ i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl ep,Finset.sum_congr rfl en]
    <;> ring
  rw [e, abs_lt] at ha
  have hp : A.card < Aᶜ.card + 2 := by
    exact_mod_cast (show (A.card:ℝ) < Aᶜ.card+2 by linarith only [ha.2])
  have hn : Aᶜ.card < A.card + 2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ) < A.card+2 by linarith only [ha.1])
  have hc : A.card + Aᶜ.card = 2*m+1 := by simp
  by_cases hh : A.card=m
  · exact ⟨A,hh,fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos
      ((mem i).mp hi) ((mem' j).mp hj).le⟩
  · refine ⟨Aᶜ,by omega,?_⟩
    intro i hi j hj
    have hj' : j ∈ A := by simpa using hj
    exact mul_nonpos_of_nonpos_of_nonneg ((mem' i).mp hi).le ((mem j).mp hj')


private theorem generic_cross (m : ℕ) (x y : Fin (2*m+1) → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (A : Finset (Fin (2*m+1))) (hA : A.card=m) :
    (m:ℝ)*(1-s) ≤ (∑ i ∈ A, ∑ j ∈ Aᶜ, (1+gram x y i j)/2) +
      ∑ i ∈ Aᶜ, ∑ j ∈ A, (1+gram x y i j)/2 := by
  classical
  let ax := ∑ i ∈ A, x i
  let ay := ∑ i ∈ A, y i
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have he (S U : Finset (Fin (2*m+1))) : (∑ i ∈ S, ∑ j ∈ U, gram x y i j) =
      (∑ i ∈ S, x i)*(∑ j ∈ U, x j) + (∑ i ∈ S,y i)*(∑ j ∈ U,y j) := by
    simp only [gram,Finset.sum_add_distrib, Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  have hnorm : ax^2+ay^2 ≤ (m:ℝ)^2 := by
    change (∑ i ∈ A,x i)^2+(∑ i ∈ A,y i)^2 ≤ (m:ℝ)^2
    rw [sq,sq,← he]
    have hh := Finset.sum_le_sum (s:=A) fun i _ =>
      Finset.sum_le_sum (s:=A) fun j _ => (abs_le.mp (gram_abs x y h i j)).2
    simpa [hA,pow_two] using hh
  have hdet : (X*ax+Y*ay)^2 + (X*ay-Y*ax)^2 = s^2*(ax^2+ay^2) := by
    change _ = _ * _
    rw [hs2]
    dsimp [X,Y]
    ring
  have hdot : -((m:ℝ)*s) ≤ X*ax+Y*ay := (abs_le_of_sq_le_sq'
      (by nlinarith only [hdet,sq_nonneg (X*ay-Y*ax),
                  mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hnorm)] :
        (X*ax+Y*ay)^2 ≤ ((m:ℝ)*s)^2) (mul_nonneg (Nat.cast_nonneg _) hs)).1
  have hx : (∑ i ∈ Aᶜ, x i) = X-ax := by
    have := Finset.sum_add_sum_compl A x
    dsimp [X,ax]; linarith
  have hy : (∑ i ∈ Aᶜ, y i) = Y-ay := by
    have := Finset.sum_add_sum_compl A y
    dsimp [Y,ay]; linarith
  have hc : Aᶜ.card=m+1 := by
    have hn : A.card + Aᶜ.card = 2*m+1 := by simp
    omega
  have e (U V : Finset (Fin (2*m+1))) :
      (∑ i ∈ U, ∑ j ∈ V, (1+gram x y i j)/2) =
      ((U.card:ℝ)*V.card + (∑ i ∈ U,x i)*(∑ j ∈ V,x j)
        + (∑ i ∈ U,y i)*(∑ j ∈ V,y j))/2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul,he]
    ring
  rw [e,e,hA,hc,hx,hy]
  push_cast
  nlinarith only [hnorm,hdot]


private theorem small_split {n : ℕ} (A : Finset (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have hh (i : Fin n) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [hh, Finset.sum_add_distrib]
  ring


private theorem log_twentyfive : (317/100:ℝ) ≤ Real.log 25 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  norm_num only [inv_div,one_div] at h
  have h5 : Real.log 5=2*Real.log 2+Real.log (5/4) := by
    calc
      _ = Real.log ((2:ℝ)^2*(5/4)) := by norm_num
      _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have h25 : Real.log 25=2*Real.log 5 := by
    rw [show (25:ℝ)=5^2 by norm_num,Real.log_pow]; norm_num
  linarith only [h25,h5,h,Real.log_two_gt_d9]

private theorem small_entropy_scalar {d h : ℝ} (hd : -1 ≤ d) (ht : (1+d)/2 ≤ 1/25)
    (hh : 0 ≤ h) (hh1 : h<1) :
    2*(317/100)*h*((1+d)/2) ≤ FrameDeletion.correction h d := by
  have hpos : 0 ≤ (1+d)/2 := by linarith only [hd]
  by_cases he : (1+d)/2=0
  · have hd' : d= -1 := by linarith only [he]
    subst d; norm_num [FrameDeletion.correction,Real.zero_rpow (by linarith : 1-h≠0)]
  have h₀ : 0<(1+d)/2 := lt_of_le_of_ne hpos (Ne.symm he)
  have hlog := Real.log_le_log h₀ ht
  rw [show Real.log (1/25:ℝ)= -Real.log 25 by rw [one_div,Real.log_inv]] at hlog
  have hH : (317/100)*(1+d) ≤ FrameDeletion.entropy d := by
    unfold FrameDeletion.entropy
    nlinarith only [mul_nonneg (show 0 ≤ 1+d by linarith only [hd])
      (show 0 ≤ -Real.log ((1+d)/2)-317/100 by linarith only [hlog,log_twentyfive])]
  have hc := FrameDeletion.correction_entropy hd hh1
  nlinarith only [hc,mul_le_mul_of_nonneg_left hH hh]

/-- Every strict competitor in the uniform exponent range has vertical
principal-coordinate mass strictly greater than 2/25. -/
theorem lower_mass_of_violation (m : ℕ) (hm : 50 ≤ m) (x y : Fin (2*m+1) → ℝ)
    (unit : ∀ i,(x i)^2+(y i)^2=1) (s h : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs₂ : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 16/25 ≤ (2*(m:ℝ)+1)*h)
    (hbad : (∑ i,∑ j,FrameDeletion.correction h (gram x y i j))<1-s^2) :
    2/25<∑ i,(y i)^2 := by
  classical
  by_contra! hμ
  let T (i j : Fin (2*m+1)) := (1+gram x y i j)/2
  let G (i j : Fin (2*m+1)) := FrameDeletion.correction h (gram x y i j)
  let L : ℝ := 2*(317/100)*h
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcoef : 1+s ≤ L*(m:ℝ) := by
    have hm' : (50:ℝ) ≤ m := by exact_mod_cast hm
    by_contra! hh
    have hmH : 634*(m:ℝ)*h<200 := by dsimp [L] at hh; nlinarith only [hh,hs1]
    have hp : h ≤ 2/317 := by
      nlinarith only [hmH,mul_nonneg (sub_nonneg.mpr hm') h₀]
    nlinarith only [hη,hmH,hp]
  have small : (∑ i,(y i)^2)<1 := by linarith only [hμ]
  obtain ⟨A,hA,hopp⟩ := generic_partition m x y unit s hs hs1 hs₂ small
  have gg (i j : Fin (2*m+1)) : 0 ≤ G i j := by
    have hd := abs_le.mp (gram_abs x y unit i j)
    have hT : 0 ≤ T i j := by dsimp [T]; linarith only [hd.1]
    have hT1 : T i j ≤ 1 := by dsimp [T]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one hT hT1
      (by linarith : 1-h ≤ 1)))
  have cross (i j : Fin (2*m+1)) (hij : i≠j) (ho : x i*x j ≤ 0) : L*T i j ≤ G i j := by
    have hy : (y i)^2+(y j)^2 ≤ ∑ t,(y t)^2 := by
      calc
        _ = ∑ t∈({i,j}:Finset (Fin (2*m+1))),(y t)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => sq_nonneg _)
    have bh := cross_unit_bound (unit i) (unit j) ho (hy.trans small.le)
    exact small_entropy_scalar (abs_le.mp (gram_abs x y unit i j)).1
      (by dsimp [gram]; linarith only [bh,hy,hμ]) h₀ h₁
  have sumCross (U V : Finset (Fin (2*m+1))) (hd : ∀ i∈U,∀ j∈V,i≠j ∧ x i*x j ≤ 0) :
      L*(∑ i∈U,∑ j∈V,T i j) ≤ ∑ i∈U,∑ j∈V,G i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      cross i j (hd i hi j hj).1 (hd i hi j hj).2
  have dis (i : Fin (2*m+1)) (hi : i∈A) (j : Fin (2*m+1)) (hj : j∈Aᶜ) : i≠j :=
    fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hab := sumCross A Aᶜ (fun i hi j hj => ⟨dis i hi j hj,hopp i hi j hj⟩)
  have hba := sumCross Aᶜ A (fun i hi j hj =>
    ⟨(dis j hj i hi).symm,by rw [mul_comm]; exact hopp j hj i hi⟩)
  have hmass := mul_le_mul_of_nonneg_left (generic_cross m x y unit s hs hs₂ A hA) hL
  change L*((m:ℝ)*(1-s)) ≤ L*((∑ i∈A,∑ j∈Aᶜ,T i j)+(∑ i∈Aᶜ,∑ j∈A,T i j)) at hmass
  have self (S : Finset (Fin (2*m+1))) : 0 ≤ ∑ i∈S,∑ j∈S,G i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gg i j
  change (∑ i,∑ j,G i j)<1-s^2 at hbad
  rw [small_split A G] at hbad
  nlinarith only [hbad,hmass,hab,hba,self A,self Aᶜ,mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hs1)]

end FramePowerFive
#print axioms FramePowerFive.lower_mass_of_violation

namespace FramePowerFive

/-- Convert four lower bounds on moments per vector into precisely the
normalized energy comparison used by the rational certificate. -/
theorem correction_from_moments {n : ℕ} (a b : Fin n → ℝ)
    (unit : ∀ i,(a i)^2+(b i)^2=1) (h s2 b0 b1 b2 b3 : ℝ)
    (hn : 101 ≤ (n:ℝ)) (h₀ : 0 ≤ h) (h₁ : h<1) (hη : 16/25 ≤ (n:ℝ)*h)
    (hs : 0 ≤ s2) (hS : (∑ i,∑ j,gram a b i j)=s2)
    (hb0 : (n:ℝ)*b0 ≤ evenMoment a b 0) (hb1 : (n:ℝ)*b1 ≤ evenMoment a b 1)
    (hb2 : (n:ℝ)*b2 ≤ evenMoment a b 2) (hb3 : (n:ℝ)*b3 ≤ evenMoment a b 3) :
    (16/25)*((693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n) ≤ ∑ i,∑ j,FrameDeletion.correction h (gram a b i j) := by
  let C := ∑ i,∑ j,FrameDeletion.correction h (gram a b i j)
  let E := ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
  let Q : ℝ := (693/1000)*b0+(193/1000)*b1+(109/1000)*b2+(76/1000)*b3-
      (182/1000)*s2/n
  have hl := uniform_entropy_lower a b unit
  rw [hS] at hl
  have hQ : (n:ℝ)*Q ≤ E := by
    change (n:ℝ)*Q ≤ ∑ i,∑ j,FrameDeletion.entropy (gram a b i j)
    dsimp [Q]
    have pen : (n:ℝ)*((182/1000)*s2/n)=((182/1000)*s2) := by
      field_simp [show (n:ℝ)≠0 by linarith only [hn]]
    nlinarith only [hl,hb0,hb1,hb2,hb3,pen]
  have hE : h*E ≤ C := by
    simp only [C,E,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      FrameDeletion.correction_entropy (abs_le.mp (gram_abs a b unit i j)).1 h₁
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    let t := (1+gram a b i j)/2
    have hd := abs_le.mp (gram_abs a b unit i j)
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hd.1]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hd.2]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.self_le_rpow_of_le_one ht ht1
      (by linarith : 1-h ≤ 1)))
  change (16/25)*Q ≤ C
  by_cases h : 0 ≤ Q
  · nlinarith only [mul_nonneg h (sub_nonneg.mpr hη),mul_le_mul_of_nonneg_left hQ h₀,hE]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge h)).trans hC

end FramePowerFive


namespace FrameDeletion
private theorem coordinate_rounding (k : ℕ) (d : Fin (2*k+1) → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    (1 - |∑ i, d i| ≤ ∑ i, (1 - |d i|)) ∧ (1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2)) := by
  classical
  let r (i : Fin (2*k+1)) := 1 - |d i|
  let sign (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin (2*k+1)) : ℝ := sign i
  have ha (i : Fin (2*k+1)) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin (2*k+1)) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin (2*k+1)) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin (2*k+1)) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin (2*k+1)) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - ((2*k+1:ℕ):ℤ) := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      push_cast
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - (2*(k:ℤ)+1)
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (lt_of_not_ge h)]; omega
    change (1:ℝ) ≤ |∑ i, (sign i : ℝ)|
    exact_mod_cast hh
  have herr := Finset.abs_sum_le_sum_abs (fun i => σ i - d i) Finset.univ
  simp only [Finset.sum_sub_distrib, he] at herr
  have htri : |∑ i, σ i| ≤ |(∑ i, σ i) - ∑ i, d i| + |∑ i, d i| := by
    calc
      _ = |((∑ i, σ i) - ∑ i, d i) + ∑ i, d i| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have hD : 1 - |∑ i, d i| ≤ ∑ i, r i := by linarith
  refine ⟨hD, ?_⟩
  have hterm (i : Fin (2*k+1)) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin (2*k+1)) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin (2*k+1)) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith) 
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]


end FrameDeletion

namespace FrameDeletion

/-- Choose one exceptional point and realize every geometric constraint of the
rational certificate. The only external size estimates here are the two
numerical bounds on the smaller principal eigenvalue. -/
theorem principal_geometry (k : ℕ) (V : Fin (2*k+1) → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (s μ : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs2 : s^2=dot (vectorSum V) (vectorSum V))
    (hμ : (∑ i,((V i).2)^2)=μ) (hlo : 2/25 ≤ μ) (hhi : μ ≤ 17/10) :
    ∃ (e : Fin (2*k+1)) (z r : ℝ),FrameUniformCertificate.Geometry s z r μ ∧
      z=|(vectorSum V).1| ∧ |(V e).1|=1-r ∧ ((V e).2)^2=r*(2-r) ∧
      ∀ i,((V i).2)^2 ≤ r*(2-r) := by
  classical
  let x (i : Fin (2*k+1)) := (V i).1
  let y (i : Fin (2*k+1)) := (V i).2
  let z := |∑ i,x i|
  let d (i : Fin (2*k+1)) := 1-|x i|
  have h (i : Fin (2*k+1)) : (x i)^2+(y i)^2=1 := by
    simpa only [x,y,dot,pow_two] using unit i
  have hx (i : Fin (2*k+1)) : |x i| ≤ 1 := abs_le_of_sq_le_sq
    (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hd (i : Fin (2*k+1)) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hd' (i : Fin (2*k+1)) : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
  obtain ⟨e,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2*k+1))) d
    Finset.univ_nonempty
  let r := d e
  have hmax' (i : Fin (2*k+1)) : d i ≤ r := hmax i (Finset.mem_univ _)
  have hy2 (i : Fin (2*k+1)) : (y i)^2=d i*(2-d i) := by
    dsimp [d]; nlinarith only [h i,sq_abs (x i)]
  have hr' : |x e|=1-r := by dsimp [r,d]; ring
  have hSq : s^2=(∑ i,x i)^2+(∑ i,y i)^2 := by
    simpa only [dot,vectorSum,x,y,pow_two] using hs2
  have hzr : z ≤ s := abs_le_of_sq_le_sq
    (by nlinarith only [hSq,sq_nonneg (∑ i,y i)]) hs
  have hround := coordinate_rounding k x (fun i => by nlinarith only [h i,sq_nonneg (y i)])
  have htrace : (∑ i,(1-(x i)^2))=μ := by
    rw [← hμ]; exact Finset.sum_congr rfl fun i _ => by linarith only [h i]
  have hdelta : 1-s^2 ≤ μ := by
    linarith only [hround.2,htrace,hSq,sq_nonneg (∑ i,y i)]
  have hprod : (2-r)*(1-z) ≤ μ := by
    calc
      _ ≤ (2-r)*(∑ i,d i) := mul_le_mul_of_nonneg_left hround.1 (by linarith only [hd' e])
      _ = ∑ i,(2-r)*d i := Finset.mul_sum .. 
      _ ≤ ∑ i,(y i)^2 := Finset.sum_le_sum fun i _ => by
        rw [hy2]; nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr (hmax' i))]
      _ = _ := hμ
  have hp := FrameUniformCertificate.rest_parity x hx e (by exact ⟨k,by omega⟩) (hzr.trans hs1)
  have hrest := Finset.sum_erase_add (Finset.univ : Finset (Fin (2*k+1)))
    (fun i => 1-(x i)^2) (Finset.mem_univ e)
  have hxye : 1-(x e)^2=r*(2-r) := by rw [← hy2 e]; linarith only [h e]
  rw [htrace,hxye] at hrest
  change abs (z-abs (x e))*(2-abs (z-abs (x e))) ≤ _ at hp
  rw [hr',show z-(1-r)=z+r-1 by ring] at hp
  have hpar : r * (2-r) + abs (z+r-1) * (2-abs (z+r-1)) ≤ μ := by
    linarith only [hp,hrest]
  refine ⟨e,z,r,⟨hs,hs1,abs_nonneg _,hzr,hd e,hd' e,hlo,hhi,hdelta,hprod,hpar⟩,
    rfl,hr',hy2 e,?_⟩
  intro i
  rw [show ((V i).2)^2=(y i)^2 by rfl,hy2 i]
  exact FrameUniformCertificate.quadratic_mono (hmax' i) (hd' e)

end FrameDeletion


namespace FrameDeletion

open OMA.S_arxiv_2212_04444

private theorem sum_without {n : ℕ} (f : Fin (n+1) → ℝ) (e : Fin (n+1)) :
    (∑ i : Fin n,f (e.succAbove i))=(∑ i,f i)-f e := by
  have h : (∑ i,f i)=f e+∑ i : Fin n,f (e.succAbove i) := by
    calc
      _ = ∑ z : Option (Fin n),f ((finSuccEquiv' e).symm z) :=
        ((finSuccEquiv' e).symm.sum_comp f).symm
      _ = _ := by simp [Fintype.sum_option] <;> ring
  linarith only [h]

/-- Diagonalization of the covariance gives the exact squared Gram mass in
any chosen row, including its diagonal entry. -/
theorem pca_row_square {n : ℕ} (V : Fin n → ℝ × ℝ)
    (unit : ∀ i,dot (V i) (V i)=1) (μ : ℝ)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0) (e : Fin n) :
    (∑ i, (dot (V e) (V i))^2) = (n:ℝ)-μ-((n:ℝ)-2*μ)*((V e).2)^2 := by
  have hu (i : Fin n) : ((V i).1)^2+((V i).2)^2=1 := by
    simpa only [dot,pow_two] using unit i
  have hx : (∑ i,((V i).1)^2)=(n:ℝ)-μ := by
    have h : (∑ i,(((V i).1)^2+((V i).2)^2))=n := by simp [hu]
    rw [Finset.sum_add_distrib,hm] at h
    linarith
  have term (i : Fin n) : (dot (V e) (V i))^2=
      ((V e).1)^2*((V i).1)^2+(2*(V e).1*(V e).2)*((V i).1*(V i).2)+
      ((V e).2)^2*((V i).2)^2 := by unfold dot; ring
  simp only [term,Finset.sum_add_distrib,← Finset.mul_sum,hx,hm,hxy,mul_zero,add_zero]
  linear_combination ((n:ℝ)-μ)*(hu e)

private theorem projection_bound (S e : ℝ × ℝ) {s z r t : ℝ} (hs : 0 ≤ s)
    (hs₂ : s^2=dot S S) (he : dot e e=1)
    (hz : z=|S.1|) (hr : |e.1|=1-r) (ht : e.2^2=t) :
    dot S e ≤ min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2)) := by
  have hdet : (dot S e)^2+(S.1*e.2-S.2*e.1)^2=dot S S*dot e e := by
    unfold dot; ring
  rw [← hs₂,he,mul_one] at hdet
  have hs' : dot S e ≤ s := (abs_le_of_sq_le_sq'
    (by nlinarith only [hdet,sq_nonneg (S.1*e.2-S.2*e.1)] : (dot S e)^2 ≤ s^2) hs).2
  apply le_min hs'
  have hy : s^2-z^2=S.2^2 := by
    rw [hz,sq_abs,hs₂]; unfold dot; ring
  rw [hy,← ht,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,← hr,hz]
  unfold dot
  have h1 := le_abs_self (S.1*e.1)
  have h2 := le_abs_self (S.2*e.2)
  rw [abs_mul] at h1 h2
  nlinarith only [h1,h2]

/-- The deletion half of the uniform certificate: its strict loss comparison,
the principal-axis data, and its balance test produce an actual smaller frame. -/
theorem transport_of_uniform_removal (k : ℕ) (hk : 49 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j))
    (e : Fin (2*(k+1)+1)) (s z r t μ u : ℝ)
    (hs : 0 ≤ s) (hs₂ : s^2=dot (vectorSum V) (vectorSum V))
    (hz : z=|(vectorSum V).1|) (hr : |(V e).1|=1-r) (ht : ((V e).2)^2=t)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0) (hu : u=μ-t)
    (hη : 16/25 ≤ (2*(k:ℝ)+3)*(1-p/2)) (hbal : z+1-r+u<2) :
    let ρ := min s ((1-r)*z+Real.sqrt t*Real.sqrt (s^2-z^2))
    ρ-s^2+max 0 (1+s^2-2*ρ)/100+u/(1+Real.sqrt (1-u))+1/10000 ≤ 
      (16/25)*((693/1000)*(1-1/101)-(1-t+μ/101)) →
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y<framePotential p (repeatedAxes k) := by
  intro ρ hbox
  let m := k+1
  let D := u/(1+Real.sqrt (1-u))
  let n : ℝ := 2*(m:ℝ)+1
  have hN : 101 ≤ n := by
    dsimp [n,m]; push_cast
    linarith only [show (49:ℝ) ≤ k by exact_mod_cast hk]
  have hη' : 16/25 ≤ n*(1-p/2) := by
    dsimp [n,m]; push_cast; linarith only [hη]
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hreg : (∑ i : Fin (2*m),((V (e.succAbove i)).2)^2)=u := by
    rw [sum_without (fun i => ((V i).2)^2),hm,ht,hu]
  obtain ⟨π,he,hproj⟩ := exceptional_partition m V hV e u hreg (by
    rw [← hz,hr]; linarith only [hbal])
  have hrho : dot (vectorSum V) (V e) ≤ ρ := projection_bound _ _ hs hs₂ (hV e) hz hr ht
  have hstrict := (strict_competitor_gram (k+1) hp hp2 X hX hbad V gram).2.2
  have hrho₁ : ρ ≤ 1 := (min_le_left _ _).trans (by nlinarith only [hs₂,hstrict])
  have hμ : 0 ≤ μ := by rw [← hm]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht1 : t ≤ 1 := by
    have h := hV e
    unfold dot at h
    nlinarith only [ht,h,sq_nonneg (V e).1]
  let H := (∑ i : Fin m,(dot (V e) (V (π (.inl (.inl i)))))^2)+
    (∑ j : Fin m,(dot (V e) (V (π (.inl (.inr j)))))^2)
  have hH : H ≤ n*(1-t+μ/101) := by
    have hrow := pca_row_square V hV μ hm hxy e
    rw [← π.sum_comp (fun i => (dot (V e) (V i))^2)] at hrow
    simp only [Fintype.sum_sum_type,Fintype.sum_unique,he,hV,one_pow] at hrow
    have hcast : ((2*m+1:ℕ):ℝ)=n := by simp [n]
    rw [hcast,ht] at hrow
    change H+1=_ at hrow
    nlinarith only [hrow,mul_nonneg hμ (sub_nonneg.mpr ht1),
      mul_nonneg hμ (sub_nonneg.mpr hN)]
  apply transport_entropy_groups k hp hp2 X hX hbad V gram π D ρ
  · simpa only [he] using hrho
  · simpa only [m,Nat.cast_succ,D] using hproj
  · have hmargin := uniform_margin (m:=(m:ℝ)) (h:=1-p/2) (s2:=s^2) (ρ:=ρ) (D:=D)
        (t:=t) (μ:=μ) (H:=H) (by exact_mod_cast (show 50 ≤ m by dsimp [m]; omega))
        (by linarith) hη' hrho₁ hH (by dsimp [D]; linarith only [hbox])
    simpa only [he,Nat.cast_succ,m,hs₂,H] using hmargin

end FrameDeletion


namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- The quadratic entropy term controls the size of the smaller principal eigenvalue. -/
theorem correction_quadratic {d h : ℝ} (hd : -1 ≤ d) (hh : 0 ≤ h) (hh1 : h<1) :
    h/2*(1-d^2) ≤ correction h d := by
  have hr := correction_entropy hd hh1
  rcases hd.eq_or_lt with he|hl
  · rw [← he] at hr ⊢
    norm_num [entropy] at hr ⊢
    exact hr
  · have ht : 0<(1+d)/2 := by linarith only [hl]
    have hlog := Real.log_le_sub_one_of_pos ht
    have hG : (1-d^2)/2 ≤ entropy d := by
      unfold entropy
      nlinarith only [mul_nonneg (show 0 ≤ 1+d by linarith only [hl]) (sub_nonneg.mpr hlog)]
    nlinarith only [mul_le_mul_of_nonneg_left hG hh,hr]

/-- Given the entropy estimate on principal coordinates and the checked finite
tree, transport each strict competitor through the actual deletion branch. -/
theorem transport_of_uniform_certificate (k : ℕ) (hk : 49 ≤ k) {p : ℝ} (hp : 0<p) (hp2 : p ≤ 2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X<framePotential p (repeatedAxes (k+1)))
    (V : Fin (2*(k+1)+1) → ℝ × ℝ)
    (gram : ∀ i j,dot (V i) (V j)=dot (doubled X i) (doubled X j)) (μ : ℝ)
    (hm : (∑ i,((V i).2)^2)=μ) (hxy : (∑ i,(V i).1*(V i).2)=0)
    (hμhi : μ ≤ 17/10)
    (hη : 16/25 ≤ (2*(k:ℝ)+3)*(1-p/2))
    {certificate : Certificate} (hcheck : check rootBox certificate=true)
    (energy : ∀ (e : Fin (2*(k+1)+1)) (s r : ℝ),0 ≤ s →
      s^2=dot (vectorSum V) (vectorSum V) → |(V e).1|=1-r →
      ((V e).2)^2=r*(2-r) → (∀ i,((V i).2)^2 ≤ r*(2-r)) →
      realLowerEnergy s r r μ μ ≤
        ∑ i,∑ j,correction (1-p/2) (dot (V i) (V j))) :
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y<framePotential p (repeatedAxes k) := by
  let m := k+1
  let S := vectorSum V
  let s := Real.sqrt (dot S S)
  let h := 1-p/2
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=dot S S := Real.sq_sqrt (by
    change 0 ≤ S.1*S.1+S.2*S.2
    nlinarith only [sq_nonneg S.1,sq_nonneg S.2])
  have hstrict := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram
  have hS : dot S S<1 := hstrict.2.2
  have hs1 : s ≤ 1 := by nlinarith only [hS,hs2]
  have hV (i : Fin (2*m+1)) : dot (V i) (V i)=1 := (gram i i).trans (doubled_unit hX i)
  have hunit (i : Fin (2*m+1)) : ((V i).1)^2+((V i).2)^2=1 := by
    simpa only [dot,pow_two] using hV i
  have hs' : s^2=(∑ i,(V i).1)^2+(∑ i,(V i).2)^2 := by
    simpa only [S,dot,vectorSum,pow_two] using hs2
  have hη' : 16/25 ≤ (2*(m:ℝ)+1)*h := by
    dsimp [m,h]; push_cast; linarith only [hη]
  have hlo := FramePowerFive.lower_mass_of_violation m (by dsimp [m]; omega)
    (fun i => (V i).1) (fun i => (V i).2) hunit s h hs hs1 hs'
    (by dsimp [h]; linarith) (by dsimp [h]; linarith) hη' (by
      change (∑ i,∑ j,correction (1-p/2) (dot (V i) (V j)))<1-s^2
      rw [hs2]; exact hstrict.2.1)
  rw [hm] at hlo
  obtain ⟨e,z,r,hgeom,hz,hr,ht,hmax⟩ :=
    principal_geometry (k+1) V hV s μ hs hs1 hs2 hm hlo.le hμhi
  rcases verified_geometry hgeom hcheck with hpass|hremove
  · have he := (hpass.trans (energy e s r hs hs2 hr ht hmax)).trans_lt hstrict.2.1
    rw [hs2] at he
    exact (lt_irrefl _ he).elim
  · obtain ⟨_,_,hbal,hbox⟩ := hremove
    apply transport_of_uniform_removal k hk hp hp2 X hX hbad V gram e s z r (r*(2-r))
      (μ) (μ-r*(2-r)) hs hs2 hz hr ht hm hxy rfl hη hbal
    exact hbox

end FrameDeletion


#print axioms FrameDeletion.principal_geometry

#print axioms FrameDeletion.transport_of_uniform_removal

#print axioms FrameDeletion.transport_of_uniform_certificate
