import OMAReductions.R_arxiv_2212_04444_R1_H1_R2_H2_R1

/-! The planar repeated axes minimize at exponent 16/9 for seven vectors, while an explicit five-vector configuration improves over the axes at a smaller exponent. -/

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

namespace FrameSevenBoxes

structure Geometry (s z r μ : ℝ) : Prop where
  hs : 0 ≤ s
  hs₁ : s ≤ 1
  hz : 0 ≤ z
  hzs : z ≤ s
  hr : 0 ≤ r
  hr₁ : r ≤ 1
  hμ : 0 ≤ μ
  hμ₁ : μ ≤ 7 / 2
  defect : 1 - s ^ 2 ≤ μ
  product : (2 - r) * (1 - z) ≤ μ
  projection :
    r * (2 - r) + (max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2))) ^ 2 / 6 ≤ μ
  concentration : 2 * (6 / (7 + s)) ^ 9 ≤ μ

noncomputable def energy (x : ℝ) : ℝ :=
  2 * x * (7 - x) * (8005 / 100000 + (2670 / 100000) * max 0 (1 - 2 * x))

def rationalEnergy (x : ℚ) : ℚ :=
  2 * x * (7 - x) * (8005 / 100000 + (2670 / 100000) * max 0 (1 - 2 * x))

theorem energy_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7 / 2) :
    energy x ≤ energy y := by
  have first {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
      energy a ≤ energy b := by
    have hsum : a + b ≤ 1 := by linarith
    have hab₀ : 0 ≤ a * b := mul_nonneg ha (ha.trans hab)
    have hco : 0 ≤ (7 - a - b) * (10675 / 100000) -
        (5340 / 100000) * (7 * (a + b) - (a ^ 2 + a * b + b ^ 2)) := by
      nlinarith only [hsum, hab₀, sq_nonneg a, sq_nonneg b]
    unfold energy
    rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * a),
      max_eq_right (by linarith : 0 ≤ 1 - 2 * b)]
    apply sub_nonneg.mp
    calc
      _ = 2 * (b - a) * ((7 - a - b) * (10675 / 100000) -
          (5340 / 100000) * (7 * (a + b) - (a ^ 2 + a * b + b ^ 2))) := by ring
      _ ≥ 0 := mul_nonneg (by linarith) hco
  have second {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 7 / 2) :
      energy a ≤ energy b := by
    unfold energy
    rw [max_eq_left (by linarith : 1 - 2 * a ≤ 0),
      max_eq_left (by linarith : 1 - 2 * b ≤ 0)]
    apply sub_nonneg.mp
    calc
      _ = (16010 / 100000) * (b - a) * (7 - a - b) := by ring
      _ ≥ 0 := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (by linarith)
  by_cases h : y ≤ 1 / 2
  · exact first hx hxy h
  by_cases h' : 1 / 2 ≤ x
  · exact second h' hxy hy
  exact (first hx (le_of_not_ge h') le_rfl).trans
    (second le_rfl (le_of_not_ge h) hy)

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ

def Box.contains (b : Box) (s z r : ℝ) : Prop :=
  ((b.sl : ℝ) ≤ s ∧ s ≤ b.sh) ∧
  ((b.zl : ℝ) ≤ z ∧ z ≤ b.zh) ∧
  ((b.rl : ℝ) ≤ r ∧ r ≤ b.rh)

inductive Bound where
  | defect
  | product
  | projection (v w : ℚ)
  | concentration

def Bound.valid (b : Box) (m : ℚ) : Bound → Bool
  | .defect => decide (m ≤ 1 - b.sh ^ 2)
  | .product => decide (m ≤ (2 - b.rh) * (1 - min b.zh b.sh))
  | .projection v w => decide (0 ≤ w ∧ v ^ 2 ≤ b.rl * (2 - b.rl) ∧
      b.sh ^ 2 - b.zl ^ 2 ≤ w ^ 2 ∧
      m ≤ b.rl * (2 - b.rl) + (max 0 (v - w)) ^ 2 / 6)
  | .concentration => decide (m ≤ 2 * (6 / (7 + b.sh)) ^ 9)

inductive Certificate where
  | empty
  | leaf (m : ℚ) (bound : Bound)
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => decide (b.sh < b.zl)
  | .leaf m bound =>
      (decide (0 ≤ m ∧ m ≤ 7 / 2 ∧ 0 ≤ b.zl ∧ b.sh ≤ 1 ∧ b.rh ≤ 1) &&
       decide (1 - (97485 / 100000) * (max b.sl b.zl) ^ 2 ≤ rationalEnergy m)) &&
      bound.valid b m
  | .splitS x left right =>
      check { b with sh := x } left && check { b with sl := x } right
  | .splitZ x left right =>
      check { b with zh := x } left && check { b with zl := x } right
  | .splitR x left right =>
      check { b with rh := x } left && check { b with rl := x } right

theorem bound_sound {s z r μ : ℝ} {b : Box} {m : ℚ}
    (hg : Geometry s z r μ) (hrange : b.contains s z r)
    (hZ₀ : (0 : ℝ) ≤ b.zl) (hS₁ : (b.sh : ℝ) ≤ 1) (hR₁ : (b.rh : ℝ) ≤ 1)
    {bound : Bound} (hb : bound.valid b m = true) : (m : ℝ) ≤ μ := by
  rcases hrange with ⟨⟨hs₀, hs₁⟩, ⟨hz₀, hz₁⟩, hr₀, hr₁⟩
  have hsh : (0 : ℝ) ≤ b.sh := hg.hs.trans hs₁
  have hssq : s ^ 2 ≤ (b.sh : ℝ) ^ 2 := pow_le_pow_left₀ hg.hs hs₁ _
  cases bound with
  | defect =>
    have hq : m ≤ 1 - b.sh ^ 2 := of_decide_eq_true hb
    have h : (m : ℝ) ≤ 1 - (b.sh : ℝ) ^ 2 := by exact_mod_cast hq
    exact h.trans (le_trans (by linarith) hg.defect)
  | product =>
    have hq : m ≤ (2 - b.rh) * (1 - min b.zh b.sh) := of_decide_eq_true hb
    have h : (m : ℝ) ≤ (2 - (b.rh : ℝ)) * (1 - ((min b.zh b.sh : ℚ) : ℝ)) := by
      exact_mod_cast hq
    have hzmin : z ≤ ((min b.zh b.sh : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      exact le_min hz₁ (hg.hzs.trans hs₁)
    have hzmin' : ((min b.zh b.sh : ℚ) : ℝ) ≤ 1 := by
      rw [Rat.cast_min]
      exact (min_le_right _ _).trans hS₁
    have hprod : (2 - (b.rh : ℝ)) * (1 - ((min b.zh b.sh : ℚ) : ℝ)) ≤
        (2 - r) * (1 - z) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hg.hr₁])
    exact h.trans (hprod.trans hg.product)
  | projection v w =>
    obtain ⟨hwq, hvq, hwsq, hmq⟩ := of_decide_eq_true hb
    have hw : (0 : ℝ) ≤ w := by exact_mod_cast hwq
    have hv : (v : ℝ) ^ 2 ≤ (b.rl : ℝ) * (2 - (b.rl : ℝ)) := by exact_mod_cast hvq
    have hwl : (b.sh : ℝ) ^ 2 - (b.zl : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
      exact_mod_cast hwsq
    have hm : (m : ℝ) ≤ (b.rl : ℝ) * (2 - (b.rl : ℝ)) +
        ((max 0 (v - w) : ℚ) : ℝ) ^ 2 / 6 := by exact_mod_cast hmq
    have htl : (b.rl : ℝ) * (2 - (b.rl : ℝ)) ≤ r * (2 - r) := by
      nlinarith only [mul_nonneg (show 0 ≤ r - (b.rl : ℝ) by linarith)
        (show 0 ≤ 2 - r - (b.rl : ℝ) by linarith [hg.hr₁])]
    have hzsq : (b.zl : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hZ₀ hz₀ _
    have hxy : 0 ≤ s ^ 2 - z ^ 2 := by
      have hzs : z ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hg.hz hg.hzs _
      linarith
    have hrq : 0 ≤ r * (2 - r) := mul_nonneg hg.hr (by linarith [hg.hr₁])
    have hsqrtV : (v : ℝ) ≤ Real.sqrt (r * (2 - r)) := by
      by_contra! h
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg (r * (2 - r))) h
      nlinarith only [hsq, hv.trans htl, Real.sq_sqrt hrq]
    have hsqrtW : Real.sqrt (s ^ 2 - z ^ 2) ≤ (w : ℝ) := by
      by_contra! h
      have hsq := mul_self_lt_mul_self hw h
      nlinarith only [hsq, hwl, hssq, hzsq, Real.sq_sqrt hxy]
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub] at hm
    have hclip : max 0 ((v : ℝ) - (w : ℝ)) ≤
        max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2)) :=
      max_le_max le_rfl (sub_le_sub hsqrtV hsqrtW)
    have hclipSq : (max 0 ((v : ℝ) - (w : ℝ))) ^ 2 ≤
        (max 0 (Real.sqrt (r * (2 - r)) - Real.sqrt (s ^ 2 - z ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hclip _
    exact hm.trans (le_trans (by linarith) hg.projection)
  | concentration =>
    have hq : m ≤ 2 * (6 / (7 + b.sh)) ^ 9 := of_decide_eq_true hb
    have h : (m : ℝ) ≤ 2 * (6 / (7 + (b.sh : ℝ))) ^ 9 := by exact_mod_cast hq
    have hfrac : (6 : ℝ) / (7 + (b.sh : ℝ)) ≤ 6 / (7 + s) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith [hg.hs]) (by linarith)
    have hpow : (6 / (7 + (b.sh : ℝ))) ^ 9 ≤ (6 / (7 + s)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hfrac _
    exact h.trans (le_trans (by linarith) hg.concentration)

theorem check_sound {s z r μ : ℝ} (hg : Geometry s z r μ)
    (c : Certificate) (b : Box) (hrange : b.contains s z r) (hc : check b c = true) :
    1 - (97485 / 100000) * s ^ 2 ≤ energy μ := by
  induction c generalizing b with
  | empty =>
    have hq : b.sh < b.zl := of_decide_eq_true hc
    have hbad : (b.sh : ℝ) < b.zl := by exact_mod_cast hq
    have hgood := hrange.2.1.1.trans (hg.hzs.trans hrange.1.2)
    exact ((not_lt_of_ge hgood) hbad).elim
  | leaf m e =>
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨hmeta, hval⟩, he⟩ := hc
    obtain ⟨hm₀, hm₁, hz₀, hs₁, hr₁⟩ := of_decide_eq_true hmeta
    have hμ : (m : ℝ) ≤ μ :=
      bound_sound hg hrange (by exact_mod_cast hz₀) (by exact_mod_cast hs₁)
        (by exact_mod_cast hr₁) he
    have hl₀ : (0 : ℝ) ≤ ((max b.sl b.zl : ℚ) : ℝ) := by
      exact_mod_cast hz₀.trans (le_max_right b.sl b.zl)
    have hls : ((max b.sl b.zl : ℚ) : ℝ) ≤ s := by
      rw [Rat.cast_max]
      exact max_le hrange.1.1 (hrange.2.1.1.trans hg.hzs)
    have hlsq : (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hl₀ hls _
    have hrat := of_decide_eq_true hval
    have hnum : 1 - (97485 / 100000) * (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 ≤
        (rationalEnergy m : ℝ) := by
      have hcast : ((1 - (97485 / 100000 : ℚ) * (max b.sl b.zl) ^ 2 : ℚ) : ℝ) ≤
          (rationalEnergy m : ℝ) := Rat.cast_le.mpr hrat
      push_cast at hcast ⊢
      exact hcast
    have heq : (rationalEnergy m : ℝ) = energy m := by
      simp [rationalEnergy, energy, Rat.cast_max]
    rw [heq] at hnum
    calc
      _ ≤ 1 - (97485 / 100000) * (((max b.sl b.zl : ℚ) : ℝ)) ^ 2 := by linarith
      _ ≤ energy m := hnum
      _ ≤ energy μ := energy_mono (by exact_mod_cast hm₀) hμ hg.hμ₁
  | splitS x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : s ≤ (x : ℝ)
    · exact ha { b with sh := x } ⟨⟨hrange.1.1, h⟩, hrange.2⟩ hc.1
    · exact hcc { b with sl := x } ⟨⟨le_of_not_ge h, hrange.1.2⟩, hrange.2⟩ hc.2
  | splitZ x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : z ≤ (x : ℝ)
    · exact ha { b with zh := x } ⟨hrange.1, ⟨hrange.2.1.1, h⟩, hrange.2.2⟩ hc.1
    · exact hcc { b with zl := x } ⟨hrange.1, ⟨le_of_not_ge h, hrange.2.1.2⟩, hrange.2.2⟩ hc.2
  | splitR x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : r ≤ (x : ℝ)
    · exact ha { b with rh := x } ⟨hrange.1, hrange.2.1, ⟨hrange.2.2.1, h⟩⟩ hc.1
    · exact hcc { b with rl := x } ⟨hrange.1, hrange.2.1, ⟨le_of_not_ge h, hrange.2.2.2⟩⟩ hc.2

end FrameSevenBoxes

namespace FrameSevenBoxes

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1⟩

set_option maxRecDepth 4096 in
def planeCertificate : Certificate :=
  (.splitS (8192 / 16384)
  (.splitZ (8192 / 16384)
  (.splitR (8192 / 16384)
  (.splitS (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitZ (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitR (4096 / 16384)
  (.splitS (6144 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitZ (6144 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (2048 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitS (7168 / 16384)
  (.leaf (16128 / 16384) .product)
  (.leaf (14336 / 16384) .product)))))
  (.splitS (6144 / 16384)
  (.splitZ (6144 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitS (5120 / 16384)
  (.leaf (16896 / 16384) .product)
  (.leaf (15360 / 16384) .product)))
  (.leaf (15360 / 16384) .product))
  (.splitZ (6144 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitR (6144 / 16384)
  (.splitS (7168 / 16384)
  (.leaf (14976 / 16384) .product)
  (.splitZ (7168 / 16384)
  (.leaf (14976 / 16384) .product)
  (.splitR (5120 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitS (7680 / 16384)
  (.leaf (14144 / 16384) .product)
  (.leaf (13312 / 16384) .product)))))
  (.splitS (7168 / 16384)
  (.splitZ (7168 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (6656 / 16384)
  (.leaf (15200 / 16384) .product)
  (.leaf (14400 / 16384) .product))
  (.splitS (6656 / 16384)
  (.leaf (14592 / 16384) .product)
  (.splitZ (6656 / 16384)
  (.leaf (14592 / 16384) .product)
  (.splitR (7680 / 16384)
  (.leaf (14112 / 16384) .product)
  (.splitS (6912 / 16384)
  (.leaf (14208 / 16384) .product)
  (.leaf (13824 / 16384) .product))))))
  (.leaf (13824 / 16384) .product))
  (.splitZ (7168 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitR (7168 / 16384)
  (.splitS (7680 / 16384)
  (.leaf (13600 / 16384) .product)
  (.splitZ (7680 / 16384)
  (.leaf (13600 / 16384) .product)
  (.splitR (6656 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitS (7936 / 16384)
  (.leaf (13200 / 16384) .product)
  (.leaf (12800 / 16384) .product)))))
  (.splitS (7680 / 16384)
  (.splitZ (7680 / 16384)
  (.splitR (7680 / 16384)
  (.splitS (7424 / 16384)
  (.leaf (13720 / 16384) .product)
  (.leaf (13328 / 16384) .product))
  (.splitS (7424 / 16384)
  (.splitZ (7424 / 16384)
  (.splitR (7936 / 16384)
  (.leaf (13580 / 16384) .product)
  (.leaf (13518 / 16384) (.projection (14038 / 16384) (1933 / 16384))))
  (.leaf (13719 / 16384) (.projection (13880 / 16384) (0 / 16384))))
  (.splitZ (7424 / 16384)
  (.leaf (13440 / 16384) .product)
  (.splitR (7936 / 16384)
  (.splitS (7552 / 16384)
  (.leaf (13386 / 16384) .product)
  (.leaf (13203 / 16384) (.projection (13880 / 16384) (1967 / 16384))))
  (.leaf (13510 / 16384) (.projection (14038 / 16384) (1967 / 16384)))))))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.splitZ (7680 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitR (7680 / 16384)
  (.splitS (7936 / 16384)
  (.splitZ (7936 / 16384)
  (.splitR (7424 / 16384)
  (.leaf (13068 / 16384) .product)
  (.splitS (7808 / 16384)
  (.leaf (13132 / 16384) .product)
  (.leaf (12936 / 16384) .product)))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.splitZ (7936 / 16384)
  (.leaf (12936 / 16384) .product)
  (.splitR (7424 / 16384)
  (.splitS (8064 / 16384)
  (.leaf (12870 / 16384) .product)
  (.leaf (12672 / 16384) .product))
  (.leaf (12872 / 16384) (.projection (13716 / 16384) (2032 / 16384))))))
  (.leaf (12997 / 16384) (.projection (13880 / 16384) (2851 / 16384)))))))))))))))
  (.splitS (4096 / 16384)
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.splitS (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitZ (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.splitS (3072 / 16384)
  (.splitZ (3072 / 16384)
  (.splitR (11264 / 16384)
  (.leaf (17472 / 16384) .product)
  (.splitS (2560 / 16384)
  (.leaf (17280 / 16384) .product)
  (.splitZ (2560 / 16384)
  (.leaf (17280 / 16384) .product)
  (.leaf (16739 / 16384) (.projection (15563 / 16384) (1699 / 16384))))))
  (.leaf (16640 / 16384) .product))
  (.splitZ (3072 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitR (11264 / 16384)
  (.splitS (3584 / 16384)
  (.leaf (16800 / 16384) .product)
  (.splitZ (3584 / 16384)
  (.leaf (16800 / 16384) .product)
  (.splitR (10752 / 16384)
  (.leaf (16512 / 16384) .product)
  (.leaf (16275 / 16384) (.projection (15385 / 16384) (1983 / 16384))))))
  (.splitS (3584 / 16384)
  (.leaf (16697 / 16384) (.projection (15563 / 16384) (1847 / 16384)))
  (.leaf (16464 / 16384) (.projection (15563 / 16384) (2710 / 16384))))))))))
  (.splitS (2048 / 16384)
  (.leaf (17301 / 16384) (.projection (15863 / 16384) (2048 / 16384)))
  (.splitZ (2048 / 16384)
  (.splitR (14336 / 16384)
  (.splitS (3072 / 16384)
  (.leaf (17024 / 16384) (.projection (15863 / 16384) (3072 / 16384)))
  (.leaf (16768 / 16384) (.projection (15863 / 16384) (4096 / 16384))))
  (.leaf (17631 / 16384) (.projection (16255 / 16384) (4096 / 16384))))
  (.leaf (16902 / 16384) (.projection (15863 / 16384) (3548 / 16384))))))
  (.splitR (12288 / 16384)
  (.splitS (2048 / 16384)
  .empty
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  .empty))
  (.leaf (17919 / 16384) (.projection (15863 / 16384) (0 / 16384)))))
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.splitS (6144 / 16384)
  (.splitZ (2048 / 16384)
  (.leaf (17920 / 16384) .product)
  (.splitR (10240 / 16384)
  (.leaf (16896 / 16384) .product)
  (.splitS (5120 / 16384)
  (.splitZ (3072 / 16384)
  (.leaf (16640 / 16384) .product)
  (.splitR (11264 / 16384)
  (.leaf (16128 / 16384) .product)
  (.leaf (16121 / 16384) (.projection (15563 / 16384) (4096 / 16384)))))
  (.leaf (15360 / 16384) .product))))
  (.leaf (15360 / 16384) .product))
  (.leaf (15958 / 16384) (.projection (15863 / 16384) (8192 / 16384))))
  (.splitR (12288 / 16384)
  (.splitS (6144 / 16384)
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.splitS (5120 / 16384)
  (.splitZ (5120 / 16384)
  (.splitR (9216 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitS (4608 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitZ (4608 / 16384)
  (.leaf (16192 / 16384) .product)
  (.splitR (9728 / 16384)
  (.leaf (15840 / 16384) .product)
  (.splitS (4864 / 16384)
  (.leaf (15840 / 16384) .product)
  (.leaf (15488 / 16384) .product))))))
  (.leaf (15488 / 16384) .product))
  (.splitZ (5120 / 16384)
  (.leaf (15488 / 16384) .product)
  (.splitR (9216 / 16384)
  (.splitS (5632 / 16384)
  (.leaf (15456 / 16384) .product)
  (.splitZ (5632 / 16384)
  (.leaf (15456 / 16384) .product)
  (.splitR (8704 / 16384)
  (.leaf (15040 / 16384) .product)
  (.splitS (5888 / 16384)
  (.leaf (15088 / 16384) .product)
  (.leaf (14720 / 16384) .product)))))
  (.splitS (5632 / 16384)
  (.splitZ (5632 / 16384)
  (.splitR (9728 / 16384)
  (.splitS (5376 / 16384)
  (.leaf (15480 / 16384) .product)
  (.leaf (15120 / 16384) .product))
  (.leaf (15301 / 16384) (.projection (14971 / 16384) (2347 / 16384))))
  (.leaf (15455 / 16384) (.projection (14732 / 16384) (0 / 16384))))
  (.splitZ (5632 / 16384)
  (.splitR (9728 / 16384)
  (.leaf (15120 / 16384) .product)
  (.leaf (15042 / 16384) (.projection (14971 / 16384) (3397 / 16384))))
  (.splitR (9728 / 16384)
  (.splitS (5888 / 16384)
  (.leaf (14970 / 16384) (.projection (14732 / 16384) (1718 / 16384)))
  (.leaf (14781 / 16384) (.projection (14732 / 16384) (2456 / 16384))))
  (.leaf (15273 / 16384) (.projection (14971 / 16384) (2456 / 16384)))))))))
  (.splitS (5120 / 16384)
  (.splitZ (5120 / 16384)
  (.splitR (11264 / 16384)
  (.splitS (4608 / 16384)
  (.splitZ (4608 / 16384)
  (.splitR (10752 / 16384)
  (.splitS (4352 / 16384)
  (.leaf (16168 / 16384) .product)
  (.leaf (15824 / 16384) .product))
  (.leaf (16240 / 16384) (.projection (15385 / 16384) (2112 / 16384))))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  (.splitZ (4608 / 16384)
  (.splitR (10752 / 16384)
  (.leaf (15824 / 16384) .product)
  (.leaf (15990 / 16384) (.projection (15385 / 16384) (3072 / 16384))))
  (.leaf (15787 / 16384) (.projection (15188 / 16384) (2232 / 16384)))))
  (.leaf (16371 / 16384) (.projection (15563 / 16384) (3072 / 16384))))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384))))
  (.splitZ (5120 / 16384)
  (.splitR (11264 / 16384)
  (.splitS (5632 / 16384)
  (.leaf (15383 / 16384) (.projection (15188 / 16384) (3866 / 16384)))
  (.leaf (15224 / 16384) (.projection (15188 / 16384) (4580 / 16384))))
  (.leaf (16011 / 16384) (.projection (15563 / 16384) (4580 / 16384))))
  (.leaf (15494 / 16384) (.projection (15188 / 16384) (3397 / 16384))))))
  (.splitR (10240 / 16384)
  (.splitS (5120 / 16384)
  .empty
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.leaf (14720 / 16384) .product)
  (.leaf (15455 / 16384) (.projection (14732 / 16384) (0 / 16384))))
  .empty))
  (.leaf (16426 / 16384) (.projection (15188 / 16384) (0 / 16384)))))
  (.splitZ (6144 / 16384)
  (.splitR (10240 / 16384)
  (.splitS (7168 / 16384)
  (.splitZ (5120 / 16384)
  (.leaf (15488 / 16384) .product)
  (.splitR (9216 / 16384)
  (.leaf (14720 / 16384) .product)
  (.splitS (6656 / 16384)
  (.splitZ (5632 / 16384)
  (.leaf (14784 / 16384) .product)
  (.leaf (14520 / 16384) (.projection (14732 / 16384) (3548 / 16384))))
  (.leaf (14208 / 16384) (.projection (14732 / 16384) (5017 / 16384))))))
  (.leaf (14080 / 16384) .product))
  (.leaf (14746 / 16384) (.projection (15188 / 16384) (7095 / 16384))))
  (.splitR (10240 / 16384)
  (.splitS (7168 / 16384)
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.splitS (6656 / 16384)
  (.splitZ (6656 / 16384)
  (.splitR (8704 / 16384)
  (.splitS (6400 / 16384)
  (.leaf (14664 / 16384) .product)
  (.leaf (14288 / 16384) .product))
  (.splitS (6400 / 16384)
  (.splitZ (6400 / 16384)
  (.splitR (8960 / 16384)
  (.leaf (14508 / 16384) .product)
  (.leaf (14690 / 16384) (.projection (14605 / 16384) (1792 / 16384))))
  (.leaf (14914 / 16384) (.projection (14472 / 16384) (0 / 16384))))
  (.leaf (14227 / 16384) (.projection (14472 / 16384) (2560 / 16384)))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (6656 / 16384)
  (.leaf (13984 / 16384) .product)
  (.splitR (8704 / 16384)
  (.splitS (6912 / 16384)
  (.splitZ (6912 / 16384)
  (.splitR (8448 / 16384)
  (.leaf (14060 / 16384) .product)
  (.leaf (14121 / 16384) (.projection (14333 / 16384) (1864 / 16384))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (6912 / 16384)
  (.leaf (13912 / 16384) .product)
  (.leaf (13824 / 16384) (.projection (14188 / 16384) (1899 / 16384)))))
  (.leaf (14203 / 16384) (.projection (14472 / 16384) (2661 / 16384))))))
  (.leaf (14487 / 16384) (.projection (14732 / 16384) (3693 / 16384))))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384))))
  (.splitZ (7168 / 16384)
  (.splitR (9216 / 16384)
  (.splitS (7680 / 16384)
  (.splitZ (6656 / 16384)
  (.leaf (13984 / 16384) .product)
  (.splitR (8704 / 16384)
  (.leaf (13536 / 16384) .product)
  (.leaf (13935 / 16384) (.projection (14472 / 16384) (3832 / 16384)))))
  (.leaf (13248 / 16384) .product))
  (.leaf (14130 / 16384) (.projection (14732 / 16384) (5419 / 16384))))
  (.splitR (9216 / 16384)
  (.splitS (7680 / 16384)
  (.leaf (13616 / 16384) (.projection (14188 / 16384) (2758 / 16384)))
  (.leaf (13350 / 16384) (.projection (14188 / 16384) (3966 / 16384))))
  (.leaf (14427 / 16384) (.projection (14732 / 16384) (3966 / 16384))))))
  (.leaf (15050 / 16384) (.projection (15188 / 16384) (5419 / 16384))))))
  (.leaf (16142 / 16384) (.projection (15863 / 16384) (7095 / 16384)))))))
  (.splitR (8192 / 16384)
  (.splitS (4096 / 16384)
  .empty
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.leaf (14336 / 16384) .product)
  (.splitS (6144 / 16384)
  .empty
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (13312 / 16384) .product)
  (.splitS (7168 / 16384)
  .empty
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.leaf (12800 / 16384) .product)
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  .empty)))
  .empty)))
  .empty))
  (.leaf (14335 / 16384) (.projection (14188 / 16384) (0 / 16384)))))
  (.splitZ (8192 / 16384)
  (.splitR (8192 / 16384)
  (.splitS (12288 / 16384)
  (.splitZ (4096 / 16384)
  (.leaf (18432 / 16384) .product)
  (.splitR (4096 / 16384)
  (.leaf (14336 / 16384) .product)
  (.splitS (10240 / 16384)
  (.splitZ (6144 / 16384)
  (.leaf (15360 / 16384) .product)
  (.splitR (6144 / 16384)
  (.leaf (13312 / 16384) .product)
  (.splitS (9216 / 16384)
  (.splitZ (7168 / 16384)
  (.leaf (13824 / 16384) .product)
  (.splitR (7168 / 16384)
  (.leaf (12800 / 16384) .product)
  (.splitS (8704 / 16384)
  (.splitZ (7680 / 16384)
  (.leaf (13056 / 16384) .product)
  (.splitR (7680 / 16384)
  (.leaf (12544 / 16384) .product)
  (.leaf (12733 / 16384) (.projection (13880 / 16384) (4096 / 16384)))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))))
  (.leaf (12288 / 16384) .product))
  (.splitS (12288 / 16384)
  (.splitZ (4096 / 16384)
  (.splitR (12288 / 16384)
  (.leaf (15360 / 16384) .product)
  (.leaf (15490 / 16384) (.projection (15863 / 16384) (12288 / 16384))))
  (.splitR (12288 / 16384)
  (.splitS (10240 / 16384)
  (.leaf (12522 / 16384) (.projection (14188 / 16384) (9386 / 16384)))
  (.leaf (12356 / 16384) (.projection (14188 / 16384) (11586 / 16384))))
  (.leaf (15546 / 16384) (.projection (15863 / 16384) (11586 / 16384)))))
  (.leaf (12288 / 16384) (.projection (14188 / 16384) (16384 / 16384)))))
  (.splitR (8192 / 16384)
  (.splitS (12288 / 16384)
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.splitS (10240 / 16384)
  (.splitZ (10240 / 16384)
  (.splitR (2048 / 16384)
  (.splitS (9216 / 16384)
  (.leaf (13440 / 16384) .product)
  (.leaf (11520 / 16384) .product))
  (.splitS (9216 / 16384)
  (.leaf (12544 / 16384) .product)
  (.splitZ (9216 / 16384)
  (.leaf (12544 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (9728 / 16384)
  (.leaf (12064 / 16384) .product)
  (.leaf (11136 / 16384) .product))
  (.splitS (9728 / 16384)
  (.leaf (11648 / 16384) .product)
  (.leaf (10752 / 16384) .product))))))
  (.leaf (10752 / 16384) .product))
  (.splitZ (10240 / 16384)
  (.leaf (10752 / 16384) .product)
  (.splitR (2048 / 16384)
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (1024 / 16384)
  (.leaf (9920 / 16384) .product)
  (.splitS (10752 / 16384)
  (.leaf (10560 / 16384) .product)
  (.leaf (9600 / 16384) .product)))
  (.leaf (9600 / 16384) .product))
  (.splitZ (11264 / 16384)
  (.leaf (9600 / 16384) .product)
  (.splitR (1024 / 16384)
  (.splitS (11776 / 16384)
  (.leaf (8928 / 16384) .product)
  (.leaf (7936 / 16384) .product))
  (.splitS (11776 / 16384)
  (.leaf (8640 / 16384) .product)
  (.leaf (7680 / 16384) .product)))))
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (3072 / 16384)
  (.splitS (10752 / 16384)
  (.leaf (10208 / 16384) .product)
  (.leaf (9280 / 16384) .product))
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (3584 / 16384)
  (.leaf (10032 / 16384) .product)
  (.splitS (10496 / 16384)
  (.leaf (10304 / 16384) .product)
  (.leaf (9856 / 16384) .product)))
  (.leaf (9856 / 16384) .product))
  (.splitZ (10752 / 16384)
  (.leaf (9856 / 16384) .product)
  (.splitR (3584 / 16384)
  (.splitS (11008 / 16384)
  (.leaf (9576 / 16384) .product)
  (.leaf (9120 / 16384) .product))
  (.splitS (11008 / 16384)
  (.leaf (9408 / 16384) .product)
  (.leaf (8960 / 16384) .product))))))
  (.leaf (8960 / 16384) .product))
  (.splitZ (11264 / 16384)
  (.leaf (8960 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (2560 / 16384)
  (.splitS (11520 / 16384)
  (.leaf (8968 / 16384) .product)
  (.leaf (8496 / 16384) .product))
  (.splitS (11520 / 16384)
  (.leaf (8816 / 16384) .product)
  (.leaf (8352 / 16384) .product)))
  (.leaf (8352 / 16384) .product))
  (.splitZ (11776 / 16384)
  (.leaf (8352 / 16384) .product)
  (.splitR (2560 / 16384)
  (.splitS (12032 / 16384)
  (.leaf (8024 / 16384) .product)
  (.leaf (7552 / 16384) .product))
  (.splitS (12032 / 16384)
  (.leaf (7888 / 16384) .product)
  (.leaf (7424 / 16384) .product)))))
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (3584 / 16384)
  (.splitS (11520 / 16384)
  (.leaf (8664 / 16384) .product)
  (.leaf (8208 / 16384) .product))
  (.splitS (11520 / 16384)
  (.splitZ (11520 / 16384)
  (.splitR (3840 / 16384)
  (.leaf (8588 / 16384) .product)
  (.splitS (11392 / 16384)
  (.leaf (8736 / 16384) .product)
  (.leaf (8512 / 16384) .product)))
  (.leaf (8512 / 16384) .product))
  (.splitZ (11520 / 16384)
  (.leaf (8512 / 16384) .product)
  (.splitR (3840 / 16384)
  (.leaf (8136 / 16384) .product)
  (.splitS (11648 / 16384)
  (.leaf (8288 / 16384) .product)
  (.leaf (8064 / 16384) .product))))))
  (.leaf (8064 / 16384) .product))
  (.splitZ (11776 / 16384)
  (.leaf (8064 / 16384) .product)
  (.splitR (3584 / 16384)
  (.splitS (12032 / 16384)
  (.leaf (7752 / 16384) .product)
  (.leaf (7296 / 16384) .product))
  (.splitS (12032 / 16384)
  (.leaf (7616 / 16384) .product)
  (.leaf (7168 / 16384) .defect)))))))))))
  (.splitS (10240 / 16384)
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.splitS (9216 / 16384)
  (.splitZ (9216 / 16384)
  (.splitR (5120 / 16384)
  (.splitS (8704 / 16384)
  (.leaf (12960 / 16384) .product)
  (.leaf (12096 / 16384) .product))
  (.splitS (8704 / 16384)
  (.leaf (12480 / 16384) .product)
  (.splitZ (8704 / 16384)
  (.leaf (12480 / 16384) .product)
  (.splitR (5632 / 16384)
  (.leaf (11872 / 16384) .product)
  (.splitS (8960 / 16384)
  (.leaf (12064 / 16384) .product)
  (.leaf (11648 / 16384) .product))))))
  (.leaf (11648 / 16384) .product))
  (.splitZ (9216 / 16384)
  (.leaf (11648 / 16384) .product)
  (.splitR (5120 / 16384)
  (.splitS (9728 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitZ (9728 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitR (4608 / 16384)
  (.splitS (9984 / 16384)
  (.leaf (11000 / 16384) .product)
  (.leaf (10560 / 16384) .product))
  (.splitS (9984 / 16384)
  (.leaf (10800 / 16384) .product)
  (.leaf (10368 / 16384) .product)))))
  (.splitS (9728 / 16384)
  (.splitZ (9728 / 16384)
  (.splitR (5632 / 16384)
  (.splitS (9472 / 16384)
  (.leaf (11448 / 16384) .product)
  (.leaf (11024 / 16384) .product))
  (.splitS (9472 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitZ (9472 / 16384)
  (.leaf (11232 / 16384) .product)
  (.splitR (5888 / 16384)
  (.leaf (10920 / 16384) .product)
  (.splitS (9600 / 16384)
  (.leaf (11024 / 16384) .product)
  (.leaf (10816 / 16384) .product))))))
  (.leaf (10816 / 16384) .product))
  (.splitZ (9728 / 16384)
  (.leaf (10816 / 16384) .product)
  (.splitR (5632 / 16384)
  (.splitS (9984 / 16384)
  (.leaf (10600 / 16384) .product)
  (.splitZ (9984 / 16384)
  (.leaf (10600 / 16384) .product)
  (.splitR (5376 / 16384)
  (.leaf (10272 / 16384) .product)
  (.splitS (10112 / 16384)
  (.leaf (10388 / 16384) .product)
  (.leaf (10176 / 16384) .product)))))
  (.splitS (9984 / 16384)
  (.splitZ (9984 / 16384)
  (.splitR (5888 / 16384)
  (.splitS (9856 / 16384)
  (.leaf (10710 / 16384) .product)
  (.leaf (10500 / 16384) .product))
  (.leaf (10746 / 16384) (.projection (12580 / 16384) (2247 / 16384))))
  (.leaf (10882 / 16384) (.projection (12362 / 16384) (0 / 16384))))
  (.splitZ (9984 / 16384)
  (.leaf (10400 / 16384) .product)
  (.leaf (10362 / 16384) (.projection (12362 / 16384) (2276 / 16384)))))))))))
  (.splitS (9216 / 16384)
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (8704 / 16384)
  (.splitZ (8704 / 16384)
  (.splitR (6656 / 16384)
  (.splitS (8448 / 16384)
  (.leaf (12648 / 16384) .product)
  (.leaf (12240 / 16384) .product))
  (.splitS (8448 / 16384)
  (.leaf (12400 / 16384) .product)
  (.splitZ (8448 / 16384)
  (.leaf (12400 / 16384) .product)
  (.splitR (6912 / 16384)
  (.leaf (12120 / 16384) .product)
  (.leaf (12200 / 16384) (.projection (13368 / 16384) (2096 / 16384)))))))
  (.leaf (12000 / 16384) .product))
  (.splitZ (8704 / 16384)
  (.leaf (12000 / 16384) .product)
  (.splitR (6656 / 16384)
  (.splitS (8960 / 16384)
  (.leaf (11832 / 16384) .product)
  (.splitZ (8960 / 16384)
  (.leaf (11832 / 16384) .product)
  (.splitR (6400 / 16384)
  (.leaf (11536 / 16384) .product)
  (.splitS (9088 / 16384)
  (.leaf (11638 / 16384) (.projection (12990 / 16384) (1520 / 16384)))
  (.leaf (11493 / 16384) (.projection (12990 / 16384) (2158 / 16384)))))))
  (.splitS (8960 / 16384)
  (.leaf (11851 / 16384) (.projection (13183 / 16384) (2127 / 16384)))
  (.leaf (11656 / 16384) (.projection (13183 / 16384) (3030 / 16384)))))))
  (.splitS (8704 / 16384)
  (.splitZ (8704 / 16384)
  (.splitR (7680 / 16384)
  (.splitS (8448 / 16384)
  (.leaf (12541 / 16384) (.projection (13546 / 16384) (2064 / 16384)))
  (.leaf (12343 / 16384) (.projection (13546 / 16384) (2942 / 16384))))
  (.leaf (12977 / 16384) (.projection (13880 / 16384) (2942 / 16384))))
  (.leaf (13066 / 16384) (.projection (13546 / 16384) (0 / 16384))))
  (.leaf (12084 / 16384) (.projection (13546 / 16384) (4223 / 16384)))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.splitZ (9216 / 16384)
  (.splitR (7168 / 16384)
  (.splitS (9728 / 16384)
  (.splitZ (8704 / 16384)
  (.leaf (12000 / 16384) .product)
  (.splitR (6656 / 16384)
  (.leaf (11424 / 16384) .product)
  (.leaf (11402 / 16384) (.projection (13183 / 16384) (4345 / 16384)))))
  (.leaf (11200 / 16384) .product))
  (.leaf (11757 / 16384) (.projection (13546 / 16384) (6144 / 16384))))
  (.splitR (7168 / 16384)
  (.splitS (9728 / 16384)
  (.splitZ (9728 / 16384)
  (.splitR (6656 / 16384)
  (.splitS (9472 / 16384)
  (.splitZ (9472 / 16384)
  (.splitR (6400 / 16384)
  (.splitS (9344 / 16384)
  (.leaf (11330 / 16384) .product)
  (.leaf (11127 / 16384) (.projection (12789 / 16384) (2188 / 16384))))
  (.leaf (11486 / 16384) (.projection (12990 / 16384) (2188 / 16384))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.leaf (10936 / 16384) (.projection (12789 / 16384) (3115 / 16384))))
  (.leaf (11639 / 16384) (.projection (13183 / 16384) (3115 / 16384))))
  (.leaf (11647 / 16384) (.projection (12789 / 16384) (0 / 16384))))
  (.leaf (10689 / 16384) (.projection (12789 / 16384) (4464 / 16384))))
  (.leaf (12039 / 16384) (.projection (13546 / 16384) (4464 / 16384)))))))
  (.leaf (9984 / 16384) .defect))
  (.splitZ (10240 / 16384)
  (.splitR (6144 / 16384)
  (.leaf (9984 / 16384) .product)
  (.leaf (10118 / 16384) (.projection (12789 / 16384) (9159 / 16384))))
  (.splitR (6144 / 16384)
  (.splitS (11264 / 16384)
  (.splitZ (11264 / 16384)
  (.splitR (5120 / 16384)
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (4608 / 16384)
  (.splitS (10496 / 16384)
  (.leaf (10120 / 16384) .product)
  (.leaf (9680 / 16384) .product))
  (.splitS (10496 / 16384)
  (.leaf (9936 / 16384) .product)
  (.splitZ (10496 / 16384)
  (.leaf (9936 / 16384) .product)
  (.splitR (4864 / 16384)
  (.leaf (9592 / 16384) .product)
  (.splitS (10624 / 16384)
  (.leaf (9720 / 16384) .product)
  (.leaf (9504 / 16384) .product))))))
  (.leaf (9504 / 16384) .product))
  (.splitZ (10752 / 16384)
  (.leaf (9504 / 16384) .product)
  (.splitR (4608 / 16384)
  (.splitS (11008 / 16384)
  (.leaf (9240 / 16384) .product)
  (.splitZ (11008 / 16384)
  (.leaf (9240 / 16384) .product)
  (.splitR (4352 / 16384)
  (.leaf (8880 / 16384) .product)
  (.splitS (11136 / 16384)
  (.leaf (9020 / 16384) .product)
  (.leaf (8800 / 16384) .product)))))
  (.splitS (11008 / 16384)
  (.splitZ (11008 / 16384)
  (.splitR (4864 / 16384)
  (.splitS (10880 / 16384)
  (.leaf (9374 / 16384) .product)
  (.leaf (9156 / 16384) .product))
  (.splitS (10880 / 16384)
  (.leaf (9298 / 16384) (.projection (11650 / 16384) (1664 / 16384)))
  (.leaf (9161 / 16384) (.projection (11650 / 16384) (2361 / 16384)))))
  (.leaf (9239 / 16384) (.projection (11391 / 16384) (0 / 16384))))
  (.splitZ (11008 / 16384)
  (.leaf (9072 / 16384) .product)
  (.splitR (4864 / 16384)
  (.splitS (11136 / 16384)
  (.leaf (8938 / 16384) .product)
  (.leaf (8744 / 16384) (.projection (11391 / 16384) (2388 / 16384))))
  (.leaf (9156 / 16384) (.projection (11650 / 16384) (2388 / 16384)))))))))
  (.splitS (10752 / 16384)
  (.splitZ (10752 / 16384)
  (.splitR (5632 / 16384)
  (.splitS (10496 / 16384)
  (.splitZ (10496 / 16384)
  (.splitR (5376 / 16384)
  (.splitS (10368 / 16384)
  (.leaf (10058 / 16384) .product)
  (.leaf (9844 / 16384) .product))
  (.leaf (9971 / 16384) (.projection (12135 / 16384) (2304 / 16384))))
  (.leaf (10079 / 16384) (.projection (11897 / 16384) (0 / 16384))))
  (.splitZ (10496 / 16384)
  (.leaf (9752 / 16384) .product)
  (.leaf (9570 / 16384) (.projection (11897 / 16384) (2333 / 16384)))))
  (.leaf (10167 / 16384) (.projection (12362 / 16384) (3279 / 16384))))
  (.leaf (10079 / 16384) (.projection (11897 / 16384) (0 / 16384))))
  (.splitZ (10752 / 16384)
  (.splitR (5632 / 16384)
  (.leaf (9328 / 16384) .product)
  (.leaf (9926 / 16384) (.projection (12362 / 16384) (4693 / 16384))))
  (.leaf (9381 / 16384) (.projection (11897 / 16384) (3358 / 16384))))))
  (.leaf (8640 / 16384) .defect))
  (.splitZ (11264 / 16384)
  (.splitR (5120 / 16384)
  (.leaf (8640 / 16384) .product)
  (.leaf (8905 / 16384) (.projection (11897 / 16384) (6793 / 16384))))
  (.splitR (5120 / 16384)
  (.splitS (11776 / 16384)
  (.splitZ (11776 / 16384)
  (.splitR (4608 / 16384)
  (.splitS (11520 / 16384)
  (.splitZ (11520 / 16384)
  (.splitR (4352 / 16384)
  (.splitS (11392 / 16384)
  (.leaf (8658 / 16384) .product)
  (.leaf (8436 / 16384) .product))
  (.splitS (11392 / 16384)
  (.leaf (8580 / 16384) .product)
  (.leaf (8360 / 16384) .product)))
  (.leaf (8362 / 16384) (.projection (10836 / 16384) (0 / 16384))))
  (.splitZ (11520 / 16384)
  (.leaf (8360 / 16384) .product)
  (.splitR (4352 / 16384)
  (.splitS (11648 / 16384)
  (.leaf (8214 / 16384) .product)
  (.leaf (7992 / 16384) .product))
  (.leaf (8313 / 16384) (.projection (11120 / 16384) (2443 / 16384))))))
  (.leaf (8563 / 16384) (.projection (11391 / 16384) (3435 / 16384))))
  (.leaf (8362 / 16384) (.projection (10836 / 16384) (0 / 16384))))
  (.splitZ (11776 / 16384)
  (.leaf (7776 / 16384) .product)
  (.leaf (7713 / 16384) (.projection (10836 / 16384) (3511 / 16384)))))
  (.leaf (9136 / 16384) (.projection (11897 / 16384) (4911 / 16384))))))
  (.leaf (10349 / 16384) (.projection (12789 / 16384) (6793 / 16384)))))))
  (.leaf (7168 / 16384) .defect))
  (.splitZ (12288 / 16384)
  (.splitR (4096 / 16384)
  (.leaf (7168 / 16384) .product)
  (.leaf (7168 / 16384) (.projection (10836 / 16384) (14189 / 16384))))
  (.splitR (4096 / 16384)
  (.splitS (14336 / 16384)
  (.splitZ (14336 / 16384)
  (.splitR (2048 / 16384)
  (.splitS (13312 / 16384)
  (.splitZ (13312 / 16384)
  (.splitR (1024 / 16384)
  (.splitS (12800 / 16384)
  (.leaf (6944 / 16384) .product)
  (.leaf (5952 / 16384) .product))
  (.splitS (12800 / 16384)
  (.leaf (6720 / 16384) .product)
  (.leaf (5760 / 16384) .product)))
  (.leaf (5760 / 16384) .product))
  (.splitZ (13312 / 16384)
  (.leaf (5760 / 16384) .product)
  (.splitR (1024 / 16384)
  (.splitS (13824 / 16384)
  (.leaf (4960 / 16384) .product)
  (.leaf (3968 / 16384) .product))
  (.splitS (13824 / 16384)
  (.leaf (4800 / 16384) .product)
  (.splitZ (13824 / 16384)
  (.leaf (4800 / 16384) .product)
  (.splitR (1536 / 16384)
  (.splitS (14080 / 16384)
  (.leaf (4392 / 16384) .product)
  (.leaf (3904 / 16384) .product))
  (.splitS (14080 / 16384)
  (.leaf (4320 / 16384) .product)
  (.leaf (3840 / 16384) .defect))))))))
  (.splitS (13312 / 16384)
  (.splitZ (13312 / 16384)
  (.splitR (3072 / 16384)
  (.splitS (12800 / 16384)
  (.splitZ (12800 / 16384)
  (.splitR (2560 / 16384)
  (.leaf (6608 / 16384) .product)
  (.splitS (12544 / 16384)
  (.leaf (6960 / 16384) .product)
  (.leaf (6496 / 16384) .product)))
  (.leaf (6496 / 16384) .product))
  (.splitZ (12800 / 16384)
  (.leaf (6496 / 16384) .product)
  (.splitR (2560 / 16384)
  (.leaf (5664 / 16384) .product)
  (.splitS (13056 / 16384)
  (.leaf (6032 / 16384) .product)
  (.leaf (5568 / 16384) .defect)))))
  (.splitS (12800 / 16384)
  (.splitZ (12800 / 16384)
  (.splitR (3584 / 16384)
  (.splitS (12544 / 16384)
  (.leaf (6840 / 16384) .product)
  (.leaf (6384 / 16384) .defect))
  (.leaf (6832 / 16384) (.projection (10227 / 16384) (3584 / 16384))))
  (.leaf (6495 / 16384) (.projection (9551 / 16384) (0 / 16384))))
  (.leaf (5767 / 16384) (.projection (9551 / 16384) (5120 / 16384)))))
  (.leaf (5568 / 16384) .defect))
  (.splitZ (13312 / 16384)
  (.leaf (5376 / 16384) .product)
  (.splitR (3072 / 16384)
  (.splitS (13824 / 16384)
  (.splitZ (13824 / 16384)
  (.splitR (2560 / 16384)
  (.splitS (13568 / 16384)
  (.leaf (5192 / 16384) .product)
  (.leaf (4720 / 16384) .defect))
  (.leaf (4980 / 16384) (.projection (8793 / 16384) (3728 / 16384))))
  (.leaf (4720 / 16384) .defect))
  (.splitZ (13824 / 16384)
  (.leaf (4640 / 16384) .product)
  (.leaf (4013 / 16384) (.projection (7931 / 16384) (3798 / 16384)))))
  (.leaf (5750 / 16384) (.projection (9551 / 16384) (5321 / 16384)))))))
  (.leaf (3840 / 16384) .defect))
  (.splitZ (14336 / 16384)
  (.leaf (3584 / 16384) .product)
  (.splitR (2048 / 16384)
  (.splitS (15360 / 16384)
  (.splitZ (15360 / 16384)
  (.splitR (1024 / 16384)
  (.splitS (14848 / 16384)
  (.splitZ (14848 / 16384)
  (.splitR (512 / 16384)
  (.splitS (14592 / 16384)
  (.leaf (3528 / 16384) .product)
  (.leaf (3024 / 16384) .product))
  (.splitS (14592 / 16384)
  (.leaf (3472 / 16384) .product)
  (.leaf (2976 / 16384) .product)))
  (.leaf (2976 / 16384) .product))
  (.leaf (2640 / 16384) .concentration))
  (.splitS (14848 / 16384)
  (.splitZ (14848 / 16384)
  (.splitR (1536 / 16384)
  (.splitS (14592 / 16384)
  (.leaf (3416 / 16384) .product)
  (.leaf (2928 / 16384) .defect))
  (.splitS (14592 / 16384)
  (.leaf (3388 / 16384) .defect)
  (.leaf (3023 / 16384) (.projection (6926 / 16384) (3866 / 16384)))))
  (.leaf (2928 / 16384) .defect))
  (.leaf (2640 / 16384) .concentration)))
  (.leaf (2640 / 16384) .concentration))
  (.leaf (2460 / 16384) .concentration))
  (.leaf (3840 / 16384) (.projection (7931 / 16384) (7932 / 16384))))))
  (.leaf (7168 / 16384) (.projection (10836 / 16384) (10837 / 16384))))))
  (.splitS (12288 / 16384)
  (.leaf (12545 / 16384) (.projection (14188 / 16384) (9159 / 16384)))
  (.leaf (12288 / 16384) (.projection (14188 / 16384) (14189 / 16384)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem planeCertificate_valid : check rootBox planeCertificate = true := by
  decide +kernel

theorem geometry_energy {s z r μ : ℝ} (g : Geometry s z r μ) :
    1 - (1 - 2515 / 100000) * s ^ 2 ≤ energy μ := by
  have hrange : rootBox.contains s z r := by
    have hz₁ := g.hzs.trans g.hs₁
    norm_num [rootBox, Box.contains]
    exact ⟨⟨g.hs, g.hs₁⟩, ⟨g.hz, hz₁⟩, g.hr, g.hr₁⟩
  convert check_sound g planeCertificate rootBox hrange planeCertificate_valid using 1 <;> ring

end FrameSevenBoxes

/-! A finite algebraic moment bound for the planar frame exponent 16/9. -/


open scoped BigOperators
namespace FrameSeven

private def polyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

private def polyLower : List ℤ → ℤ
  | [] => 0
  | a :: p => a + min 0 (polyLower p)

private theorem lower_sound (p : List ℤ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (polyLower p : ℝ) ≤ polyEval p x := by
  induction p with
  | nil => simp [polyLower,polyEval]
  | cons a p ih =>
    simp only [polyLower, polyEval, Int.cast_add, Int.cast_min, Int.cast_zero, add_le_add_iff_left]
    rcases le_total 0 (polyLower p : ℝ) with h | h
    · rw [min_eq_left h]
      exact mul_nonneg h0 (le_trans h ih)
    · rw [min_eq_right h]
      exact le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h)] :
        (polyLower p : ℝ) ≤ x*(polyLower p : ℝ)) (mul_le_mul_of_nonneg_left ih h0)

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: polyAdd p q

private theorem eval_add (p q : List ℤ) (x : ℝ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd,polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd,polyEval]
    | cons b q =>
      simp only [polyAdd,polyEval,Int.cast_add,ih]
      ring

private theorem eval_scale (p : List ℤ) (a : ℤ) (x : ℝ) :
    polyEval (p.map (a*·)) x = a*polyEval p x := by
  induction p with
  | nil => simp [polyEval]
  | cons b p ih =>
    simp only [List.map_cons, polyEval, Int.cast_mul, ih]
    ring

private def polyConst (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: p => (a+b) :: p

private theorem eval_const (a : ℤ) (p : List ℤ) (x : ℝ) :
    polyEval (polyConst a p) x = a + polyEval p x := by
  cases p <;> simp [polyConst,polyEval,add_assoc]

/-- In the shifted coordinates, x ranges from zero to one. The first
component clears every power of the positive denominator. -/
private def affineShift (d i : ℤ) : List ℤ → ℤ × List ℤ
  | [] => (1,[])
  | a :: p =>
    let s := affineShift d i p
    (d*s.1, polyConst (a*d*s.1) (polyAdd (s.2.map (i*·)) (0::s.2)))

private theorem shift_positive (d i : ℤ) (hd : 0<d) (p : List ℤ) :
    0 < (affineShift d i p).1 := by
  induction p with
  | nil => change (0:ℤ)<1; decide
  | cons a p ih => exact mul_pos hd ih

private theorem eval_shift (d i : ℤ) (hd : 0<d) (p : List ℤ) (x : ℝ) :
    polyEval (affineShift d i p).2 x = ((affineShift d i p).1 : ℝ) *
      polyEval p (((i:ℝ)+x)/d) := by
  have hd' : (d:ℝ) ≠ 0 := (show (0:ℝ)<d by exact_mod_cast hd).ne'
  induction p with
  | nil => simp [affineShift,polyEval]
  | cons a p ih =>
    simp only [affineShift,eval_const,eval_add,eval_scale,polyEval,
      Int.cast_mul,Int.cast_zero,zero_add,ih]
    field_simp [hd']

private theorem piece (p : List ℤ) (d i : ℤ) (hd : 0<d)
    (hcheck : 0 ≤ polyLower (affineShift d i p).2) (x : ℝ)
    (hl : (i:ℝ) ≤ d*x) (hu : d*x ≤ (i:ℝ)+1) : 0 ≤ polyEval p x := by
  let w := (d:ℝ)*x-i
  have h0 : 0 ≤ w := sub_nonneg.mpr hl
  have h1 : w ≤ 1 := by dsimp [w]; linarith
  have hb := lower_sound (affineShift d i p).2 h0 h1
  have hlo : (0:ℝ) ≤ polyLower (affineShift d i p).2 := by exact_mod_cast hcheck
  have hv := le_trans hlo hb
  rw [eval_shift d i hd] at hv
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hx : ((i:ℝ)+w)/d=x := by dsimp [w]; field_simp [hd'.ne']; ring
  rw [hx] at hv
  have hpos : (0:ℝ) < (affineShift d i p).1 := by exact_mod_cast shift_positive d i hd p
  exact nonneg_of_mul_nonneg_right hv hpos

private def coefficients : List ℤ := [200000,-66756,-66756,-66756,-66756,-66756,-66756,-66756,-66756,-66756,123136,123136,123136,123136,123136,123136,123136,123136,123136,-139632,-139632,-139632,-139632,-139632,-139632,-139632,-139632,-139632,64608,64608,64608,64608,64608,64608,64608,64608,64608]

private theorem polynomial_positive (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ polyEval coefficients x := by
  by_cases h2 : x ≤ (1:ℝ)/2
  · apply piece coefficients 2 0 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h3 : x ≤ (3:ℝ)/4
  · apply piece coefficients 4 2 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h4 : x ≤ (13:ℝ)/16
  · apply piece coefficients 16 12 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h5 : x ≤ (27:ℝ)/32
  · apply piece coefficients 32 26 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h6 : x ≤ (55:ℝ)/64
  · apply piece coefficients 64 54 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h7 : x ≤ (56:ℝ)/64
  · apply piece coefficients 64 55 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h8 : x ≤ (113:ℝ)/128
  · apply piece coefficients 128 112 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h9 : x ≤ (114:ℝ)/128
  · apply piece coefficients 128 113 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h10 : x ≤ (115:ℝ)/128
  · apply piece coefficients 128 114 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h11 : x ≤ (116:ℝ)/128
  · apply piece coefficients 128 115 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h12 : x ≤ (117:ℝ)/128
  · apply piece coefficients 128 116 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h13 : x ≤ (118:ℝ)/128
  · apply piece coefficients 128 117 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  by_cases h14 : x ≤ (60:ℝ)/64
  · apply piece coefficients 64 59 (by decide) (by decide +kernel) x <;> norm_num <;> linarith
  apply piece coefficients 16 15 (by decide) (by decide +kernel) x <;> norm_num <;> linarith

/-- Scalar polynomial minorant at the exponent 16/9 in squared inner products. -/
theorem scalar_gain (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    8005*(1-(2*t-1)^2) + 2670*(2*t-1)^2*(1-(2*t-1)^2)
    + 1976*((2*t-1)^3-(2*t-1)) + 2019*((2*t-1)^5-(2*t-1)) ≤
      200000*(t^(8/9:ℝ)-t) := by
  let u := t^(1/9:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg ht _
  have h9 : u^9=t := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h8 : u^8=t^(8/9:ℝ) := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hu1 : u ≤ 1 := by
    by_contra! h
    have h' : (1:ℝ)^9 < u^9 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    rw [h9] at h'
    norm_num at h'
    linarith only [h',ht1]
  have hpoly := polynomial_positive u hu hu1
  rw [← h8, ← h9]
  apply sub_nonneg.mp
  calc
    0 ≤ u^8*(1-u)*polyEval coefficients u :=
      mul_nonneg (mul_nonneg (pow_nonneg hu _) (sub_nonneg.mpr hu1)) hpoly
    _ = _ := by norm_num [coefficients,polyEval]; ring

def gram {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i*a j+b i*b j

noncomputable def gain (d : ℝ) : ℝ := ((1+d)/2)^(8/9:ℝ)-(1+d)/2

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

private theorem gram_fifth {n : ℕ} (a b : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (gram a b i j)^5 := by
  have h (i j : Fin n) : (gram a b i j)^5 =
      (a i)^5*(a j)^5+5*((a i^4*b i)*(a j^4*b j))+
      10*((a i^3*b i^2)*(a j^3*b j^2))+10*((a i^2*b i^3)*(a j^2*b j^3))+
      5*((a i*b i^4)*(a j*b j^4))+(b i)^5*(b j)^5 := by unfold gram; ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, (a i)^5), sq_nonneg (∑ i, (a i)^4*b i),
    sq_nonneg (∑ i, (a i)^3*(b i)^2), sq_nonneg (∑ i, (a i)^2*(b i)^3),
    sq_nonneg (∑ i, a i*(b i)^4), sq_nonneg (∑ i, (b i)^5)]

/-- The first two even moments control the energy correction for N unit
vectors at p=16/9. The constants are integers scaled by 100000. -/
theorem seven_moment {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i, (a i)^2+(b i)^2=1) :
    8005*(∑ i, ∑ j, (1-(gram a b i j)^2))+
    2670*(∑ i, ∑ j, (gram a b i j)^2*(1-(gram a b i j)^2))-
    2513*(∑ i, ∑ j, gram a b i j) ≤ 200000*(∑ i, ∑ j, gain (gram a b i j)) := by
  have hp (i j : Fin n) :
      8005*(1-(gram a b i j)^2)+2670*((gram a b i j)^2*(1-(gram a b i j)^2))+
      1976*((gram a b i j)^3-gram a b i j)+2019*((gram a b i j)^5-gram a b i j) ≤
      200000*gain (gram a b i j) := by
    let d := gram a b i j
    have ha := abs_le.mp (gram_abs a b h i j)
    have ht : 0≤(1+d)/2 := by dsimp [d]; linarith only [ha.1]
    have ht1 : (1+d)/2≤1 := by dsimp [d]; linarith only [ha.2]
    have hs := scalar_gain ((1+d)/2) ht ht1
    rw [show 2*((1+d)/2)-1=d by ring] at hs
    simpa only [d,gain,mul_assoc] using hs
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => hp i j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh ⊢
  linarith only [hh,gram_cubic a b h,gram_fifth a b]


/-- A unit rotation simultaneously diagonalizes a planar symmetric matrix and
places the greater diagonal coefficient on the first axis. -/
private theorem principal_pair (A B : ℝ) :
    ∃ c t : ℝ, c^2+t^2=1 ∧ (c^2-t^2)*B-2*c*t*A=0 ∧
      0 ≤ (c^2-t^2)*A+2*c*t*B := by
  by_cases hb : B=0
  · subst B
    by_cases ha : 0 ≤ A
    · exact ⟨1,0,by norm_num,by ring,by simpa using ha⟩
    · exact ⟨0,1,by norm_num,by ring,by simpa using (le_of_not_ge ha)⟩
  let R := Real.sqrt (A^2+B^2)
  let u := R+A
  let W := Real.sqrt (u^2+B^2)
  have hr : R^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hb2 : 0 < B^2 := sq_pos_of_ne_zero hb
  have hu : 0 ≤ u := by
    have hr' : -A ≤ R := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg B])
    dsimp [u]; linarith only [hr']
  have hw : 0 < W := Real.sqrt_pos.2 (by linarith only [sq_nonneg u,hb2])
  have hw2 : W^2=u^2+B^2 := Real.sq_sqrt (by positivity)
  have hsub : u^2-B^2=2*A*u := by dsimp [u]; nlinarith only [hr]
  refine ⟨u/W,B/W,?_,?_,?_⟩
  · field_simp [hw.ne']; nlinarith only [hw2]
  · have hh : (u^2-B^2)*B-2*u*B*A=0 := by rw [hsub]; ring
    field_simp [hw.ne']; nlinarith only [hh]
  · have hh : 0 ≤ (u^2-B^2)*A+2*u*B*B := by
      rw [hsub]
      nlinarith only [mul_nonneg hu (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    calc
      0 ≤ ((u^2-B^2)*A+2*u*B*B)/W^2 := div_nonneg hh (sq_nonneg _)
      _ = _ := by field_simp [hw.ne']

theorem exists_principal_coordinates {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ i, (a i)^2+(b i)^2=1) :
    ∃ x y : Fin n → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
      (∀ i j, gram x y i j=gram a b i j) ∧
      (∑ i, x i*y i)=0 ∧ (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := by
  let A := (∑ i, (a i)^2) - ∑ i, (b i)^2
  let B := 2*∑ i, a i*b i
  obtain ⟨c,t,hct,hcross,hdiag⟩ := principal_pair A B
  let x (i : Fin n) := c*a i+t*b i
  let y (i : Fin n) := c*b i-t*a i
  have hg (i j : Fin n) : gram x y i j=gram a b i j := by
    calc
      _ = (c^2+t^2)*gram a b i j := by dsimp [gram,x,y]; ring
      _ = _ := by rw [hct,one_mul]
  refine ⟨x,y,?_,hg,?_,?_⟩
  · intro i
    simpa only [gram, ← sq] using (hg i i).trans (by simpa only [gram, ← sq] using h i)
  · have refl (i : Fin n) : 2*(x i*y i) =
        (2*(c^2-t^2))*(a i*b i) - (2*c*t)*((a i)^2-(b i)^2) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hcross
    nlinarith only [he,hcross]
  · have refl (i : Fin n) : (x i)^2-(y i)^2 =
        (c^2-t^2)*((a i)^2-(b i)^2) + (4*c*t)*(a i*b i) := by
      dsimp [x,y]; ring
    have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => refl i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at he
    dsimp [A,B] at hdiag
    nlinarith only [he,hdiag]


theorem principal_energy (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (hc : (∑ i, x i*y i)=0) (hminor : (∑ i,(y i)^2) ≤ ∑ i,(x i)^2) :
    let μ := ∑ i,(y i)^2
    let S2 := (∑ i,x i)^2+(∑ i,y i)^2
    0 ≤ μ ∧ μ ≤ 7/2 ∧
      2*μ*(7-μ)*(8005+2670*max 0 (1-2*μ))-2515*S2 ≤
      200000*(∑ i,∑ j,gain (gram x y i j)) := by
  intro μ S2
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have tr : (∑ i,(x i)^2)+μ=7 := by
    have hh := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => h i
    simpa [μ, Finset.sum_add_distrib] using hh
  refine ⟨hμ,by dsimp [μ] at *; linarith only [tr,hminor],?_⟩
  have h1 : (∑ i, ∑ j, gram x y i j)=S2 := by
    simp only [gram,S2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have he (i j : Fin 7) : (gram x y i j)^2 =
      (x i)^2*(x j)^2 + 2*((x i*y i)*(x j*y j)) + (y i)^2*(y j)^2 := by
    unfold gram; ring
  have hB : (∑ i,∑ j, (1-(gram x y i j)^2))=2*μ*(7-μ) := by
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,hc]
    rw [show (∑ i,(x i)^2)=7-μ by linarith only [tr]]
    change 7*(7*(1:ℝ)) - _ = _
    dsimp [μ]; ring
  have hi (i j : Fin 7) : (gram x y i j)^2+(x i*y j-x j*y i)^2=1 := by
    calc
      _ = ((x i)^2+(y i)^2)*((x j)^2+(y j)^2) := by unfold gram; ring
      _ = _ := by simp [h]
  have hd (i j : Fin 7) : 1-(gram x y i j)^2 ≤ 2*μ := by
    by_cases hij : i=j
    · subst j
      have hh := hi i i
      nlinarith only [hh,hμ]
    · have hp : (y i)^2+(y j)^2 ≤ μ := by
        calc
          _ = ∑ k ∈ ({i,j} : Finset (Fin 7)), (y k)^2 := by simp [hij]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun k _ _ => sq_nonneg _)
      have hxi : (x i)^2 ≤ 1 := by linarith only [h i,sq_nonneg (y i)]
      have hxj : (x j)^2 ≤ 1 := by linarith only [h j,sq_nonneg (y j)]
      nlinarith only [hi i j, hp, sq_nonneg (x i*y j+x j*y i),
        mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg (y j)),
        mul_nonneg (sub_nonneg.mpr hxj) (sq_nonneg (y i))]
  have point (i j : Fin 7) :
      max 0 (1-2*μ)*(1-(gram x y i j)^2) ≤ (gram x y i j)^2*(1-(gram x y i j)^2) := by
    apply mul_le_mul_of_nonneg_right (max_le (sq_nonneg _) (by linarith only [hd i j]))
    nlinarith only [hi i j,sq_nonneg (x i*y j-x j*y i)]
  have hb4 := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => point i j
  simp only [← Finset.mul_sum,hB] at hb4
  have hh := seven_moment x y h
  rw [hB,h1] at hh
  have hS2 : 0 ≤ S2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [hh,hb4,hS2]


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



/-- The horizontal moment and the maximal individual projection defect give
three simultaneous lower bounds for the vertical second moment. -/
theorem coordinate_bounds (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2) :
    let μ := ∑ i,(y i)^2
    ∃ z r : ℝ, 0 ≤ z ∧ z ≤ s ∧ 0 ≤ r ∧ r ≤ 1 ∧ 1-s^2 ≤ μ ∧
      (2-r)*(1-z) ≤ μ ∧ r*(2-r)+(max 0
        (Real.sqrt (r*(2-r))-Real.sqrt (s^2-z^2)))^2/6 ≤ μ := by
  intro μ
  classical
  let d (i : Fin 7) := 1-|x i|
  let z := |∑ i,x i|
  have hx (i : Fin 7) : |x i| ≤ 1 := by
    nlinarith only [h i,sq_nonneg (y i),sq_abs (x i),abs_nonneg (x i)]
  have hdx (i : Fin 7) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hdle (i : Fin 7) : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 7))
    d Finset.univ_nonempty
  let r := d j
  have hmax (i : Fin 7) : d i ≤ r := hj i (Finset.mem_univ _)
  have hy2 (i : Fin 7) : (y i)^2=d i*(2-d i) := by
    dsimp [d]; nlinarith only [h i,sq_abs (x i)]
  have hσ := coordinate_rounding 3 x (fun i => by nlinarith only [h i,sq_nonneg (y i)])
  have hz : z^2=(∑ i,x i)^2 := sq_abs _
  have hsum : (∑ i, (1-(x i)^2))=μ := Finset.sum_congr rfl fun i _ =>
    (by linarith only [h i])
  have hδ : 1-s^2 ≤ μ := by
    linarith only [hσ.2,hsum,hs2,sq_nonneg (∑ i,y i)]
  have hzr : z ≤ s := by nlinarith only [hz,hs2,hs,abs_nonneg (∑ i,x i),sq_nonneg (∑ i,y i)]
  have hscaled : (2-r)*(1-z) ≤ μ := by
    calc
      _ ≤ (2-r)*(∑ i,d i) := mul_le_mul_of_nonneg_left hσ.1 (by linarith only [hdle j])
      _ = ∑ i,(2-r)*d i := Finset.mul_sum ..
      _ ≤ μ := Finset.sum_le_sum fun i _ => by
        rw [hy2]; nlinarith only [mul_nonneg (hdx i) (sub_nonneg.mpr (hmax i))]
  refine ⟨z,r,abs_nonneg _,hzr,hdx j,hdle j,hδ,hscaled,?_⟩
  let rest : Finset (Fin 7) := Finset.univ.erase j
  have hc : rest.card=6 := by simp [rest]
  have hrest : (∑ i ∈ rest,y i)+y j=∑ i,y i :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hrest2 : (∑ i ∈ rest,(y i)^2)+(y j)^2=μ :=
    Finset.sum_erase_add _ _ (Finset.mem_univ j)
  have hcs := sq_sum_le_card_mul_sum_sq (s:=rest) (f:=y)
  rw [hc] at hcs
  norm_num only [Nat.cast_ofNat] at hcs
  have hsqrtj : Real.sqrt (r*(2-r))=|y j| := by
    change Real.sqrt (d j*(2-d j))=_
    rw [← hy2,Real.sqrt_sq_eq_abs]
  have hsqrty : Real.sqrt (s^2-z^2)=|∑ i,y i| := by
    rw [show s^2-z^2=(∑ i,y i)^2 by linarith only [hs2,hz],Real.sqrt_sq_eq_abs]
  have htri : |y j| ≤ |∑ i,y i|+|∑ i ∈ rest,y i| := by
    calc
      _ = |(∑ i,y i) - ∑ i ∈ rest,y i| := by congr 1; linarith only [hrest]
      _ ≤ _ := abs_sub _ _
  have hle : max 0 (|y j|-|∑ i,y i|) ≤ |∑ i ∈ rest,y i| :=
    max_le (abs_nonneg _) (by linarith only [htri])
  have hp := mul_self_le_mul_self (le_max_left 0 _) hle
  rw [hsqrtj,hsqrty]
  nlinarith only [hp,sq_abs (∑ i ∈ rest,y i),hcs,hrest2,hy2 j]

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

private theorem small_scalar {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsmall : t ≤ (6/(7+s))^9) : (1+s)*t ≤ 6*(t^(8/9:ℝ)-t) := by
  let u := t^(1/9:ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg ht _
  have h9 : u^9=t := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have h8 : u^8=t^(8/9:ℝ) := by dsimp [u]; rw [← Real.rpow_mul_natCast ht]; norm_num
  have hpos : 0 < 7+s := by linarith only [hs]
  have hu' : u ≤ 6/(7+s) := by
    by_contra! hl
    have hp : (6/(7+s))^9 < u^9 := pow_lt_pow_left₀ hl (by positivity) (by decide)
    linarith only [hp,h9,hsmall]
  have hm := (le_div_iff₀ hpos).mp hu'
  rw [← h8, ← h9]
  nlinarith only [mul_nonneg (show 0 ≤ u^8 by positivity) (sub_nonneg.mpr hm)]

private theorem small_partition (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) < 1) :
    ∃ A : Finset (Fin 7), A.card=3 ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ, x i*x j ≤ 0 := by
  classical
  let A := Finset.univ.filter fun i => 0 ≤ x i
  let σ (i : Fin 7) : ℝ := if i ∈ A then 1 else -1
  have mem (i : Fin 7) : i ∈ A ↔ 0 ≤ x i := by simp [A]
  have mem' (i : Fin 7) : i ∈ Aᶜ ↔ x i < 0 := by simp [A]
  have hx (i : Fin 7) : |x i| ≤ 1 := by
    exact abs_le_of_sq_le_sq (by nlinarith only [h i,sq_nonneg (y i)]) (by norm_num)
  have hm (i : Fin 7) : |σ i - x i| ≤ (y i)^2 := by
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
    have ep (i : Fin 7) (hi : i ∈ A) : σ i=1 := if_pos hi
    have en (i : Fin 7) (hi : i ∈ Aᶜ) : σ i= -1 := if_neg (Finset.mem_compl.mp hi)
    simp [Finset.sum_congr rfl ep,Finset.sum_congr rfl en]
    <;> ring
  rw [e, abs_lt] at ha
  have hp : A.card < Aᶜ.card + 2 := by
    exact_mod_cast (show (A.card:ℝ) < Aᶜ.card+2 by linarith only [ha.2])
  have hn : Aᶜ.card < A.card + 2 := by
    exact_mod_cast (show (Aᶜ.card:ℝ) < A.card+2 by linarith only [ha.1])
  have hc : A.card + Aᶜ.card = 7 := by simp
  by_cases hh : A.card=3
  · exact ⟨A,hh,fun i hi j hj => mul_nonpos_of_nonneg_of_nonpos
      ((mem i).mp hi) ((mem' j).mp hj).le⟩
  · refine ⟨Aᶜ,by omega,?_⟩
    intro i hi j hj
    have hj' : j ∈ A := by simpa using hj
    exact mul_nonpos_of_nonpos_of_nonneg ((mem' i).mp hi).le ((mem j).mp hj')

private theorem small_cross_moment (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (A : Finset (Fin 7)) (hA : A.card=3) :
    3*(1-s) ≤ (∑ i ∈ A, ∑ j ∈ Aᶜ, (1+gram x y i j)/2) +
      ∑ i ∈ Aᶜ, ∑ j ∈ A, (1+gram x y i j)/2 := by
  classical
  let ax := ∑ i ∈ A, x i
  let ay := ∑ i ∈ A, y i
  let X := ∑ i,x i
  let Y := ∑ i,y i
  have he (S U : Finset (Fin 7)) : (∑ i ∈ S, ∑ j ∈ U, gram x y i j) =
      (∑ i ∈ S, x i)*(∑ j ∈ U, x j) + (∑ i ∈ S,y i)*(∑ j ∈ U,y j) := by
    simp only [gram,Finset.sum_add_distrib, Finset.sum_mul,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_comm
  have hnorm : ax^2+ay^2 ≤ 9 := by
    change (∑ i ∈ A,x i)^2+(∑ i ∈ A,y i)^2 ≤ 9
    rw [sq,sq,← he]
    have hh := Finset.sum_le_sum (s:=A) fun i _ =>
      Finset.sum_le_sum (s:=A) fun j _ => (abs_le.mp (gram_abs x y h i j)).2
    norm_num [hA] at hh
    exact hh
  have hdet : (X*ax+Y*ay)^2 + (X*ay-Y*ax)^2 = s^2*(ax^2+ay^2) := by
    change _ = _ * _
    rw [hs2]
    dsimp [X,Y]
    ring
  have hdot : -(3*s) ≤ X*ax+Y*ay := (abs_le_of_sq_le_sq'
      (by nlinarith only [hdet,sq_nonneg (X*ay-Y*ax),
                  mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hnorm)] :
        (X*ax+Y*ay)^2 ≤ (3*s)^2) (by linarith only [hs])).1
  have hx : (∑ i ∈ Aᶜ, x i) = X-ax := by
    have := Finset.sum_add_sum_compl A x
    dsimp [X,ax]; linarith
  have hy : (∑ i ∈ Aᶜ, y i) = Y-ay := by
    have := Finset.sum_add_sum_compl A y
    dsimp [Y,ay]; linarith
  have hc : Aᶜ.card=4 := by
    have hn : A.card + Aᶜ.card = 7 := by simp
    omega
  have e (U V : Finset (Fin 7)) :
      (∑ i ∈ U, ∑ j ∈ V, (1+gram x y i j)/2) =
      ((U.card:ℝ)*V.card + (∑ i ∈ U,x i)*(∑ j ∈ V,x j)
        + (∑ i ∈ U,y i)*(∑ j ∈ V,y j))/2 := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul,he]
    ring
  rw [e,e,hA,hc,hx,hy]
  change _ ≤ (((3:ℕ):ℝ)*((4:ℕ):ℝ) + ax*(X-ax) + ay*(Y-ay))/2 +
    (((4:ℕ):ℝ)*((3:ℕ):ℝ) + (X-ax)*ax + (Y-ay)*ay)/2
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

theorem seven_small (x y : Fin 7 → ℝ) (h : ∀ i,(x i)^2+(y i)^2=1)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2)
    (hμ : (∑ i,(y i)^2) ≤ 2*(6/(7+s))^9) :
    1-s^2 ≤ 2*(∑ i,∑ j,gain (gram x y i j)) := by
  classical
  let T (i j : Fin 7) := (1+gram x y i j)/2
  let G (i j : Fin 7) := gain (gram x y i j)
  have rbound : 6/(7+s) ≤ (6/7 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0<7+s)).mpr
    linarith only [hs]
  have small : (∑ i,(y i)^2) < 1 := by
    have eh := pow_le_pow_left₀ (by positivity : 0 ≤ 6/(7+s)) rbound 9
    norm_num at eh
    linarith only [hμ,eh]
  obtain ⟨A,hA,hopp⟩ := small_partition x y h s hs hs1 hs2 small
  have hT (i j : Fin 7) : 0 ≤ T i j ∧ T i j ≤ 1 := by
    have hh := abs_le.mp (gram_abs x y h i j)
    dsimp [T]
    constructor <;> linarith only [hh.1,hh.2]
  have gg (i j : Fin 7) : 0 ≤ G i j :=
    sub_nonneg.mpr (Real.self_le_rpow_of_le_one (hT i j).1 (hT i j).2 (by norm_num))
  have cross (i j : Fin 7) (hh : i≠j) (ho : x i*x j ≤ 0) : (1+s)*T i j ≤ 6*G i j := by
    have hy : (y i)^2+(y j)^2 ≤ ∑ k,(y k)^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin 7)), (y k)^2 := by simp [hh]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    have bh := cross_unit_bound (h i) (h j) ho (hy.trans small.le)
    apply small_scalar hs (hT i j).1
    change (1+(x i*x j+y i*y j))/2 ≤ _
    linarith only [bh,hy,hμ]
  have sumCross (U V : Finset (Fin 7)) (hd : ∀ i ∈ U, ∀ j ∈ V, i≠j ∧ x i*x j≤0) :
      (1+s)*(∑ i ∈ U,∑ j ∈ V,T i j) ≤ 6*(∑ i ∈ U,∑ j ∈ V,G i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      cross i j (hd i hi j hj).1 (hd i hi j hj).2
  have dis (i : Fin 7) (hi : i ∈ A) (j : Fin 7) (hj : j ∈ Aᶜ) : i≠j :=
    fun e => Finset.mem_compl.mp hj (e ▸ hi)
  have hab := sumCross A Aᶜ (fun i hi j hj => ⟨dis i hi j hj,hopp i hi j hj⟩)
  have hba := sumCross Aᶜ A (fun i hi j hj => ⟨(dis j hj i hi).symm,by rw [mul_comm]; exact hopp j hj i hi⟩)
  have hm := mul_le_mul_of_nonneg_left (small_cross_moment x y h s hs hs2 A hA)
    (show 0≤1+s by linarith only [hs])
  change (1+s)*(3*(1-s)) ≤ (1+s)*((∑ i ∈ A,∑ j ∈ Aᶜ,T i j)+(∑ i ∈ Aᶜ,∑ j ∈ A,T i j)) at hm
  have self (S : Finset (Fin 7)) : 0 ≤ ∑ i ∈ S,∑ j ∈ S,G i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gg i j
  change 1-s^2 ≤ 2*(∑ i,∑ j,G i j)
  rw [small_split A G]
  nlinarith only [hab,hba,hm,self A,self Aᶜ]

private theorem first_gram_eq (x y : Fin 7 → ℝ) :
    (∑ i,∑ j,gram x y i j)=(∑ i,x i)^2+(∑ i,y i)^2 := by
  simp only [gram, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem seven_gap (a b : Fin 7 → ℝ) (hu : ∀ i,(a i)^2+(b i)^2=1) :
    1-((∑ i,a i)^2+(∑ i,b i)^2) ≤ 2*(∑ i,∑ j,gain (gram a b i j)) := by
  obtain ⟨x,y,h,hgram,hxy,hminor⟩ := exists_principal_coordinates a b hu
  let μ := ∑ i,(y i)^2
  let s := Real.sqrt ((∑ i,x i)^2+(∑ i,y i)^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=(∑ i,x i)^2+(∑ i,y i)^2 := Real.sq_sqrt (by positivity)
  have hs2' : s^2=(∑ i,a i)^2+(∑ i,b i)^2 := by
    rw [hs2,← first_gram_eq x y,← first_gram_eq a b]
    simp only [hgram]
  rw [← hs2']
  have htarget : 1-s^2 ≤ 2*(∑ i,∑ j,gain (gram x y i j)) := by
    by_cases hlarge : 1 ≤ s
    · have hpoint (i j : Fin 7) : 0 ≤ gain (gram x y i j) := by
        let t := (1+gram x y i j)/2
        have hh := abs_le.mp (gram_abs x y h i j)
        have ht : 0 ≤ t := by dsimp [t]; linarith only [hh.1]
        have ht1 : t ≤ 1 := by dsimp [t]; linarith only [hh.2]
        change 0 ≤ t^(8/9:ℝ)-t
        apply sub_nonneg.mpr
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0:ℝ) ≤ 8/9)
            (by norm_num : (8/9:ℝ) ≤ 1))
      have hsum : 0 ≤ ∑ i,∑ j,gain (gram x y i j) := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hpoint i j
      nlinarith only [hsum,hlarge,sq_nonneg (s-1)]
    have hs1 := le_of_not_ge hlarge
    by_cases hsmall : μ ≤ 2*(6/(7+s))^9
    · exact seven_small x y h s hs hs1 hs2 hsmall
    obtain ⟨hμ,hμ1,hen⟩ := principal_energy x y h hxy hminor
    obtain ⟨z,r,hz,hzs,hr,hr1,hδ,hrz,hrp⟩ := coordinate_bounds x y h s hs hs2
    have hg : FrameSevenBoxes.Geometry s z r μ :=
      ⟨hs,hs1,hz,hzs,hr,hr1,hμ,hμ1,hδ,hrz,hrp,le_of_not_ge hsmall⟩
    have hbox := FrameSevenBoxes.geometry_energy hg
    unfold FrameSevenBoxes.energy at hbox
    rw [← hs2] at hen
    change 2*μ*(7-μ)*(8005+2670*max 0 (1-2*μ))-2515*s^2 ≤ _ at hen
    nlinarith only [hen,hbox]
  simpa only [hgram] using htarget

end FrameSeven

namespace FrameTransition

private noncomputable def momentX {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ((X i 0)^2 - (X i 1)^2)

private noncomputable def momentY {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, 2 * X i 0 * X i 1

namespace FrameCore

private def x₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  (X i 0)^2 - (X i 1)^2

private def y₂ {N : ℕ} (X : Configuration N) (i : Fin N) : ℝ :=
  2 * X i 0 * X i 1

private def dot {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  X i 0 * X j 0 + X i 1 * X j 1

private def dot₂ {N : ℕ} (X : Configuration N) (i j : Fin N) : ℝ :=
  x₂ X i * x₂ X j + y₂ X i * y₂ X j

private theorem unit {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (X i 0)^2 + (X i 1)^2 = 1 := by
  simpa only [Fin.sum_univ_two] using hX i

private theorem unit₂ {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) (i : Fin N) :
    (x₂ X i)^2 + (y₂ X i)^2 = 1 := by
  calc
    _ = ((X i 0)^2 + (X i 1)^2)^2 := by unfold x₂ y₂; ring
    _ = _ := by rw [unit hX i]; norm_num

private theorem dot_sq_le_one {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot X i j ^ 2 ≤ 1 := by
  let c := X i 0 * X j 1 - X i 1 * X j 0
  calc
    _ ≤ dot X i j ^ 2 + c^2 := le_add_of_nonneg_right (sq_nonneg c)
    _ = ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by unfold dot c; ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private theorem dot₂_eq {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j = 2 * dot X i j ^ 2 - 1 := by
  calc
    _ = 2 * dot X i j ^ 2 - ((X i 0)^2 + (X i 1)^2) * ((X j 0)^2 + (X j 1)^2) := by
      unfold dot₂ dot x₂ y₂
      ring
    _ = _ := by rw [unit hX i, unit hX j, one_mul]

private noncomputable def momentSq {N : ℕ} (X : Configuration N) : ℝ :=
  momentX X ^ 2 + momentY X ^ 2

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

private noncomputable def total (p : ℝ) {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, Real.rpow |dot X i j| p

private theorem potential_add_card (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) : framePotential p X + (N : ℝ) = total p X := by
  have hc : (∑ _ : Fin N, (1 : ℝ)) = N := by simp
  unfold framePotential total
  simp only [Fin.sum_univ_two]
  change (∑ i, ∑ j ∈ Finset.univ.erase i, Real.rpow |dot X i j| p) + (N : ℝ) =
    ∑ i, ∑ j, Real.rpow |dot X i j| p
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hdiag : Real.rpow |dot X i i| p = 1 := by
    have h : dot X i i = 1 := by
      unfold dot
      rw [← pow_two, ← pow_two, unit hX i]
    rw [h, abs_one]
    exact Real.one_rpow _
  rw [← hdiag]
  exact Finset.sum_erase_add _ _ hi

private theorem dot_rpow_two {N : ℕ} (X : Configuration N) (i j : Fin N) :
    Real.rpow |dot X i j| 2 = dot X i j ^ 2 := by
  calc
    _ = |dot X i j| ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ = _ := sq_abs _

private theorem total_two {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    total 2 X = ((N : ℝ)^2 + momentSq X) / 2 := by
  have hpow (i j : Fin N) : Real.rpow |dot X i j| 2 = (1 + dot₂ X i j) / 2 := by
    rw [dot_rpow_two, dot₂_eq hX]
    ring
  have hterm (i : Fin N) :
      (∑ j, Real.rpow |dot X i j| 2) = ((N : ℝ) + ∑ j, dot₂ X i j) / 2 := by
    simp only [hpow, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [total, hterm, ← Finset.sum_div, Finset.sum_add_distrib, sum_sum_dot₂]
  simp [nsmul_eq_mul, pow_two]

end FrameCore

private theorem axis_pointX (k : ℕ) (i : Fin (2*k+1)) :
    (repeatedAxes k i 0)^2 - (repeatedAxes k i 1)^2 =
      (if i.val ≤ k then (1:ℝ) else -1) := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_pointY (k : ℕ) (i : Fin (2*k+1)) :
    2 * repeatedAxes k i 0 * repeatedAxes k i 1 = 0 := by
  by_cases h : i.val ≤ k <;> simp [repeatedAxes,h]

private theorem axis_unit (k : ℕ) : UnitConfiguration (repeatedAxes k) := by
  intro i
  by_cases h : i.val ≤ k <;> simp [repeatedAxes, h]

private theorem axis_momentX (k : ℕ) : momentX (repeatedAxes k) = 1 := by
  unfold momentX
  simp_rw [axis_pointX]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ k then (1:ℝ) else -1)]
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add]
  have hl (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (if i ≤ k then (1:ℝ) else -1) = 1 :=
    if_pos (by have := Finset.mem_range.mp hi; omega)
  have hr (i : ℕ) : ¬ k+1+i ≤ k := by omega
  rw [Finset.sum_congr rfl hl]
  simp [hr, nsmul_eq_mul]

private theorem axis_momentY (k : ℕ) : momentY (repeatedAxes k) = 0 := by
  simp [momentY,axis_pointY]

private theorem axis_power (k : ℕ) {p : ℝ} (hp : 0 < p) :
    framePotential p (repeatedAxes k) = framePotential 2 (repeatedAxes k) := by
  unfold framePotential
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k <;>
    simp [repeatedAxes, hi, hj, Real.zero_rpow hp.ne']

private theorem tight_exists (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (2*k+1), UnitConfiguration X ∧ momentX X = 0 ∧ momentY X = 0 := by
  let a : Fin (2*k+1) := ⟨0,by omega⟩
  let b : Fin (2*k+1) := ⟨1,by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have ha : a.val ≤ k := by simp [a]
  have hb : b.val ≤ k := by simpa [b] using hk
  let X : Configuration (2*k+1) := fun i c =>
    if i = a then (if c = 0 then Real.sqrt 3 / 2 else 1/2)
    else if i = b then (if c = 0 then Real.sqrt 3 / 2 else -(1/2))
    else repeatedAxes k i c
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx (i : Fin (2*k+1)) : (X i 0)^2-(X i 1)^2 =
      ((repeatedAxes k i 0)^2-(repeatedAxes k i 1)^2) -
      (if i=a then (1/2:ℝ) else 0) - (if i=b then (1/2:ℝ) else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab,axis_pointX,ha] <;> nlinarith only [sq]
    by_cases h' : i=b
    · subst i; simp [X,hab.symm,axis_pointX,hb] <;> nlinarith only [sq]
    · simp [X,h,h']
  have hy (i : Fin (2*k+1)) : 2*X i 0*X i 1 =
      (if i=a then Real.sqrt 3/2 else 0) - (if i=b then Real.sqrt 3/2 else 0) := by
    by_cases h : i=a
    · subst i; simp [X,hab] <;> ring
    by_cases h' : i=b
    · subst i; simp [X,hab.symm] <;> ring
    · simp [X,h,h',axis_pointY]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = a
    · subst i; simp [X,Fin.sum_univ_two] <;> nlinarith only [sq]
    by_cases h' : i = b
    · subst i; simp [X,hab.symm,Fin.sum_univ_two] <;> nlinarith only [sq]
    · simpa only [X, if_neg h, if_neg h'] using axis_unit k i
  · unfold momentX
    simp_rw [hx]
    simp only [Finset.sum_sub_distrib]
    have haxis := axis_momentX k
    simp only [momentX, Finset.sum_sub_distrib] at haxis
    rw [haxis]
    simp <;> ring
  · unfold momentY
    simp_rw [hy]
    simp [Finset.sum_sub_distrib]

private def goodCutoffs (k : ℕ) : Set ℝ :=
  {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}

private theorem potential_antitone {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) : framePotential q X ≤ framePotential p X := by
  unfold framePotential
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simp only [Fin.sum_univ_two]
  change Real.rpow |FrameCore.dot X i j| q ≤ Real.rpow |FrameCore.dot X i j| p
  have hb : |FrameCore.dot X i j| ≤ 1 := by
    nlinarith [sq_abs (FrameCore.dot X i j), abs_nonneg (FrameCore.dot X i j),
      FrameCore.dot_sq_le_one hX i j]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hb hp hpq

private theorem good_bounded (k : ℕ) (hk : 1 ≤ k) : BddAbove (goodCutoffs k) := by
  refine ⟨2, ?_⟩
  intro q hq
  by_contra! hq₂
  obtain ⟨X, hX, hx, hy⟩ := tight_exists k hk
  have hle := hq 2 (by norm_num) hq₂ X hX
  have ha := (FrameCore.potential_add_card 2 (axis_unit k)).trans (FrameCore.total_two (axis_unit k))
  have hb := (FrameCore.potential_add_card 2 hX).trans (FrameCore.total_two hX)
  simp [FrameCore.momentSq, axis_momentX, axis_momentY] at ha
  simp [FrameCore.momentSq, hx, hy] at hb
  linarith only [ha, hb, hle]

open FrameCore

theorem seven_axis_minimizes (X : Configuration 7) (hX : UnitConfiguration X) :
    framePotential (16/9) (repeatedAxes 3) ≤ framePotential (16/9) X := by
  let a := x₂ X
  let b := y₂ X
  have hu (i : Fin 7) : (a i)^2+(b i)^2=1 := unit₂ hX i
  have hgain := FrameSeven.seven_gap a b hu
  have hmoment : (∑ i,a i)^2+(∑ i,b i)^2=momentSq X := rfl
  have he (i j : Fin 7) : FrameSeven.gain (FrameSeven.gram a b i j)=
      Real.rpow |dot X i j| (16/9)-dot X i j^2 := by
    change ((1+dot₂ X i j)/2)^(8/9:ℝ)-(1+dot₂ X i j)/2=_
    rw [dot₂_eq hX,show (1+(2*dot X i j^2-1))/2=dot X i j^2 by ring]
    congr 1
    rw [← sq_abs (dot X i j), ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  have htotal : (∑ i,∑ j,FrameSeven.gain (FrameSeven.gram a b i j))=
      total (16/9) X - total 2 X := by
    simp only [he,total,Finset.sum_sub_distrib,dot_rpow_two]
  rw [hmoment,htotal] at hgain
  have hxt := potential_add_card (16/9) hX
  have hx2 := total_two hX
  have hat := potential_add_card 2 (axis_unit 3)
  have ha2 := total_two (axis_unit 3)
  have hma : momentSq (repeatedAxes 3) = 1 := by
    simp [momentSq, axis_momentX, axis_momentY]
  rw [hma] at ha2
  rw [axis_power 3 (by norm_num : (0:ℝ)<16/9)]
  norm_num at hxt hx2 hat ha2
  linarith only [hgain,hxt,hx2,hat,ha2]

theorem seven_cutoff_lower : (16 : ℝ)/9 ≤ transition 3 := by
  change _ ≤ sSup (goodCutoffs 3)
  apply le_csSup (good_bounded 3 (by decide))
  intro p hp hlt X hX
  rw [axis_power 3 hp, ← axis_power 3 (show 0 < (16:ℝ)/9 by norm_num)]
  exact (seven_axis_minimizes X hX).trans (potential_antitone hX hp.le hlt.le)

end FrameTransition

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H1 :=
  FrameComparison.five_strict_upper.le.trans FrameTransition.seven_cutoff_lower
