import Mathlib

namespace FrameUniformCertificate

structure Box where
  sl : ℚ
  sh : ℚ
  zl : ℚ
  zh : ℚ
  rl : ℚ
  rh : ℚ
  ml : ℚ
  mh : ℚ

def grid : Nat := 8192
def Nmin : ℚ := 101
def gainScale : ℚ := 16 / 25
def logLower : ℚ := 693 / 1000
def margin : ℚ := 1 / 10000

def sqrtLower (x : ℚ) : ℚ :=
  let k := Nat.sqrt ((x.num.natAbs * grid ^ 2) / x.den)
  (k : ℚ) / grid

def sqrtUpper (x : ℚ) : ℚ :=
  let l := sqrtLower x
  if l ^ 2 = x then l else l + 1 / grid

def clip (b : Box) : Box :=
  let sl := max b.sl b.zl
  let zh := min b.zh b.sh
  let mh := min b.mh (17 / 10)
  let tl := b.rl * (2 - b.rl)
  let g := max 0 (max (b.zl + b.rl - 1) (1 - zh - b.rh))
  let ml := max b.ml (max (2 / 25)
    (max (1 - b.sh ^ 2) (max ((2 - b.rh) * (1 - zh)) (tl + g * (2 - g)))))
  { b with sl, zh, ml, mh }

def infeasible (b : Box) : Bool :=
  decide (b.sh < b.zl ∨ (clip b).mh < (clip b).ml)

def lowerEnergy (b : Box) : ℚ :=
  let tl := b.rl * (2 - b.rl)
  let th := b.rh * (2 - b.rh)
  let ul := max 0 (b.ml - th)
  let uh := max 0 (b.mh - tl)
  let b₀ := 2 * b.ml * (1 - b.mh / Nmin)
  let J := max 0 (max ((1 - th) * b.ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * b.mh) * b₀) (2 * (1 - 4 * b.mh / Nmin) * J))
  let br := max 0 (b₀ - 2 * (b.mh / Nmin + th))
  let f := max 0 (1 - 2 * uh)
  gainScale * (logLower * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * b.sh ^ 2 / Nmin)

def energyTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (1 - b.sl ^ 2 ≤ lowerEnergy b)

def tLower (b : Box) : ℚ := b.rl * (2 - b.rl)

def tUpper (b : Box) : ℚ := b.rh * (2 - b.rh)

def upperU (b : Box) : ℚ := max 0 (b.mh - tLower b)

def upperRho (b : Box) : ℚ :=
  min b.sh ((1 - b.rl) * b.zh +
    sqrtUpper (tUpper b) * sqrtUpper (max 0 (b.sh ^ 2 - b.zl ^ 2)))

def lowerRow (b : Box) : ℚ :=
  gainScale * (logLower * (1 - 1 / Nmin) - (1 - tLower b + b.mh / Nmin))

def upperDisplacement (b : Box) : ℚ :=
  upperU b / (1 + sqrtLower (1 - upperU b))

def upperLoss (b : Box) : ℚ :=
  upperRho b - b.sl ^ 2 +
    max 0 (1 + b.sl ^ 2 - 2 * upperRho b) / (Nmin - 1) + upperDisplacement b

def removalTest (unclipped : Box) : Bool :=
  let b := clip unclipped
  decide (upperU b < 1 ∧ b.zh + 1 - b.rl + upperU b < 2 ∧
    lowerRow b ≥ upperLoss b + margin)

inductive Certificate where
  | empty
  | energy
  | removal
  | splitS (x : ℚ) (left right : Certificate)
  | splitZ (x : ℚ) (left right : Certificate)
  | splitR (x : ℚ) (left right : Certificate)
  | splitM (x : ℚ) (left right : Certificate)

def check (b : Box) : Certificate → Bool
  | .empty => infeasible b
  | .energy => energyTest b
  | .removal => removalTest b
  | .splitS x left right =>
      check { b with sh := min b.sh x } left && check { b with sl := max b.sl x } right
  | .splitZ x left right =>
      check { b with zh := min b.zh x } left && check { b with zl := max b.zl x } right
  | .splitR x left right =>
      check { b with rh := min b.rh x } left && check { b with rl := max b.rl x } right
  | .splitM x left right =>
      check { b with mh := min b.mh x } left && check { b with ml := max b.ml x } right

def rootBox : Box := ⟨0, 1, 0, 1, 0, 1, 0, 2⟩

def Box.contains (b : Box) (s z r μ : ℝ) : Prop :=
  ((b.sl : ℝ) ≤ s ∧ s ≤ b.sh) ∧ ((b.zl : ℝ) ≤ z ∧ z ≤ b.zh) ∧
  ((b.rl : ℝ) ≤ r ∧ r ≤ b.rh) ∧ ((b.ml : ℝ) ≤ μ ∧ μ ≤ b.mh)

def Box.insideUnit (b : Box) : Prop :=
  0 ≤ b.sl ∧ b.sh ≤ 1 ∧ 0 ≤ b.zl ∧ b.zh ≤ 1 ∧ 0 ≤ b.rl ∧ b.rh ≤ 1

theorem coordinate_left {a b x : ℝ} (hb : x ≤ b) (ha : x ≤ a) : x ≤ min b a :=
  le_min hb ha

theorem coordinate_right {a b x : ℝ} (hb : b ≤ x) (ha : ¬ x ≤ a) : max b a ≤ x :=
  max_le hb (le_of_not_ge ha)

theorem cover {s z r μ : ℝ} (c : Certificate) (b : Box)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : check b c = true) :
    ∃ cell : Box, cell.insideUnit ∧ cell.contains s z r μ ∧
      (infeasible cell = true ∨ energyTest cell = true ∨ removalTest cell = true) := by
  induction c generalizing b with
  | empty => exact ⟨b, hb, hp, Or.inl hc⟩
  | energy => exact ⟨b, hb, hp, Or.inr (Or.inl hc)⟩
  | removal => exact ⟨b, hb, hp, Or.inr (Or.inr hc)⟩
  | splitS x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : s ≤ (x : ℝ)
    · apply ha { b with sh := min b.sh x } _ _ hc.1
      · exact ⟨s₀, (min_le_left _ _).trans s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨hp.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.1.2 h⟩, hp.2⟩
    · apply hcc { b with sl := max b.sl x } _ _ hc.2
      · exact ⟨s₀.trans (le_max_left _ _), s₁, z₀, z₁, r₀, r₁⟩
      · exact ⟨⟨by simpa only [Rat.cast_max] using coordinate_right hp.1.1 h, hp.1.2⟩, hp.2⟩
  | splitZ x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : z ≤ (x : ℝ)
    · apply ha { b with zh := min b.zh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, (min_le_left _ _).trans z₁, r₀, r₁⟩
      · exact ⟨hp.1, ⟨hp.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.1.2 h⟩,
          hp.2.2⟩
    · apply hcc { b with zl := max b.zl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀.trans (le_max_left _ _), z₁, r₀, r₁⟩
      · exact ⟨hp.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.1.1 h, hp.2.1.2⟩, hp.2.2⟩
  | splitR x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hb with ⟨s₀, s₁, z₀, z₁, r₀, r₁⟩
    by_cases h : r ≤ (x : ℝ)
    · apply ha { b with rh := min b.rh x } _ _ hc.1
      · exact ⟨s₀, s₁, z₀, z₁, r₀, (min_le_left _ _).trans r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨hp.2.2.1.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.1.2 h⟩,
          hp.2.2.2⟩
    · apply hcc { b with rl := max b.rl x } _ _ hc.2
      · exact ⟨s₀, s₁, z₀, z₁, r₀.trans (le_max_left _ _), r₁⟩
      · exact ⟨hp.1, hp.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.1.1 h, hp.2.2.1.2⟩,
          hp.2.2.2⟩
  | splitM x a c ha hcc =>
    simp only [check, Bool.and_eq_true] at hc
    by_cases h : μ ≤ (x : ℝ)
    · exact ha { b with mh := min b.mh x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨hp.2.2.2.1, by simpa only [Rat.cast_min] using coordinate_left hp.2.2.2.2 h⟩⟩
        hc.1
    · exact hcc { b with ml := max b.ml x } hb
        ⟨hp.1, hp.2.1, hp.2.2.1,
          ⟨by simpa only [Rat.cast_max] using coordinate_right hp.2.2.2.1 h, hp.2.2.2.2⟩⟩
        hc.2

structure Geometry (s z r μ : ℝ) : Prop where
  hs : 0 ≤ s
  hs₁ : s ≤ 1
  hz : 0 ≤ z
  hzs : z ≤ s
  hr : 0 ≤ r
  hr₁ : r ≤ 1
  lower : 2 / 25 ≤ μ
  upper : μ ≤ 17 / 10
  defect : 1 - s ^ 2 ≤ μ
  product : (2 - r) * (1 - z) ≤ μ
  parity : r * (2 - r) + |z + r - 1| * (2 - |z + r - 1|) ≤ μ

theorem interval_square {s lo hi : ℝ} (h₀ : 0 ≤ lo) (hL : lo ≤ s) (hU : s ≤ hi) :
    lo ^ 2 ≤ s ^ 2 ∧ s ^ 2 ≤ hi ^ 2 :=
  ⟨pow_le_pow_left₀ h₀ hL _, pow_le_pow_left₀ (h₀.trans hL) hU _⟩

theorem quadratic_mono {l x : ℝ} (hlx : l ≤ x) (hx : x ≤ 1) :
    l * (2 - l) ≤ x * (2 - x) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlx) (show 0 ≤ 2 - x - l by linarith)]

theorem clip_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    (clip b).contains s z r μ := by
  have hzUpper : z ≤ min (b.zh : ℝ) (b.sh : ℝ) :=
    le_min hp.2.1.2 (domain.hzs.trans hp.1.2)
  have hzUpper₁ : min (b.zh : ℝ) (b.sh : ℝ) ≤ 1 := by
    exact (min_le_left _ _).trans (by exact_mod_cast hb.2.2.2.1)
  have hrUpper₁ : (b.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hdefect : 1 - (b.sh : ℝ) ^ 2 ≤ μ := by
    have h := pow_le_pow_left₀ domain.hs hp.1.2 2
    linarith only [h, domain.defect]
  have hproduct : (2 - (b.rh : ℝ)) * (1 - min (b.zh : ℝ) (b.sh : ℝ)) ≤ μ := by
    apply (mul_le_mul _ _ (sub_nonneg.mpr hzUpper₁) (by linarith [domain.hr₁])).trans domain.product
    · linarith [hp.2.2.1.2]
    · linarith
  let g : ℝ := max 0 (max ((b.zl : ℝ) + (b.rl : ℝ) - 1)
    (1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ)))
  have hg : g ≤ |z + r - 1| := by
    apply max_le (abs_nonneg _)
    apply max_le
    · exact (show (b.zl : ℝ) + (b.rl : ℝ) - 1 ≤ z + r - 1 by
        linarith [hp.2.1.1, hp.2.2.1.1]).trans (le_abs_self _)
    · exact (show 1 - min (b.zh : ℝ) (b.sh : ℝ) - (b.rh : ℝ) ≤ -(z + r - 1) by
        linarith [hp.2.2.1.2]).trans (neg_le_abs _)
  have hg₁ : |z + r - 1| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
  have hparity : (b.rl : ℝ) * (2 - (b.rl : ℝ)) + g * (2 - g) ≤ μ :=
    (add_le_add (quadratic_mono hp.2.2.1.1 domain.hr₁) (quadratic_mono hg hg₁)).trans domain.parity
  have hleft : ((clip b).ml : ℝ) ≤ μ := by
    unfold clip
    dsimp
    push_cast
    exact max_le hp.2.2.2.1 (max_le domain.lower (max_le hdefect (max_le hproduct hparity)))
  have hright : μ ≤ ((clip b).mh : ℝ) := by
    unfold clip
    dsimp
    push_cast
    exact le_min hp.2.2.2.2 domain.upper
  refine ⟨⟨?_, hp.1.2⟩, ⟨hp.2.1.1, ?_⟩, hp.2.2.1, ⟨hleft, hright⟩⟩
  · simpa only [clip, Rat.cast_max] using max_le hp.1.1 (hp.2.1.1.trans domain.hzs)
  · simpa only [clip, Rat.cast_min] using hzUpper

theorem feasible_for_point {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) :
    infeasible b = false := by
  apply decide_eq_false_iff_not.mpr
  intro h
  rcases h with hz | hμ
  · have hlt : (b.sh : ℝ) < (b.zl : ℝ) := by exact_mod_cast hz
    exact (not_lt_of_ge (hp.2.1.1.trans (domain.hzs.trans hp.1.2))) hlt
  · have hlt : ((clip b).mh : ℝ) < ((clip b).ml : ℝ) := by exact_mod_cast hμ
    have hclip := clip_sound domain hb hp
    exact (not_lt_of_ge (hclip.2.2.2.1.trans hclip.2.2.2.2)) hlt

end FrameUniformCertificate


namespace FrameUniformCertificate

noncomputable def realLowerEnergy (sh rl rh ml mh : ℝ) : ℝ :=
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let b₀ := 2 * ml * (1 - mh / 101)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J))
  let br := max 0 (b₀ - 2 * (mh / 101 + th))
  let f := max 0 (1 - 2 * uh)
  (16 / 25) * ((693 / 1000) * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * sh ^ 2 / 101)

theorem cast_lowerEnergy (b : Box) :
    ((lowerEnergy b : ℚ) : ℝ) = realLowerEnergy b.sh b.rl b.rh b.ml b.mh := by
  simp [lowerEnergy, realLowerEnergy, gainScale, logLower, Nmin,
    Rat.cast_max, Rat.cast_min]

theorem concave_min {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (l * (1 - l)) (h * (1 - h)) ≤ x * (1 - x) := by
  by_cases hb : x ≤ 1 / 2
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1 - x - l by linarith)]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h + x - 1 by linarith)]

theorem relaxed_first_moment {a b μ h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hμ : μ ≤ h) :
    max 0 ((1 - 2 * h) * a) ≤ max 0 ((1 - 2 * μ) * b) := by
  by_cases hx : 0 ≤ 1 - 2 * h
  · exact max_le_max le_rfl (mul_le_mul (by linarith) hab ha (by linarith))
  · have hx' : (1 - 2 * h) * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) ha
    exact max_le (le_max_left _ _) (hx'.trans (le_max_left _ _))

theorem realLowerEnergy_le {s r μ sh rl rh ml mh : ℝ}
    (hs : 0 ≤ s) (hS : s ≤ sh) (hRl : rl ≤ r) (hRh : r ≤ rh) (hR : rh ≤ 1)
    (hm₀ : 0 ≤ ml) (hmL : ml ≤ μ) (hmH : μ ≤ mh) (hm₁ : mh ≤ 17 / 10) :
    realLowerEnergy sh rl rh ml mh ≤ realLowerEnergy s r r μ μ := by
  let tl := rl * (2 - rl)
  let th := rh * (2 - rh)
  let t := r * (2 - r)
  let ul := max 0 (ml - th)
  let uh := max 0 (mh - tl)
  let u := max 0 (μ - t)
  let b₀ := 2 * ml * (1 - mh / 101)
  let B₀ := 2 * μ * (1 - μ / 101)
  let J := max 0 (max ((1 - th) * ml)
    (min (tl * (1 - tl)) (th * (1 - th)) + min (ul * (1 - ul)) (uh * (1 - uh))))
  let JJ := max 0 (max ((1 - t) * μ) (t * (1 - t) + u * (1 - u)))
  let b₁ := max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J))
  let B₁ := max 0 (max ((1 - 2 * μ) * B₀) (2 * (1 - 4 * μ / 101) * JJ))
  let br := max 0 (b₀ - 2 * (mh / 101 + th))
  let BR := max 0 (B₀ - 2 * (μ / 101 + t))
  let f := max 0 (1 - 2 * uh)
  let F := max 0 (1 - 2 * u)
  have htL : tl ≤ t := quadratic_mono hRl (hRh.trans hR)
  have htH : t ≤ th := quadratic_mono hRh hR
  have ht₁ : th ≤ 1 := by dsimp [th]; nlinarith only [sq_nonneg (rh - 1)]
  have huL : ul ≤ u := max_le_max le_rfl (sub_le_sub hmL htH)
  have huH : u ≤ uh := max_le_max le_rfl (sub_le_sub hmH htL)
  have hb₀ : 0 ≤ b₀ := by
    dsimp [b₀]
    exact mul_nonneg (by positivity) (by linarith)
  have hB : b₀ ≤ B₀ := by
    dsimp [b₀, B₀]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hJ : J ≤ JJ := by
    apply max_le_max le_rfl
    apply max_le_max
    · exact mul_le_mul (sub_le_sub_left htH 1) hmL hm₀
        (sub_nonneg.mpr (htH.trans ht₁))
    · exact add_le_add (concave_min htL htH) (concave_min huL huH)
  have hMoment : b₁ ≤ B₁ := by
    change max 0 (max ((1 - 2 * mh) * b₀) (2 * (1 - 4 * mh / 101) * J)) ≤ B₁
    apply max_le (le_max_left _ _)
    apply max_le
    · have h := relaxed_first_moment hb₀ hB hmH
      refine (le_max_right (0 : ℝ) _).trans (h.trans ?_)
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    · have h : 2 * (1 - 4 * mh / 101) * J ≤ 2 * (1 - 4 * μ / 101) * JJ :=
        mul_le_mul (by linarith) hJ (le_max_left _ _) (by linarith)
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRest : br ≤ BR := by
    apply max_le_max le_rfl
    linarith only [hB, htH, hmH]
  have hFactor : f ≤ F := by
    apply max_le_max le_rfl
    linarith only [huH]
  have hf₀ : 0 ≤ f := le_max_left _ _
  have hBR₀ : 0 ≤ BR := le_max_left _ _
  have h1 := mul_le_mul hRest hFactor hf₀ hBR₀
  have h2 := mul_le_mul hRest (pow_le_pow_left₀ hf₀ hFactor 2) (sq_nonneg f) hBR₀
  have h3 := mul_le_mul hRest (pow_le_pow_left₀ hf₀ hFactor 3) (pow_nonneg hf₀ 3) hBR₀
  have hmax := max_le_max hMoment h1
  have hs2 := pow_le_pow_left₀ hs hS 2
  simp only [realLowerEnergy, min_self]
  change (16 / 25) * ((693 / 1000) * b₀ + (193 / 1000) * max b₁ (br * f) +
    (109 / 1000) * br * f ^ 2 + (76 / 1000) * br * f ^ 3 -
    (182 / 1000) * sh ^ 2 / 101) ≤
    (16 / 25) * ((693 / 1000) * B₀ + (193 / 1000) * max B₁ (BR * F) +
    (109 / 1000) * BR * F ^ 2 + (76 / 1000) * BR * F ^ 3 -
    (182 / 1000) * s ^ 2 / 101)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hB, hmax, h2, h3, hs2]

theorem energyTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : energyTest b = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ := by
  let a := clip b
  have ha := clip_sound domain hb hp
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    have hq : (0 : ℚ) ≤ a.sl := hb.1.trans (le_max_left _ _)
    exact_mod_cast hq
  have hml₀ : (0 : ℝ) ≤ a.ml := by
    have hq : (0 : ℚ) ≤ a.ml :=
      (show (0 : ℚ) ≤ 2 / 25 by norm_num).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact_mod_cast hq
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hmh₁ : (a.mh : ℝ) ≤ 17 / 10 := by
    have h : (a.mh : ℝ) ≤ ((17 / 10 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (show a.mh ≤ (17 / 10 : ℚ) from min_le_right _ _)
    simpa using h
  have hq : 1 - a.sl ^ 2 ≤ lowerEnergy a := of_decide_eq_true hc
  have hr : 1 - (a.sl : ℝ) ^ 2 ≤ realLowerEnergy a.sh a.rl a.rh a.ml a.mh := by
    have hc' : ((1 - a.sl ^ 2 : ℚ) : ℝ) ≤ ((lowerEnergy a : ℚ) : ℝ) := Rat.cast_le.mpr hq
    simpa [cast_lowerEnergy] using hc'
  exact (sub_le_sub_left (pow_le_pow_left₀ hsl₀ ha.1.1 2) 1).trans
    (hr.trans (realLowerEnergy_le domain.hs ha.1.2 ha.2.2.1.1 ha.2.2.1.2 hrh₁
      hml₀ ha.2.2.2.1 ha.2.2.2.2 hmh₁))

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem floor_squares {x : ℚ} (hx : 0 ≤ x) :
    ((sqrtLower x : ℝ)) ^ 2 ≤ (x : ℝ) ∧
      (x : ℝ) < ((sqrtLower x : ℝ) + 1 / (grid : ℝ)) ^ 2 := by
  let a := x.num.natAbs * grid ^ 2
  let k := Nat.sqrt (a / x.den)
  have hd : 0 < x.den := x.den_pos
  have hlo : k ^ 2 * x.den ≤ a := by
    calc
      _ ≤ (a / x.den) * x.den := Nat.mul_le_mul_right _ (Nat.sqrt_le' _)
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hhi : a < (k + 1) ^ 2 * x.den := by
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hnum : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
    have h : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simpa only [Int.cast_natCast] using h'
  have hloR : (k : ℝ) ^ 2 * x.den ≤ (x.num : ℝ) * (grid : ℝ) ^ 2 := by
    rw [← hnum]
    exact_mod_cast hlo
  have hhiR : (x.num : ℝ) * (grid : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 2 * x.den := by
    rw [← hnum]
    exact_mod_cast hhi
  have hD : (0 : ℝ) < x.den := by exact_mod_cast hd
  have hG : (0 : ℝ) < grid := by norm_num [grid]
  have hk : (sqrtLower x : ℝ) = (k : ℝ) / grid := by
    simp [sqrtLower, k, a]
  rw [hk, Rat.cast_def]
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_le_div_iff₀ (pow_pos hG _) hD]
    exact hloR
  · rw [← add_div, div_pow, div_lt_div_iff₀ hD (pow_pos hG _)]
    exact hhiR

theorem sqrt_lower_le {x : ℚ} (hx : 0 ≤ x) :
    (sqrtLower x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  by_contra! h
  have hs := mul_self_lt_mul_self (Real.sqrt_nonneg (x : ℝ)) h
  nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).1]

theorem sqrt_le_upper {x : ℚ} (hx : 0 ≤ x) :
    Real.sqrt (x : ℝ) ≤ (sqrtUpper x : ℝ) := by
  have hz : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hl : (0 : ℝ) ≤ (sqrtLower x : ℝ) := by simp [sqrtLower]; positivity
  change Real.sqrt (x : ℝ) ≤
    ((if (sqrtLower x) ^ 2 = x then sqrtLower x else sqrtLower x + 1 / grid : ℚ) : ℝ)
  split
  · rename_i h
    have h' : (sqrtLower x : ℝ) ^ 2 = (x : ℝ) := by exact_mod_cast h
    by_contra! hc
    have hs := mul_self_lt_mul_self hl hc
    nlinarith only [hs, h', Real.sq_sqrt hz]
  · push_cast
    have hG : (0 : ℝ) < grid := by norm_num [grid]
    by_contra! hc
    have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ (sqrtLower x : ℝ) + 1 / grid by positivity) hc
    nlinarith only [hs, Real.sq_sqrt hz, (floor_squares hx).2]

noncomputable def exceptionalProjection (s z r : ℝ) : ℝ :=
  min s ((1 - r) * z + Real.sqrt (r * (2 - r)) * Real.sqrt (s ^ 2 - z ^ 2))

noncomputable def lossLinear (rho ss : ℝ) : ℝ :=
  rho - ss + max 0 (1 + ss - 2 * rho) / 100

theorem lossLinear_mono {rho rho' ss ss' : ℝ} (hr : rho ≤ rho') (hs : ss' ≤ ss) :
    lossLinear rho ss ≤ lossLinear rho' ss' := by
  have h (x y : ℝ) : x - y + max 0 (1 + y - 2 * x) / 100 =
      max (x - y) ((98 * x - 99 * y + 1) / 100) := by
    by_cases h : 0 ≤ 1 + y - 2 * x
    · rw [max_eq_right h, max_eq_right (by linarith : x - y ≤ (98 * x - 99 * y + 1) / 100)]
      ring
    · rw [max_eq_left (le_of_not_ge h),
        max_eq_left (by linarith : (98 * x - 99 * y + 1) / 100 ≤ x - y)]
      ring
  unfold lossLinear
  rw [h, h]
  exact max_le_max (by linarith) (by linarith)

theorem loss_n_le {n rho ss : ℝ} (hn : 101 ≤ n) :
    rho - ss + (1 + ss - 2 * rho) / (n - 1) ≤ lossLinear rho ss := by
  unfold lossLinear
  apply add_le_add_right
  by_cases h : 0 ≤ 1 + ss - 2 * rho
  · rw [max_eq_right h]
    exact div_le_div_of_nonneg_left h (by norm_num) (by linarith)
  · have h₀ : (1 + ss - 2 * rho) / (n - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by linarith)
    exact h₀.trans (div_nonneg (le_max_left _ _) (by norm_num))

theorem removalTest_sound {s z r μ : ℝ} {b : Box} (domain : Geometry s z r μ)
    (hb : b.insideUnit) (hp : b.contains s z r μ) (hc : removalTest b = true) :
    let t := r * (2 - r)
    let u := μ - t
    0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
      lossLinear (exceptionalProjection s z r) (s ^ 2) +
        u / (1 + Real.sqrt (1 - u)) + 1 / 10000 ≤
      (16 / 25) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
  let a := clip b
  let t := r * (2 - r)
  let u := μ - t
  have ha := clip_sound domain hb hp
  have hq : upperU a < 1 ∧ a.zh + 1 - a.rl + upperU a < 2 ∧
      upperLoss a + margin ≤ lowerRow a := of_decide_eq_true hc
  have hrl₀ : (0 : ℝ) ≤ a.rl := by exact_mod_cast hb.2.2.2.2.1
  have hrh₁ : (a.rh : ℝ) ≤ 1 := by exact_mod_cast hb.2.2.2.2.2
  have hsh₀ : (0 : ℝ) ≤ a.sh := domain.hs.trans ha.1.2
  have hsl₀ : (0 : ℝ) ≤ a.sl := by
    exact_mod_cast (show (0 : ℚ) ≤ a.sl from hb.1.trans (le_max_left _ _))
  have hzl₀ : (0 : ℝ) ≤ a.zl := by exact_mod_cast hb.2.2.1
  have htL : (tLower a : ℝ) ≤ t := by
    simpa [tLower] using quadratic_mono ha.2.2.1.1 domain.hr₁
  have htH : t ≤ (tUpper a : ℝ) := by
    simpa [tUpper] using quadratic_mono ha.2.2.1.2 hrh₁
  have ht₀ : 0 ≤ t := mul_nonneg domain.hr (by linarith [domain.hr₁])
  have hu₀ : 0 ≤ u := by
    have hAbs : |z + r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [domain.hz, domain.hr],
      by linarith [domain.hzs, domain.hs₁, domain.hr₁]⟩
    have h := mul_nonneg (abs_nonneg (z + r - 1)) (show 0 ≤ 2 - |z + r - 1| by linarith)
    dsimp [u, t]
    linarith only [domain.parity, h]
  have huH : u ≤ (upperU a : ℝ) := by
    have h : u ≤ (a.mh : ℝ) - (tLower a : ℝ) := sub_le_sub ha.2.2.2.2 htL
    exact h.trans (by simp [upperU, Rat.cast_max])
  have hu₁ : (upperU a : ℝ) < 1 := by exact_mod_cast hq.1
  have hzsum : (a.zh : ℝ) + 1 - (a.rl : ℝ) + (upperU a : ℝ) < 2 := by
    exact_mod_cast hq.2.1
  refine ⟨hu₀, huH.trans_lt hu₁, ?_, ?_⟩
  · linarith only [ha.2.1.2, ha.2.2.1.1, huH, hzsum]
  have hProjection : exceptionalProjection s z r ≤ (upperRho a : ℝ) := by
    unfold exceptionalProjection upperRho
    push_cast
    apply min_le_min ha.1.2
    apply add_le_add
    · exact mul_le_mul (by linarith only [ha.2.2.1.1]) ha.2.1.2 domain.hz
        (by linarith only [ha.2.2.1.1, domain.hr₁])
    · have hA₀ : 0 ≤ tUpper a := by exact_mod_cast ht₀.trans htH
      have hB₀ : (0 : ℚ) ≤ max 0 (a.sh ^ 2 - a.zl ^ 2) := le_max_left _ _
      have hA := (Real.sqrt_le_sqrt htH).trans (sqrt_le_upper hA₀)
      have hB' : s ^ 2 - z ^ 2 ≤ ((max 0 (a.sh ^ 2 - a.zl ^ 2) : ℚ) : ℝ) := by
        push_cast
        exact (sub_le_sub (pow_le_pow_left₀ domain.hs ha.1.2 2)
          (pow_le_pow_left₀ hzl₀ ha.2.1.1 2)).trans (le_max_right _ _)
      have hB := (Real.sqrt_le_sqrt hB').trans (sqrt_le_upper hB₀)
      exact mul_le_mul hA hB (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hA)
  have hDisp : u / (1 + Real.sqrt (1 - u)) ≤ (upperDisplacement a : ℝ) := by
    have hq₀ : (0 : ℚ) ≤ 1 - upperU a := sub_nonneg.mpr hq.1.le
    have hrad : ((1 - upperU a : ℚ) : ℝ) ≤ 1 - u := by push_cast; linarith only [huH]
    have hD := (sqrt_lower_le hq₀).trans (Real.sqrt_le_sqrt hrad)
    have hl₀ : (0 : ℝ) ≤ (sqrtLower (1 - upperU a) : ℝ) := by simp [sqrtLower]; positivity
    simp only [upperDisplacement, Rat.cast_div, Rat.cast_add, Rat.cast_one]
    exact div_le_div₀ (hu₀.trans huH) huH (by linarith) (by linarith only [hD])
  have hLoss : lossLinear (exceptionalProjection s z r) (s ^ 2) +
      u / (1 + Real.sqrt (1 - u)) ≤ (upperLoss a : ℝ) := by
    have h := lossLinear_mono hProjection (pow_le_pow_left₀ hsl₀ ha.1.1 2)
    simpa [upperLoss, lossLinear, Nmin, show (101 : ℝ) - 1 = 100 by norm_num] using
      add_le_add h hDisp
  have hRow : (lowerRow a : ℝ) ≤
      (16 / 25) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
    simp [lowerRow, gainScale, logLower, Nmin]
    linarith only [htL, ha.2.2.2.2]
  have hfin : (upperLoss a : ℝ) + 1 / 10000 ≤ (lowerRow a : ℝ) := by
    have h : ((upperLoss a + margin : ℚ) : ℝ) ≤ (lowerRow a : ℝ) := Rat.cast_le.mpr hq.2.2
    simpa [margin] using h
  exact (add_le_add_left hLoss _).trans (hfin.trans hRow)

end FrameUniformCertificate


namespace FrameUniformCertificate

theorem defect_le_distance_to_even {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (k : ℤ) :
    |(|a| - |b|)| ≤ |a - b - 2 * (k : ℝ)| := by
  have h₀ : |(|a| - |b|)| ≤ |a - b| := by
    rw [abs_le]
    constructor
    · have h := abs_add_le (b - a) a
      rw [sub_add_cancel, abs_sub_comm b a] at h
      linarith only [h]
    · have h := abs_add_le (a - b) b
      rw [sub_add_cancel] at h
      linarith only [h]
  have h₂ : |(|a| - |b|)| ≤ 2 - |a - b| := by
    have h := abs_sub a b
    rcases le_total |a| |b| with h₁ | h₁
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [hb, h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [ha, h]
  obtain rfl | hk := eq_or_ne k 0
  · simpa using h₀
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h : (1 : ℤ) ≤ |k| := by
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    exact_mod_cast h
  have hterm : 2 * |(k : ℝ)| ≤ |a - b - 2 * (k : ℝ)| + |a - b| := by
    have h := abs_add_le (2 * (k : ℝ) - (a - b)) (a - b)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_sub_comm (2 * (k : ℝ)) (a - b)] at h
    exact h
  linarith only [h₂, hk₁, hterm]

theorem rest_parity {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (j : Fin n) (heven : Even (n - 1)) (hX : |∑ i, x i| ≤ 1) :
    let g := |(|∑ i, x i| - |x j|)|
    g * (2 - g) ≤ ∑ i ∈ Finset.univ.erase j, (1 - (x i)^2) := by
  classical
  let rest : Finset (Fin n) := Finset.univ.erase j
  let X := ∑ i, x i
  let g := |(|X| - |x j|)|
  let d (i : Fin n) := 1 - |x i|
  let D := ∑ i ∈ rest, d i
  let sign (i : Fin n) : ℤ := if 0 ≤ x i then 1 else -1
  let bit (i : Fin n) : ℤ := if 0 ≤ x i then 1 else 0
  have hsign (i : Fin n) : sign i = 2 * bit i - 1 := by
    by_cases h : 0 ≤ x i <;> simp [sign, bit, h]
  have hc : rest.card = n - 1 := by simp [rest]
  obtain ⟨k, hk⟩ := heven
  have hsum : (∑ i ∈ rest, sign i) = 2 * ((∑ i ∈ rest, bit i) - (k : ℤ)) := by
    simp only [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hc, hk]
    push_cast
    ring
  have hrem : (∑ i ∈ rest, x i) + x j = X :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hdist (i : Fin n) : |x i - (sign i : ℝ)| = d i := by
    rw [abs_sub_comm]
    by_cases hz : 0 ≤ x i
    · simp [sign, d, hz, abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp (hx i)).2)]
    · have ht := (abs_le.mp (hx i)).1
      simp [sign, d, hz, abs_of_neg (lt_of_not_ge hz),
        abs_of_nonpos (show -1 - x i ≤ 0 by linarith), add_comm]
  have herr := Finset.abs_sum_le_sum_abs (fun i => x i - (sign i : ℝ)) rest
  simp only [Finset.sum_sub_distrib, hdist] at herr
  have hcast : ((∑ i ∈ rest, sign i : ℤ) : ℝ) =
      2 * (((∑ i ∈ rest, bit i) - (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsum
  push_cast only [Int.cast_sum] at hcast
  rw [hcast, show (∑ i ∈ rest, x i) = X - x j by linarith only [hrem]] at herr
  have hg : g ≤ D :=
    (defect_le_distance_to_even hX (hx j) ((∑ i ∈ rest, bit i) - (k : ℤ))).trans herr
  have hd (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (hx i)
  have hg₁ : g ≤ 1 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hx j, abs_nonneg X], by linarith only [hX, abs_nonneg (x j)]⟩
  have hterm (i : Fin n) : 1 - (x i)^2 = d i * (2 - d i) := by
    dsimp [d]
    nlinarith only [sq_abs (x i)]
  have hsum' : (∑ i ∈ rest, (1 - (x i)^2)) = 2 * D - ∑ i ∈ rest, (d i)^2 := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      (Finset.sum_congr (s₁ := rest) rfl fun i _ => by rw [hterm]; ring :
        (∑ i ∈ rest, (1 - (x i)^2)) = ∑ i ∈ rest, (2 * d i - (d i)^2))
  change g * (2 - g) ≤ _
  by_cases hD : 1 ≤ D
  · have hle : D ≤ ∑ i ∈ rest, (1 - (x i)^2) := Finset.sum_le_sum fun i _ => by
      rw [hterm]
      have h : d i ≤ 1 := by dsimp [d]; linarith only [abs_nonneg (x i)]
      nlinarith only [mul_nonneg (hd i) (sub_nonneg.mpr h)]
    nlinarith only [hD, hle, sq_nonneg (g - 1)]
  · have hpoint (i : Fin n) (hi : i ∈ rest) : (d i)^2 ≤ d i * D := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hd j) hi) (hd i)
    have hs : (∑ i ∈ rest, (d i)^2) ≤ D ^ 2 := by
      simpa only [← Finset.sum_mul, pow_two] using (Finset.sum_le_sum hpoint)
    rw [hsum']
    have h := quadratic_mono hg (le_of_not_ge hD)
    nlinarith only [h, hs]

end FrameUniformCertificate


namespace FrameUniformCertificate

/-- A passing rational tree gives either the energy estimate or the sign
conditions and a positive quantitative margin for deleting a pair. -/
theorem verified_geometry {s z r μ : ℝ} (domain : Geometry s z r μ)
    {certificate : Certificate} (hcheck : check rootBox certificate = true) :
    1 - s ^ 2 ≤ realLowerEnergy s r r μ μ ∨
      let t := r * (2 - r)
      let u := μ - t
      0 ≤ u ∧ u < 1 ∧ z + 1 - r + u < 2 ∧
        lossLinear (exceptionalProjection s z r) (s ^ 2) +
          u / (1 + Real.sqrt (1 - u)) + 1 / 10000 ≤
        (16 / 25) * ((693 / 1000) * (1 - 1 / 101) - (1 - t + μ / 101)) := by
  have hr : rootBox.insideUnit := by norm_num [rootBox, Box.insideUnit]
  have hp : rootBox.contains s z r μ := by
    norm_num [rootBox, Box.contains]
    exact ⟨⟨domain.hs, domain.hs₁⟩, ⟨domain.hz, domain.hzs.trans domain.hs₁⟩,
      ⟨domain.hr, domain.hr₁⟩, ⟨by linarith only [domain.lower], by linarith only [domain.upper]⟩⟩
  obtain ⟨b, hb, hpoint, hempty | henergy | hremoval⟩ := cover certificate rootBox hr hp hcheck
  · have hf := feasible_for_point domain hb hpoint
    rw [hempty] at hf
    contradiction
  · exact Or.inl (energyTest_sound domain hb hpoint henergy)
  · exact Or.inr (removalTest_sound domain hb hpoint hremoval)

end FrameUniformCertificate



#print axioms FrameUniformCertificate.cover
#print axioms FrameUniformCertificate.feasible_for_point
#print axioms FrameUniformCertificate.energyTest_sound
#print axioms FrameUniformCertificate.removalTest_sound
#print axioms FrameUniformCertificate.rest_parity
#print axioms FrameUniformCertificate.verified_geometry
