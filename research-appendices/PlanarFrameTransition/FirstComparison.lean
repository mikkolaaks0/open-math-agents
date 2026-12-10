import OMAReductions.R_arxiv_2212_04444_R1_H1_R2

/-!
# The first planar frame-potential comparison

An elementary five-vector energy estimate gives p(5) ≥ 8/5. A
three-vector configuration with absolute pairwise inner products 1/2
shows p(3) ≤ 8/5.
-/

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology

namespace FrameTransition

-- Core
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

private noncomputable def defectSum {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2)

private theorem defectSum_nonneg {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X) :
    0 ≤ defectSum X := by
  unfold defectSum
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (dot_sq_le_one hX i j))

private theorem sum_dot₂ {N : ℕ} (X : Configuration N) (i : Fin N) :
    (∑ j, dot₂ X i j) = x₂ X i * momentX X + y₂ X i * momentY X := by
  change (∑ j, (x₂ X i * x₂ X j + y₂ X i * y₂ X j)) =
    x₂ X i * (∑ j, x₂ X j) + y₂ X i * (∑ j, y₂ X j)
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

private theorem sum_sum_dot₂ {N : ℕ} (X : Configuration N) :
    (∑ i, ∑ j, dot₂ X i j) = momentSq X := by
  simp only [sum_dot₂, Finset.sum_add_distrib, ← Finset.sum_mul, momentSq, pow_two]
  rfl

/-- Every list of an odd number of sign choices has a nonzero signed sum.
Replacing bounded real numbers by their signs bounds the loss in their first moment. -/
private theorem odd_sign_defect (k : ℕ) (d : Fin (2*k+1) → ℝ)
    (hd : ∀ j, (d j)^2 ≤ 1) : 1 - (∑ j, d j)^2 ≤ 2 * ∑ j, (1 - (d j)^2) := by
  classical
  let bit (j : Fin (2*k+1)) : ℤ := if 0 ≤ d j then 1 else 0
  let sign (j : Fin (2*k+1)) : ℤ := 2 * bit j - 1
  let σ (j : Fin (2*k+1)) : ℝ := sign j
  have hcount : (∑ j, sign j) = 2 * (∑ j, bit j) - ((2*k+1 : ℕ) : ℤ) := by
    simp [sign, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsign : 1 ≤ |∑ j, σ j| := by
    have hne : (∑ j, sign j) ≠ 0 := by
      intro hz
      push_cast at hcount
      omega
    have h : (1 : ℤ) ≤ |∑ j, sign j| := by
      rcases lt_or_gt_of_ne hne with hn | hp
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hp]; omega
    change (1 : ℝ) ≤ |∑ j, (sign j : ℝ)|
    exact_mod_cast h
  have herror (j : Fin (2*k+1)) : |σ j - d j| ≤ 1 - (d j)^2 := by
    have ha : |d j| ≤ 1 := by nlinarith [hd j, sq_abs (d j), abs_nonneg (d j)]
    have hs : (d j)^2 ≤ |d j| := by
      nlinarith [sq_abs (d j), mul_nonneg (abs_nonneg (d j)) (sub_nonneg.mpr ha)]
    by_cases h : 0 ≤ d j
    · have h' : d j ≤ 1 := abs_le.mp ha |>.2
      have hσ : σ j = 1 := by norm_num [σ, sign, bit, h]
      rw [hσ, abs_of_nonneg (sub_nonneg.mpr h')]
      rw [abs_of_nonneg h] at hs
      linarith
    · have h' : -1 ≤ d j := abs_le.mp ha |>.1
      have hσ : σ j = -1 := by simp [σ, sign, bit, h]
      rw [hσ, abs_of_nonpos (by linarith : -1 - d j ≤ 0)]
      rw [abs_of_neg (lt_of_not_ge h)] at hs
      linarith
  have herr := (Finset.abs_sum_le_sum_abs (fun j => σ j - d j) Finset.univ).trans
    (Finset.sum_le_sum fun j _ => herror j)
  rw [Finset.sum_sub_distrib] at herr
  have htri : |∑ j, σ j| ≤ |(∑ j, σ j) - ∑ j, d j| + |∑ j, d j| := by
    calc
      _ = |((∑ j, σ j) - (∑ j, d j)) + ∑ j, d j| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have habs : 1 - |∑ j, d j| ≤ ∑ j, (1 - (d j)^2) := by linarith
  nlinarith only [habs, sq_abs (∑ j, d j), sq_nonneg (|∑ j, d j| - 1)]

private theorem defect_estimate (k : ℕ) {X : Configuration (2*k+1)} (hX : UnitConfiguration X) :
    ((2*k+1 : ℕ) : ℝ) * (1 - momentSq X) ≤ 8 * defectSum X := by
  have hrow (i : Fin (2*k+1)) :
      1 - momentSq X ≤ 8 * ∑ j, dot X i j ^ 2 * (1 - dot X i j ^ 2) := by
    have hs (j : Fin (2*k+1)) : (dot₂ X i j)^2 ≤ 1 := by
      rw [dot₂_eq hX]
      nlinarith only [dot_sq_le_one hX i j, sq_nonneg (dot X i j),
        mul_nonneg (sq_nonneg (dot X i j)) (sub_nonneg.mpr (dot_sq_le_one hX i j))]
    have hproj : (∑ j, dot₂ X i j)^2 ≤ momentSq X := by
      rw [sum_dot₂]
      let c := x₂ X i * momentY X - y₂ X i * momentX X
      calc
        _ ≤ (x₂ X i * momentX X + y₂ X i * momentY X)^2 + c^2 :=
          le_add_of_nonneg_right (sq_nonneg c)
        _ = ((x₂ X i)^2 + (y₂ X i)^2) * momentSq X := by unfold c momentSq; ring
        _ = _ := by rw [unit₂ hX i, one_mul]
    have hpoly (j : Fin (2*k+1)) :
        1 - (dot₂ X i j)^2 = 4 * (dot X i j ^ 2 * (1 - dot X i j ^ 2)) := by
      rw [dot₂_eq hX]
      ring
    have h := odd_sign_defect k (dot₂ X i) hs
    simp_rw [hpoly, ← Finset.mul_sum] at h
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*k+1)))) fun i _ => hrow i
  simpa only [defectSum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using h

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

private theorem power_gain (t p : ℝ) (ht : 0 ≤ t) (htsq : t^2 ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 2) : t^2 + ((2-p)/2) * (t^2 * (1-t^2)) ≤ Real.rpow t p := by
  by_cases hz : t = 0
  · simp [hz, Real.zero_rpow hp.ne']
  have ha : 0 < t^2 := (sq_pos_of_pos (lt_of_le_of_ne ht (Ne.symm hz)))
  let δ : ℝ := (2-p)/2
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ₁ : δ ≤ 1 := by dsimp [δ]; linarith
  have hb : (t^2 : ℝ) ^ δ ≤ 1 - δ * (1-t^2) := by
    have h := rpow_one_add_le_one_add_mul_self (s := t^2 - 1)
      (by linarith only [sq_nonneg t]) hδ₀ hδ₁
    rw [show 1 + (t^2 - 1) = t^2 by ring] at h
    convert h using 1 <;> ring
  have haq : t^2 ≤ (t^2 : ℝ) ^ (p/2) := by
    calc
      _ = (t^2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha htsq (by linarith)
  have hfactor : (t^2 : ℝ) ^ (p/2) * (t^2 : ℝ) ^ δ = t^2 := by
    rw [← Real.rpow_add ha, show p/2 + δ = 1 by unfold δ; ring, Real.rpow_one]
  have hg := mul_le_mul haq (show δ * (1-t^2) ≤ 1 - (t^2 : ℝ)^δ by linarith)
    (mul_nonneg hδ₀ (sub_nonneg.mpr htsq)) (Real.rpow_nonneg ha.le _)
  have hr : (t^2 : ℝ) ^ (p/2) * (1 - (t^2 : ℝ) ^ δ) =
      (t^2 : ℝ) ^ (p/2) - t^2 := by rw [mul_sub, mul_one, hfactor]
  rw [hr] at hg
  have hpow : (t^2 : ℝ) ^ (p/2) = Real.rpow t p := by
    rw [← Real.rpow_natCast_mul ht 2]
    congr 1 <;> push_cast <;> ring
  rw [hpow] at hg
  dsimp [δ] at hg
  calc
    _ = t^2 + t^2 * ((2-p)/2 * (1-t^2)) := by ring
    _ ≤ t^2 + (Real.rpow t p - t^2) := add_le_add_right hg _
    _ = _ := by ring

private theorem total_gain (p : ℝ) {N : ℕ} {X : Configuration N}
    (hX : UnitConfiguration X) (hp : 0 < p) (hp' : p ≤ 2) :
    total 2 X + ((2-p)/2) * defectSum X ≤ total p X := by
  have h (i j : Fin N) :
      Real.rpow |dot X i j| 2 + ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2))
        ≤ Real.rpow |dot X i j| p := by
    have hterm := power_gain |dot X i j| p (abs_nonneg _) (by rw [sq_abs]; exact dot_sq_le_one hX i j) hp hp'
    rw [sq_abs] at hterm
    simpa only [dot_rpow_two] using hterm
  have hsum : (∑ i, ∑ j, (Real.rpow |dot X i j| 2 +
      ((2-p)/2) * (dot X i j ^ 2 * (1 - dot X i j ^ 2)))) ≤ total p X := by
    unfold total
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simpa only [total, defectSum, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

end FrameCore

-- Upper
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

-- Three
private def goodCutoffs (k : ℕ) : Set ℝ :=
  {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}

private theorem zero_good (k : ℕ) : 0 ∈ goodCutoffs k := by
  intro p hp hlt
  exact (not_lt_of_ge hp.le hlt).elim

private theorem three_cutoff_upper : transition 1 ≤ (8 : ℝ)/5 := by
  let Y : Configuration 3 := ![![1, 0], ![1/2, Real.sqrt 3/2], ![-(1/2), Real.sqrt 3/2]]
  have hsqrt : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hY : UnitConfiguration Y := by
    intro i
    fin_cases i <;> norm_num [Y, Fin.sum_univ_two] <;> nlinarith only [hsqrt]
  have hdot (i j : Fin 3) (hne : i ≠ j) : |FrameCore.dot Y i j| = 1/2 := by
    fin_cases i <;> fin_cases j
    all_goals try exact (hne rfl).elim
    all_goals
      have h : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3/4 := by nlinarith only [hsqrt]
      norm_num [FrameCore.dot, Y, h]
  let p : ℝ := 8/5
  let b : ℝ := Real.rpow (1/2 : ℝ) p
  have hb : b^5 = (1/2 : ℝ)^8 := by
    calc
      b^5 = ((1/2 : ℝ)^p) ^ ((5 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (1/2 : ℝ) ^ (p*((5 : ℕ) : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = _ := by
        have h : p * ((5 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) := by norm_num [p]
        rw [h, Real.rpow_natCast]
  have hbs : b < 1/3 := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3) h 5
    rw [hb] at hpow
    norm_num at hpow
  have hrows (i : Fin 3) :
      (∑ j ∈ Finset.univ.erase i, Real.rpow |∑ c : Fin 2, Y i c * Y j c| p) = 2*b := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, b := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Fin.sum_univ_two]
        change Real.rpow |FrameCore.dot Y i j| p = b
        rw [hdot i j (Finset.mem_erase.mp hj).1.symm]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
  have hy : framePotential p Y = 6*b := by
    unfold framePotential
    simp only [hrows, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num <;> ring
  have haxes : framePotential p (repeatedAxes 1) = 2 := by
    rw [axis_power 1 (by norm_num [p])]
    have h := (FrameCore.potential_add_card 2 (axis_unit 1)).trans
      (FrameCore.total_two (axis_unit 1))
    norm_num [FrameCore.momentSq, axis_momentX, axis_momentY] at h
    linarith only [h]
  change sSup (goodCutoffs 1) ≤ p
  refine csSup_le ⟨0, zero_good 1⟩ ?_
  intro q hq
  by_contra! hpq
  have hopt := hq p (by norm_num [p]) hpq Y hY
  linarith only [hopt, haxes, hy, hbs]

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

-- ScalarFive
private theorem five_root_data (a : ℝ) (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 ≤ b ∧ b^5 = a ∧ b^4 = a^(4/5 : ℝ) := by
  refine ⟨a^(1/5 : ℝ), Real.rpow_nonneg ha _, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast ha]
    norm_num
  · rw [← Real.rpow_mul_natCast ha]
    norm_num

private theorem five_power_gain (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a*(1-a)/5 + (3/25)*a*(1-a)^2 ≤ a^(4/5 : ℝ)-a := by
  obtain ⟨b,hb,h5,h4⟩ := five_root_data a ha
  have hb1 : b ≤ 1 := by
    by_contra! h
    have hp : (1 : ℝ)^5 < b^5 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    rw [h5] at hp
    norm_num at hp
    linarith
  have hdiff : 0 ≤ 1-b := sub_nonneg.mpr hb1
  rw [← h4,← h5]
  apply sub_nonneg.mp
  calc
    0 ≤ b^4*(1-b)^3*(25+42*b+51*b^2+52*b^3+45*b^4+30*b^5+18*b^6+9*b^7+3*b^8)/25 := by
      positivity
    _ = _ := by ring

private theorem five_power_gain_small (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1/10) :
    a/2 ≤ a^(4/5 : ℝ)-a := by
  obtain ⟨b,hb,h5,h4⟩ := five_root_data a ha
  have hb' : b ≤ 2/3 := by
    by_contra! h
    have hp : (2/3 : ℝ)^5 ≤ b^5 := pow_le_pow_left₀ (by norm_num) h.le 5
    rw [h5] at hp
    norm_num at hp
    linarith
  rw [← h4,← h5]
  apply sub_nonneg.mp
  calc
    0 ≤ b^4*(1-3/2*b) := mul_nonneg (by positivity) (by linarith)
    _ = _ := by ring

-- FiveDefs
open FrameCore

private noncomputable def fiveB (X : Configuration 5) : ℝ :=
  ∑ i, ∑ j, (1 - dot₂ X i j ^ 2)

private theorem five_sep (a b : Fin 5 → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private theorem five_cube_nonneg (X : Configuration 5) :
    0 ≤ ∑ i, ∑ j, (dot₂ X i j)^3 := by
  let a := x₂ X
  let b := y₂ X
  have h (i j : Fin 5) : (dot₂ X i j)^3 =
      (a i)^3*(a j)^3 + 3*((a i^2*b i)*(a j^2*b j)) +
      3*((a i*b i^2)*(a j*b j^2)) + (b i)^3*(b j)^3 := by
    change (a i*a j+b i*b j)^3 = _
    ring
  simp_rw [h]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [sq_nonneg (∑ i, (a i)^3), sq_nonneg (∑ i, (a i)^2*b i),
    sq_nonneg (∑ i, a i*(b i)^2), sq_nonneg (∑ i, (b i)^3)]

private theorem five_round (d : Fin 5 → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2) := by
  classical
  let r (i : Fin 5) := 1 - |d i|
  let sign (i : Fin 5) : ℤ := if 0 ≤ d i then 1 else -1
  let σ (i : Fin 5) : ℝ := sign i
  have ha (i : Fin 5) : |d i| ≤ 1 := by
    nlinarith only [hd i, sq_abs (d i), abs_nonneg (d i)]
  have hr (i : Fin 5) : 0 ≤ r i := sub_nonneg.mpr (ha i)
  have he (i : Fin 5) : |σ i - d i| = r i := by
    by_cases h : 0 ≤ d i
    · have h' := (abs_le.mp (ha i)).2
      simp [σ, sign, r, h, abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr h')]
    · have h' := (abs_le.mp (ha i)).1
      simp [σ, sign, r, h, abs_of_neg (lt_of_not_ge h),
        abs_of_nonpos (show -1 - d i ≤ 0 by linarith), add_comm]
  have hs : 1 ≤ |∑ i, σ i| := by
    let bit (i : Fin 5) : ℤ := if 0 ≤ d i then 1 else 0
    have hid (i : Fin 5) : sign i = 2 * bit i - 1 := by
      by_cases h : 0 ≤ d i <;> simp [bit, sign, h]
    have hcnt : (∑ i, sign i) = 2 * (∑ i, bit i) - 5 := by
      simp [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hh : (1:ℤ) ≤ |∑ i, sign i| := by
      rw [hcnt]
      by_cases h : 0 ≤ 2 * (∑ i, bit i) - 5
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
  have hterm (i : Fin 5) : 1 - (d i)^2 = 2*r i - (r i)^2 := by
    unfold r
    nlinarith only [sq_abs (d i)]
  have hsum : (∑ i, (1 - (d i)^2)) = 2*(∑ i, r i) - ∑ i, (r i)^2 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hbig : 1 ≤ ∑ i, r i
  · have leterm (i : Fin 5) : r i ≤ 1 - (d i)^2 := by
      unfold r
      nlinarith only [sq_abs (d i), mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr (ha i))]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => leterm i
    nlinarith only [hh, hbig, sq_nonneg (∑ i, d i)]
  · have hsq : (∑ i, (r i)^2) ≤ (∑ i, r i)^2 := by
      have hte (i : Fin 5) : (r i)^2 ≤ r i*(∑ j, r j) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hr j)
          (Finset.mem_univ i)) (hr i)
      simpa only [← Finset.sum_mul, pow_two] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hte i)
    have hsq2 := mul_self_le_mul_self (show 0 ≤ 1 - ∑ i, r i by linarith)
      (show 1 - ∑ i, r i ≤ |∑ i, d i| by linarith)
    rw [hsum]
    nlinarith only [hsq2, hsq, sq_abs (∑ i, d i)]

private theorem five_gram_bound (X : Configuration 5) (hX : UnitConfiguration X) :
    2*(1-momentSq X)*(5-(1-momentSq X)) ≤ fiveB X := by
  let x := x₂ X
  let y := y₂ X
  let A : ℝ := ∑ i, (y i)^2
  let D : ℝ := ∑ i, (x i)^2
  let C : ℝ := -(∑ i, x i * y i)
  let δ : ℝ := 1-momentSq X
  have hnorm (i : Fin 5) : (x i)^2+(y i)^2=1 := unit₂ hX i
  have trace : A+D=5 := by
    have h : (∑ i, ((x i)^2+(y i)^2)) = ∑ _ : Fin 5, (1:ℝ) :=
      Finset.sum_congr rfl fun i _ => hnorm i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    norm_num at h
    change (∑ i, (y i)^2) + (∑ i, (x i)^2) = 5
    linarith only [h]
  have hgram (i j : Fin 5) : (dot₂ X i j)^2 =
      (x i)^2*(x j)^2 + 2*((x i*y i)*(x j*y j)) + (y i)^2*(y j)^2 := by
    change (x i*x j+y i*y j)^2 = _
    ring
  have hB : fiveB X = 25-(D^2+2*C^2+A^2) := by
    unfold fiveB
    simp only [hgram, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [A, D, C]
    ring
  have ray (a b : ℝ) (hh : a^2+b^2=1) :
      δ ≤ A*a^2 + 2*C*a*b + D*b^2 := by
    let d (i : Fin 5) := a*x i + b*y i
    have hi (i : Fin 5) :
        (d i)^2 + (a*y i-b*x i)^2 = 1 := by
      calc
        _ = (a^2+b^2)*((x i)^2+(y i)^2) := by dsimp [d]; ring
        _ = 1 := by rw [hh, hnorm]; norm_num
    have hr := five_round d fun i => by nlinarith only [hi i, sq_nonneg (a*y i-b*x i)]
    have hproj : (∑ i, d i)^2 ≤ momentSq X := by
      have hs : (∑ i, d i) = a*momentX X+b*momentY X := by
        change (∑ i, (a*x i+b*y i)) = a*(∑ i, x i)+b*(∑ i, y i)
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hs]
      calc
        _ ≤ (a*momentX X+b*momentY X)^2+(a*momentY X-b*momentX X)^2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        _ = (a^2+b^2)*momentSq X := by unfold momentSq; ring
        _ = _ := by rw [hh,one_mul]
    have he (i : Fin 5) : 1-(d i)^2 =
        a^2*(y i)^2 - (2*a*b)*(x i*y i) + b^2*(x i)^2 := by
      nlinarith only [hi i]
    have hval : (∑ i, (1-(d i)^2)) = A*a^2 + 2*C*a*b + D*b^2 := by
      simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [A,C,D]
      ring
    dsimp [δ]
    linarith only [hr, hval, hproj]
  have ray' (u v : ℝ) : 0 ≤ (A-δ)*u^2 + 2*C*u*v+(D-δ)*v^2 := by
    by_cases hz : u^2+v^2=0
    · have hu : u=0 := by nlinarith only [hz, sq_nonneg u, sq_nonneg v]
      have hv : v=0 := by nlinarith only [hz, sq_nonneg u, sq_nonneg v]
      simp [hu,hv]
    let r := Real.sqrt (u^2+v^2)
    have hrp : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hz))
    have hr : r^2=u^2+v^2 := Real.sq_sqrt (by positivity)
    have hunit : (u/r)^2+(v/r)^2=1 := by field_simp [hrp.ne']; linarith only [hr]
    have he := mul_le_mul_of_nonneg_right (ray (u/r) (v/r) hunit) (sq_nonneg r)
    have hhom :
        (A*(u/r)^2+2*C*(u/r)*(v/r)+D*(v/r)^2)*r^2 =
          A*u^2+2*C*u*v+D*v^2 := by field_simp [hrp.ne']
    rw [hhom,hr] at he
    nlinarith only [he]
  have hD : 0 ≤ D-δ := by simpa using ray' 0 1
  have detQ : 0 ≤ (A-δ)*(D-δ)-C^2 := by
    by_cases hd : D-δ=0
    · have h := ray' (2*C) (-(A-δ+1))
      rw [hd] at h ⊢
      nlinarith only [h]
    · have hDp : 0 < D-δ := lt_of_le_of_ne hD (Ne.symm hd)
      have h := ray' (D-δ) (-C)
      have he : 0 ≤ (D-δ)*((A-δ)*(D-δ)-C^2) := by
        nlinarith only [h]
      exact nonneg_of_mul_nonneg_right he hDp
  change 2*δ*(5-δ) ≤ fiveB X
  rw [hB]
  nlinarith only [detQ, trace, congrArg (fun z : ℝ => z^2) trace,
    congrArg (fun z : ℝ => z*δ) trace]

-- CrossFive
private theorem cross_five_scalar {u v w z : ℝ} (hu : u^2+v^2=1)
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

private theorem cross_five_inner {N : ℕ} (X : Configuration N)
    (A B : Finset (Fin N)) :
    (∑ i ∈ A, ∑ j ∈ B, dot₂ X i j) =
      (∑ i ∈ A, x₂ X i)*(∑ j ∈ B, x₂ X j) +
      (∑ i ∈ A, y₂ X i)*(∑ j ∈ B, y₂ X j) := by
  simp only [dot₂, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_comm

private theorem cross_five_split {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) +
      (∑ i ∈ Aᶜ, ∑ j ∈ A, f i j) + (∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, f i j) := by
  classical
  have h (i : Fin N) : (∑ j, f i j) = (∑ j ∈ A, f i j) + ∑ j ∈ Aᶜ, f i j :=
    (Finset.sum_add_sum_compl A (f i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j, f i j)]
  simp only [h, Finset.sum_add_distrib]
  ring

private theorem cross_five_dot_le {N : ℕ} {X : Configuration N} (hX : UnitConfiguration X)
    (i j : Fin N) : dot₂ X i j ≤ 1 := by
  rw [dot₂_eq hX]
  linarith [dot_sq_le_one hX i j]

private theorem cross_five_moment (X : Configuration 5) (hX : UnitConfiguration X)
    (A : Finset (Fin 5)) (hA : 1 ≤ A.card) (hA' : A.card ≤ 2) :
    1 - momentSq X ≤
      (∑ i ∈ A, ∑ j ∈ Aᶜ, dot X i j ^ 2) + (∑ i ∈ Aᶜ, ∑ j ∈ A, dot X i j ^ 2) := by
  classical
  let x := fun S : Finset (Fin 5) => ∑ i ∈ S, x₂ X i
  let y := fun S : Finset (Fin 5) => ∑ i ∈ S, y₂ X i
  have he (S T : Finset (Fin 5)) : (∑ i ∈ S, ∑ j ∈ T, dot₂ X i j)
      = x S * x T + y S * y T := cross_five_inner X S T
  have hS (S T : Finset (Fin 5)) : 2 * (∑ i ∈ S, ∑ j ∈ T, dot X i j ^ 2)
      = S.card*T.card + (x S*x T+y S*y T) := by
    rw [← he]
    have h (i j : Fin 5) : 2 * dot X i j ^ 2 = 1+dot₂ X i j := by rw [dot₂_eq hX]; ring
    simp only [Finset.mul_sum, h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hn : x A*x A + y A*y A ≤ (A.card : ℝ)^2 := by
    rw [← he]
    simpa [nsmul_eq_mul, pow_two] using (Finset.sum_le_sum (s := A) fun i _ =>
      Finset.sum_le_sum (s := A) fun j _ => cross_five_dot_le hX i j)
  have hm : momentSq X = (x A + x Aᶜ)^2 + (y A + y Aᶜ)^2 := by
    unfold momentSq momentX momentY
    change (∑ i, x₂ X i)^2 + (∑ i, y₂ X i)^2 = _
    rw [← Finset.sum_add_sum_compl A (x₂ X), ← Finset.sum_add_sum_compl A (y₂ X)]
  have hc : A.card + Aᶜ.card = 5 := by simp
  have hnum : 1 ≤ (A.card : ℝ)*Aᶜ.card - 5*(A.card : ℝ)^2/4 := by
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with ha|ha
    · have hb : Aᶜ.card = 4 := by omega
      norm_num [ha,hb]
    · have hb : Aᶜ.card = 3 := by omega
      norm_num [ha,hb]
  rw [hm]
  nlinarith only [hS A Aᶜ,hS Aᶜ A,hn,hnum,
      sq_nonneg (x Aᶜ + 3*x A/2),sq_nonneg (y Aᶜ + 3*y A/2)]

private theorem cross_five_finish (X : Configuration 5) (hX : UnitConfiguration X)
    (A : Finset (Fin 5)) (hA : 1 ≤ A.card) (hA' : A.card ≤ 2)
    (hsmall : ∀ i ∈ A, ∀ j ∈ Aᶜ, dot X i j ^ 2 ≤ 1/10) :
    1 - momentSq X ≤ 2*(total (8/5) X - total 2 X) := by
  classical
  let g (i j : Fin 5) := Real.rpow |dot X i j| (8/5) - dot X i j ^ 2
  have hg (i j : Fin 5) : g i j = (dot X i j ^ 2) ^ (4/5 : ℝ) - dot X i j ^ 2 := by
    change _ - _ = _ - _
    congr 1
    rw [← sq_abs (dot X i j), ← Real.rpow_natCast_mul (abs_nonneg _) 2]
    norm_num
  have hn (i j : Fin 5) : 0 ≤ g i j := by
    rw [hg]
    have h := five_power_gain (dot X i j ^ 2) (sq_nonneg _) (dot_sq_le_one hX _ _)
    have h₀ := sub_nonneg.mpr (dot_sq_le_one hX i j)
    have h₁ := mul_nonneg (sq_nonneg (dot X i j)) h₀
    have h₂ := mul_nonneg (sq_nonneg (dot X i j)) (sq_nonneg (1-dot X i j^2))
    linarith
  have hs (i j : Fin 5) (h : dot X i j^2 ≤ 1/10) : dot X i j^2 ≤ 2*g i j := by
    rw [hg]
    linarith [five_power_gain_small (dot X i j^2) (sq_nonneg _) h]
  have hh (S T : Finset (Fin 5)) (h : ∀ i ∈ S, ∀ j ∈ T, dot X i j^2 ≤ 1/10) :
      (∑ i ∈ S, ∑ j ∈ T, dot X i j^2) ≤ 2*(∑ i ∈ S, ∑ j ∈ T, g i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hs i j (h i hi j hj)
  have hnS (S : Finset (Fin 5)) : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, g i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j
  have hsum : (∑ i, ∑ j, g i j) = total (8/5) X - total 2 X := by
    simp only [g,total,Finset.sum_sub_distrib,dot_rpow_two]
  have rev (i : Fin 5) (hi : i ∈ Aᶜ) (j : Fin 5) (hj : j ∈ A) :
      dot X i j^2 ≤ 1/10 := by
    rw [show dot X i j = dot X j i by unfold dot; ring]
    exact hsmall j hj i hi
  rw [← hsum,cross_five_split A g]
  linarith only [cross_five_moment X hX A hA hA', hh A Aᶜ hsmall, hh Aᶜ A rev,
    hnS A, hnS Aᶜ]

private theorem cross_five_absmin (u v : ℝ) (hu : 0 ≤ u) (hs : u^2+v^2=1)
    (hv : v^2 < 1/5) : 1/2 ≤ u := by
  by_contra! bad
  have h := mul_nonneg (sub_nonneg.mpr bad.le) (by linarith : 0 ≤ 1/2 + u)
  nlinarith

private theorem five_small_gain (X : Configuration 5) (hX : UnitConfiguration X)
    (hδ : 0 < 1 - momentSq X) (hB : fiveB X < 1) :
    1 - momentSq X ≤ 2*(total (8/5) X - total 2 X) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin 5, (∑ j, (1 - dot₂ X r j ^ 2)) < 1/5 := by
    by_contra! bad
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ => bad i
    norm_num [fiveB] at hB h
    linarith
  let u (j : Fin 5) := dot₂ X r j
  let v (j : Fin 5) := x₂ X r * y₂ X j - y₂ X r * x₂ X j
  have rot (i j : Fin 5) : u i*u j + v i*v j = dot₂ X i j := by
    calc
      _ = (x₂ X r ^ 2 + y₂ X r ^ 2) * dot₂ X i j := by dsimp [u,v,dot₂]; ring
      _ = _ := by rw [unit₂ hX r,one_mul]
  have hv (j : Fin 5) : u j^2 + v j^2 = 1 := by
    rw [sq,sq,rot]
    simpa [dot₂, pow_two] using unit₂ hX j
  have hr' : (∑ j, v j^2) < 1/5 := by
    have e (j : Fin 5) : v j^2 = 1 - dot₂ X r j ^ 2 := by
      have h := hv j; dsimp [u] at h; linarith
    simpa only [e] using hr
  have hpoint (j : Fin 5) : v j^2 < 1/5 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun j => v j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hr'
  have hproj : (∑ j, u j)^2 < 1 := by
    have h : (∑ j, u j)^2 ≤ momentSq X := by
      change (∑ j, dot₂ X r j)^2 ≤ _
      rw [sum_dot₂]
      calc
        _ ≤ _ + (x₂ X r*momentY X-y₂ X r*momentX X)^2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = (x₂ X r^2+y₂ X r^2)*momentSq X := by unfold momentSq; ring
        _ = _ := by rw [unit₂ hX r,one_mul]
    linarith
  let S : Finset (Fin 5) := Finset.univ.filter fun i => 0 ≤ u i
  have mem (i : Fin 5) : i ∈ S ↔ 0 ≤ u i := by simp [S]
  have mem' (i : Fin 5) : i ∈ Sᶜ ↔ u i < 0 := by simp [S]
  have Spos : 0 < S.card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    have bad : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have bound (j : Fin 5) : u j ≤ -(1/2) := by
      have hj : u j < 0 := (mem' j).mp (Finset.mem_compl.mpr (by simpa [bad] : j ∉ S))
      have hm := cross_five_absmin (-u j) (v j) (by linarith) (by simpa using hv j) (hpoint j)
      linarith
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => bound j
    norm_num at h
    nlinarith only [h,hproj,sq_nonneg ((∑ j,u j)+1)]
  have Scpos : 0 < Sᶜ.card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    have bad : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
    have bound (j : Fin 5) : 1/2 ≤ u j := by
      have hj : ¬ j ∈ Sᶜ := by simp [bad]
      have hpos : 0 ≤ u j := by simpa [mem' j] using hj
      exact cross_five_absmin _ _ hpos (hv j) (hpoint j)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => bound j
    norm_num at h
    nlinarith only [h,hproj,sq_nonneg ((∑ j,u j)-1)]
  have scross (i j : Fin 5) (hne : i ≠ j) (hop : u i * u j ≤ 0) :
      dot X i j ^ 2 ≤ 1/10 := by
    have htotal : v i^2 + v j^2 ≤ ∑ k, v k^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin 5)), v k^2 := by simp [hne]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
    have h := cross_five_scalar (hv i) (hv j) hop (by linarith : v i^2+v j^2 ≤ 1)
    have hrot := rot i j
    rw [dot₂_eq hX] at hrot
    linarith
  have small (i : Fin 5) (hi : i ∈ S) (j : Fin 5) (hj : j ∈ Sᶜ) :
      dot X i j ^ 2 ≤ 1/10 := by
    exact scross i j (fun e => Finset.mem_compl.mp hj (e ▸ hi))
      (mul_nonpos_of_nonneg_of_nonpos ((mem i).mp hi) ((mem' j).mp hj).le)
  have hcard : S.card + Sᶜ.card = 5 := by simp
  by_cases h : S.card ≤ 2
  · exact cross_five_finish X hX S Spos h small
  · apply cross_five_finish X hX Sᶜ Scpos (by omega)
    intro i hi j hj
    rw [show dot X i j = dot X j i by unfold dot; ring]
    exact small j (by simpa only [compl_compl] using hj) i hi

-- FiveMain
private theorem five_axis_minimizes : ∀ X : Configuration 5, UnitConfiguration X →
    framePotential (8/5) (repeatedAxes 2) ≤ framePotential (8/5) X := by
  intro X hX
  let t (i j : Fin 5) : ℝ := (dot X i j)^2
  let gain (i j : Fin 5) : ℝ := (t i j)^(4/5:ℝ) - t i j
  let C : ℝ := ∑ i, ∑ j, gain i j
  let δ : ℝ := 1 - momentSq X
  have gaineq (i j : Fin 5) : (t i j)^(4/5:ℝ) = Real.rpow |dot X i j| (8/5) := by
    rw [show t i j = |dot X i j|^2 by simp [t]]
    rw [← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  have hC : C = total (8/5) X - total 2 X := by
    unfold C gain FrameCore.total
    simp only [gaineq, Finset.sum_sub_distrib, dot_rpow_two, t]
  have hsum : 13*fiveB X - 3*momentSq X ≤ 200*C := by
    have hterm (i j : Fin 5) :
        13*(1-dot₂ X i j ^ 2) - 3*dot₂ X i j + 3*dot₂ X i j ^ 3 ≤ 200*gain i j := by
      have h := five_power_gain (t i j) (sq_nonneg _) (dot_sq_le_one hX i j)
      change _ ≤ 200*((t i j)^(4/5:ℝ)-t i j)
      rw [show dot₂ X i j = 2*t i j-1 from dot₂_eq hX i j]
      nlinarith only [h]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun i _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) fun j _ => hterm i j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_sum_dot₂] at hs
    change 13*(∑ i, ∑ j, (1-dot₂ X i j ^ 2)) - 3*momentSq X ≤ 200*(∑ i, ∑ j, gain i j)
    simp only [Finset.sum_sub_distrib]
    linarith only [hs, five_cube_nonneg X]
  have hC0 : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have ht : 0 ≤ t i j := sq_nonneg _
    have ha := sub_nonneg.mpr (dot_sq_le_one hX i j)
    have h := five_power_gain (t i j) ht (dot_sq_le_one hX i j)
    change 0 ≤ (t i j)^(4/5:ℝ) - t i j
    have hat : 0 ≤ 1 - t i j := ha
    exact le_trans (by positivity) h
  have hδle : δ ≤ 1 := by
    change 1-(momentX X^2+momentY X^2) ≤ 1
    nlinarith only [sq_nonneg (momentX X), sq_nonneg (momentY X)]
  have hgain : δ ≤ 2*C := by
    by_cases hpos : 0 < δ
    · by_cases hbig : 1/10 ≤ δ
      · have hb := five_gram_bound X hX
        change 2*δ*(5-δ) ≤ fiveB X at hb
        have hh := mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr hδle)
        dsimp [δ] at hbig hδle hh hb ⊢
        nlinarith only [hsum,hb,hh,hbig]
      · by_cases hB : 1 ≤ fiveB X
        · dsimp [δ] at hbig ⊢
          linarith only [hsum,hbig,hB]
        · rw [hC]
          exact five_small_gain X hX hpos (lt_of_not_ge hB)
    · linarith
  have hxt := potential_add_card (8/5) hX
  have hx2 := total_two hX
  have hat := potential_add_card 2 (axis_unit 2)
  have ha2 := total_two (axis_unit 2)
  have hma : momentSq (repeatedAxes 2) = 1 := by
    simp [momentSq, axis_momentX, axis_momentY]
  rw [hma] at ha2
  rw [axis_power 2 (by norm_num : (0:ℝ)<8/5)]
  rw [hC] at hgain
  dsimp [δ] at hgain
  norm_num at hxt hx2 hat ha2
  linarith only [hgain, hxt, hx2, hat, ha2]

-- FirstFinish
private theorem five_cutoff_lower : (8 : ℝ)/5 ≤ transition 2 := by
  change _ ≤ sSup (goodCutoffs 2)
  apply le_csSup (good_bounded 2 (by decide))
  intro p hp hlt X hX
  rw [axis_power 2 hp, ← axis_power 2 (show 0 < (8:ℝ)/5 by norm_num)]
  exact (five_axis_minimizes X hX).trans (potential_antitone hX hp.le hlt.le)

end FrameTransition

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2.H1 := by
  exact FrameTransition.three_cutoff_upper.trans FrameTransition.five_cutoff_lower
