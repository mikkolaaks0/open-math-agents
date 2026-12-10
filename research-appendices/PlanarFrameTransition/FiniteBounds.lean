import OMAReductions.R_arxiv_2212_04444_R1

/-!
# A uniform quantitative lower bound for odd planar transition exponents

For N=2k+1 and k≥1, the first transition of the repeated coordinate axes satisfies
  2-2/(N-1) ≤ transition k.
All estimates are uniform over all unit configurations, including those with repeated vectors.
-/

open OMA.S_arxiv_2212_04444
open scoped BigOperators Topology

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

open FrameCore

private noncomputable def oddB {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j, (1 - dot₂ X i j ^ 2)

private theorem uniform_round (k : ℕ) (d : Fin (2*k+1) → ℝ) (hd : ∀ i, (d i)^2 ≤ 1) :
    1 - (∑ i, d i)^2 ≤ ∑ i, (1 - (d i)^2) := by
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

private theorem uniform_gram (k : ℕ) (X : Configuration (2*k+1)) (hX : UnitConfiguration X) :
    2*(1-momentSq X)*(((2*k+1:ℕ):ℝ)-(1-momentSq X)) ≤ oddB X := by
  let n : ℝ := ((2*k+1:ℕ):ℝ)
  let x := x₂ X
  let y := y₂ X
  let A : ℝ := ∑ i, (y i)^2
  let D : ℝ := ∑ i, (x i)^2
  let C : ℝ := -(∑ i, x i * y i)
  let δ : ℝ := 1-momentSq X
  have hnorm (i : Fin (2*k+1)) : (x i)^2+(y i)^2=1 := unit₂ hX i
  have trace : A+D=n := by
    have h : (∑ i, ((x i)^2+(y i)^2)) = ∑ _ : Fin (2*k+1), (1:ℝ) :=
      Finset.sum_congr rfl fun i _ => hnorm i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact (add_comm _ _).trans h
  have hgram (i j : Fin (2*k+1)) : (dot₂ X i j)^2 =
      (x i)^2*(x j)^2 + 2*((x i*y i)*(x j*y j)) + (y i)^2*(y j)^2 := by
    change (x i*x j+y i*y j)^2 = _
    ring
  have hB : oddB X = n^2-(D^2+2*C^2+A^2) := by
    unfold oddB
    simp only [hgram, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [A, D, C, n]
    ring
  have ray (a b : ℝ) (hh : a^2+b^2=1) :
      δ ≤ A*a^2 + 2*C*a*b + D*b^2 := by
    let d (i : Fin (2*k+1)) := a*x i + b*y i
    have hi (i : Fin (2*k+1)) :
        (d i)^2 + (a*y i-b*x i)^2 = 1 := by
      calc
        _ = (a^2+b^2)*((x i)^2+(y i)^2) := by dsimp [d]; ring
        _ = 1 := by rw [hh, hnorm]; norm_num
    have hr := uniform_round k d fun i => by nlinarith only [hi i, sq_nonneg (a*y i-b*x i)]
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
    have he (i : Fin (2*k+1)) : 1-(d i)^2 =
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
  change 2*δ*(n-δ) ≤ oddB X
  rw [hB]
  nlinarith only [detQ, trace, congrArg (fun z : ℝ => z^2) trace,
    congrArg (fun z : ℝ => z*δ) trace]

/-- The first transition for 2k+1 odd planar unit vectors is at least 2-1/k. -/
theorem uniform_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    2 - 2 / (((2*k+1:ℕ):ℝ)-1) ≤ transition k := by
  let S : Set ℝ := {p₀ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}
  change _ ≤ sSup S
  let N : ℝ := ((2*k+1:ℕ):ℝ)
  have hN : 0 < N-1 := by
    have hcast : (1:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [N]
    push_cast
    linarith only [hcast]
  have axis₂ : framePotential 2 (repeatedAxes k) + N = (N^2+1) / 2 := by
    rw [potential_add_card 2 (axis_unit k), total_two (axis_unit k)]
    simp [momentSq, axis_momentX, axis_momentY, N]
  have hupper : ∀ b ∈ S, b ≤ 2 := by
    intro b hb
    by_contra! h
    obtain ⟨X,hX,hx,hy⟩ := tight_exists k hk
    have hX₂ : framePotential 2 X + N = N^2/2 := by
      rw [potential_add_card 2 hX, total_two hX]
      simp [momentSq, hx, hy, N]
    have hle := hb 2 (by norm_num) h X hX
    linarith only [axis₂,hX₂,hle]
  apply le_csSup ⟨2,hupper⟩
  intro p hp hlim X hX
  change p < 2-2/(N-1) at hlim
  have hp₂ : p ≤ 2 := by linarith only [hlim, div_nonneg (by norm_num : (0:ℝ)≤2) hN.le]
  have hfactor : 1 ≤ ((2-p)/2)*(N-1) := by
    have h := (div_lt_iff₀ hN).mp (show 2/(N-1) < 2-p by linarith only [hlim])
    nlinarith only [h]
  have hpairs : oddB X = 4*defectSum X := by
    have hh (i j : Fin (2*k+1)) :
        1-(dot₂ X i j)^2=4*((dot X i j)^2*(1-(dot X i j)^2)) := by
      rw [dot₂_eq hX]; ring
    simp only [oddB, defectSum, hh, ← Finset.mul_sum]
  let δ := 1-momentSq X
  have hδle : δ ≤ 1 := by
    dsimp [δ, momentSq]
    nlinarith only [sq_nonneg (momentX X), sq_nonneg (momentY X)]
  have hcoef : 0 ≤ (2-p)/2 := by linarith only [hp₂]
  have hg : δ/2 ≤ ((2-p)/2)*defectSum X := by
    by_cases hpos : 0 ≤ δ
    · have hGram := uniform_gram k X hX
      change 2*δ*(N-δ) ≤ oddB X at hGram
      rw [hpairs] at hGram
      have hDef : (N-1)*δ ≤ 2*defectSum X := by
        nlinarith only [hGram,mul_nonneg hpos (sub_nonneg.mpr hδle)]
      have hA := mul_le_mul_of_nonneg_left hDef hcoef
      have hC := mul_le_mul_of_nonneg_right hfactor hpos
      nlinarith only [hA,hC]
    · have hD := mul_nonneg hcoef (defectSum_nonneg hX)
      linarith only [hpos,hD]
  have hX₂ : total 2 X = (N^2+momentSq X)/2 := total_two hX
  have hXₚ : framePotential p X + N = total p X := potential_add_card p hX
  rw [axis_power k hp]
  dsimp [δ] at hg
  linarith only [hg, total_gain p hX hp hp₂, hX₂, hXₚ, axis₂]

private theorem tight_sparse (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Configuration (2*k+1), UnitConfiguration X ∧ momentX X = 0 ∧ momentY X = 0 ∧
      ∃ a b : Fin (2*k+1), ∀ i, i ≠ a → i ≠ b → X i = repeatedAxes k i := by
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
  refine ⟨X, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨a,b,?_⟩
    intro i hi hj
    funext c
    simp [X,hi,hj]

private theorem scalar_upper_bound (t ε : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (he : 0 ≤ ε) (he1 : ε ≤ 1) : Real.rpow t (2-ε) ≤ t^2+ε/4 := by
  by_cases hz : t=0
  · change t^(2-ε:ℝ) ≤ t^2+ε/4
    rw [hz, Real.zero_rpow (by linarith : 2-ε≠0)]
    nlinarith only [he]
  have hr : Real.rpow t (2-ε) = t*t^(1-ε:ℝ) := by
    change t^(2-ε:ℝ)=_
    rw [show 2-ε=1+(1-ε) by ring, Real.rpow_add (lt_of_le_of_ne ht (Ne.symm hz)), Real.rpow_one]
  have hh := rpow_one_add_le_one_add_mul_self (s := t-1)
    (show -1 ≤ t-1 by linarith) (show 0 ≤ 1-ε by linarith) (show 1-ε ≤ 1 by linarith)
  rw [show 1+(t-1)=t by ring] at hh
  rw [hr]
  nlinarith only [mul_le_mul_of_nonneg_left hh ht, mul_nonneg he (sq_nonneg (t-1/2))]

/-- Every odd transition has a strictly positive finite-size gap below 2. -/
theorem uniform_upper_bound (k : ℕ) (hk : 1 ≤ k) :
    transition k ≤ 2-1/(2*((2*k+1:ℕ):ℝ)) := by
  let S : Set ℝ := {p₀ | ∀ p : ℝ, 0<p → p<p₀ →
    ∀ X : Configuration (2*k+1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X}
  let N : ℝ := ((2*k+1:ℕ):ℝ)
  have hN : 1 ≤ N := by
    change (1:ℝ) ≤ ((2*k+1:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ 2*k+1 by omega)
  have hN' : 0 < 2*N := by linarith
  have hm : 1 < 2-1/(2*N) := by
    have h := (div_lt_iff₀ hN').2 (by linarith : (1:ℝ) < 1*(2*N))
    linarith
  have hu : 2-1/(2*N)<2 := sub_lt_self _ (div_pos (by norm_num) hN')
  change sSup S ≤ 2-1/(2*N)
  apply csSup_le ⟨0, by intro p hp hp'; linarith⟩
  intro b hb
  by_contra! h
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min h hu)
  have hp0 : 0<p := by linarith only [hm, hp]
  have hpb := (lt_min_iff.mp hp').1
  have hp2 := (lt_min_iff.mp hp').2
  let ε := 2-p
  have he : 0 ≤ ε := by dsimp [ε]; linarith
  have he1 : ε ≤ 1 := by dsimp [ε]; linarith only [hm, hp]
  have hsmall : ε*N < 1/2 := by
    have hh := (lt_div_iff₀ hN').mp (show ε < 1/(2*N) by dsimp [ε]; linarith only [hp])
    nlinarith only [hh]
  obtain ⟨X,hX,hx,hy,a,b',hmatch⟩ := tight_sparse k hk
  let w (i : Fin (2*k+1)) : ℝ := (if i=a then 1 else 0)+(if i=b' then 1 else 0)
  have hw (i : Fin (2*k+1)) : 0 ≤ w i := by
    dsimp [w]; split_ifs <;> norm_num
  have hw1 (i : Fin (2*k+1)) (h : i=a ∨ i=b') : 1 ≤ w i := by
    change 1 ≤ (if i=a then (1:ℝ) else 0)+(if i=b' then 1 else 0)
    rcases h with h | h <;> rw [if_pos h] <;> split_ifs <;> norm_num
  have hpair (i j : Fin (2*k+1)) : Real.rpow |dot X i j| p ≤
      dot X i j^2 + (ε/4)*(w i+w j) := by
    have hh := scalar_upper_bound |dot X i j| ε (abs_nonneg _)
      (by nlinarith only [dot_sq_le_one hX i j, sq_abs (dot X i j), abs_nonneg (dot X i j)]) he he1
    rw [show 2-ε=p by dsimp [ε];ring, sq_abs] at hh
    by_cases h : (i=a ∨ i=b') ∨ (j=a ∨ j=b')
    · have hweight : 1 ≤ w i+w j := by
        rcases h with hi | hj
        · linarith only [hw1 i hi,hw j]
        · linarith only [hw i, hw1 j hj]
      have hmul := mul_le_mul_of_nonneg_left hweight (div_nonneg he (by norm_num : (0:ℝ)≤4))
      linarith only [hh,hmul]
    · push Not at h
      have hi := hmatch i h.1.1 h.1.2
      have hj := hmatch j h.2.1 h.2.2
      unfold dot
      rw [hi,hj]
      by_cases hi' : i.val ≤ k <;> by_cases hj' : j.val ≤ k <;>
        simp [repeatedAxes,hi',hj',w,h.1.1,h.1.2,h.2.1,h.2.2,Real.zero_rpow hp0.ne']
  have hW : (∑ i, w i)=2 := by norm_num [w, Finset.sum_add_distrib]
  have hWW : (∑ i, ∑ j, (w i+w j)) = 4*N := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hW]
    dsimp [N]
    ring
  have htot : total p X ≤ total 2 X + (ε/4)*(4*N) := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) fun j _ => hpair i j
    have hsplit : (∑ i, ∑ j, (dot X i j^2 + (ε/4)*(w i+w j))) =
        (∑ i, ∑ j, dot X i j^2) + (ε/4)*(∑ i,∑ j, (w i+w j)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit,hWW] at hh
    simpa only [total, dot_rpow_two] using hh
  have ha := potential_add_card 2 (axis_unit k)
  have hb' := total_two (axis_unit k)
  have hma : momentSq (repeatedAxes k) = 1 := by simp [momentSq, axis_momentX,axis_momentY]
  rw [hma] at hb'
  have hX2 := total_two hX
  have hmX : momentSq X=0 := by simp [momentSq,hx,hy]
  rw [hmX] at hX2
  have hX' := potential_add_card p hX
  have hopt := hb p hp0 hpb X hX
  rw [axis_power k hp0] at hopt
  dsimp [N] at htot hsmall
  nlinarith only [ha,hb',hX2,hX',hopt,htot,hsmall]

/-- Explicit two-sided bounds for the transition of every odd planar frame size. -/
theorem finite_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 - 2 / (((2*k+1:ℕ):ℝ)-1) ≤ transition k ∧
      transition k ≤ 2-1/(2*((2*k+1:ℕ):ℝ)) :=
  ⟨uniform_lower_bound k hk, uniform_upper_bound k hk⟩

end FrameTransition
