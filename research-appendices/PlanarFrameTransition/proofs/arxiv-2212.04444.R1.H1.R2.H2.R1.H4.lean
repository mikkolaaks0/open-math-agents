import OMAReductions.R_arxiv_2212_04444_R1_H1_R2_H2_R1

/-! A rational certificate for uniform two-point deletion in planar frames. -/

section

open scoped BigOperators

namespace FrameTransition
open OMA.S_arxiv_2212_04444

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

end FrameTransition

open scoped BigOperators

namespace FrameDeletion

noncomputable def entropy (d : ℝ) : ℝ :=
  -(1 + d) * Real.log ((1 + d) / 2)

noncomputable def correction (h d : ℝ) : ℝ :=
  2 * (((1 + d) / 2) ^ (1 - h) - (1 + d) / 2)

theorem row_entropy {d : ℝ} (hd : -1 ≤ d) :
    Real.log 2 - d ^ 2 - (1 - Real.log 2) * d ≤ entropy d := by
  by_cases he : d = -1
  · subst d
    norm_num [entropy]
    <;> ring
  have hdpos : 0 < 1 + d := by
    have hlt : -1 < d := lt_of_le_of_ne hd (Ne.symm he)
    linarith
  have hlog : Real.log (1 + d) ≤ d := by
    simpa using Real.log_le_sub_one_of_pos hdpos
  have hmul := mul_le_mul_of_nonneg_left hlog hdpos.le
  unfold entropy
  rw [Real.log_div hdpos.ne' (by norm_num)]
  nlinarith only [hmul]

theorem correction_entropy {h d : ℝ} (hd : -1 ≤ d) (hh : h < 1) :
    h * entropy d ≤ correction h d := by
  by_cases he : d = -1
  · subst d
    have hp : (1 - h : ℝ) ≠ 0 := (sub_pos.mpr hh).ne'
    norm_num [entropy, correction, Real.zero_rpow hp]
  let t : ℝ := (1 + d) / 2
  have ht : 0 < t := by
    have hlt : -1 < d := lt_of_le_of_ne hd (Ne.symm he)
    dsimp [t]
    linarith
  have hgain := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h * Real.log t)) ht.le
  have hpower : t ^ (1 - h) = t * Real.exp (-h * Real.log t) := by
    rw [Real.rpow_def_of_pos ht, show Real.log t * (1 - h) = Real.log t + (-h * Real.log t) by ring,
      Real.exp_add, Real.exp_log ht]
  have hT : 1 + d = 2 * t := by dsimp [t]; ring
  change h * (-(1 + d) * Real.log t) ≤ 2 * (t ^ (1 - h) - t)
  rw [hpower, hT]
  nlinarith only [hgain]

theorem row_correction {ι : Type*} (indices : Finset ι) (d : ι → ℝ)
    {h ρ : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < 1)
    (hd : ∀ i ∈ indices, -1 ≤ d i) (hs : (∑ i ∈ indices, d i) ≤ ρ - 1) :
    h * ((indices.card : ℝ) * Real.log 2 - (∑ i ∈ indices, (d i) ^ 2) +
      (1 - Real.log 2) * (1 - ρ)) ≤ ∑ i ∈ indices, correction h (d i) := by
  have hL : 0 ≤ 1 - Real.log 2 := by linarith only [Real.log_two_lt_d9]
  have hterm (i : ι) (hi : i ∈ indices) :
      h * (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i) ≤ correction h (d i) :=
    (mul_le_mul_of_nonneg_left (row_entropy (hd i hi)) hh₀).trans (correction_entropy (hd i hi) hh₁)
  have hpoly :
      (∑ i ∈ indices, (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i)) =
        (indices.card : ℝ) * Real.log 2 - (∑ i ∈ indices, (d i) ^ 2) -
        (1 - Real.log 2) * (∑ i ∈ indices, d i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  calc
    _ ≤ h * (∑ i ∈ indices, (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i)) := by
      rw [hpoly]
      apply mul_le_mul_of_nonneg_left _ hh₀
      have h := mul_le_mul_of_nonneg_left hs hL
      linarith
    _ = ∑ i ∈ indices, h * (Real.log 2 - (d i) ^ 2 - (1 - Real.log 2) * d i) :=
      Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum hterm

end FrameDeletion

open scoped BigOperators

namespace FrameDeletion

def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

noncomputable def quadraticChange (s u v : ℝ × ℝ) : ℝ :=
  -s.1 * (u.1 + v.1) - s.2 * (u.2 + v.2) +
    ((u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2) / 2

noncomputable def vectorSum {k : ℕ} (u : Fin k → ℝ × ℝ) : ℝ × ℝ :=
  (∑ i, (u i).1, ∑ i, (u i).2)

theorem sum_change {k : ℕ} (s : ℝ × ℝ) (u v : Fin k → ℝ × ℝ)
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) =
      -(k : ℝ) * (dot s (vectorSum u) + dot s (vectorSum v)) +
      (k : ℝ) ^ 2 + dot (vectorSum u) (vectorSum v) := by
  have hpoint (i j : Fin k) :
      quadraticChange s (u i) (v j) =
        -(s.1 * (u i).1) - s.2 * (u i).2 - s.1 * (v j).1 - s.2 * (v j).2 +
          1 + (u i).1 * (v j).1 + (u i).2 * (v j).2 := by
    have hui := hu i
    have hvj := hv j
    unfold dot at hui hvj
    unfold quadraticChange
    nlinarith only [hui, hvj]
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, dot, vectorSum]
  ring

theorem sum_change_upper {k : ℕ} (hk : 1 ≤ k)
    {s e : ℝ × ℝ} (u v : Fin k → ℝ × ℝ) {D ρ : ℝ}
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1)
    (he : dot e e = 1)
    (hs₁ : s.1 = (vectorSum u).1 + (vectorSum v).1 + e.1)
    (hs₂ : s.2 = (vectorSum u).2 + (vectorSum v).2 + e.2)
    (hρ : dot s e ≤ ρ)
    (hD : 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) * D ≤
      dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v)) :
    (∑ i, ∑ j, quadraticChange s (u i) (v j)) ≤
      (k : ℝ) * (D + ρ - dot s s) + (1 + dot s s - 2 * ρ) / 2 := by
  have hsum_id : dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v) +
      2 * dot (vectorSum u) (vectorSum v) = 1 + dot s s - 2 * dot s e := by
    unfold dot at he ⊢
    rw [hs₁, hs₂]
    nlinarith only [he]
  have hsproj : dot s (vectorSum u) + dot s (vectorSum v) = dot s s - dot s e := by
    unfold dot
    rw [hs₁, hs₂]
    ring
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ' := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hρ)
  rw [sum_change s u v hu hv, hsproj]
  nlinarith only [hD, hsum_id, hρ']

theorem pair_from_total {k : ℕ} {s : ℝ × ℝ} (u v : Fin k → ℝ × ℝ)
    (g₁ g₂ : Fin k → ℝ)
    (htotal : (∑ i, ∑ j, quadraticChange s (u i) (v j)) <
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j))) :
    ∃ i j, quadraticChange s (u i) (v j) < g₁ i + g₂ j := by
  by_contra! h
  have hsum : (∑ i, ∑ j, (g₁ i + g₂ j)) ≤
      ∑ i, ∑ j, quadraticChange s (u i) (v j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  have hgain : (∑ i, ∑ j, (g₁ i + g₂ j)) =
      (k : ℝ) * ((∑ i, g₁ i) + (∑ j, g₂ j)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hgain] at hsum
  exact (not_lt_of_ge hsum) htotal

end FrameDeletion

namespace FrameDeletion

theorem exists_pair_from_entropy {k : ℕ} (hk : 1 ≤ k)
    {s e : ℝ × ℝ} (u v : Fin k → ℝ × ℝ) {D ρ h : ℝ}
    (hu : ∀ i, dot (u i) (u i) = 1) (hv : ∀ j, dot (v j) (v j) = 1)
    (he : dot e e = 1) (hh₀ : 0 ≤ h) (hh₁ : h < 1)
    (hs₁ : s.1 = (vectorSum u).1 + (vectorSum v).1 + e.1)
    (hs₂ : s.2 = (vectorSum u).2 + (vectorSum v).2 + e.2)
    (hρ : dot s e ≤ ρ)
    (hD : 2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) * D ≤
      dot (vectorSum u) (vectorSum u) + dot (vectorSum v) (vectorSum v))
    (hmargin : (k : ℝ) * (D + ρ - dot s s) + (1 + dot s s - 2 * ρ) / 2 <
      (k : ℝ) * (h * (2 * (k : ℝ) * Real.log 2 -
        ((∑ i, (dot e (u i)) ^ 2) + (∑ j, (dot e (v j)) ^ 2)) +
        (1 - Real.log 2) * (1 - ρ)))) :
    ∃ i j, quadraticChange s (u i) (v j) <
      correction h (dot e (u i)) + correction h (dot e (v j)) := by
  have hlower (w : ℝ × ℝ) (hw : dot w w = 1) : -1 ≤ dot e w := by
    unfold dot at he hw ⊢
    nlinarith only [he, hw, sq_nonneg (e.1 + w.1), sq_nonneg (e.2 + w.2)]
  let d : Fin k ⊕ Fin k → ℝ := Sum.elim (fun i => dot e (u i)) (fun j => dot e (v j))
  have hsum : (∑ i : Fin k ⊕ Fin k, d i) ≤ ρ - 1 := by
    rw [Fintype.sum_sum_type]
    have hid : (∑ i, dot e (u i)) + (∑ j, dot e (v j)) = dot s e - 1 := by
      simp only [dot, vectorSum, Finset.sum_add_distrib, ← Finset.mul_sum] at he hs₁ hs₂ ⊢
      rw [hs₁, hs₂]
      nlinarith only [he]
    simpa [d, hid] using (sub_le_sub_right hρ 1)
  have hrow := row_correction (Finset.univ : Finset (Fin k ⊕ Fin k)) d hh₀ hh₁
    (fun i _ => by cases i with
      | inl a => exact hlower (u a) (hu a)
      | inr b => exact hlower (v b) (hv b)) hsum
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.sum_sum_type,
    Nat.cast_add, d, Sum.elim_inl, Sum.elim_inr] at hrow
  have hcard : (k : ℝ) + (k : ℝ) = 2 * (k : ℝ) := by ring
  rw [hcard] at hrow
  have hquad := sum_change_upper hk u v hu hv he hs₁ hs₂ hρ hD
  exact pair_from_total u v (fun i => correction h (dot e (u i)))
    (fun j => correction h (dot e (v j)))
    (hquad.trans_lt (hmargin.trans_le (mul_le_mul_of_nonneg_left hrow (by positivity))))

end FrameDeletion

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameTransition

def doubled {n : ℕ} (X : Configuration n) (i : Fin n) : ℝ × ℝ :=
  ((X i 0)^2-(X i 1)^2,2*X i 0*X i 1)

theorem doubled_unit {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i : Fin n) :
    dot (doubled X i) (doubled X i)=1 := by
  simpa only [dot,doubled,FrameCore.x₂,FrameCore.y₂,pow_two] using FrameCore.unit₂ hX i

theorem doubled_inner {n : ℕ} {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) :
    dot (doubled X i) (doubled X j) = 2*(∑ c,X i c*X j c)^2-1 := by
  simpa only [Fin.sum_univ_two,dot,doubled,FrameCore.dot₂,FrameCore.x₂,FrameCore.y₂,FrameCore.dot]
    using FrameCore.dot₂_eq hX i j

private theorem quadraticChange_sum {n : ℕ} (u : Fin n → ℝ × ℝ) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j) =
      -(∑ t,(dot (u t) (u i)+dot (u t) (u j)))+
      (dot (u i) (u i)+2*dot (u i) (u j)+dot (u j) (u j))/2 := by
  simp only [quadraticChange,vectorSum,dot, Finset.sum_add_distrib,← Finset.sum_mul]
  ring

theorem quadraticChange_congr {n : ℕ} (u v : Fin n → ℝ × ℝ)
    (h : ∀ i j,dot (u i) (u j)=dot (v i) (v j)) (i j : Fin n) :
    quadraticChange (vectorSum u) (u i) (u j)=quadraticChange (vectorSum v) (v i) (v j) := by
  rw [quadraticChange_sum u,quadraticChange_sum v]
  simp only [h]

private noncomputable def gainAt {n : ℕ} (p : ℝ) (X : Configuration n) (i j : Fin n) : ℝ :=
  Real.rpow |FrameCore.dot X i j| p - (FrameCore.dot X i j)^2

private theorem gainAt_nonneg {n : ℕ} (p : ℝ) (hp : 0≤p) (hp2 : p≤2)
    {X : Configuration n} (hX : UnitConfiguration X) (i j : Fin n) : 0≤gainAt p X i j := by
  have ha : |FrameCore.dot X i j|≤1 := by
    nlinarith only [FrameCore.dot_sq_le_one hX i j,sq_abs (FrameCore.dot X i j),
      abs_nonneg (FrameCore.dot X i j)]
  have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ha hp hp2
  change Real.rpow |FrameCore.dot X i j| 2 ≤ Real.rpow |FrameCore.dot X i j| p at hh
  rw [FrameCore.dot_rpow_two] at hh
  exact sub_nonneg.mpr hh

private theorem gainAt_symm {n : ℕ} (p : ℝ) (X : Configuration n) (i j : Fin n) :
    gainAt p X i j=gainAt p X j i := by
  rw [gainAt,gainAt,show FrameCore.dot X i j=FrameCore.dot X j i by unfold FrameCore.dot; ring]

private theorem correction_eq_gain {n : ℕ} (p : ℝ) {X : Configuration n}
    (hX : UnitConfiguration X) (i j : Fin n) :
    correction (1-p/2) (dot (doubled X i) (doubled X j))=2*gainAt p X i j := by
  have h : dot (doubled X i) (doubled X j)=2*(FrameCore.dot X i j)^2-1 :=
    FrameCore.dot₂_eq hX i j
  have hsq : ((1+dot (doubled X i) (doubled X j))/2)=(FrameCore.dot X i j)^2 := by rw [h];ring
  unfold correction gainAt
  rw [hsq,show 1-(1-p/2)=p/2 by ring]
  have hr : ((FrameCore.dot X i j)^2)^(p/2)=|FrameCore.dot X i j|^p := by
    rw [← sq_abs (FrameCore.dot X i j),← Real.rpow_natCast_mul (abs_nonneg _) 2]
    congr 1 <;> push_cast <;> ring
  change 2 * (((FrameCore.dot X i j)^2)^(p/2)-(FrameCore.dot X i j)^2) =
    2 * (|FrameCore.dot X i j|^p-(FrameCore.dot X i j)^2)
  rw [hr]

private theorem discrepancy (k : ℕ) {p : ℝ} (hp : 0<p) (X : Configuration (2*k+1))
    (hX : UnitConfiguration X) :
    framePotential p X-framePotential p (repeatedAxes k) =
      (∑ i,∑ j,gainAt p X i j) +
      (dot (vectorSum (doubled X)) (vectorSum (doubled X))-1)/2 := by
  have hg : (∑ i,∑ j,gainAt p X i j) = FrameCore.total p X-FrameCore.total 2 X := by
    simp only [gainAt,FrameCore.total, FrameCore.dot_rpow_two, Finset.sum_sub_distrib]
  have hv : dot (vectorSum (doubled X)) (vectorSum (doubled X))=FrameCore.momentSq X := by
    simp only [dot,vectorSum,doubled,FrameCore.momentSq,momentX,momentY,pow_two]
  have haxis : FrameCore.momentSq (repeatedAxes k)=1 := by
    simp [FrameCore.momentSq,axis_momentX,axis_momentY]
  have hpX := FrameCore.potential_add_card p hX
  have h₂X := FrameCore.total_two hX
  have hpA := FrameCore.potential_add_card 2 (axis_unit k)
  have h₂A := FrameCore.total_two (axis_unit k)
  rw [haxis] at h₂A
  rw [axis_power k hp,hg,hv]
  linarith only [hpX,h₂X,hpA,h₂A]

/-- A strict competitor has moment norm below one and its total correction
is strictly below the moment defect. -/
theorem strict_competitor_correction (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p≤2)
    (X : Configuration (2*k+1)) (hX : UnitConfiguration X)
    (hbad : framePotential p X < framePotential p (repeatedAxes k)) :
    let s := vectorSum (doubled X)
    let C := ∑ i,∑ j,correction (1-p/2) (dot (doubled X i) (doubled X j))
    0≤C ∧ C < 1-dot s s ∧ dot s s < 1 := by
  intro s C
  have hg : 0≤∑ i,∑ j,gainAt p X i j := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => gainAt_nonneg p hp.le hp2 hX i j
  have hc : C=2*(∑ i,∑ j,gainAt p X i j) := by
    simp only [C,correction_eq_gain p hX,← Finset.mul_sum]
  have hd := discrepancy k hp X hX
  change _ = _ + (dot s s-1)/2 at hd
  constructor
  · linarith only [hg,hc]
  constructor <;> linarith only [hbad,hd,hc,hg]

private theorem split_sum {n : ℕ} (A : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    (∑ i,∑ j,g i j)=
      (∑ i∈A,∑ j∈A,g i j)+(∑ i∈A,∑ j∈Aᶜ,g i j)+
      (∑ i∈Aᶜ,∑ j∈A,g i j)+(∑ i∈Aᶜ,∑ j∈Aᶜ,g i j) := by
  classical
  have hh (i : Fin n) : (∑ j,g i j)=(∑ j∈A,g i j)+∑ j∈Aᶜ,g i j :=
    (Finset.sum_add_sum_compl A (g i)).symm
  rw [← Finset.sum_add_sum_compl A (fun i => ∑ j,g i j)]
  simp only [hh,Finset.sum_add_distrib]
  ring

private theorem four_incidences {n : ℕ} (g : Fin n → Fin n → ℝ) (gn : ∀ i j,0≤g i j)
    (gs : ∀ i j,g i j=g j i) (e i j : Fin n) (hij : i≠j) (hei : e≠i) (hej : e≠j) :
    let A : Finset (Fin n) := {i,j}
    (∑ u∈Aᶜ,∑ v∈Aᶜ,g u v)+2*g e i+2*g e j ≤ ∑ u,∑ v,g u v := by
  classical
  intro A
  have he : e ∈ Aᶜ := by simp [A,hei,hej]
  have left (u : Fin n) : g u e ≤ ∑ v∈Aᶜ,g u v :=
    Finset.single_le_sum (fun v _ => gn u v) he
  have ab : g i e+g j e ≤ ∑ u∈A,∑ v∈Aᶜ,g u v := by
    rw [show (∑ u∈A,∑ v∈Aᶜ,g u v)=(∑ v∈Aᶜ,g i v)+∑ v∈Aᶜ,g j v by
      simp [A,hij] <;> ring]
    exact add_le_add (left i) (left j)
  have ba : g e i+g e j ≤ ∑ u∈Aᶜ,∑ v∈A,g u v := by
    have h := Finset.single_le_sum (f:=fun u => ∑ v∈A,g u v)
      (fun u _ => Finset.sum_nonneg fun v _ => gn u v) he
    simpa [A,hij] using h
  have aa : 0≤∑ u∈A,∑ v∈A,g u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => gn u v
  rw [gs i e,gs j e] at ab
  rw [split_sum A g]
  linarith only [aa,ab,ba]

theorem transport_chosen (k : ℕ) {p : ℝ} (hp : 0<p) (hp2 : p≤2)
    (X : Configuration (2*(k+1)+1)) (hX : UnitConfiguration X)
    (e i j : Fin (2*(k+1)+1)) (hij : i≠j) (hei : e≠i) (hej : e≠j)
    (hbad : framePotential p X < framePotential p (repeatedAxes (k+1)))
    (hpair : quadraticChange (vectorSum (doubled X)) (doubled X i) (doubled X j) <
      correction (1-p/2) (dot (doubled X e) (doubled X i))+
      correction (1-p/2) (dot (doubled X e) (doubled X j))) :
    ∃ Y : Configuration (2*k+1),UnitConfiguration Y ∧
      framePotential p Y < framePotential p (repeatedAxes k) := by
  classical
  let A : Finset (Fin (2*(k+1)+1)) := {i,j}
  let R := Aᶜ
  have hc : R.card=2*k+1 := by
    simp only [R,A,Finset.card_compl,Finset.card_pair hij,Fintype.card_fin]
    omega
  let equiv : Fin (2*k+1) ≃ ↥R := Fintype.equivOfCardEq (by simpa using hc.symm)
  let f (z : Fin (2*k+1)) : Fin (2*(k+1)+1) := (equiv z).val
  let Y : Configuration (2*k+1) := fun z => X (f z)
  have hY : UnitConfiguration Y := fun z => hX (f z)
  refine ⟨Y,hY,?_⟩
  have reindex (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=∑ u∈R,v u := by
    calc
      _ = ∑ z : ↥R,v z.val := equiv.sum_comp (fun z : ↥R => v z.val)
      _ = _ := Finset.sum_attach R v
  have coord (v : Fin (2*(k+1)+1) → ℝ) : (∑ z,v (f z))=(∑ u,v u)-v i-v j := by
    have hsum := Finset.sum_add_sum_compl A v
    have hA : (∑ u∈A,v u)=v i+v j := by simp [A,hij]
    rw [hA] at hsum
    rw [reindex]
    dsimp [R]
    linarith only [hsum]
  let s := vectorSum (doubled X)
  let s' := vectorSum (doubled Y)
  have sx : s'.1=s.1-(doubled X i).1-(doubled X j).1 := coord (fun u => (doubled X u).1)
  have sy : s'.2=s.2-(doubled X i).2-(doubled X j).2 := coord (fun u => (doubled X u).2)
  have hd : (dot s' s'-dot s s)/2=quadraticChange s (doubled X i) (doubled X j) := by
    unfold dot quadraticChange
    rw [sx,sy];ring
  have both : (∑ a,∑ b,gainAt p Y a b) = ∑ u∈R,∑ v∈R,gainAt p X u v := by
    change (∑ a,∑ b,gainAt p X (f a) (f b))=_
    calc
      _ = ∑ a,∑ v∈R,gainAt p X (f a) v := Finset.sum_congr rfl fun a _ =>
        reindex (fun v => gainAt p X (f a) v)
      _ = _ := reindex (fun u => ∑ v∈R,gainAt p X u v)
  have hfour := four_incidences (gainAt p X) (gainAt_nonneg p hp.le hp2 hX)
    (gainAt_symm p X) e i j hij hei hej
  change (∑ u∈R,∑ v∈R,gainAt p X u v)+2*gainAt p X e i+2*gainAt p X e j ≤ _ at hfour
  rw [correction_eq_gain p hX,correction_eq_gain p hX] at hpair
  have hy := discrepancy k hp Y hY
  have hx := discrepancy (k+1) hp X hX
  change _ = _ + (dot s' s'-1)/2 at hy
  change _ = _ + (dot s s-1)/2 at hx
  change quadraticChange s (doubled X i) (doubled X j) < _ at hpair
  linarith only [hx,hy,hbad,hpair,hfour,both,hd]

end FrameDeletion



/-! A finite-order Rolle argument for the repeated central interpolation knot in
the planar frame energy bound. Differentiability is needed only in the open interval. -/


open Set
open scoped BigOperators

namespace FrameHermite

private theorem rolle_subinterval {F : ℕ → ℝ → ℝ} {a d u v : ℝ} (i : ℕ)
    (hD : ∀ j x, x ∈ Ioo a d → HasDerivAt (F j) (F (j+1) x) x)
    (huv : u < v) (hau : a < u) (hvd : v < d) (he : F i u=F i v) :
    ∃ c ∈ Ioo u v, F (i+1) c=0 :=
  exists_hasDerivAt_eq_zero huv
    (fun x hx => (hD i x ⟨hau.trans_le hx.1,hx.2.trans_lt hvd⟩).continuousAt.continuousWithinAt)
    he (fun x hx => hD i x ⟨hau.trans hx.1,hx.2.trans hvd⟩)

/-- Four ordered roots, one of the two middle roots carrying k extra zero derivatives,
force a root of derivative k+3. -/
theorem four_roots (k : ℕ) (F : ℕ → ℝ → ℝ) (a b c d p : ℝ)
    (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hC : ContinuousOn (F 0) (Icc a d))
    (hD : ∀ j x, x ∈ Ioo a d → HasDerivAt (F j) (F (j+1) x) x)
    (ha : F 0 a=0) (hb : F 0 b=0) (hc : F 0 c=0) (hd : F 0 d=0)
    (hp : p=b ∨ p=c) (hj : ∀ j ≤ k, F j p=0) :
    ∃ u ∈ Ioo a d, F (k+3) u=0 := by
  induction k generalizing F a b c d p with
  | zero =>
    have split (u v : ℝ) (hau : a≤u) (huv : u<v) (hvd : v≤d)
        (he : F 0 u=F 0 v) : ∃ t ∈ Ioo u v,F 1 t=0 :=
      exists_hasDerivAt_eq_zero huv (hC.mono (Icc_subset_Icc hau hvd)) he
        (fun x hx => hD 0 x ⟨hau.trans_lt hx.1,hx.2.trans_le hvd⟩)
    obtain ⟨x,hx,ex⟩ := split a b le_rfl hab (hbc.trans hcd).le (ha.trans hb.symm)
    obtain ⟨y,hy,ey⟩ := split b c hab.le hbc hcd.le (hb.trans hc.symm)
    obtain ⟨z,hz,ez⟩ := split c d (hab.trans hbc).le hcd le_rfl (hc.trans hd.symm)
    obtain ⟨u,hu,eu⟩ := rolle_subinterval 1 hD (hx.2.trans hy.1) hx.1 (hy.2.trans hcd)
      (ex.trans ey.symm)
    obtain ⟨v,hv,ev⟩ := rolle_subinterval 1 hD (hy.2.trans hz.1) (hab.trans hy.1) hz.2
      (ey.trans ez.symm)
    obtain ⟨w,hw,ew⟩ := rolle_subinterval 2 hD (hu.2.trans hv.1) (hx.1.trans hu.1)
      (hv.2.trans hz.2) (eu.trans ev.symm)
    exact ⟨w,⟨(hx.1.trans hu.1).trans hw.1,(hw.2.trans hv.2).trans hz.2⟩,ew⟩
  | succ k ih =>
    have split (u v : ℝ) (hau : a≤u) (huv : u<v) (hvd : v≤d)
        (he : F 0 u=F 0 v) : ∃ t ∈ Ioo u v,F 1 t=0 :=
      exists_hasDerivAt_eq_zero huv (hC.mono (Icc_subset_Icc hau hvd)) he
        (fun x hx => hD 0 x ⟨hau.trans_lt hx.1,hx.2.trans_le hvd⟩)
    obtain ⟨x,hx,ex⟩ := split a b le_rfl hab (hbc.trans hcd).le (ha.trans hb.symm)
    obtain ⟨y,hy,ey⟩ := split b c hab.le hbc hcd.le (hb.trans hc.symm)
    obtain ⟨z,hz,ez⟩ := split c d (hab.trans hbc).le hcd le_rfl (hc.trans hd.symm)
    let G (j : ℕ) := F (j+1)
    have hC' : ContinuousOn (G 0) (Icc x z) := fun w hw =>
      (hD 1 w ⟨hx.1.trans_le hw.1,hw.2.trans_lt hz.2⟩).continuousAt.continuousWithinAt
    have hD' (i : ℕ) (w : ℝ) (hw : w∈Ioo x z) : HasDerivAt (G i) (G (i+1) w) w :=
      hD (i+1) w ⟨hx.1.trans hw.1,hw.2.trans hz.2⟩
    have hj' (i : ℕ) (hi : i≤k) : G i p=0 := hj (i+1) (by omega)
    have hmid : ∃ w ∈ Ioo x z, G (k+3) w=0 := by
      rcases hp with hp|hp
      · exact ih G x b y z p hx.2 hy.1 (hy.2.trans hz.1) hC' hD'
          ex (hp ▸ hj' 0 (Nat.zero_le _)) ey ez (Or.inl hp) hj'
      · exact ih G x y c z p (hx.2.trans hy.1) hy.2 hz.1 hC' hD'
          ex ey (hp ▸ hj' 0 (Nat.zero_le _)) ez (Or.inr hp) hj'
    obtain ⟨w,hw,ew⟩ := hmid
    exact ⟨w,⟨hx.1.trans hw.1,hw.2.trans hz.2⟩,ew⟩

/-- The sign of a Hermite interpolation remainder with a repeated central root.
The application takes W(0)(x) = (x²-1)x^(2H+2) and k = 2H+1. -/
theorem central_minorant (k : ℕ) (F W : ℕ → ℝ → ℝ)
    (fc : ContinuousOn (F 0) (Icc (-1) 1)) (wc : ContinuousOn (W 0) (Icc (-1) 1))
    (df : ∀ j x, x ∈ Ioo (-1) 1 → HasDerivAt (F j) (F (j+1) x) x)
    (dw : ∀ j x, x ∈ Ioo (-1) 1 → HasDerivAt (W j) (W (j+1) x) x)
    (fl : F 0 (-1)=0) (fr : F 0 1=0) (wl : W 0 (-1)=0) (wr : W 0 1=0)
    (jets : ∀ j≤k,F j 0=0 ∧ W j 0=0)
    (wneg : ∀ x∈Ioo (-1) 1,x≠0 → W 0 x<0)
    (ftop : ∀ x∈Ioo (-1) 1,F (k+3) x≤0)
    (wtop : ∀ x∈Ioo (-1) 1,0<W (k+3) x) :
    ∀ x∈Icc (-1) 1,0 ≤ F 0 x := by
  intro x hx
  rcases hx.1.eq_or_lt with he|hl
  · rw [← he, fl]
  rcases hx.2.eq_or_lt with he|hr
  · rw [he,fr]
  by_cases hz : x=0
  · rw [hz,(jets 0 (Nat.zero_le _)).1]
  by_contra! hbad
  let t := F 0 x/W 0 x
  have hw := wneg x ⟨hl,hr⟩ hz
  have ht : 0 < t := div_pos_of_neg_of_neg hbad hw
  let E (j : ℕ) (u : ℝ) := F j u - t*W j u
  have ec : ContinuousOn (E 0) (Icc (-1) 1) := fc.sub (continuousOn_const.mul wc)
  have ed (j : ℕ) (u : ℝ) (hu : u∈Ioo (-1) 1) : HasDerivAt (E j) (E (j+1) u) u :=
    (df j u hu).sub ((dw j u hu).const_mul t)
  have el : E 0 (-1)=0 := by simp [E,fl,wl]
  have er : E 0 1=0 := by simp [E,fr,wr]
  have ej (j : ℕ) (hj : j≤k) : E j 0=0 := by simp [E,(jets j hj).1,(jets j hj).2]
  have ex : E 0 x=0 := by dsimp [E,t]; field_simp [hw.ne] <;> ring
  have he : ∃ u∈Ioo (-1) 1, E (k+3) u=0 := by
    rcases lt_or_gt_of_ne hz with hn|hp
    · exact four_roots k E (-1) x 0 1 0 hl hn (by norm_num) ec ed el ex
        (ej 0 (Nat.zero_le _)) er (Or.inr rfl) ej
    · exact four_roots k E (-1) 0 x 1 0 (by norm_num) hp hr ec ed el
        (ej 0 (Nat.zero_le _)) ex er (Or.inl rfl) ej
  obtain ⟨u,hu,heu⟩ := he
  have hp := mul_pos ht (wtop u hu)
  dsimp [E] at heu
  linarith only [heu,hp,ftop u hu]

/-- The j-th falling factorial of a real exponent. -/
def falling (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => falling q j * (q-j)

private theorem falling_even_neg {q : ℝ} (hq : 0<q) (hq1 : q<1) (h : ℕ) :
    falling q (2*h+2)<0 := by
  induction h with
  | zero =>
    simpa [falling] using mul_neg_of_pos_of_neg hq (sub_neg.mpr hq1)
  | succ h ih =>
    have hn : 0≤(h:ℝ) := Nat.cast_nonneg _
    rw [show 2*(h+1)+2=(2*h+2)+1+1 by omega,falling,falling]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ih (by push_cast; linarith))
      (by push_cast; linarith)

private noncomputable def powerJet (q : ℝ) (j : ℕ) (x : ℝ) :=
  falling q j * (1+x)^(q-j)

private theorem power_deriv (q : ℝ) (j : ℕ) (x : ℝ) (hx : -1<x) :
    HasDerivAt (powerJet q j) (powerJet q (j+1) x) x := by
  have hr := Real.hasDerivAt_rpow_const (p:=q-j)
    (Or.inl (show (1+x:ℝ)≠0 by linarith))
  have hlin : HasDerivAt (fun u : ℝ => 1+u) 1 x := (hasDerivAt_id x).const_add 1
  have h := ((hr.comp x hlin).const_mul (falling q j))
  have he : q-((j+1:ℕ):ℝ)=q-(j:ℝ)-1 := by push_cast; ring
  change HasDerivAt (fun y : ℝ => falling q j*(1+y)^(q-j))
    (falling q j*(q-j)*(1+x)^(q-((j+1:ℕ):ℝ))) x
  rw [he,mul_assoc]
  convert! h using 1 <;> simp [Function.comp_def,mul_assoc]

private def monoJet (d j : ℕ) (x : ℝ) : ℝ :=
  (d.descFactorial j:ℝ)*x^(d-j)

private theorem mono_deriv (d j : ℕ) (x : ℝ) :
    HasDerivAt (monoJet d j) (monoJet d (j+1) x) x := by
  have e : monoJet d (j+1) x =
      (d.descFactorial j:ℝ)*((d-j:ℕ)*x^(d-j-1)) := by
    rw [monoJet,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
    ring
  rw [e]
  exact (hasDerivAt_pow (d-j) x).const_mul (d.descFactorial j:ℝ)

/-- Every polynomial matching the two endpoint values and jets through order
2h+1 at the origin minorizes (1+x)^q on the whole closed interval. -/
theorem power_interpolant_jet (h : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ 2*h+3)
    (hleft : P.eval (-1)=0) (hright : P.eval 1=(2:ℝ)^q)
    (hjet : ∀ j ≤ 2*h+1,((Polynomial.derivative^[j]) P).eval 0=falling q j) :
    ∀ x∈Icc (-1) 1,P.eval x ≤ (1+x)^q := by
  let k := 2*h+1
  let F (j : ℕ) (x : ℝ) := powerJet q j x-((Polynomial.derivative^[j]) P).eval x
  let W (j : ℕ) (x : ℝ) := monoJet (k+3) j x-monoJet (k+1) j x
  have f₀ (x : ℝ) : F 0 x = (1+x)^q-P.eval x := by simp [F,powerJet,falling]
  have w₀ (x : ℝ) : W 0 x = x^(k+1)*(x^2-1) := by
    simp only [W,monoJet,Nat.descFactorial_zero,Nat.cast_one,one_mul,Nat.sub_zero]
    rw [show k+3=k+1+2 by omega,pow_add]
    ring
  have fc : ContinuousOn (F 0) (Icc (-1) 1) := by
    rw [funext f₀]
    exact (((Real.continuous_rpow_const hq.le).comp (continuous_const.add continuous_id)).sub
      P.continuous).continuousOn
  have wc : ContinuousOn (W 0) (Icc (-1) 1) := by
    rw [funext w₀]
    fun_prop
  have df (j : ℕ) (x : ℝ) (hx : x∈Ioo (-1) 1) : HasDerivAt (F j) (F (j+1) x) x := by
    change HasDerivAt (fun y : ℝ => powerJet q j y-((Polynomial.derivative^[j]) P).eval y)
      (powerJet q (j+1) x-((Polynomial.derivative^[j+1]) P).eval x) x
    rw [Function.iterate_succ_apply']
    exact (power_deriv q j x hx.1).fun_sub (((Polynomial.derivative^[j]) P).hasDerivAt x)
  have dw (j : ℕ) (x : ℝ) (_ : x∈Ioo (-1) 1) : HasDerivAt (W j) (W (j+1) x) x :=
    (mono_deriv (k+3) j x).sub (mono_deriv (k+1) j x)
  have fleft : F 0 (-1)=0 := by simp [f₀,hleft,Real.zero_rpow hq.ne']
  have fright : F 0 1=0 := by rw [f₀,hright]; norm_num
  have wleft : W 0 (-1)=0 := by rw [w₀]; norm_num
  have wright : W 0 1=0 := by rw [w₀]; norm_num
  have jets (j : ℕ) (hj : j≤k) : F j 0=0 ∧ W j 0=0 := by
    refine ⟨?_,?_⟩
    · simp [F,powerJet,hjet j hj]
    · have h1 : k+1-j≠0 := by omega
      have h3 : k+3-j≠0 := by omega
      simp [W,monoJet,zero_pow h1,zero_pow h3]
  have wneg (x : ℝ) (hx : x∈Ioo (-1) 1) (hn : x≠0) : W 0 x<0 := by
    rw [w₀,show k+1=(h+1)*2 by dsimp [k]; omega,pow_mul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (pow_ne_zero _ hn))
      (by nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)])
  have ftop (x : ℝ) (hx : x∈Ioo (-1) 1) : F (k+3) x≤0 := by
    have hd : P.natDegree<k+3 := by dsimp [k]; omega
    have hf : falling q (k+3)<0 := by
      rw [show k+3=2*(h+1)+2 by dsimp [k]; omega]
      exact falling_even_neg hq hq1 (h+1)
    simp only [F,Polynomial.iterate_derivative_eq_zero hd,Polynomial.eval_zero,sub_zero]
    exact (mul_neg_of_neg_of_pos hf (Real.rpow_pos_of_pos (by linarith only [hx.1]) _)).le
  have wtop (x : ℝ) (_ : x∈Ioo (-1) 1) : 0<W (k+3) x := by
    have hh : (k+1).descFactorial (k+3)=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [W,monoJet,Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one,
      hh,Nat.cast_zero,zero_mul,sub_zero]
    positivity
  intro x hx
  simpa only [f₀,sub_nonneg] using
    central_minorant k F W fc wc df dw fleft fright wleft wright jets wneg ftop wtop x hx

/-- Coefficient form for applying the Hermite bound without differentiating
the candidate polynomial. -/
theorem power_interpolant (h : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ 2*h+3)
    (hleft : P.eval (-1)=0) (hright : P.eval 1=(2:ℝ)^q)
    (hc : ∀ j ≤ 2*h+1,(j.factorial:ℝ)*P.coeff j=falling q j) :
    ∀ x∈Icc (-1) 1,P.eval x ≤ (1+x)^q := by
  apply power_interpolant_jet h q hq hq1 P hdeg hleft hright
  intro j hj
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simpa only [zero_add,Nat.descFactorial_self,nsmul_eq_mul] using hc j hj

noncomputable def truncation (q : ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (k+1), Polynomial.monomial j (falling q j/j.factorial)

private theorem truncation_coeff (q : ℝ) (k j : ℕ) :
    (truncation q k).coeff j = if j≤k then falling q j/j.factorial else 0 := by
  simp [truncation, Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Nat.lt_succ_iff]

/-- Taylor data at zero determine the low terms. Two endpoint values determine
the remaining two coefficients. -/
noncomputable def interpolatingPolynomial (q : ℝ) (h : ℕ) : Polynomial ℝ :=
  let k := 2*h+1
  let T := truncation q k
  let R := (2:ℝ)^q-T.eval 1
  let L := T.eval (-1)
  T + Polynomial.monomial (k+1) ((R-L)/2) + Polynomial.monomial (k+2) ((R+L)/2)

/-- Explicit finite lower approximants for every real exponent strictly
between zero and one and every Hermite truncation order. -/
theorem finite_power_lower (h : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    ∀ x∈Icc (-1) 1,(interpolatingPolynomial q h).eval x ≤ (1+x)^q := by
  let k := 2*h+1
  let T := truncation q k
  let R := (2:ℝ)^q-T.eval 1
  let L := T.eval (-1)
  let P := T + Polynomial.monomial (k+1) ((R-L)/2) + Polynomial.monomial (k+2) ((R+L)/2)
  change ∀ x∈Icc (-1) 1,P.eval x ≤ (1+x)^q
  apply power_interpolant h q hq hq1 P
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have h₀ : ¬j≤k := by dsimp [k]; omega
    have h₁ : k+1≠j := by dsimp [k]; omega
    have h₂ : k+2≠j := by dsimp [k]; omega
    simp [P,T,Polynomial.coeff_monomial,truncation_coeff,h₀,h₁,h₂]
  · have he : (-1:ℝ)^(k+1)=1 := by
      rw [show k+1=2*(h+1) by dsimp [k]; omega,pow_mul]
      norm_num
    have ho : (-1:ℝ)^(k+2)= -1 := by rw [show k+2=k+1+1 by omega,pow_succ,he]; norm_num
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,he,ho,mul_one,mul_neg_one]
    dsimp [L]; ring
  · simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,one_pow,mul_one]
    dsimp [R]; ring
  · intro j hj
    have hj' : j≤k := hj
    have h₁ : k+1≠j := by omega
    have h₂ : k+2≠j := by omega
    simp only [P,T,Polynomial.coeff_add,Polynomial.coeff_monomial,h₁,h₂,ite_false,
      add_zero,truncation_coeff,if_pos hj']
    field_simp [show (j.factorial:ℝ)≠0 by positivity] <;> ring

/-- Every integer power of a planar Gram matrix has nonnegative total entry sum. -/
theorem planar_gram_power_sum {n : ℕ} (a b : Fin n → ℝ) (m : ℕ) :
    0 ≤ ∑ i,∑ j,(a i * a j+b i * b j)^m := by
  let w (k : ℕ) (i : Fin n) := (a i)^k*(b i)^(m-k)
  let g (k : ℕ) (i j : Fin n) := (m.choose k:ℝ)*(w k i*w k j)
  have he (i j : Fin n) :
      (a i*a j+b i*b j)^m=∑ k ∈ Finset.range (m+1),g k i j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g,w]
    rw [mul_pow,mul_pow]
    ring
  have hs (k : ℕ) : (∑ i,∑ j,g k i j)=(m.choose k:ℝ)*(∑ i,w k i)^2 := by
    simp only [g,← Finset.mul_sum,← Finset.sum_mul]
    ring
  calc
    0 ≤ ∑ k ∈ Finset.range (m+1),(m.choose k:ℝ)*(∑ i,w k i)^2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    _ = ∑ k ∈ Finset.range (m+1),∑ i,∑ j,g k i j := by simp only [hs]
    _ = ∑ i,∑ k ∈ Finset.range (m+1),∑ j,g k i j := Finset.sum_comm
    _ = ∑ i,∑ j,∑ k ∈ Finset.range (m+1),g k i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by simp only [he]


private theorem first_three_roots (F : ℕ → ℝ → ℝ) (a b c : ℝ)
    (hab : a<b) (hbc : b<c) (hC : ContinuousOn (F 0) (Icc a c))
    (hD : ∀ j x, x∈Ioo a c → HasDerivAt (F j) (F (j+1) x) x)
    (ha : F 0 a=0) (hb : F 0 b=0) (hc : F 0 c=0) :
    (∃ u∈Ioo a b,F 1 u=0) ∧ (∃ v∈Ioo b c,F 1 v=0) := by
  have split (u v : ℝ) (hau : a≤u) (huv : u<v) (hvc : v≤c)
      (he : F 0 u=F 0 v) : ∃ t∈Ioo u v,F 1 t=0 :=
    exists_hasDerivAt_eq_zero huv (hC.mono (Icc_subset_Icc hau hvc)) he
      (fun x hx => hD 0 x ⟨hau.trans_lt hx.1,hx.2.trans_le hvc⟩)
  exact ⟨split a b le_rfl hab hbc.le (ha.trans hb.symm),
    split b c hab.le hbc le_rfl (hb.trans hc.symm)⟩

/-- Two endpoint roots and a central root with k extra vanishing jets force a
zero of derivative k+2. The outermost derivative need not exist at either endpoint. -/
theorem three_roots (k : ℕ) (F : ℕ → ℝ → ℝ) (a b c : ℝ)
    (hab : a<b) (hbc : b<c) (hC : ContinuousOn (F 0) (Icc a c))
    (hD : ∀ j x, x∈Ioo a c → HasDerivAt (F j) (F (j+1) x) x)
    (ha : F 0 a=0) (hc : F 0 c=0) (hj : ∀ j≤k,F j b=0) :
    ∃ x∈Ioo a c,F (k+2) x=0 := by
  induction k generalizing F a b c with
  | zero =>
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := first_three_roots F a b c hab hbc hC hD
      ha (hj 0 (Nat.zero_le _)) hc
    obtain ⟨w,hw,ew⟩ := rolle_subinterval 1 hD (hu.2.trans hv.1) hu.1 hv.2
      (eu.trans ev.symm)
    exact ⟨w,⟨hu.1.trans hw.1,hw.2.trans hv.2⟩,ew⟩
  | succ k ih =>
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := first_three_roots F a b c hab hbc hC hD
      ha (hj 0 (Nat.zero_le _)) hc
    let G (j : ℕ) := F (j+1)
    have hC' : ContinuousOn (G 0) (Icc u v) := fun x hx =>
      (hD 1 x ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩).continuousAt.continuousWithinAt
    have hD' (j : ℕ) (x : ℝ) (hx : x∈Ioo u v) : HasDerivAt (G j) (G (j+1) x) x :=
      hD (j+1) x ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩
    have gj (j : ℕ) (hj' : j≤k) : G j b=0 := hj (j+1) (by omega)
    obtain ⟨w,hw,ew⟩ := ih G u b v hu.2 hv.1 hC' hD' eu ev gj
    exact ⟨w,⟨hu.1.trans hw.1,hw.2.trans hv.2⟩,ew⟩

/-- Positivity of the highest odd coefficient. Repeated Rolle identifies
the constant top derivative of the interpolant at an interior point. -/
theorem top_coefficient_pos (h : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ 2*h+3)
    (hleft : P.eval (-1)=0) (hright : P.eval 1=(2:ℝ)^q)
    (hjet : ∀ j ≤ 2*h+1,((Polynomial.derivative^[j]) P).eval 0=falling q j) :
    0<P.coeff (2*h+3) := by
  let k := 2*h+1
  let d := 2*h+3
  let F (j : ℕ) (x : ℝ) := powerJet q j x-((Polynomial.derivative^[j]) P).eval x
  have f₀ (x : ℝ) : F 0 x=(1+x)^q-P.eval x := by simp [F,powerJet,falling]
  have fc : ContinuousOn (F 0) (Icc (-1) 1) := by
    rw [funext f₀]
    exact (((Real.continuous_rpow_const hq.le).comp (continuous_const.add continuous_id)).sub
      P.continuous).continuousOn
  have df (j : ℕ) (x : ℝ) (hx : x∈Ioo (-1) 1) : HasDerivAt (F j) (F (j+1) x) x := by
    change HasDerivAt (fun y : ℝ => powerJet q j y-((Polynomial.derivative^[j]) P).eval y)
      (powerJet q (j+1) x-((Polynomial.derivative^[j+1]) P).eval x) x
    rw [Function.iterate_succ_apply']
    exact (power_deriv q j x hx.1).fun_sub (((Polynomial.derivative^[j]) P).hasDerivAt x)
  have jl (j : ℕ) (hj : j≤k) : F j 0=0 := by simp [F,powerJet,hjet j hj]
  obtain ⟨x,hx,he⟩ := three_roots k F (-1) 0 1 (by norm_num) (by norm_num) fc df
    (by simp [f₀,hleft,Real.zero_rpow hq.ne']) (by rw [f₀,hright]; norm_num) jl
  change powerJet q d x-((Polynomial.derivative^[d]) P).eval x=0 at he
  have hf : 0<falling q d := by
    change 0<falling q (2*h+2+1)
    rw [falling]
    exact mul_pos_of_neg_of_neg (falling_even_neg hq hq1 h) (by
      push_cast
      linarith only [hq1,Nat.cast_nonneg (α:=ℝ) h])
  have hxpos : 0<powerJet q d x :=
    mul_pos hf (Real.rpow_pos_of_pos (by linarith only [hx.1]) _)
  have hconst : ((Polynomial.derivative^[d]) P).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative P d).trans (by dsimp [d]; omega)
  have heval : ((Polynomial.derivative^[d]) P).eval x=
      (d.factorial:ℝ)*P.coeff d := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hconst]
    simp only [Polynomial.eval_C,Polynomial.coeff_iterate_derivative,zero_add,
      Nat.descFactorial_self,nsmul_eq_mul]
  rw [heval] at he
  by_contra! hbad
  have hp := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) d.factorial) hbad
  linarith only [hp,he,hxpos]


end FrameHermite

end

section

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

end

section

namespace FrameUniformCertificate

def gram {n : ℕ} (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  x i * x j + y i * y j

noncomputable def momentOn {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (h : ℕ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A, gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2)

theorem gram_det_identity {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (i j : Fin n) :
    gram x y i j ^ 2 + (x i * y j - x j * y i)^2 = 1 := by
  calc
    _ = ((x i)^2 + (y i)^2) * ((x j)^2 + (y j)^2) := by unfold gram; ring
    _ = _ := by simp [hu]

theorem gram_det_le_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
    1 - gram x y i j ^ 2 ≤ 2 * ∑ k ∈ A, (y k)^2 := by
  have hg := gram_det_identity x y hu i j
  by_cases hij : i = j
  · subst j
    nlinarith only [hg, Finset.sum_nonneg (s := A) fun k _ => sq_nonneg (y k)]
  · have hy : (y i)^2 + (y j)^2 ≤ ∑ k ∈ A, (y k)^2 := by
      calc
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (y k)^2 := by simp [hij]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
          (fun k _ _ => sq_nonneg (y k))
    have hxi : (x i)^2 ≤ 1 := by linarith only [hu i, sq_nonneg (y i)]
    have hxj : (x j)^2 ≤ 1 := by linarith only [hu j, sq_nonneg (y j)]
    nlinarith only [hg, hy, sq_nonneg (x i * y j + x j * y i),
      mul_nonneg (sub_nonneg.mpr hxi) (sq_nonneg (y j)),
      mul_nonneg (sub_nonneg.mpr hxj) (sq_nonneg (y i))]

theorem moment_lower_on {n : ℕ} (A : Finset (Fin n)) (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y 0 * (max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)) ^ h ≤
      momentOn A x y h := by
  let F : ℝ := max 0 (1 - 2 * ∑ k ∈ A, (y k)^2)
  have bound (i j : Fin n) (hi : i ∈ A) (hj : j ∈ A) :
      (1 - gram x y i j ^ 2) * F ^ h ≤
        gram x y i j ^ (2 * h) * (1 - gram x y i j ^ 2) := by
    have hbase : F ≤ gram x y i j ^ 2 :=
      max_le (sq_nonneg _) (by linarith only [gram_det_le_on A x y hu hi hj])
    have hdefect : 0 ≤ 1 - gram x y i j ^ 2 := by
      linarith only [gram_det_identity x y hu i j, sq_nonneg (x i * y j - x j * y i)]
    unfold F at hbase
    rw [mul_comm (1 - gram x y i j ^ 2), pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) hbase h) hdefect
  unfold momentOn
  simp only [mul_zero, pow_zero, one_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => bound i j hi hj

theorem moment_zero_principal {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    momentOn Finset.univ x y 0 = 2 * μ * ((n : ℝ) - μ) := by
  intro μ
  have trace : (∑ i, (x i)^2) + μ = (n : ℝ) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
    simpa [μ, Finset.sum_add_distrib] using he
  have he (i j : Fin n) : gram x y i j ^ 2 =
      (x i)^2 * (x j)^2 + 2 * ((x i * y i) * (x j * y j)) + (y i)^2 * (y j)^2 := by
    unfold gram
    ring
  simp only [momentOn, mul_zero, pow_zero, one_mul, he, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  rw [show (∑ i, (x i)^2) = (n : ℝ) - μ by linarith only [trace]]
  change (n : ℝ) * ((n : ℝ) * (1 : ℝ)) - _ = _
  dsimp [μ]
  ring

theorem moment_one_covariance {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) :
    let μ := ∑ i, (y i)^2
    let J := ∑ i, (x i * y i)^2
    2 * ((n : ℝ) - 4 * μ) * J ≤ momentOn Finset.univ x y 1 := by
  intro μ J
  let K := ∑ i, (x i * y i) * (y i)^2
  let a (i : Fin n) := (x i)^2 - (y i)^2
  let b (i : Fin n) := 2 * x i * y i
  let c (i : Fin n) := (a i)^2 - (b i)^2
  let d (i : Fin n) := 2 * a i * b i
  have hdouble {A B C D : ℝ} (h₁ : A^2 + B^2 = 1) (h₂ : C^2 + D^2 = 1) :
      (A^2 - B^2) * (C^2 - D^2) + (2*A*B) * (2*C*D) =
        2*(A*C+B*D)^2 - 1 := by
    linear_combination -(A^2+B^2) * h₂ - h₁
  have hnorm (i : Fin n) : (a i)^2 + (b i)^2 = 1 := by
    calc
      _ = ((x i)^2 + (y i)^2)^2 := by dsimp [a,b]; ring
      _ = _ := by rw [hu]; norm_num
  have hpair (i j : Fin n) : 1 - (c i * c j + d i * d j) =
      8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
    have h₁ := hdouble (hu i) (hu j)
    change a i * a j + b i * b j = 2 * gram x y i j ^ 2 - 1 at h₁
    have h₂ := hdouble (hnorm i) (hnorm j)
    change c i * c j + d i * d j = 2 * (a i * a j + b i * b j)^2 - 1 at h₂
    rw [h₁] at h₂
    rw [h₂]
    ring
  have hc' (i : Fin n) : c i = 1 - 8*(x i*y i)^2 := by
    have h := hnorm i
    dsimp [b] at h
    dsimp [c, b]
    nlinarith only [h]
  have hd' (i : Fin n) : d i = 4*(x i*y i) - 8*((x i*y i)*(y i)^2) := by
    dsimp [a,b,d]
    linear_combination (4 * x i * y i) * hu i
  have hcs : (∑ i, c i) = (n : ℝ) - 8*J := by
    simp [hc', Finset.sum_sub_distrib, ← Finset.mul_sum, J]
  have hds : (∑ i, d i) = -8*K := by
    simp [hd', Finset.sum_sub_distrib, ← Finset.mul_sum, hc, K]
  have hexpand :
      8 * momentOn Finset.univ x y 1 = (n : ℝ)^2 - (∑ i, c i)^2 - (∑ i, d i)^2 := by
    calc
      _ = ∑ i, ∑ j, 8 * (gram x y i j ^ 2 * (1 - gram x y i j ^ 2)) := by
        simp only [momentOn, mul_one, Finset.mul_sum]
      _ = ∑ i, ∑ j, (1 - (c i * c j + d i * d j)) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpair i j).symm
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hK : K^2 ≤ J * (μ - J) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin n => x i * y i) (g := fun i : Fin n => (y i)^2)
    have hyt (i : Fin n) : ((y i)^2)^2 = (y i)^2 - (x i * y i)^2 := by
      linear_combination ((y i)^2) * hu i
    simpa only [hyt, Finset.sum_sub_distrib, K, J, μ] using hcs
  rw [hcs,hds] at hexpand
  nlinarith only [hexpand, hK]

theorem small_mass_of_violation {n h μ C : ℝ} (hn : 101 ≤ n) (hμ : 0 ≤ μ)
    (hminor : μ ≤ n / 2) (hscale : 16/25 ≤ n*h)
    (hcorrection : h*μ*(n-μ) ≤ C) (hbad : C < 1) :
    μ < 17/10 := by
  have hn₀ : 0 < n := by linarith
  have hx : μ/n ≤ 1/2 := by
    rw [div_le_iff₀ hn₀]
    linarith only [hminor]
  have hf : 0 ≤ μ*(1-μ/n) := mul_nonneg hμ (by linarith only [hx])
  have hident : (n*h)*(μ*(1-μ/n)) = h*μ*(n-μ) := by
    field_simp [hn₀.ne'] <;> ring
  have hmain : (16/25)*(μ*(1-μ/n)) < 1 :=
    ((mul_le_mul_of_nonneg_right hscale hf).trans (hident.le.trans hcorrection)).trans_lt hbad
  have hfirst : μ < 25/8 := by
    have hpos := mul_nonneg hμ (show 0 ≤ 1/2-μ/n by linarith only [hx])
    nlinarith only [hmain, hpos]
  have hxd : μ/n ≤ (25/8)/101 :=
    div_le_div₀ (by norm_num) hfirst.le (by norm_num) hn
  have hm := mul_nonneg hμ (show 0 ≤ (25/8)/101-μ/n by linarith only [hxd])
  nlinarith only [hmain, hm]

end FrameUniformCertificate

namespace FrameUniformCertificate

/-- Convert the normalized moment bounds into the exact real expression used
by the rational energy boxes. The maximums remove any negative lower terms. -/
theorem energy_from_moments {s r μ n b₀ b₁ b₂ b₃ : ℝ} (hn : 101 ≤ n)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 17 / 10) (ht : r * (2-r) ≤ μ)
    (hb₀ : b₀ = 2*μ*(1-μ/n)) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hweak : (1-2*μ)*b₀ ≤ b₁)
    (hcov : 2*(1-4*μ/n)*max ((1-r*(2-r))*μ)
      ((r*(2-r))*(1-r*(2-r))+(μ-r*(2-r))*(1-(μ-r*(2-r)))) ≤ b₁)
    (h₁ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r)))) ≤ b₁)
    (h₂ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r))))^2 ≤ b₂)
    (h₃ : (b₀-2*(μ/n+r*(2-r))) * (max 0 (1-2*(μ-r*(2-r))))^3 ≤ b₃) :
    realLowerEnergy s r r μ μ ≤ (16/25) * ((693/1000)*b₀ + (193/1000)*b₁ +
      (109/1000)*b₂ + (76/1000)*b₃ - (182/1000)*s^2/n) := by
  let t := r * (2-r)
  let b := 2*μ*(1-μ/101)
  let u := μ-t
  let f := max 0 (1-2*u)
  let B := b₀-2*(μ/n+t)
  let bR := max 0 (b-2*(μ/101+t))
  let J := max 0 (max ((1-t)*μ) (t*(1-t)+u*(1-u)))
  have hn₀ : 0 < n := by linarith
  have hd : μ/n ≤ μ/101 := div_le_div_of_nonneg_left hμ (by norm_num) hn
  have hb : b ≤ b₀ := by
    rw [hb₀]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hd 1) (by positivity)
  have hb₀' : 0 ≤ b := by
    exact mul_nonneg (by positivity) (by linarith only [hμ₁])
  have hB : b-2*(μ/101+t) ≤ B := by
    dsimp [B]
    linarith only [hb, hd]
  have hf : 0 ≤ f := le_max_left _ _
  have scaled {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (h : B*a ≤ z) :
      bR*a ≤ z := by
    dsimp [bR]
    by_cases hsg : 0 ≤ b-2*(μ/101+t)
    · rw [max_eq_right hsg]
      exact (mul_le_mul_of_nonneg_right hB ha).trans h
    · rw [max_eq_left (le_of_not_ge hsg), zero_mul]
      exact hz
  have hR₁ : bR*f ≤ b₁ := scaled hf hb₁ h₁
  have hR₂ : bR*f^2 ≤ b₂ := scaled (sq_nonneg f) hb₂ h₂
  have hR₃ : bR*f^3 ≤ b₃ := scaled (pow_nonneg hf 3) hb₃ h₃
  have hm : (1-2*μ)*b ≤ b₁ := by
    by_cases h : 0 ≤ 1 - 2*μ
    · exact (mul_le_mul_of_nonneg_left hb h).trans hweak
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb₀').trans hb₁
  have hJ : 2*(1-4*μ/101)*J ≤ b₁ := by
    have hd4 : 4*μ/n ≤ 4*μ/101 := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 4)
    dsimp [J]
    by_cases h : 0 ≤ max ((1-t)*μ) (t*(1-t)+u*(1-u))
    · rw [max_eq_right h]
      apply le_trans _ hcov
      exact mul_le_mul_of_nonneg_right (by linarith only [hd4]) h
    · rw [max_eq_left (le_of_not_ge h), mul_zero]
      exact hb₁
  have hFirst : max (max 0 (max ((1-2*μ)*b) (2*(1-4*μ/101)*J))) (bR*f) ≤ b₁ :=
    max_le (max_le hb₁ (max_le hm hJ)) hR₁
  have hpenalty : s^2/n ≤ s^2/101 :=
    div_le_div_of_nonneg_left (sq_nonneg s) (by norm_num) hn
  simp only [realLowerEnergy, min_self, max_eq_right (sub_nonneg.mpr ht)]
  change (16/25) * ((693/1000)*b + (193/1000) *
    max (max 0 (max ((1-2*μ)*b) (2*(1-4*μ/101)*J))) (bR*f) +
    (109/1000)*bR*f^2 + (76/1000)*bR*f^3 - (182/1000)*s^2/101) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_div_assoc (182/1000 : ℝ) (s^2) 101, mul_div_assoc (182/1000 : ℝ) (s^2) n]
  linarith only [hb, hFirst, hR₂, hR₃, hpenalty]

theorem energy_contradicts_competitor {s E n h C : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hs₁ : s ≤ 1) (hscale : 16/25 ≤ n*h) (htangent : h*E ≤ C)
    (hbad : C < 1-s^2) (henergy : 1-s^2 ≤ (16/25)*(E/n)) : False := by
  have hdefect : 0 ≤ 1-s^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ 1+s by linarith only [hs])]
  have hE : 0 ≤ E/n := by linarith only [hdefect.trans henergy]
  have hscaled := mul_le_mul_of_nonneg_right hscale hE
  have heq : n*h*(E/n) = h*E := by field_simp [hn.ne']
  rw [heq] at hscaled
  exact (not_lt_of_ge (henergy.trans (hscaled.trans htangent))) hbad

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem entropy_tangent {d : ℝ} (hd : -1 ≤ d) :
    (1 - d^2)/2 ≤ FrameDeletion.entropy d := by
  by_cases he : d = -1
  · subst d
    norm_num [FrameDeletion.entropy]
  let t := (1+d)/2
  have hp := lt_of_le_of_ne hd (Ne.symm he)
  have ht : 0 < t := by dsimp [t]; linarith only [hp]
  have hl := Real.log_le_sub_one_of_pos ht
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+d by linarith)
  change (1-d^2)/2 ≤ -(1+d)*Real.log t
  dsimp [t] at hm
  nlinarith only [hm]

theorem principal_defect_correction {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < 1) :
    let μ := ∑ i, (y i)^2
    h * μ * ((n : ℝ) - μ) ≤ ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
  intro μ
  have point (i j : Fin n) : h/2 * (1-(gram x y i j)^2) ≤
      FrameDeletion.correction h (gram x y i j) := by
    have hg : -1 ≤ gram x y i j := by
      have h := gram_det_identity x y hu i j
      by_contra! hbad
      have hs := mul_self_lt_mul_self (show (0 : ℝ) ≤ 1 by norm_num) (show 1 < -gram x y i j by linarith)
      nlinarith only [h, hs, sq_nonneg (x i * y j - x j * y i)]
    have h := (mul_le_mul_of_nonneg_left (entropy_tangent hg) hh₀).trans
      (FrameDeletion.correction_entropy hg hh₁)
    linarith only [h]
  have hsum : h/2 * momentOn Finset.univ x y 0 ≤
      ∑ i, ∑ j, FrameDeletion.correction h (gram x y i j) := by
    simpa only [momentOn, mul_zero, pow_zero, one_mul, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j)
  rw [moment_zero_principal x y hu hc] at hsum
  nlinarith only [hsum]

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem covariance_mass_bounds {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (e : Fin n)
    (hy : ∀ i, (y i)^2 ≤ (y e)^2) :
    let μ := ∑ i, (y i)^2
    let t := (y e)^2
    let u := μ-t
    max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ ∑ i, (x i * y i)^2 := by
  intro μ t u
  have term (i : Fin n) : (x i*y i)^2 = (y i)^2 * (1-(y i)^2) := by
    linear_combination ((y i)^2) * hu i
  apply max_le
  · dsimp [μ]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [term]
      have h := mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hy i))
      dsimp [t]
      nlinarith only [h]
  · let A : Finset (Fin n) := Finset.univ.erase e
    have hrem : (∑ i ∈ A, (y i)^2) + (y e)^2 = μ :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    have hU : (∑ i ∈ A, (y i)^2) = u := by dsimp [u,t]; linarith only [hrem]
    have hpt (i : Fin n) (hi : i ∈ A) : ((y i)^2)^2 ≤ (y i)^2*u := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (fun j _ => sq_nonneg (y j)) hi).trans hU.le) (sq_nonneg _)
    have hSq : (∑ i ∈ A, ((y i)^2)^2) ≤ u^2 := by
      have h := Finset.sum_le_sum hpt
      rw [← Finset.sum_mul, hU] at h
      simpa only [pow_two] using h
    have hres : u*(1-u) ≤ ∑ i ∈ A, (x i * y i)^2 := by
      simp only [term, mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hU]
      nlinarith only [hSq]
    have hsum : (∑ i ∈ A, (x i * y i)^2) + (x e * y e)^2 = ∑ i, (x i * y i)^2 :=
      Finset.sum_erase_add _ _ (Finset.mem_univ e)
    rw [term e] at hsum
    dsimp [t]
    linarith only [hsum,hres]

theorem moment_mono_domain {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (x y : Fin n → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (h : ℕ) :
    momentOn A x y h ≤ momentOn B x y h := by
  have hnonneg (i j : Fin n) : 0 ≤
      gram x y i j ^ (2*h) * (1 - gram x y i j ^ 2) := by
    rw [pow_mul]
    apply mul_nonneg (pow_nonneg (sq_nonneg _) _)
    linarith only [gram_det_identity x y hu i j, sq_nonneg (x i*y j-x j*y i)]
  unfold momentOn
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, gram x y i j ^ (2*h) * (1-gram x y i j^2) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ => hnonneg i j
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hAB fun i _ _ =>
      Finset.sum_nonneg fun j _ => hnonneg i j

theorem moment_zero_erase {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (e : Fin n) :
    momentOn (Finset.univ.erase e) x y 0 = momentOn Finset.univ x y 0 -
      2 * ∑ j, (1 - (gram x y e j)^2) := by
  let A : Finset (Fin n) := Finset.univ.erase e
  let f (i j : Fin n) := 1 - (gram x y i j)^2
  have hsym (i j : Fin n) : f i j = f j i := by
    dsimp [f, gram]
    ring
  have hdiag : f e e = 0 := by
    have h : gram x y e e = 1 := by simpa [gram, pow_two] using hu e
    simp [f, h]
  have hrow : (∑ j ∈ A, f e j) + f e e = ∑ j, f e j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ e)
  have hcol : (∑ i ∈ A, f i e) = ∑ j, f e j := by
    rw [hdiag, add_zero] at hrow
    calc
      _ = ∑ i ∈ A, f e i := Finset.sum_congr rfl fun i _ => hsym i e
      _ = _ := hrow
  have heach (i : Fin n) : (∑ j ∈ A, f i j) + f i e = ∑ j, f i j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ e)
  have hinner : (∑ i ∈ A, ∑ j ∈ A, f i j) + (∑ i ∈ A, f i e) =
      ∑ i ∈ A, ∑ j, f i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => heach i
  have houter : (∑ i ∈ A, ∑ j, f i j) + (∑ j, f e j) =
      ∑ i, ∑ j, f i j := Finset.sum_erase_add _ _ (Finset.mem_univ e)
  simp only [momentOn, mul_zero, pow_zero, one_mul]
  change (∑ i ∈ A, ∑ j ∈ A, f i j) = (∑ i, ∑ j, f i j) - 2 * (∑ j, f e j)
  linarith only [houter,hinner,hcol]

end FrameUniformCertificate

namespace FrameUniformCertificate

theorem moment_zero_row {n : ℕ} (x y : Fin n → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) (hc : (∑ i, x i * y i) = 0) (e : Fin n) :
    let μ := ∑ i, (y i)^2
    ∑ j, (1 - (gram x y e j)^2) = μ + ((n : ℝ) - 2*μ)*(y e)^2 := by
  intro μ
  have tr : (∑ i, (x i)^2) + μ = (n : ℝ) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hu i
    simpa [μ, Finset.sum_add_distrib] using he
  have hint (j : Fin n) :
      gram x y e j ^ 2 = (x e)^2*(x j)^2 + (2*x e*y e)*(x j*y j) + (y e)^2*(y j)^2 := by
    simp only [gram]
    ring
  simp only [hint, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  rw [show (∑ i, (x i)^2) = (n : ℝ)-μ by linarith only [tr]]
  rw [show (∑ i, (y i)^2) = μ from rfl]
  linear_combination -(↑n-μ) * hu e

theorem principal_normalized_energy {n : ℕ} (x y : Fin n → ℝ)
    (hn : 101 ≤ (n : ℝ)) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (hc : (∑ i,x i*y i) = 0) (e : Fin n) (hy : ∀ i, (y i)^2 ≤ (y e)^2)
    {s r : ℝ} (ht : r*(2-r) = (y e)^2) (hμMax : (∑ i, (y i)^2) ≤ 17/10) :
    let M (j : ℕ) := momentOn Finset.univ x y j / (n : ℝ)
    realLowerEnergy s r r (∑ i, (y i)^2) (∑ i, (y i)^2) ≤
      (16/25)*((693/1000)*M 0+(193/1000)*M 1+
        (109/1000)*M 2+(76/1000)*M 3-(182/1000)*s^2/(n : ℝ)) := by
  intro M
  let N := (n : ℝ)
  let μ := ∑ i, (y i)^2
  let t := (y e)^2
  let u := μ-t
  let A : Finset (Fin n) := Finset.univ.erase e
  have hN : 0 < N := by linarith
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
  have hT : t ≤ μ := Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ e)
  have h₀ : M 0 = 2*μ*(1-μ/N) := by
    dsimp [M]
    rw [moment_zero_principal x y hu hc]
    change 2*μ*(N-μ)/N = _
    field_simp [hN.ne'] <;> ring
  have hM (j : ℕ) : 0 ≤ M j := by
    have h := moment_mono_domain (A := (∅ : Finset (Fin n))) (B := Finset.univ)
      (Finset.empty_subset _) x y hu j
    simp [momentOn] at h
    exact div_nonneg h hN.le
  have hWeak : (1-2*μ)*M 0 ≤ M 1 := by
    have h := (div_le_div_iff_of_pos_right hN).mpr (moment_lower_on Finset.univ x y hu 1)
    change momentOn Finset.univ x y 0 * (max 0 (1-2*μ))^1/N ≤ M 1 at h
    rw [pow_one] at h
    rw [mul_comm (momentOn Finset.univ x y 0), mul_div_assoc] at h
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM 0)).trans h
  have hCov : 2*(1-4*μ/N)*max ((1-t)*μ) (t*(1-t)+u*(1-u)) ≤ M 1 := by
    let J := max ((1-t)*μ) (t*(1-t)+u*(1-u))
    have hJ := covariance_mass_bounds x y hu e hy
    have hcoef : 0 ≤ 2*(N-4*μ) := by linarith only [hn,hμMax]
    have h := (mul_le_mul_of_nonneg_left hJ hcoef).trans (moment_one_covariance x y hu hc)
    change 2*(N-4*μ)*J ≤ momentOn Finset.univ x y 1 at h
    apply (le_div_iff₀ hN).mpr
    change (2*(1-4*μ/N)*J)*N ≤ momentOn Finset.univ x y 1
    have he : (2*(1-4*μ/N)*J)*N = 2*(N-4*μ)*J := by
      field_simp [hN.ne'] <;> ring
    rw [he]
    exact h
  have hU : (∑ i ∈ A, (y i)^2) = u := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun i : Fin n => (y i)^2)
      (Finset.mem_univ e)
    dsimp [u,t,μ]
    linarith only [h]
  have hRest : M 0 - 2*(μ/N+t) ≤ momentOn A x y 0 / N := by
    dsimp [A]
    rw [moment_zero_erase x y hu e, moment_zero_row x y hu hc e]
    change M 0 - 2*(μ/N+t) ≤ (momentOn Finset.univ x y 0 - 2*(μ+(N-2*μ)*t))/N
    rw [sub_div, mul_div_assoc]
    have hd : (μ+(N-2*μ)*t)/N ≤ μ/N+t := by
      rw [div_le_iff₀ hN]
      have he : (μ/N+t)*N = μ+N*t := by field_simp [hN.ne'] <;> ring
      rw [he]
      nlinarith only [mul_nonneg hμ (sq_nonneg (y e))]
    change M 0 - 2*(μ/N+t) ≤ M 0 - 2*((μ+(N-2*μ)*t)/N)
    linarith only [hd]
  have hHigher (j : ℕ) : (M 0 - 2*(μ/N+t))*max 0 (1-2*u)^j ≤ M j := by
    have h := (moment_lower_on A x y hu j).trans
      (moment_mono_domain (Finset.subset_univ A) x y hu j)
    rw [hU] at h
    have hdiv := (div_le_div_iff_of_pos_right hN).mpr h
    rw [mul_comm (momentOn A x y 0), mul_div_assoc, mul_comm] at hdiv
    exact (mul_le_mul_of_nonneg_right hRest (pow_nonneg (le_max_left _ _) _)).trans hdiv
  apply energy_from_moments hn hμ hμMax (ht.trans_le hT) h₀ (hM 1) (hM 2) (hM 3) hWeak
  · rw [ht]
    exact hCov
  · rw [ht]
    simpa only [pow_one] using hHigher 1
  · rw [ht]
    exact hHigher 2
  · rw [ht]
    exact hHigher 3

end FrameUniformCertificate

end

section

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

end

section

open scoped BigOperators

namespace FramePowerFive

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

end FramePowerFive

namespace FrameDeletion

open OMA.S_arxiv_2212_04444
open FrameUniformCertificate

/-- In the official large-size transport statement, only the validity of the
explicit finite rational certificate remains as an assumption. -/
theorem H4_of_checked (certificate : Certificate) (checked : check rootBox certificate=true) :
    OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H4 := by
  intro k hk p hp hceiling hbad
  obtain ⟨X,hX,hbad⟩ := hbad
  let m := k+1
  let n := 2*m+1
  let N := (n:ℝ)
  let h := 1-p/2
  have hN : 101 ≤ N := by
    change (101:ℝ) ≤ ((2*(k+1)+1:ℕ):ℝ)
    exact_mod_cast (show 101 ≤ 2*(k+1)+1 by omega)
  have hN₀ : 0<N := by linarith
  have hNc : N=2*(k:ℝ)+3 := by dsimp [N,n,m]; push_cast; ring
  have hsel : (32/25)/N<2-p := by rw [hNc]; linarith only [hceiling]
  have hmult := (div_lt_iff₀ hN₀).mp hsel
  have hη : (16/25:ℝ) ≤ N*h := by dsimp [h]; nlinarith only [hmult]
  have hp2 : p ≤ 2 := by
    have x : 0<(32/25:ℝ)/N := by positivity
    linarith only [x,hsel]
  have hh₀ : 0 ≤ h := by dsimp [h]; linarith
  have hh₁ : h<1 := by dsimp [h]; linarith
  let a (i : Fin n) := (doubled X i).1
  let b (i : Fin n) := (doubled X i).2
  have unit₀ (i : Fin n) : (a i)^2+(b i)^2=1 := by
    simpa only [a,b,dot,pow_two] using doubled_unit hX i
  obtain ⟨x,y,unit,hgram,hxy,hminor⟩ := FramePowerFive.exists_principal_coordinates a b unit₀
  let V (i : Fin n) := (x i,y i)
  let μ := ∑ i,(y i)^2
  let C := ∑ i,∑ j,correction h (dot (V i) (V j))
  have gram' (i j : Fin n) : dot (V i) (V j)=dot (doubled X i) (doubled X j) := hgram i j
  have hμ₀ : 0 ≤ μ := Finset.sum_nonneg fun i _ => sq_nonneg _
  have htrace : (∑ i,(x i)^2)+μ=N := by
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => unit i
    simpa [μ,N,Finset.sum_add_distrib] using H
  have hμsmall : μ ≤ N/2 := by
    change μ ≤ ∑ i,(x i)^2 at hminor
    linarith only [hminor,htrace]
  have ht := strict_competitor_gram (k+1) hp hp2 X hX hbad V gram'
  have hC : C<1 := by
    have hpos : 0 ≤ dot (vectorSum V) (vectorSum V) := by
      unfold dot
      nlinarith only [sq_nonneg (vectorSum V).1,sq_nonneg (vectorSum V).2]
    have hlt : C<1-dot (vectorSum V) (vectorSum V) := ht.2.1
    linarith only [hpos,hlt]
  have hcor : h*μ*(N-μ) ≤ C := principal_defect_correction x y unit hxy hh₀ hh₁
  have hμMax : μ ≤ 17/10 := (small_mass_of_violation hN hμ₀ hμsmall hη hcor hC).le
  apply transport_of_uniform_certificate k hk hp hp2 X hX hbad V gram' μ rfl hxy hμMax
    (by simpa only [hNc,h] using hη) checked
  intro e s r hs hs₂ _ hr hmax
  let M (j : ℕ) := momentOn Finset.univ x y j/N
  have hmax' (i : Fin n) : (y i)^2 ≤ (y e)^2 := (hmax i).trans hr.symm.le
  have henergy := principal_normalized_energy x y hN unit hxy e hmax' hr.symm hμMax (s:=s)
  have hM (j : ℕ) : N*M j ≤ FramePowerFive.evenMoment x y j := by
    calc
      _ = momentOn Finset.univ x y j := by dsimp [M]; field_simp [hN₀.ne']
      _ ≤ FramePowerFive.evenMoment x y j := le_rfl
  have hsum : (∑ i,∑ j, FramePowerFive.gram x y i j)=s^2 :=
    (sum_norm_gram V).symm.trans hs₂.symm
  exact henergy.trans (FramePowerFive.correction_from_moments x y unit h (s^2)
    (M 0) (M 1) (M 2) (M 3) hN hh₀ hh₁ hη (sq_nonneg _) hsum
    (hM 0) (hM 1) (hM 2) (hM 3))

end FrameDeletion

end

section

namespace FrameUniformCertificate

def subtree000 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree000_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree000 = true := by
  decide +kernel

def subtree001 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree001_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree001 = true := by
  decide +kernel

def subtree002 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree002_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree002 = true := by
  decide +kernel

def subtree003 : Certificate :=
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .empty
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree003_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree003 = true := by
  decide +kernel

def subtree004 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .empty
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (3584 / 8192)
  .empty
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  .removal)))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree004_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree004 = true := by
  decide +kernel

def subtree005 : Certificate :=
  (.splitZ (3072 / 8192)
  (.splitR (3072 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .empty
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree005_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree005 = true := by
  decide +kernel

def subtree006 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree006_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree006 = true := by
  decide +kernel

def subtree007 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .empty
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree007_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree007 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree008 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (3584 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3456 / 8192)
  .empty
  (.splitZ (3456 / 8192)
  .empty
  .removal))
  (.splitS (3456 / 8192)
  .energy
  (.splitZ (3456 / 8192)
  .energy
  .removal))))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree008_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree008 = true := by
  decide +kernel

def subtree009 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree009_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree009 = true := by
  decide +kernel

def subtree010 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  .empty
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .energy
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .empty
  .energy)
  (.splitS (3968 / 8192)
  .energy
  .energy)))))
  (.splitS (3840 / 8192)
  .energy
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree010_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree010 = true := by
  decide +kernel

def subtree011 : Certificate :=
  (.splitS (3840 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .empty
  (.splitM (6400 / 8192)
  .empty
  (.splitS (3712 / 8192)
  .empty
  .removal)))
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .empty
  (.splitM (6400 / 8192)
  .empty
  (.splitS (3968 / 8192)
  (.splitZ (3712 / 8192)
  .empty
  .removal)
  (.splitZ (3712 / 8192)
  .empty
  .removal))))
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (3968 / 8192)
  .empty
  (.splitZ (3968 / 8192)
  .empty
  .removal))
  (.splitS (3968 / 8192)
  .removal
  (.splitZ (3968 / 8192)
  .energy
  .removal)))
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree011_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 6656 / 8192⟩ subtree011 = true := by
  decide +kernel

def subtree012 : Certificate :=
  (.splitS (3840 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .energy
  (.splitZ (3712 / 8192)
  .energy
  (.splitR (3712 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .removal
  (.splitZ (3712 / 8192)
  .removal
  .removal))
  .energy))
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  (.splitZ (3712 / 8192)
  .energy
  .removal)
  .energy)
  .energy))
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  .removal
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree012_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6656 / 8192, 7168 / 8192⟩ subtree012 = true := by
  decide +kernel

def subtree013 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (3584 / 8192)
  (.splitR (3584 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree013_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree013 = true := by
  decide +kernel

def subtree014 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree014_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩ subtree014 = true := by
  decide +kernel

def subtree015 : Certificate :=
  (.splitZ (2048 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  .removal))))
  .removal)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree015_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree015 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree016 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (2560 / 8192)
  .removal
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))))))
  (.splitZ (1024 / 8192)
  .empty
  (.splitR (5120 / 8192)
  .empty
  (.splitM (7168 / 8192)
  .empty
  (.splitS (3584 / 8192)
  (.splitZ (1536 / 8192)
  .empty
  (.splitR (5632 / 8192)
  .energy
  .removal))
  .energy))))))
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .removal
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree016_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree016 = true := by
  decide +kernel

def subtree017 : Certificate :=
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (4608 / 8192)
  (.splitM (5632 / 8192)
  .empty
  (.splitS (3840 / 8192)
  .empty
  .removal))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree017_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree017 = true := by
  decide +kernel

def subtree018 : Certificate :=
  (.splitS (2560 / 8192)
  .empty
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree018_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree018 = true := by
  decide +kernel

def subtree019 : Certificate :=
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  .empty
  (.splitS (2304 / 8192)
  .removal
  (.splitZ (2304 / 8192)
  .energy
  .removal))))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree019_valid : check ⟨2048 / 8192, 2560 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree019 = true := by
  decide +kernel

def subtree020 : Certificate :=
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  .empty
  (.splitS (2816 / 8192)
  (.splitZ (2304 / 8192)
  .energy
  (.splitR (4864 / 8192)
  .energy
  .removal))
  .energy)))
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .empty
  (.splitZ (2816 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .energy
  .removal)))
  (.splitS (2816 / 8192)
  (.splitZ (2816 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .energy)
  .energy)
  .energy))
  (.splitM (7680 / 8192)
  (.splitS (2816 / 8192)
  .removal
  .removal)
  (.splitS (2816 / 8192)
  .removal
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)))))

set_option maxHeartbeats 1500000 in
theorem subtree020_valid : check ⟨2560 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree020 = true := by
  decide +kernel

def subtree021 : Certificate :=
  (.splitM (7168 / 8192)
  .removal
  (.splitS (2560 / 8192)
  .removal
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (2816 / 8192)
  .removal
  .removal))
  .removal)
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree021_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree021 = true := by
  decide +kernel

def subtree022 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree022_valid : check ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree022 = true := by
  decide +kernel

def subtree023 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3328 / 8192)
  .removal
  .removal))))
  (.splitZ (2560 / 8192)
  .empty
  (.splitR (4608 / 8192)
  .empty
  (.splitM (6656 / 8192)
  .empty
  (.splitS (3840 / 8192)
  (.splitZ (2816 / 8192)
  .empty
  .removal)
  .energy)))))

set_option maxHeartbeats 1500000 in
theorem subtree023_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree023 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree024 : Certificate :=
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  .energy
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (2816 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .energy
  (.splitM (7424 / 8192)
  (.splitS (3200 / 8192)
  .removal
  .energy)
  .energy)))
  .energy)
  .energy)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)
  (.splitZ (2816 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  (.splitR (4864 / 8192)
  (.splitM (7424 / 8192)
  .removal
  .energy)
  .removal)))
  .energy)))
  (.splitZ (2560 / 8192)
  .energy
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (2816 / 8192)
  .energy
  (.splitR (4864 / 8192)
  .energy
  .removal))
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree024_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree024 = true := by
  decide +kernel

def subtree025 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .removal
  .removal)
  (.splitS (3584 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (3328 / 8192)
  .removal
  .energy))
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  (.splitS (3328 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  .removal
  .energy)
  .energy)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree025_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree025 = true := by
  decide +kernel

def subtree026 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3328 / 8192)
  .empty
  (.splitZ (3328 / 8192)
  .empty
  .removal))
  (.splitS (3328 / 8192)
  .removal
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .removal)
  .removal)))
  .removal)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree026_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree026 = true := by
  decide +kernel

def subtree027 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  .empty
  .removal)
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .empty
  .removal)))
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  (.splitM (6912 / 8192)
  .empty
  (.splitS (3712 / 8192)
  .removal
  .energy)))
  (.splitR (4352 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3712 / 8192)
  .removal
  .removal)
  (.splitS (3712 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (3328 / 8192)
  .energy
  (.splitR (4352 / 8192)
  .energy
  (.splitM (6912 / 8192)
  .removal
  .energy)))))
  (.splitM (6656 / 8192)
  .removal
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3328 / 8192)
  .removal
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree027_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree027 = true := by
  decide +kernel

def subtree028 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  .removal
  .removal))
  (.splitS (3840 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (6912 / 8192)
  (.splitS (3968 / 8192)
  .removal
  .removal)
  .energy)
  .removal)
  .removal)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree028_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree028 = true := by
  decide +kernel

def subtree029 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (7424 / 8192)
  (.splitS (3200 / 8192)
  .energy
  (.splitZ (3200 / 8192)
  .energy
  .removal))
  .energy)
  .removal)
  .removal)
  (.splitZ (3328 / 8192)
  (.splitR (4352 / 8192)
  .energy
  (.splitM (7424 / 8192)
  (.splitS (3456 / 8192)
  .removal
  .energy)
  .energy))
  (.splitR (4352 / 8192)
  .energy
  .removal)))
  .energy)
  (.splitM (7680 / 8192)
  (.splitS (3328 / 8192)
  .removal
  .removal)
  .energy))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree029_valid : check ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree029 = true := by
  decide +kernel

def subtree030 : Certificate :=
  (.splitZ (3584 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .removal)
  .removal)
  .energy)
  .energy))
  (.splitR (4608 / 8192)
  .energy
  (.splitM (7680 / 8192)
  (.splitS (3840 / 8192)
  .removal
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree030_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree030 = true := by
  decide +kernel

def subtree031 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .removal
  .removal)
  (.splitS (3584 / 8192)
  .removal
  (.splitZ (3584 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (7680 / 8192)
  .removal
  .energy)
  .empty)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree031_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree031 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree032 : Certificate :=
  (.splitM (6144 / 8192)
  .empty
  (.splitS (3072 / 8192)
  .removal
  .removal))

set_option maxHeartbeats 1500000 in
theorem subtree032_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree032 = true := by
  decide +kernel

def subtree033 : Certificate :=
  (.splitR (4096 / 8192)
  (.splitM (4096 / 8192)
  .empty
  (.splitS (2048 / 8192)
  .empty
  (.splitZ (6144 / 8192)
  (.splitR (2048 / 8192)
  .energy
  (.splitM (6144 / 8192)
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  (.splitR (3072 / 8192)
  .empty
  .removal)
  .empty))
  (.splitS (3072 / 8192)
  .empty
  (.splitZ (5120 / 8192)
  (.splitR (3072 / 8192)
  .energy
  (.splitM (7168 / 8192)
  (.splitS (3584 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  (.splitR (3584 / 8192)
  .energy
  .removal)
  .empty))
  .energy))
  .empty))))
  .empty)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree033_valid : check ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree033 = true := by
  decide +kernel

def subtree034 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree034_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree034 = true := by
  decide +kernel

def subtree035 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree035_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree035 = true := by
  decide +kernel

def subtree036 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree036_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree036 = true := by
  decide +kernel

def subtree037 : Certificate :=
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .empty
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (3584 / 8192)
  .empty
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  .removal))
  (.splitZ (3840 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .empty
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .removal
  .energy))))))))
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree037_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree037 = true := by
  decide +kernel

def subtree038 : Certificate :=
  (.splitZ (3072 / 8192)
  .energy
  (.splitR (3072 / 8192)
  .energy
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .energy
  (.splitR (3584 / 8192)
  .energy
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  .energy
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  (.splitZ (3968 / 8192)
  .empty
  (.splitR (3712 / 8192)
  .energy
  .removal))
  .energy)
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .removal
  .removal)
  (.splitS (4224 / 8192)
  (.splitZ (3968 / 8192)
  .removal
  .removal)
  .energy))))
  (.splitZ (3840 / 8192)
  .energy
  (.splitR (3840 / 8192)
  .energy
  (.splitM (6400 / 8192)
  (.splitS (4480 / 8192)
  (.splitZ (3968 / 8192)
  .energy
  .removal)
  .energy)
  .energy))))
  .energy)))
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree038_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree038 = true := by
  decide +kernel

def subtree039 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree039_valid : check ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree039 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree040 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree040_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree040 = true := by
  decide +kernel

def subtree041 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree041_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩ subtree041 = true := by
  decide +kernel

def subtree042 : Certificate :=
  (.splitR (6144 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree042_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree042 = true := by
  decide +kernel

def subtree043 : Certificate :=
  (.splitS (5120 / 8192)
  (.splitZ (3072 / 8192)
  .empty
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  (.splitZ (3584 / 8192)
  .empty
  (.splitR (4608 / 8192)
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  .removal
  (.splitZ (3840 / 8192)
  .empty
  .removal)))
  .empty))
  .energy))
  .empty))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree043_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree043 = true := by
  decide +kernel

def subtree044 : Certificate :=
  (.splitR (5120 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree044_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree044 = true := by
  decide +kernel

def subtree045 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3328 / 8192)
  .empty
  (.splitR (4352 / 8192)
  .empty
  .removal))
  .energy)
  .energy)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .removal
  .energy)
  (.splitS (4352 / 8192)
  (.splitZ (3328 / 8192)
  (.splitR (4864 / 8192)
  .energy
  .energy)
  .removal)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree045_valid : check ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree045 = true := by
  decide +kernel

def subtree046 : Certificate :=
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  .removal
  (.splitS (4224 / 8192)
  .removal
  .removal))
  .removal)
  .removal)
  (.splitZ (3840 / 8192)
  (.splitR (4352 / 8192)
  .energy
  .energy)
  (.splitR (4352 / 8192)
  (.splitM (6400 / 8192)
  .removal
  .energy)
  .energy)))
  .energy)
  (.splitM (6656 / 8192)
  .removal
  (.splitS (4352 / 8192)
  .removal
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree046_valid : check ⟨4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree046 = true := by
  decide +kernel

def subtree047 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree047_valid : check ⟨4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree047 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree048 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree048_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree048 = true := by
  decide +kernel

def subtree049 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree049_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree049 = true := by
  decide +kernel

def subtree050 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree050_valid : check ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree050 = true := by
  decide +kernel

def subtree051 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree051_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree051 = true := by
  decide +kernel

def subtree052 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree052_valid : check ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree052 = true := by
  decide +kernel

def subtree053 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree053_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree053 = true := by
  decide +kernel

def subtree054 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree054_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree054 = true := by
  decide +kernel

def subtree055 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree055_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree055 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree056 : Certificate :=
  (.splitM (3072 / 8192)
  .empty
  (.splitS (5632 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  .empty
  (.splitR (512 / 8192)
  .energy
  (.splitM (3584 / 8192)
  .empty
  (.splitS (5888 / 8192)
  .empty
  .energy))))))

set_option maxHeartbeats 1500000 in
theorem subtree056_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree056 = true := by
  decide +kernel

def subtree057 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree057_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree057 = true := by
  decide +kernel

def subtree058 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree058_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree058 = true := by
  decide +kernel

def subtree059 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree059_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree059 = true := by
  decide +kernel

def subtree060 : Certificate :=
  (.splitM (3584 / 8192)
  .empty
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (1280 / 8192)
  .energy
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  .empty
  .energy)
  .energy)))))

set_option maxHeartbeats 1500000 in
theorem subtree060_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree060 = true := by
  decide +kernel

def subtree061 : Certificate :=
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (1792 / 8192)
  .empty
  (.splitM (3328 / 8192)
  .empty
  (.splitS (6016 / 8192)
  .empty
  (.splitZ (6016 / 8192)
  .empty
  (.splitR (1920 / 8192)
  .empty
  (.splitM (3456 / 8192)
  .empty
  (.splitS (6080 / 8192)
  .empty
  (.splitZ (6080 / 8192)
  .empty
  (.splitR (1984 / 8192)
  .empty
  (.splitM (3520 / 8192)
  .empty
  (.splitS (6112 / 8192)
  .empty
  .energy)))))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree061_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree061 = true := by
  decide +kernel

def subtree062 : Certificate :=
  (.splitZ (5888 / 8192)
  (.splitR (1792 / 8192)
  .empty
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree062_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree062 = true := by
  decide +kernel

def subtree063 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree063_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree063 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree064 : Certificate :=
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  .empty
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree064_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 1792 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree064 = true := by
  decide +kernel

def subtree065 : Certificate :=
  (.splitM (3840 / 8192)
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (1920 / 8192)
  .empty
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6016 / 8192)
  .energy
  (.splitR (1920 / 8192)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  .energy
  (.splitZ (6080 / 8192)
  .energy
  (.splitR (1984 / 8192)
  .energy
  (.splitM (3648 / 8192)
  (.splitS (6112 / 8192)
  .energy
  .energy)
  .energy))))
  .energy))))
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (1920 / 8192)
  .energy
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree065_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1792 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree065 = true := by
  decide +kernel

def subtree066 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree066_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192⟩ subtree066 = true := by
  decide +kernel

def subtree067 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree067_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree067 = true := by
  decide +kernel

def subtree068 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree068_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree068 = true := by
  decide +kernel

def subtree069 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree069_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree069 = true := by
  decide +kernel

def subtree070 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree070_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree070 = true := by
  decide +kernel

def subtree071 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree071_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree071 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree072 : Certificate :=
  (.splitS (5888 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  .empty
  (.splitR (2304 / 8192)
  (.splitM (3328 / 8192)
  .empty
  (.splitS (6016 / 8192)
  .empty
  (.splitZ (6016 / 8192)
  .empty
  (.splitR (2176 / 8192)
  (.splitM (3456 / 8192)
  .empty
  (.splitS (6080 / 8192)
  .empty
  (.splitZ (6080 / 8192)
  .empty
  (.splitR (2112 / 8192)
  (.splitM (3520 / 8192)
  .empty
  (.splitS (6112 / 8192)
  .empty
  .energy))
  .empty))))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree072_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree072 = true := by
  decide +kernel

def subtree073 : Certificate :=
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  (.splitZ (5760 / 8192)
  .empty
  (.splitR (2176 / 8192)
  (.splitM (3968 / 8192)
  .empty
  (.splitS (5824 / 8192)
  .empty
  .energy))
  (.splitM (3968 / 8192)
  (.splitS (5824 / 8192)
  .empty
  (.splitZ (5824 / 8192)
  .empty
  (.splitR (2240 / 8192)
  .empty
  (.splitM (3904 / 8192)
  .empty
  (.splitS (5856 / 8192)
  .empty
  .removal)))))
  (.splitS (5824 / 8192)
  (.splitZ (5824 / 8192)
  (.splitR (2240 / 8192)
  .energy
  (.splitM (4032 / 8192)
  .empty
  (.splitS (5792 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (5824 / 8192)
  .energy
  (.splitR (2240 / 8192)
  (.splitM (4032 / 8192)
  (.splitS (5856 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (4032 / 8192)
  (.splitS (5856 / 8192)
  .removal
  .removal)
  .energy)))))))))

set_option maxHeartbeats 1500000 in
theorem subtree073_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree073 = true := by
  decide +kernel

def subtree074 : Certificate :=
  (.splitM (3840 / 8192)
  .empty
  (.splitS (5760 / 8192)
  .empty
  (.splitZ (5760 / 8192)
  .empty
  (.splitR (2432 / 8192)
  (.splitM (3968 / 8192)
  (.splitS (5824 / 8192)
  .empty
  (.splitZ (5824 / 8192)
  .empty
  .removal))
  (.splitS (5824 / 8192)
  .removal
  (.splitZ (5824 / 8192)
  (.splitR (2368 / 8192)
  .energy
  .energy)
  .removal)))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree074_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree074 = true := by
  decide +kernel

def subtree075 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree075_valid : check ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree075 = true := by
  decide +kernel

def subtree076 : Certificate :=
  (.splitR (2304 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree076_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree076 = true := by
  decide +kernel

def subtree077 : Certificate :=
  (.splitZ (6016 / 8192)
  (.splitR (2176 / 8192)
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  (.splitZ (5952 / 8192)
  .empty
  (.splitR (2112 / 8192)
  .energy
  (.splitM (3776 / 8192)
  (.splitS (5984 / 8192)
  .empty
  .energy)
  (.splitS (5984 / 8192)
  .energy
  .energy))))))
  (.splitM (3712 / 8192)
  .empty
  (.splitS (5952 / 8192)
  .empty
  (.splitZ (5952 / 8192)
  .empty
  (.splitR (2240 / 8192)
  (.splitM (3776 / 8192)
  .removal
  (.splitS (5984 / 8192)
  .removal
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree077_valid : check ⟨5888 / 8192, 6016 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ subtree077 = true := by
  decide +kernel

def subtree078 : Certificate :=
  (.splitZ (6016 / 8192)
  .energy
  (.splitR (2176 / 8192)
  (.splitM (3712 / 8192)
  (.splitS (6080 / 8192)
  (.splitZ (6080 / 8192)
  (.splitR (2112 / 8192)
  (.splitM (3648 / 8192)
  .empty
  (.splitS (6048 / 8192)
  .empty
  .energy))
  (.splitM (3648 / 8192)
  .empty
  (.splitS (6048 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6080 / 8192)
  .energy
  (.splitR (2112 / 8192)
  (.splitM (3648 / 8192)
  (.splitS (6112 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (6080 / 8192)
  (.splitZ (6080 / 8192)
  (.splitR (2112 / 8192)
  (.splitM (3776 / 8192)
  (.splitS (6048 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3776 / 8192)
  (.splitS (6048 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree078_valid : check ⟨6016 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ subtree078 = true := by
  decide +kernel

def subtree079 : Certificate :=
  (.splitS (6016 / 8192)
  (.splitZ (6016 / 8192)
  (.splitR (2176 / 8192)
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  (.splitZ (5952 / 8192)
  (.splitR (2112 / 8192)
  .energy
  (.splitM (3904 / 8192)
  (.splitS (5920 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (3968 / 8192)
  (.splitS (5952 / 8192)
  (.splitZ (5952 / 8192)
  (.splitR (2240 / 8192)
  (.splitM (3904 / 8192)
  (.splitS (5920 / 8192)
  .empty
  (.splitZ (5920 / 8192)
  .empty
  .removal))
  (.splitS (5920 / 8192)
  .energy
  .energy))
  .removal)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree079_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3840 / 8192, 4096 / 8192⟩ subtree079 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree080 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree080_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree080 = true := by
  decide +kernel

def subtree081 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree081_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree081 = true := by
  decide +kernel

def subtree082 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree082_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree082 = true := by
  decide +kernel

def subtree083 : Certificate :=
  (.splitR (2048 / 8192)
  .energy
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree083_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree083 = true := by
  decide +kernel

def subtree084 : Certificate :=
  (.splitR (2048 / 8192)
  .energy
  (.splitM (2048 / 8192)
  .empty
  (.splitS (7168 / 8192)
  (.splitZ (5120 / 8192)
  .empty
  (.splitR (3072 / 8192)
  .energy
  .empty))
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree084_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree084 = true := by
  decide +kernel

def subtree085 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree085_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree085 = true := by
  decide +kernel

def subtree086 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree086_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree086 = true := by
  decide +kernel

def subtree087 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree087_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree087 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree088 : Certificate :=
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (256 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))))))

set_option maxHeartbeats 1500000 in
theorem subtree088_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree088 = true := by
  decide +kernel

def subtree089 : Certificate :=
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (768 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  .energy))
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  (.splitZ (7040 / 8192)
  .empty
  (.splitR (896 / 8192)
  (.splitM (1920 / 8192)
  .empty
  (.splitS (7104 / 8192)
  .empty
  .energy))
  (.splitM (1920 / 8192)
  (.splitS (7104 / 8192)
  .empty
  .energy)
  (.splitS (7104 / 8192)
  .energy
  .energy))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree089_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree089 = true := by
  decide +kernel

def subtree090 : Certificate :=
  (.splitM (1024 / 8192)
  .empty
  (.splitS (6656 / 8192)
  .empty
  (.splitZ (6656 / 8192)
  .empty
  (.splitR (1536 / 8192)
  (.splitM (1536 / 8192)
  .empty
  (.splitS (6912 / 8192)
  .empty
  (.splitZ (6912 / 8192)
  .empty
  (.splitR (1280 / 8192)
  (.splitM (1792 / 8192)
  .empty
  (.splitS (7040 / 8192)
  .empty
  (.splitZ (7040 / 8192)
  .empty
  (.splitR (1152 / 8192)
  (.splitM (1920 / 8192)
  (.splitS (7104 / 8192)
  .empty
  .energy)
  (.splitS (7104 / 8192)
  .energy
  .energy))
  .empty))))
  .empty))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree090_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree090 = true := by
  decide +kernel

def subtree091 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree091_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree091 = true := by
  decide +kernel

def subtree092 : Certificate :=
  (.splitR (1024 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree092_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree092 = true := by
  decide +kernel

def subtree093 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree093_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩ subtree093 = true := by
  decide +kernel

def subtree094 : Certificate :=
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (256 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (128 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))))))
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (384 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  .energy))
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  (.splitZ (7616 / 8192)
  .empty
  (.splitR (448 / 8192)
  .energy
  (.splitM (960 / 8192)
  .empty
  (.splitS (7648 / 8192)
  .empty
  .energy)))))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree094_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree094 = true := by
  decide +kernel

def subtree095 : Certificate :=
  (.splitM (512 / 8192)
  .empty
  (.splitS (7424 / 8192)
  .empty
  (.splitZ (7424 / 8192)
  .empty
  (.splitR (768 / 8192)
  (.splitM (768 / 8192)
  .empty
  (.splitS (7552 / 8192)
  .empty
  (.splitZ (7552 / 8192)
  .empty
  (.splitR (640 / 8192)
  (.splitM (896 / 8192)
  .empty
  (.splitS (7616 / 8192)
  .empty
  (.splitZ (7616 / 8192)
  .empty
  (.splitR (576 / 8192)
  (.splitM (960 / 8192)
  .empty
  (.splitS (7648 / 8192)
  .empty
  .energy))
  .empty))))
  .empty))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree095_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree095 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree096 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree096_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree096 = true := by
  decide +kernel

def subtree097 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree097_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree097 = true := by
  decide +kernel

def subtree098 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree098_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩ subtree098 = true := by
  decide +kernel

def subtree099 : Certificate :=
  (.splitM (768 / 8192)
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy))
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7808 / 8192)
  .energy
  (.splitR (128 / 8192)
  .energy
  (.splitM (640 / 8192)
  .empty
  (.splitS (7872 / 8192)
  (.splitZ (7872 / 8192)
  (.splitR (192 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))))
  (.splitS (7808 / 8192)
  (.splitZ (7808 / 8192)
  (.splitR (128 / 8192)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree099_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩ subtree099 = true := by
  decide +kernel

def subtree100 : Certificate :=
  (.splitZ (7808 / 8192)
  (.splitR (384 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  (.splitZ (7744 / 8192)
  .empty
  (.splitR (320 / 8192)
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))))))
  (.splitM (640 / 8192)
  .empty
  (.splitS (7744 / 8192)
  .empty
  (.splitZ (7744 / 8192)
  .empty
  (.splitR (448 / 8192)
  (.splitM (704 / 8192)
  .empty
  (.splitS (7776 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree100_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ subtree100 = true := by
  decide +kernel

def subtree101 : Certificate :=
  (.splitZ (7808 / 8192)
  .energy
  (.splitR (384 / 8192)
  (.splitM (640 / 8192)
  .empty
  (.splitS (7872 / 8192)
  (.splitZ (7872 / 8192)
  (.splitR (320 / 8192)
  (.splitM (704 / 8192)
  (.splitS (7840 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (704 / 8192)
  (.splitS (7840 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree101_valid : check ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ subtree101 = true := by
  decide +kernel

def subtree102 : Certificate :=
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (320 / 8192)
  .energy
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7744 / 8192)
  .energy
  (.splitR (320 / 8192)
  (.splitM (832 / 8192)
  .energy
  .energy)
  (.splitM (832 / 8192)
  (.splitS (7776 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree102_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 384 / 8192, 768 / 8192, 1024 / 8192⟩ subtree102 = true := by
  decide +kernel

def subtree103 : Certificate :=
  (.splitM (896 / 8192)
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (448 / 8192)
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy))
  (.splitM (832 / 8192)
  .empty
  (.splitS (7712 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7744 / 8192)
  .energy
  (.splitR (448 / 8192)
  (.splitM (832 / 8192)
  (.splitS (7776 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (7744 / 8192)
  (.splitZ (7744 / 8192)
  (.splitR (448 / 8192)
  (.splitM (960 / 8192)
  (.splitS (7712 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (960 / 8192)
  (.splitS (7712 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree103_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 384 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree103 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree104 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree104_valid : check ⟨7680 / 8192, 7808 / 8192, 7808 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree104 = true := by
  decide +kernel

def subtree105 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree105_valid : check ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ subtree105 = true := by
  decide +kernel

def subtree106 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree106_valid : check ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree106 = true := by
  decide +kernel

def subtree107 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree107_valid : check ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ subtree107 = true := by
  decide +kernel

def subtree108 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree108_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ subtree108 = true := by
  decide +kernel

def subtree109 : Certificate :=
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  .energy))
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (384 / 8192)
  .energy
  .energy)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree109_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree109 = true := by
  decide +kernel

def subtree110 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree110_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree110 = true := by
  decide +kernel

def subtree111 : Certificate :=
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  .energy
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (128 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree111_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 256 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree111 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree112 : Certificate :=
  (.splitM (1280 / 8192)
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (384 / 8192)
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy))
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (384 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  .energy
  .energy)
  .energy))))
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (384 / 8192)
  .energy
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree112_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree112 = true := by
  decide +kernel

def subtree113 : Certificate :=
  (.splitS (7424 / 8192)
  (.splitZ (7424 / 8192)
  (.splitR (256 / 8192)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree113_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree113 = true := by
  decide +kernel

def subtree114 : Certificate :=
  (.splitZ (7424 / 8192)
  (.splitR (768 / 8192)
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (640 / 8192)
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))))))
  (.splitM (1280 / 8192)
  .empty
  (.splitS (7296 / 8192)
  .empty
  (.splitZ (7296 / 8192)
  .empty
  (.splitR (896 / 8192)
  (.splitM (1408 / 8192)
  .empty
  (.splitS (7360 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree114_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree114 = true := by
  decide +kernel

def subtree115 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree115_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree115 = true := by
  decide +kernel

def subtree116 : Certificate :=
  (.splitZ (7552 / 8192)
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  (.splitZ (7488 / 8192)
  .empty
  (.splitR (576 / 8192)
  .energy
  (.splitM (1216 / 8192)
  .empty
  (.splitS (7520 / 8192)
  .empty
  .energy))))))
  (.splitM (1152 / 8192)
  .empty
  (.splitS (7488 / 8192)
  .empty
  (.splitZ (7488 / 8192)
  .empty
  (.splitR (704 / 8192)
  (.splitM (1216 / 8192)
  .empty
  (.splitS (7520 / 8192)
  .empty
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree116_valid : check ⟨7424 / 8192, 7552 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ subtree116 = true := by
  decide +kernel

def subtree117 : Certificate :=
  (.splitZ (7552 / 8192)
  .energy
  (.splitR (640 / 8192)
  (.splitM (1152 / 8192)
  (.splitS (7616 / 8192)
  (.splitZ (7616 / 8192)
  (.splitR (576 / 8192)
  (.splitM (1088 / 8192)
  .empty
  (.splitS (7584 / 8192)
  .empty
  .energy))
  (.splitM (1088 / 8192)
  .empty
  (.splitS (7584 / 8192)
  .empty
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree117_valid : check ⟨7552 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ subtree117 = true := by
  decide +kernel

def subtree118 : Certificate :=
  (.splitS (7552 / 8192)
  (.splitZ (7552 / 8192)
  (.splitR (640 / 8192)
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (1408 / 8192)
  (.splitS (7488 / 8192)
  (.splitZ (7488 / 8192)
  (.splitR (704 / 8192)
  (.splitM (1344 / 8192)
  .empty
  (.splitS (7456 / 8192)
  .empty
  .energy))
  (.splitM (1344 / 8192)
  .empty
  (.splitS (7456 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree118_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1280 / 8192, 1536 / 8192⟩ subtree118 = true := by
  decide +kernel

def subtree119 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree119_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 768 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ subtree119 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree120 : Certificate :=
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (640 / 8192)
  .energy
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7296 / 8192)
  .energy
  (.splitR (640 / 8192)
  .energy
  (.splitM (1664 / 8192)
  (.splitS (7360 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree120_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 768 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree120 = true := by
  decide +kernel

def subtree121 : Certificate :=
  (.splitM (1792 / 8192)
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (896 / 8192)
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy))
  (.splitM (1664 / 8192)
  .empty
  (.splitS (7232 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (7296 / 8192)
  .energy
  (.splitR (896 / 8192)
  (.splitM (1664 / 8192)
  (.splitS (7360 / 8192)
  .energy
  .energy)
  .energy)
  .energy)))
  (.splitS (7296 / 8192)
  (.splitZ (7296 / 8192)
  (.splitR (896 / 8192)
  .energy
  (.splitM (1920 / 8192)
  (.splitS (7232 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree121_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree121 = true := by
  decide +kernel

def subtree122 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree122_valid : check ⟨7168 / 8192, 7424 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree122 = true := by
  decide +kernel

def subtree123 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree123_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ subtree123 = true := by
  decide +kernel

def subtree124 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree124_valid : check ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree124 = true := by
  decide +kernel

def subtree125 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree125_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ subtree125 = true := by
  decide +kernel

def subtree126 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree126_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ subtree126 = true := by
  decide +kernel

def subtree127 : Certificate :=
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  .energy))
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (768 / 8192)
  .energy
  (.splitM (2816 / 8192)
  .empty
  (.splitS (6528 / 8192)
  .empty
  .energy)))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree127_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree127 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree128 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree128_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree128 = true := by
  decide +kernel

def subtree129 : Certificate :=
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (256 / 8192)
  .energy
  .energy)
  .energy)
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (256 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree129_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree129 = true := by
  decide +kernel

def subtree130 : Certificate :=
  (.splitM (2560 / 8192)
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (768 / 8192)
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy))
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (768 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  (.splitZ (7040 / 8192)
  (.splitR (896 / 8192)
  .energy
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (768 / 8192)
  .energy
  (.splitM (2816 / 8192)
  .energy
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree130_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree130 = true := by
  decide +kernel

def subtree131 : Certificate :=
  (.splitS (6656 / 8192)
  (.splitZ (6656 / 8192)
  (.splitR (512 / 8192)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree131_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree131 = true := by
  decide +kernel

def subtree132 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree132_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree132 = true := by
  decide +kernel

def subtree133 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree133_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree133 = true := by
  decide +kernel

def subtree134 : Certificate :=
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1280 / 8192)
  (.splitM (2816 / 8192)
  .empty
  (.splitS (6528 / 8192)
  .energy
  .energy))
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  (.splitZ (6528 / 8192)
  .empty
  (.splitR (1408 / 8192)
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy))
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy)))))
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1408 / 8192)
  .energy
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6528 / 8192)
  .energy
  (.splitR (1408 / 8192)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)))))))

set_option maxHeartbeats 1500000 in
theorem subtree134_valid : check ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree134 = true := by
  decide +kernel

def subtree135 : Certificate :=
  (.splitM (2560 / 8192)
  .empty
  (.splitS (6400 / 8192)
  .empty
  (.splitZ (6400 / 8192)
  .empty
  (.splitR (1792 / 8192)
  (.splitM (2816 / 8192)
  (.splitS (6528 / 8192)
  .empty
  (.splitZ (6528 / 8192)
  .empty
  (.splitR (1664 / 8192)
  (.splitM (2688 / 8192)
  .empty
  (.splitS (6592 / 8192)
  .empty
  .energy))
  .empty)))
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1664 / 8192)
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy))
  (.splitM (2944 / 8192)
  .empty
  (.splitS (6464 / 8192)
  .empty
  .energy)))
  .energy)
  (.splitZ (6528 / 8192)
  .energy
  (.splitR (1664 / 8192)
  (.splitM (2944 / 8192)
  (.splitS (6592 / 8192)
  .energy
  .energy)
  .energy)
  .energy))))
  .empty))))

set_option maxHeartbeats 1500000 in
theorem subtree135_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree135 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree136 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree136_valid : check ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree136 = true := by
  decide +kernel

def subtree137 : Certificate :=
  (.splitR (1536 / 8192)
  .energy
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree137_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree137 = true := by
  decide +kernel

def subtree138 : Certificate :=
  (.splitZ (6912 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  (.splitZ (6784 / 8192)
  .empty
  (.splitR (1152 / 8192)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  (.splitS (6848 / 8192)
  .energy
  .energy))))))
  (.splitM (2304 / 8192)
  .empty
  (.splitS (6784 / 8192)
  .empty
  (.splitZ (6784 / 8192)
  .energy
  (.splitR (1408 / 8192)
  (.splitM (2432 / 8192)
  (.splitS (6848 / 8192)
  .empty
  .energy)
  (.splitS (6848 / 8192)
  .energy
  .energy))
  .empty)))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree138_valid : check ⟨6656 / 8192, 6912 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree138 = true := by
  decide +kernel

def subtree139 : Certificate :=
  (.splitZ (6912 / 8192)
  .energy
  (.splitR (1280 / 8192)
  (.splitM (2304 / 8192)
  (.splitS (7040 / 8192)
  (.splitZ (7040 / 8192)
  (.splitR (1152 / 8192)
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  (.splitS (6976 / 8192)
  .energy
  .energy))
  (.splitM (2176 / 8192)
  (.splitS (6976 / 8192)
  .empty
  .energy)
  (.splitS (6976 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree139_valid : check ⟨6912 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ subtree139 = true := by
  decide +kernel

def subtree140 : Certificate :=
  (.splitS (6912 / 8192)
  (.splitZ (6912 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (2816 / 8192)
  (.splitS (6784 / 8192)
  (.splitZ (6784 / 8192)
  (.splitR (1152 / 8192)
  .energy
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (2816 / 8192)
  (.splitS (6784 / 8192)
  (.splitZ (6784 / 8192)
  (.splitR (1408 / 8192)
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (2688 / 8192)
  (.splitS (6720 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree140_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ subtree140 = true := by
  decide +kernel

def subtree141 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree141_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ subtree141 = true := by
  decide +kernel

def subtree142 : Certificate :=
  (.splitM (3584 / 8192)
  (.splitS (6400 / 8192)
  (.splitZ (6400 / 8192)
  (.splitR (1280 / 8192)
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  .energy)
  (.splitS (6272 / 8192)
  .energy
  .energy))
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  .energy)
  (.splitS (6272 / 8192)
  .energy
  .energy)))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree142_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree142 = true := by
  decide +kernel

def subtree143 : Certificate :=
  (.splitM (3328 / 8192)
  (.splitS (6272 / 8192)
  .empty
  (.splitZ (6272 / 8192)
  .empty
  (.splitR (1664 / 8192)
  (.splitM (3200 / 8192)
  .empty
  (.splitS (6336 / 8192)
  .empty
  .energy))
  (.splitM (3200 / 8192)
  (.splitS (6336 / 8192)
  .empty
  (.splitZ (6336 / 8192)
  .empty
  (.splitR (1728 / 8192)
  .empty
  (.splitM (3136 / 8192)
  .empty
  (.splitS (6368 / 8192)
  .empty
  .energy)))))
  (.splitS (6336 / 8192)
  .energy
  .energy)))))
  (.splitS (6272 / 8192)
  (.splitZ (6272 / 8192)
  (.splitR (1664 / 8192)
  .energy
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree143_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 1792 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree143 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree144 : Certificate :=
  (.splitS (6272 / 8192)
  .empty
  (.splitZ (6272 / 8192)
  .empty
  (.splitR (1920 / 8192)
  (.splitM (3200 / 8192)
  (.splitS (6336 / 8192)
  .empty
  (.splitZ (6336 / 8192)
  .empty
  (.splitR (1856 / 8192)
  (.splitM (3136 / 8192)
  .empty
  (.splitS (6368 / 8192)
  .empty
  .energy))
  .empty)))
  (.splitS (6336 / 8192)
  (.splitZ (6336 / 8192)
  (.splitR (1856 / 8192)
  (.splitM (3264 / 8192)
  .empty
  (.splitS (6304 / 8192)
  .empty
  .energy))
  (.splitM (3264 / 8192)
  .empty
  (.splitS (6304 / 8192)
  .empty
  .energy)))
  .energy)
  .energy))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree144_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3328 / 8192⟩ subtree144 = true := by
  decide +kernel

def subtree145 : Certificate :=
  (.splitR (1920 / 8192)
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  (.splitZ (6208 / 8192)
  .empty
  (.splitR (1856 / 8192)
  .energy
  (.splitM (3392 / 8192)
  (.splitS (6240 / 8192)
  .empty
  .energy)
  (.splitS (6240 / 8192)
  .energy
  .energy)))))
  (.splitS (6208 / 8192)
  .energy
  .energy))
  (.splitM (3456 / 8192)
  (.splitS (6208 / 8192)
  .empty
  (.splitZ (6208 / 8192)
  .empty
  (.splitR (1984 / 8192)
  (.splitM (3392 / 8192)
  (.splitS (6240 / 8192)
  .empty
  .energy)
  (.splitS (6240 / 8192)
  .energy
  .energy))
  .empty)))
  (.splitS (6208 / 8192)
  (.splitZ (6208 / 8192)
  (.splitR (1984 / 8192)
  (.splitM (3520 / 8192)
  (.splitS (6176 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (3520 / 8192)
  (.splitS (6176 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree145_valid : check ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6272 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree145 = true := by
  decide +kernel

def subtree146 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree146_valid : check ⟨6144 / 8192, 6272 / 8192, 6272 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree146 = true := by
  decide +kernel

def subtree147 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree147_valid : check ⟨6272 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ subtree147 = true := by
  decide +kernel

def subtree148 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree148_valid : check ⟨6144 / 8192, 6400 / 8192, 6400 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree148 = true := by
  decide +kernel

def subtree149 : Certificate :=
  (.splitZ (6400 / 8192)
  .energy
  (.splitR (1792 / 8192)
  (.splitM (3328 / 8192)
  (.splitS (6528 / 8192)
  (.splitZ (6528 / 8192)
  (.splitR (1664 / 8192)
  (.splitM (3200 / 8192)
  (.splitS (6464 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (3200 / 8192)
  (.splitS (6464 / 8192)
  (.splitZ (6464 / 8192)
  (.splitR (1728 / 8192)
  .energy
  .energy)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree149_valid : check ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ subtree149 = true := by
  decide +kernel

def subtree150 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree150_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ subtree150 = true := by
  decide +kernel

def subtree151 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree151_valid : check ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree151 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree152 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree152_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ subtree152 = true := by
  decide +kernel

def subtree153 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree153_valid : check ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree153 = true := by
  decide +kernel

def subtree154 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree154_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ subtree154 = true := by
  decide +kernel

def subtree155 : Certificate :=
  (.splitM (2048 / 8192)
  .empty
  (.splitS (7168 / 8192)
  (.splitZ (7168 / 8192)
  (.splitR (3072 / 8192)
  .energy
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree155_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ subtree155 = true := by
  decide +kernel

def subtree156 : Certificate :=
  (.splitZ (5120 / 8192)
  (.splitR (1024 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .empty
  .energy))
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (1536 / 8192)
  .energy
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .empty
  .energy)
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree156_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree156 = true := by
  decide +kernel

def subtree157 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree157_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree157 = true := by
  decide +kernel

def subtree158 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  .energy
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree158_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree158 = true := by
  decide +kernel

def subtree159 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (1536 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  .energy
  .energy))
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  (.splitZ (5376 / 8192)
  .empty
  (.splitR (1792 / 8192)
  .energy
  .energy)))
  (.splitS (5376 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5632 / 8192)
  .energy
  (.splitR (1536 / 8192)
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5888 / 8192)
  (.splitR (1792 / 8192)
  (.splitM (4352 / 8192)
  .energy
  .energy)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree159_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree159 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree160 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree160_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree160 = true := by
  decide +kernel

def subtree161 : Certificate :=
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (2560 / 8192)
  .empty
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2688 / 8192)
  .empty
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .empty
  .energy))))))
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .empty
  (.splitZ (5056 / 8192)
  .empty
  .removal)))
  .removal)))))))))))

set_option maxHeartbeats 1500000 in
theorem subtree161_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree161 = true := by
  decide +kernel

def subtree162 : Certificate :=
  (.splitZ (4608 / 8192)
  (.splitR (2560 / 8192)
  .energy
  (.splitM (5632 / 8192)
  .empty
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (2816 / 8192)
  .energy
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .empty
  .energy)
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree162_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree162 = true := by
  decide +kernel

def subtree163 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree163_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree163 = true := by
  decide +kernel

def subtree164 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .energy
  (.splitZ (4864 / 8192)
  .energy
  (.splitR (2304 / 8192)
  .energy
  (.splitM (5376 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree164_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 2560 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree164 = true := by
  decide +kernel

def subtree165 : Certificate :=
  (.splitZ (4864 / 8192)
  (.splitR (2816 / 8192)
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  .empty
  .energy))
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  .energy
  (.splitZ (4736 / 8192)
  .energy
  (.splitR (2944 / 8192)
  .energy
  (.splitM (5504 / 8192)
  (.splitS (4800 / 8192)
  .empty
  (.splitZ (4800 / 8192)
  .empty
  .removal))
  .energy))))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree165_valid : check ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree165 = true := by
  decide +kernel

def subtree166 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree166_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree166 = true := by
  decide +kernel

def subtree167 : Certificate :=
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .energy
  (.splitZ (4992 / 8192)
  .energy
  (.splitR (2688 / 8192)
  .energy
  (.splitM (5248 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree167_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 2816 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree167 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree168 : Certificate :=
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (5248 / 8192)
  .empty
  (.splitS (4928 / 8192)
  .energy
  .energy))
  (.splitM (5248 / 8192)
  (.splitS (4928 / 8192)
  .empty
  .removal)
  (.splitS (4928 / 8192)
  .removal
  (.splitZ (4928 / 8192)
  .energy
  .removal))))
  .removal)
  (.splitZ (4992 / 8192)
  (.splitR (2944 / 8192)
  .energy
  (.splitM (5248 / 8192)
  (.splitS (5056 / 8192)
  (.splitZ (4928 / 8192)
  .empty
  .removal)
  .energy)
  .energy))
  (.splitR (2944 / 8192)
  (.splitM (5248 / 8192)
  (.splitS (5056 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (5248 / 8192)
  .removal
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree168_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2816 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree168 = true := by
  decide +kernel

def subtree169 : Certificate :=
  (.splitS (4864 / 8192)
  (.splitZ (4864 / 8192)
  (.splitR (2816 / 8192)
  .energy
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree169_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree169 = true := by
  decide +kernel

def subtree170 : Certificate :=
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (4864 / 8192)
  .empty
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (4992 / 8192)
  .empty
  (.splitZ (4992 / 8192)
  .removal
  .removal)))
  .empty))))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree170_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree170 = true := by
  decide +kernel

def subtree171 : Certificate :=
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .empty
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4480 / 8192)
  .empty
  (.splitZ (4480 / 8192)
  .empty
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree171_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree171 = true := by
  decide +kernel

def subtree172 : Certificate :=
  (.splitZ (4352 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4224 / 8192)
  .empty
  .energy))
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4224 / 8192)
  .empty
  (.splitZ (4224 / 8192)
  .empty
  (.splitR (3456 / 8192)
  (.splitM (6016 / 8192)
  .empty
  (.splitS (4288 / 8192)
  .empty
  .energy))
  .removal)))))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree172_valid : check ⟨4096 / 8192, 4352 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree172 = true := by
  decide +kernel

def subtree173 : Certificate :=
  (.splitR (3328 / 8192)
  .energy
  (.splitM (5888 / 8192)
  .empty
  (.splitS (4480 / 8192)
  (.splitZ (4224 / 8192)
  .empty
  (.splitR (3456 / 8192)
  .energy
  (.splitM (6016 / 8192)
  .removal
  (.splitS (4416 / 8192)
  .removal
  .energy))))
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree173_valid : check ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4352 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree173 = true := by
  decide +kernel

def subtree174 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .empty
  (.splitZ (4480 / 8192)
  .empty
  (.splitR (3200 / 8192)
  (.splitM (5760 / 8192)
  .empty
  (.splitS (4544 / 8192)
  .energy
  .energy))
  (.splitM (5760 / 8192)
  .removal
  (.splitS (4544 / 8192)
  .removal
  .energy)))))
  (.splitS (4480 / 8192)
  (.splitZ (4480 / 8192)
  (.splitR (3200 / 8192)
  .energy
  (.splitM (6016 / 8192)
  (.splitS (4416 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  (.splitM (5760 / 8192)
  .empty
  (.splitS (4544 / 8192)
  .removal
  .energy))
  .removal)
  .removal))
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree174_valid : check ⟨4352 / 8192, 4608 / 8192, 4352 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree174 = true := by
  decide +kernel

def subtree175 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4352 / 8192)
  .empty
  (.splitZ (4352 / 8192)
  .empty
  .removal))
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  .removal
  (.splitS (4224 / 8192)
  .removal
  .removal))
  .removal)
  .removal)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4480 / 8192)
  .removal
  (.splitZ (4224 / 8192)
  .empty
  .removal))
  (.splitS (4480 / 8192)
  (.splitZ (4224 / 8192)
  (.splitR (3712 / 8192)
  .energy
  .removal)
  .removal)
  (.splitZ (4224 / 8192)
  .energy
  .removal)))
  .removal)
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree175_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree175 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree176 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree176_valid : check ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree176 = true := by
  decide +kernel

def subtree177 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3328 / 8192)
  .empty
  (.splitM (5376 / 8192)
  .empty
  (.splitS (4736 / 8192)
  (.splitZ (4480 / 8192)
  .empty
  .removal)
  (.splitZ (4480 / 8192)
  .empty
  (.splitR (3456 / 8192)
  .empty
  .removal))))))
  .energy)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .energy
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  .energy
  .energy)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4480 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  (.splitR (3456 / 8192)
  (.splitM (5760 / 8192)
  .removal
  .energy)
  .removal))
  (.splitZ (4480 / 8192)
  .energy
  (.splitR (3456 / 8192)
  .energy
  .removal)))
  .energy)))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree177_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree177 = true := by
  decide +kernel

def subtree178 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .removal
  .empty))
  (.splitZ (4352 / 8192)
  .empty
  (.splitR (3840 / 8192)
  .energy
  .empty)))
  (.splitS (4864 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4224 / 8192)
  .empty
  .removal)
  .energy)
  (.splitS (4736 / 8192)
  (.splitZ (4224 / 8192)
  .energy
  (.splitR (3712 / 8192)
  .energy
  .removal))
  .energy))
  (.splitM (5888 / 8192)
  .removal
  (.splitS (4736 / 8192)
  .removal
  .energy)))
  (.splitR (3840 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  .removal
  .removal)
  (.splitS (4736 / 8192)
  .removal
  .energy))
  .removal))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree178_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree178 = true := by
  decide +kernel

def subtree179 : Certificate :=
  (.splitZ (4864 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4736 / 8192)
  .empty
  (.splitZ (4736 / 8192)
  .empty
  .removal))
  (.splitS (4736 / 8192)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  .empty
  (.splitS (4672 / 8192)
  .empty
  (.splitZ (4672 / 8192)
  .empty
  .removal)))
  .removal)
  .removal)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  .energy
  (.splitM (5504 / 8192)
  .empty
  (.splitS (4800 / 8192)
  .removal
  .removal)))
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  .removal
  (.splitS (4800 / 8192)
  .removal
  .energy))
  .removal))))
  (.splitM (5376 / 8192)
  .removal
  (.splitS (4736 / 8192)
  .removal
  .removal)))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree179_valid : check ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree179 = true := by
  decide +kernel

def subtree180 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .empty
  (.splitR (3200 / 8192)
  (.splitM (5248 / 8192)
  .empty
  (.splitS (4928 / 8192)
  .removal
  .energy))
  .removal))
  (.splitZ (4736 / 8192)
  .empty
  (.splitR (3200 / 8192)
  .energy
  (.splitM (5248 / 8192)
  .empty
  (.splitS (5056 / 8192)
  .removal
  .energy)))))
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .energy
  (.splitR (3200 / 8192)
  (.splitM (5504 / 8192)
  (.splitS (4928 / 8192)
  (.splitZ (4800 / 8192)
  .energy
  .removal)
  .energy)
  .energy)
  (.splitM (5504 / 8192)
  .removal
  .energy)))
  .energy))
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .removal
  (.splitZ (4736 / 8192)
  .empty
  .removal))
  (.splitS (4992 / 8192)
  (.splitZ (4736 / 8192)
  .removal
  .removal)
  .energy)))

set_option maxHeartbeats 1500000 in
theorem subtree180_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree180 = true := by
  decide +kernel

def subtree181 : Certificate :=
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (4992 / 8192)
  .removal
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5248 / 8192)
  .removal
  (.splitS (5056 / 8192)
  .removal
  .energy))
  .removal)
  .removal))
  (.splitS (4992 / 8192)
  .removal
  .energy))
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree181_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ subtree181 = true := by
  decide +kernel

def subtree182 : Certificate :=
  (.splitS (4864 / 8192)
  (.splitZ (4864 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  (.splitZ (4736 / 8192)
  (.splitR (3200 / 8192)
  (.splitM (5760 / 8192)
  (.splitS (4672 / 8192)
  .energy
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy)
  (.splitM (5888 / 8192)
  (.splitS (4736 / 8192)
  .removal
  (.splitZ (4736 / 8192)
  .removal
  .removal))
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree182_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ subtree182 = true := by
  decide +kernel

def subtree183 : Certificate :=
  (.splitM (5632 / 8192)
  (.splitS (4864 / 8192)
  .removal
  (.splitZ (4864 / 8192)
  .removal
  .empty))
  (.splitS (4864 / 8192)
  .removal
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree183_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree183 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree184 : Certificate :=
  (.splitR (3072 / 8192)
  (.splitM (5120 / 8192)
  (.splitS (4608 / 8192)
  .empty
  (.splitZ (5632 / 8192)
  (.splitR (2560 / 8192)
  .empty
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree184_valid : check ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree184 = true := by
  decide +kernel

def subtree185 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (2560 / 8192)
  .empty
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (2816 / 8192)
  .energy
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  .empty
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .empty
  (.splitS (5184 / 8192)
  (.splitZ (5056 / 8192)
  .empty
  .removal)
  .energy))
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  .removal)
  (.splitS (5184 / 8192)
  .removal
  (.splitZ (5056 / 8192)
  .energy
  .removal)))))
  .energy))))
  .energy))))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree185_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree185 = true := by
  decide +kernel

def subtree186 : Certificate :=
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .empty
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .empty
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  .empty
  .empty)
  .removal)
  .energy))
  .empty))
  .energy))
  .empty))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree186_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree186 = true := by
  decide +kernel

def subtree187 : Certificate :=
  (.splitS (5632 / 8192)
  (.splitZ (4608 / 8192)
  .energy
  (.splitR (3584 / 8192)
  (.splitM (5632 / 8192)
  (.splitS (5376 / 8192)
  (.splitZ (4864 / 8192)
  .energy
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (5248 / 8192)
  (.splitZ (4992 / 8192)
  (.splitR (3200 / 8192)
  .energy
  .removal)
  (.splitR (3200 / 8192)
  .removal
  .removal))
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree187_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree187 = true := by
  decide +kernel

def subtree188 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree188_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree188 = true := by
  decide +kernel

def subtree189 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree189_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree189 = true := by
  decide +kernel

def subtree190 : Certificate :=
  (.splitM (4352 / 8192)
  .empty
  (.splitS (5504 / 8192)
  .empty
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree190_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree190 = true := by
  decide +kernel

def subtree191 : Certificate :=
  (.splitS (5504 / 8192)
  .empty
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .empty
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .empty
  (.splitZ (5568 / 8192)
  .empty
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree191_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree191 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree192 : Certificate :=
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2432 / 8192)
  .energy
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5440 / 8192)
  .empty
  (.splitZ (5440 / 8192)
  .empty
  (.splitR (2496 / 8192)
  .energy
  (.splitM (4544 / 8192)
  .removal
  (.splitS (5472 / 8192)
  .energy
  .energy)))))))
  .energy)
  (.splitZ (5504 / 8192)
  .energy
  (.splitR (2432 / 8192)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  (.splitZ (5568 / 8192)
  (.splitR (2496 / 8192)
  .energy
  .removal)
  .energy)
  (.splitZ (5568 / 8192)
  .energy
  (.splitR (2496 / 8192)
  (.splitM (4416 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree192_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree192 = true := by
  decide +kernel

def subtree193 : Certificate :=
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4864 / 8192)
  (.splitS (5248 / 8192)
  .empty
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .energy
  .energy)))
  (.splitS (5248 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5376 / 8192)
  .energy
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2432 / 8192)
  .energy
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy))))

set_option maxHeartbeats 1500000 in
theorem subtree193_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree193 = true := by
  decide +kernel

def subtree194 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree194_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree194 = true := by
  decide +kernel

def subtree195 : Certificate :=
  (.splitR (2816 / 8192)
  .empty
  .empty)

set_option maxHeartbeats 1500000 in
theorem subtree195_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree195 = true := by
  decide +kernel

def subtree196 : Certificate :=
  (.splitS (5504 / 8192)
  .empty
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .empty
  .removal))
  .empty)))

set_option maxHeartbeats 1500000 in
theorem subtree196_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree196 = true := by
  decide +kernel

def subtree197 : Certificate :=
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5440 / 8192)
  .removal
  (.splitZ (5440 / 8192)
  (.splitR (2624 / 8192)
  .empty
  .removal)
  .removal)))
  .removal)
  .removal)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5568 / 8192)
  (.splitZ (5440 / 8192)
  .energy
  (.splitR (2624 / 8192)
  .energy
  .removal))
  .energy))
  (.splitM (4480 / 8192)
  .empty
  (.splitS (5568 / 8192)
  .removal
  .energy)))
  (.splitR (2688 / 8192)
  (.splitM (4480 / 8192)
  (.splitS (5568 / 8192)
  .removal
  .removal)
  (.splitS (5568 / 8192)
  .removal
  .energy))
  .removal)))

set_option maxHeartbeats 1500000 in
theorem subtree197_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree197 = true := by
  decide +kernel

def subtree198 : Certificate :=
  .empty

set_option maxHeartbeats 1500000 in
theorem subtree198_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2816 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree198 = true := by
  decide +kernel

def subtree199 : Certificate :=
  (.splitS (5248 / 8192)
  .empty
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5312 / 8192)
  .empty
  (.splitZ (5312 / 8192)
  .empty
  (.splitR (2624 / 8192)
  .energy
  .removal)))
  (.splitS (5312 / 8192)
  .energy
  (.splitZ (5312 / 8192)
  .energy
  (.splitR (2624 / 8192)
  .energy
  .energy))))
  (.splitM (4736 / 8192)
  (.splitS (5312 / 8192)
  .empty
  .removal)
  (.splitS (5312 / 8192)
  .removal
  (.splitZ (5312 / 8192)
  (.splitR (2752 / 8192)
  .energy
  .removal)
  .removal))))))

set_option maxHeartbeats 1500000 in
theorem subtree199_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 4864 / 8192⟩ subtree199 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree200 : Certificate :=
  (.splitS (5248 / 8192)
  (.splitZ (5248 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .empty
  .energy)
  .energy)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  (.splitZ (5184 / 8192)
  .energy
  .removal))
  .energy))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree200_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4864 / 8192, 5120 / 8192⟩ subtree200 = true := by
  decide +kernel

def subtree201 : Certificate :=
  (.splitM (4864 / 8192)
  (.splitS (5248 / 8192)
  .removal
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4736 / 8192)
  .empty
  (.splitS (5312 / 8192)
  .removal
  (.splitZ (5184 / 8192)
  .empty
  .removal)))
  .removal)
  .removal))
  (.splitS (5248 / 8192)
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5184 / 8192)
  .removal
  .removal)
  (.splitS (5184 / 8192)
  .removal
  .energy))
  .removal)
  .removal)
  (.splitZ (5248 / 8192)
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  (.splitS (5312 / 8192)
  (.splitZ (5184 / 8192)
  .energy
  .removal)
  .energy)
  .energy)
  (.splitM (4992 / 8192)
  .removal
  .energy))
  (.splitR (2944 / 8192)
  (.splitM (4992 / 8192)
  .removal
  .energy)
  .removal))))

set_option maxHeartbeats 1500000 in
theorem subtree201_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2816 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree201 = true := by
  decide +kernel

def subtree202 : Certificate :=
  .removal

set_option maxHeartbeats 1500000 in
theorem subtree202_valid : check ⟨5120 / 8192, 5376 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree202 = true := by
  decide +kernel

def subtree203 : Certificate :=
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5248 / 8192)
  .empty
  (.splitR (2688 / 8192)
  .energy
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  (.splitZ (5312 / 8192)
  .empty
  .removal)
  .energy)
  .energy)))
  .energy)
  .energy)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5248 / 8192)
  .energy
  (.splitR (2944 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .energy)
  (.splitS (5440 / 8192)
  .removal
  .energy))
  .energy))
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree203_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree203 = true := by
  decide +kernel

def subtree204 : Certificate :=
  (.splitR (2816 / 8192)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  (.splitZ (5504 / 8192)
  (.splitR (2688 / 8192)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (4736 / 8192)
  (.splitS (5440 / 8192)
  .removal
  .removal)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (4864 / 8192)
  (.splitS (5504 / 8192)
  .removal
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree204_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree204 = true := by
  decide +kernel

def subtree205 : Certificate :=
  (.splitR (2560 / 8192)
  (.splitM (4608 / 8192)
  (.splitS (5376 / 8192)
  .empty
  (.splitZ (5888 / 8192)
  (.splitR (2304 / 8192)
  .energy
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree205_valid : check ⟨5120 / 8192, 5632 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree205 = true := by
  decide +kernel

def subtree206 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5376 / 8192)
  .empty
  (.splitR (2304 / 8192)
  .energy
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2432 / 8192)
  .empty
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5696 / 8192)
  (.splitZ (5568 / 8192)
  .empty
  (.splitR (2496 / 8192)
  .energy
  .removal))
  .energy))))
  .energy)
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree206_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree206 = true := by
  decide +kernel

def subtree207 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5376 / 8192)
  .energy
  (.splitR (2816 / 8192)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .empty
  (.splitR (2688 / 8192)
  (.splitM (4224 / 8192)
  .empty
  (.splitS (5696 / 8192)
  (.splitZ (5568 / 8192)
  .empty
  .removal)
  .energy))
  .empty))
  .energy)
  (.splitS (5760 / 8192)
  (.splitZ (5504 / 8192)
  .energy
  (.splitR (2688 / 8192)
  .energy
  .energy))
  .energy))
  .empty))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree207_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree207 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree208 : Certificate :=
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  (.splitZ (5760 / 8192)
  (.splitR (2176 / 8192)
  .energy
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  .energy)
  (.splitS (5696 / 8192)
  .energy
  .energy)))
  .energy)
  (.splitZ (5760 / 8192)
  .energy
  (.splitR (2176 / 8192)
  .energy
  .energy)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree208_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree208 = true := by
  decide +kernel

def subtree209 : Certificate :=
  (.splitZ (5760 / 8192)
  (.splitR (2432 / 8192)
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  (.splitZ (5696 / 8192)
  .empty
  (.splitR (2368 / 8192)
  (.splitM (4160 / 8192)
  .empty
  (.splitS (5728 / 8192)
  .energy
  .energy))
  .removal)))
  (.splitS (5696 / 8192)
  (.splitZ (5696 / 8192)
  (.splitR (2368 / 8192)
  .energy
  (.splitM (4288 / 8192)
  (.splitS (5664 / 8192)
  .empty
  .energy)
  .energy))
  .energy)
  .energy))
  (.splitM (4224 / 8192)
  (.splitS (5696 / 8192)
  .empty
  (.splitZ (5696 / 8192)
  (.splitR (2496 / 8192)
  .empty
  .empty)
  .removal))
  (.splitS (5696 / 8192)
  .removal
  (.splitZ (5696 / 8192)
  (.splitR (2496 / 8192)
  (.splitM (4288 / 8192)
  (.splitS (5728 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .removal))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree209_valid : check ⟨5632 / 8192, 5760 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree209 = true := by
  decide +kernel

def subtree210 : Certificate :=
  (.splitZ (5760 / 8192)
  (.splitR (2432 / 8192)
  .energy
  .energy)
  (.splitR (2432 / 8192)
  (.splitM (4224 / 8192)
  (.splitS (5824 / 8192)
  (.splitZ (5824 / 8192)
  (.splitR (2368 / 8192)
  (.splitM (4160 / 8192)
  (.splitS (5792 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree210_valid : check ⟨5760 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ subtree210 = true := by
  decide +kernel

def subtree211 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree211_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩ subtree211 = true := by
  decide +kernel

def subtree212 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree212_valid : check ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree212 = true := by
  decide +kernel

def subtree213 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree213_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ subtree213 = true := by
  decide +kernel

def subtree214 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree214_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩ subtree214 = true := by
  decide +kernel

def subtree215 : Certificate :=
  (.splitM (4608 / 8192)
  (.splitS (5888 / 8192)
  (.splitZ (5888 / 8192)
  (.splitR (2816 / 8192)
  (.splitM (4352 / 8192)
  (.splitS (5760 / 8192)
  .removal
  .energy)
  (.splitS (5760 / 8192)
  (.splitZ (5760 / 8192)
  (.splitR (2688 / 8192)
  .energy
  .empty)
  .energy)
  .energy))
  .empty)
  .empty)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree215_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ subtree215 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree216 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree216_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ subtree216 = true := by
  decide +kernel

def subtree217 : Certificate :=
  (.splitM (5120 / 8192)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (3584 / 8192)
  (.splitM (4608 / 8192)
  .empty
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (4864 / 8192)
  .empty
  (.splitS (5248 / 8192)
  .removal
  .energy))
  .empty)
  .empty)
  .energy))
  .empty)
  .empty)
  .energy)
  (.splitS (5632 / 8192)
  (.splitZ (5632 / 8192)
  (.splitR (3584 / 8192)
  (.splitM (5632 / 8192)
  (.splitS (5376 / 8192)
  (.splitZ (5376 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (5376 / 8192)
  (.splitS (5248 / 8192)
  .removal
  .energy)
  .energy)
  .empty)
  .energy)
  .energy)
  .energy)
  .empty)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree217_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ subtree217 = true := by
  decide +kernel

def subtree218 : Certificate :=
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (4608 / 8192)
  (.splitR (2560 / 8192)
  .energy
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .energy
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree218_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree218 = true := by
  decide +kernel

def subtree219 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3328 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  (.splitZ (4224 / 8192)
  (.splitR (3456 / 8192)
  .energy
  .removal)
  .energy)
  (.splitZ (4224 / 8192)
  .energy
  (.splitR (3456 / 8192)
  .energy
  .removal)))
  .energy))
  .energy)
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree219_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree219 = true := by
  decide +kernel

def subtree220 : Certificate :=
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  (.splitS (4224 / 8192)
  .removal
  (.splitZ (4224 / 8192)
  .removal
  .removal))
  .energy)
  .removal)
  .removal)
  (.splitZ (4352 / 8192)
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  .energy
  .energy)
  (.splitM (6400 / 8192)
  (.splitS (4480 / 8192)
  .removal
  .energy)
  .energy))
  (.splitR (3840 / 8192)
  (.splitM (6400 / 8192)
  .energy
  .energy)
  .removal)))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree220_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree220 = true := by
  decide +kernel

def subtree221 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree221_valid : check ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree221 = true := by
  decide +kernel

def subtree222 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree222_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ subtree222 = true := by
  decide +kernel

def subtree223 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree223_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩ subtree223 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree224 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree224_valid : check ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree224 = true := by
  decide +kernel

def subtree225 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree225_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ subtree225 = true := by
  decide +kernel

def subtree226 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree226_valid : check ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree226 = true := by
  decide +kernel

def subtree227 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree227_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ subtree227 = true := by
  decide +kernel

def subtree228 : Certificate :=
  (.splitM (4096 / 8192)
  .empty
  (.splitS (6144 / 8192)
  (.splitZ (6144 / 8192)
  (.splitR (6144 / 8192)
  (.splitM (6144 / 8192)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (5120 / 8192)
  .empty
  (.splitS (4608 / 8192)
  .removal
  .energy))
  .empty)
  .empty)
  .energy)
  (.splitS (5120 / 8192)
  (.splitZ (5120 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (7168 / 8192)
  (.splitS (4608 / 8192)
  (.splitZ (4608 / 8192)
  (.splitR (4608 / 8192)
  (.splitM (6656 / 8192)
  (.splitS (4352 / 8192)
  .removal
  .removal)
  .energy)
  .empty)
  .energy)
  .energy)
  .energy)
  .empty)
  .energy)
  .energy))
  .empty)
  .empty)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree228_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ subtree228 = true := by
  decide +kernel

def subtree229 : Certificate :=
  (.splitM (12288 / 8192)
  (.splitS (2048 / 8192)
  .energy
  (.splitZ (2048 / 8192)
  .energy
  (.splitR (2048 / 8192)
  .energy
  (.splitM (10240 / 8192)
  .energy
  .energy))))
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree229_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree229 = true := by
  decide +kernel

def subtree230 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .energy
  (.splitZ (1024 / 8192)
  .energy
  (.splitR (5120 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .energy
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  (.splitS (1536 / 8192)
  .removal
  (.splitZ (1536 / 8192)
  (.splitR (5632 / 8192)
  .energy
  .removal)
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))))
  .energy)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .removal
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  .removal
  .energy)
  .removal)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  .removal
  .energy)
  .removal)))
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree230_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree230 = true := by
  decide +kernel

def subtree231 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (1024 / 8192)
  .empty
  (.splitZ (3072 / 8192)
  (.splitR (5120 / 8192)
  .energy
  .removal)
  .empty))
  .energy)
  .removal)

set_option maxHeartbeats 1500000 in
theorem subtree231_valid : check ⟨0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree231 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

def subtree232 : Certificate :=
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  .energy
  (.splitR (5120 / 8192)
  .energy
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (1536 / 8192)
  (.splitR (5632 / 8192)
  .energy
  (.splitM (8704 / 8192)
  .removal
  .energy))
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  (.splitS (2304 / 8192)
  .removal
  .energy)
  .energy)
  (.splitM (8704 / 8192)
  .removal
  .energy)))
  .energy)
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree232_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree232 = true := by
  decide +kernel

def subtree233 : Certificate :=
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (1024 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy))
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  (.splitM (9216 / 8192)
  .removal
  .energy)))
  .energy)
  .energy)

set_option maxHeartbeats 1500000 in
theorem subtree233_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree233 = true := by
  decide +kernel

def subtree234 : Certificate :=
  (.splitR (6144 / 8192)
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (3072 / 8192)
  (.splitR (5120 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (4608 / 8192)
  .energy
  (.splitM (8704 / 8192)
  .energy
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  (.splitZ (2560 / 8192)
  (.splitR (5632 / 8192)
  (.splitM (8704 / 8192)
  (.splitS (2304 / 8192)
  .removal
  .energy)
  .energy)
  .removal)
  .energy)
  .energy)
  .energy))
  .energy)
  .energy)
  .energy)
  (.splitM (10240 / 8192)
  (.splitS (3072 / 8192)
  (.splitZ (3072 / 8192)
  (.splitR (7168 / 8192)
  (.splitM (9216 / 8192)
  (.splitS (2560 / 8192)
  .removal
  .removal)
  .energy)
  .energy)
  .energy)
  .energy)
  .energy))

set_option maxHeartbeats 1500000 in
theorem subtree234_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ subtree234 = true := by
  decide +kernel

def subtree235 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree235_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 12288 / 8192, 16384 / 8192⟩ subtree235 = true := by
  decide +kernel

def subtree236 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree236_valid : check ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree236 = true := by
  decide +kernel

def subtree237 : Certificate :=
  .energy

set_option maxHeartbeats 1500000 in
theorem subtree237_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ subtree237 = true := by
  decide +kernel

end FrameUniformCertificate

end

section

namespace FrameUniformCertificate

deriving instance DecidableEq for Box

private theorem checked_at {actual documented : Box} {certificate : Certificate}
    (h : check documented certificate = true) (e : actual = documented) :
    check actual certificate = true := by
  cases e
  exact h

private theorem checked_splitS (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with sh := min b.sh x } left = true)
    (hr : check { b with sl := max b.sl x } right = true) :
    check b (.splitS x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitZ (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with zh := min b.zh x } left = true)
    (hr : check { b with zl := max b.zl x } right = true) :
    check b (.splitZ x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitR (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with rh := min b.rh x } left = true)
    (hr : check { b with rl := max b.rl x } right = true) :
    check b (.splitR x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem checked_splitM (b : Box) (x : ℚ) (left right : Certificate)
    (hl : check { b with mh := min b.mh x } left = true)
    (hr : check { b with ml := max b.ml x } right = true) :
    check b (.splitM x left right) = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private def join000 : Certificate := .splitM (6656 / 8192) subtree011 subtree012

private theorem join000_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join000 = true := by
  exact checked_splitM ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (6656 / 8192) subtree011 subtree012
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 6656 / 8192⟩) subtree011_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6656 / 8192, 7168 / 8192⟩) subtree012_valid (by decide +kernel))

private def join001 : Certificate := .splitR (3584 / 8192) subtree010 join000

private theorem join001_valid : check ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join001 = true := by
  exact checked_splitR ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree010 join000
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree010_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join000_valid (by decide +kernel))

private def join002 : Certificate := .splitZ (3584 / 8192) subtree009 join001

private theorem join002_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join002 = true := by
  exact checked_splitZ ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree009 join001
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree009_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join001_valid (by decide +kernel))

private def join003 : Certificate := .splitS (3584 / 8192) subtree008 join002

private theorem join003_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join003 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree008 join002
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree008_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join002_valid (by decide +kernel))

private def join004 : Certificate := .splitM (7168 / 8192) join003 subtree013

private theorem join004_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join004 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join003 subtree013
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join003_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree013_valid (by decide +kernel))

private def join005 : Certificate := .splitR (3072 / 8192) subtree007 join004

private theorem join005_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join005 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree007 join004
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree007_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join004_valid (by decide +kernel))

private def join006 : Certificate := .splitZ (3072 / 8192) subtree006 join005

private theorem join006_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join006 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree006 join005
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree006_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join005_valid (by decide +kernel))

private def join007 : Certificate := .splitS (3072 / 8192) subtree005 join006

private theorem join007_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join007 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree005 join006
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree005_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join006_valid (by decide +kernel))

private def join008 : Certificate := .splitM (6144 / 8192) subtree004 join007

private theorem join008_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join008 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree004 join007
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree004_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join007_valid (by decide +kernel))

private def join009 : Certificate := .splitR (2048 / 8192) subtree003 join008

private theorem join009_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join009 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree003 join008
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree003_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join008_valid (by decide +kernel))

private def join010 : Certificate := .splitZ (2048 / 8192) subtree002 join009

private theorem join010_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join010 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree002 join009
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree002_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join009_valid (by decide +kernel))

private def join011 : Certificate := .splitS (2048 / 8192) subtree001 join010

private theorem join011_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join011 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree001 join010
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree001_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join010_valid (by decide +kernel))

private def join012 : Certificate := .splitM (4096 / 8192) subtree000 join011

private theorem join012_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join012 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree000 join011
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree000_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join011_valid (by decide +kernel))

private def join013 : Certificate := .splitS (2560 / 8192) subtree019 subtree020

private theorem join013_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ join013 = true := by
  exact checked_splitS ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ (2560 / 8192) subtree019 subtree020
    (checked_at (documented := ⟨2048 / 8192, 2560 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree019_valid (by decide +kernel))
    (checked_at (documented := ⟨2560 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree020_valid (by decide +kernel))

private def join014 : Certificate := .splitM (7168 / 8192) subtree018 join013

private theorem join014_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join014 = true := by
  exact checked_splitM ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) subtree018 join013
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree018_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) join013_valid (by decide +kernel))

private def join015 : Certificate := .splitR (5120 / 8192) join014 subtree021

private theorem join015_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join015 = true := by
  exact checked_splitR ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join014 subtree021
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join014_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree021_valid (by decide +kernel))

private def join016 : Certificate := .splitZ (3072 / 8192) join015 subtree022

private theorem join016_valid : check ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join016 = true := by
  exact checked_splitZ ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join015 subtree022
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join015_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree022_valid (by decide +kernel))

private def join017 : Certificate := .splitM (7168 / 8192) subtree023 subtree024

private theorem join017_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join017 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) subtree023 subtree024
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree023_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree024_valid (by decide +kernel))

private def join018 : Certificate := .splitR (5120 / 8192) join017 subtree025

private theorem join018_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join018 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join017 subtree025
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join017_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree025_valid (by decide +kernel))

private def join019 : Certificate := .splitZ (3584 / 8192) subtree027 subtree028

private theorem join019_valid : check ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join019 = true := by
  exact checked_splitZ ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree027 subtree028
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree027_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree028_valid (by decide +kernel))

private def join020 : Certificate := .splitS (3584 / 8192) subtree026 join019

private theorem join020_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join020 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree026 join019
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree026_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join019_valid (by decide +kernel))

private def join021 : Certificate := .splitS (3584 / 8192) subtree029 subtree030

private theorem join021_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ join021 = true := by
  exact checked_splitS ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩ (3584 / 8192) subtree029 subtree030
    (checked_at (documented := ⟨3072 / 8192, 3584 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree029_valid (by decide +kernel))
    (checked_at (documented := ⟨3584 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree030_valid (by decide +kernel))

private def join022 : Certificate := .splitM (7168 / 8192) join020 join021

private theorem join022_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join022 = true := by
  exact checked_splitM ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join020 join021
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join020_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) join021_valid (by decide +kernel))

private def join023 : Certificate := .splitR (5120 / 8192) join022 subtree031

private theorem join023_valid : check ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join023 = true := by
  exact checked_splitR ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join022 subtree031
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join022_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree031_valid (by decide +kernel))

private def join024 : Certificate := .splitZ (3072 / 8192) join018 join023

private theorem join024_valid : check ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join024 = true := by
  exact checked_splitZ ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join018 join023
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join018_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join023_valid (by decide +kernel))

private def join025 : Certificate := .splitS (3072 / 8192) join016 join024

private theorem join025_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join025 = true := by
  exact checked_splitS ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) join016 join024
    (checked_at (documented := ⟨2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join016_valid (by decide +kernel))
    (checked_at (documented := ⟨3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join024_valid (by decide +kernel))

private def join026 : Certificate := .splitM (6144 / 8192) subtree017 join025

private theorem join026_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ join026 = true := by
  exact checked_splitM ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree017 join025
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree017_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join025_valid (by decide +kernel))

private def join027 : Certificate := .splitR (6144 / 8192) join026 subtree032

private theorem join027_valid : check ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join027 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join026 subtree032
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩) join026_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree032_valid (by decide +kernel))

private def join028 : Certificate := .splitZ (2048 / 8192) subtree016 join027

private theorem join028_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join028 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree016 join027
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree016_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join027_valid (by decide +kernel))

private def join029 : Certificate := .splitS (2048 / 8192) subtree015 join028

private theorem join029_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join029 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree015 join028
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree015_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join028_valid (by decide +kernel))

private def join030 : Certificate := .splitM (4096 / 8192) subtree014 join029

private theorem join030_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join030 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree014 join029
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩) subtree014_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join029_valid (by decide +kernel))

private def join031 : Certificate := .splitR (4096 / 8192) join012 join030

private theorem join031_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join031 = true := by
  exact checked_splitR ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join012 join030
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join012_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join030_valid (by decide +kernel))

private def join032 : Certificate := .splitZ (4096 / 8192) join031 subtree033

private theorem join032_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join032 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join031 subtree033
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join031_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree033_valid (by decide +kernel))

private def join033 : Certificate := .splitS (5120 / 8192) subtree038 subtree039

private theorem join033_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join033 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) subtree038 subtree039
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree038_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree039_valid (by decide +kernel))

private def join034 : Certificate := .splitM (6144 / 8192) subtree037 join033

private theorem join034_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join034 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree037 join033
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree037_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join033_valid (by decide +kernel))

private def join035 : Certificate := .splitR (2048 / 8192) subtree036 join034

private theorem join035_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join035 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree036 join034
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree036_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join034_valid (by decide +kernel))

private def join036 : Certificate := .splitZ (2048 / 8192) subtree035 join035

private theorem join036_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join036 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree035 join035
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree035_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join035_valid (by decide +kernel))

private def join037 : Certificate := .splitS (6144 / 8192) join036 subtree040

private theorem join037_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join037 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join036 subtree040
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join036_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree040_valid (by decide +kernel))

private def join038 : Certificate := .splitM (4096 / 8192) subtree034 join037

private theorem join038_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join038 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree034 join037
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree034_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join037_valid (by decide +kernel))

private def join039 : Certificate := .splitZ (3584 / 8192) subtree045 subtree046

private theorem join039_valid : check ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join039 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree045 subtree046
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree045_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree046_valid (by decide +kernel))

private def join040 : Certificate := .splitS (4608 / 8192) join039 subtree047

private theorem join040_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ join040 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join039 subtree047
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join039_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree047_valid (by decide +kernel))

private def join041 : Certificate := .splitM (7168 / 8192) join040 subtree048

private theorem join041_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ join041 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join040 subtree048
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 7168 / 8192⟩) join040_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree048_valid (by decide +kernel))

private def join042 : Certificate := .splitR (5120 / 8192) join041 subtree049

private theorem join042_valid : check ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join042 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join041 subtree049
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 8192 / 8192⟩) join041_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree049_valid (by decide +kernel))

private def join043 : Certificate := .splitZ (3072 / 8192) subtree044 join042

private theorem join043_valid : check ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join043 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree044 join042
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree044_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join042_valid (by decide +kernel))

private def join044 : Certificate := .splitS (5120 / 8192) join043 subtree050

private theorem join044_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ join044 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join043 subtree050
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join043_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree050_valid (by decide +kernel))

private def join045 : Certificate := .splitM (6144 / 8192) subtree043 join044

private theorem join045_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ join045 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) subtree043 join044
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree043_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192⟩) join044_valid (by decide +kernel))

private def join046 : Certificate := .splitR (6144 / 8192) join045 subtree051

private theorem join046_valid : check ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join046 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join045 subtree051
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192⟩) join045_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree051_valid (by decide +kernel))

private def join047 : Certificate := .splitZ (2048 / 8192) subtree042 join046

private theorem join047_valid : check ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join047 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) subtree042 join046
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree042_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join046_valid (by decide +kernel))

private def join048 : Certificate := .splitS (6144 / 8192) join047 subtree052

private theorem join048_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ join048 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join047 subtree052
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join047_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree052_valid (by decide +kernel))

private def join049 : Certificate := .splitM (4096 / 8192) subtree041 join048

private theorem join049_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join049 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) subtree041 join048
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192⟩) subtree041_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192⟩) join048_valid (by decide +kernel))

private def join050 : Certificate := .splitR (4096 / 8192) join038 join049

private theorem join050_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join050 = true := by
  exact checked_splitR ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join038 join049
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join038_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join049_valid (by decide +kernel))

private def join051 : Certificate := .splitR (1792 / 8192) subtree064 subtree065

private theorem join051_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join051 = true := by
  exact checked_splitR ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (1792 / 8192) subtree064 subtree065
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 1792 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree064_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1792 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree065_valid (by decide +kernel))

private def join052 : Certificate := .splitZ (5888 / 8192) subtree063 join051

private theorem join052_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join052 = true := by
  exact checked_splitZ ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree063 join051
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree063_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join051_valid (by decide +kernel))

private def join053 : Certificate := .splitS (5888 / 8192) subtree062 join052

private theorem join053_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ join053 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree062 join052
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree062_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join052_valid (by decide +kernel))

private def join054 : Certificate := .splitM (3584 / 8192) subtree061 join053

private theorem join054_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join054 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) subtree061 join053
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree061_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) join053_valid (by decide +kernel))

private def join055 : Certificate := .splitR (1536 / 8192) subtree060 join054

private theorem join055_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join055 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (1536 / 8192) subtree060 join054
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree060_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join054_valid (by decide +kernel))

private def join056 : Certificate := .splitZ (5632 / 8192) subtree059 join055

private theorem join056_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join056 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree059 join055
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree059_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join055_valid (by decide +kernel))

private def join057 : Certificate := .splitS (5632 / 8192) subtree058 join056

private theorem join057_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join057 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree058 join056
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree058_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join056_valid (by decide +kernel))

private def join058 : Certificate := .splitM (3072 / 8192) subtree057 join057

private theorem join058_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join058 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) subtree057 join057
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree057_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join057_valid (by decide +kernel))

private def join059 : Certificate := .splitR (1024 / 8192) subtree056 join058

private theorem join059_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join059 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (1024 / 8192) subtree056 join058
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree056_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join058_valid (by decide +kernel))

private def join060 : Certificate := .splitZ (5120 / 8192) subtree055 join059

private theorem join060_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join060 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree055 join059
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree055_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join059_valid (by decide +kernel))

private def join061 : Certificate := .splitS (5120 / 8192) subtree054 join060

private theorem join061_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join061 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree054 join060
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree054_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join060_valid (by decide +kernel))

private def join062 : Certificate := .splitM (2048 / 8192) subtree053 join061

private theorem join062_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ join062 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) subtree053 join061
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree053_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join061_valid (by decide +kernel))

private def join063 : Certificate := .splitR (2304 / 8192) subtree073 subtree074

private theorem join063_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join063 = true := by
  exact checked_splitR ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (2304 / 8192) subtree073 subtree074
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree073_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree074_valid (by decide +kernel))

private def join064 : Certificate := .splitZ (5888 / 8192) join063 subtree075

private theorem join064_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join064 = true := by
  exact checked_splitZ ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) join063 subtree075
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join063_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree075_valid (by decide +kernel))

private def join065 : Certificate := .splitS (6016 / 8192) subtree077 subtree078

private theorem join065_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ join065 = true := by
  exact checked_splitS ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩ (6016 / 8192) subtree077 subtree078
    (checked_at (documented := ⟨5888 / 8192, 6016 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) subtree077_valid (by decide +kernel))
    (checked_at (documented := ⟨6016 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) subtree078_valid (by decide +kernel))

private def join066 : Certificate := .splitM (3840 / 8192) join065 subtree079

private theorem join066_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ join066 = true := by
  exact checked_splitM ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩ (3840 / 8192) join065 subtree079
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 3840 / 8192⟩) join065_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3840 / 8192, 4096 / 8192⟩) subtree079_valid (by decide +kernel))

private def join067 : Certificate := .splitR (2304 / 8192) join066 subtree080

private theorem join067_valid : check ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join067 = true := by
  exact checked_splitR ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (2304 / 8192) join066 subtree080
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2304 / 8192, 3584 / 8192, 4096 / 8192⟩) join066_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2304 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree080_valid (by decide +kernel))

private def join068 : Certificate := .splitZ (5888 / 8192) subtree076 join067

private theorem join068_valid : check ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join068 = true := by
  exact checked_splitZ ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) subtree076 join067
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree076_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join067_valid (by decide +kernel))

private def join069 : Certificate := .splitS (5888 / 8192) join064 join068

private theorem join069_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ join069 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩ (5888 / 8192) join064 join068
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join064_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join068_valid (by decide +kernel))

private def join070 : Certificate := .splitM (3584 / 8192) subtree072 join069

private theorem join070_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩ join070 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) subtree072 join069
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree072_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3584 / 8192, 4096 / 8192⟩) join069_valid (by decide +kernel))

private def join071 : Certificate := .splitR (2560 / 8192) join070 subtree081

private theorem join071_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join071 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (2560 / 8192) join070 subtree081
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192⟩) join070_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree081_valid (by decide +kernel))

private def join072 : Certificate := .splitZ (5632 / 8192) subtree071 join071

private theorem join072_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join072 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree071 join071
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree071_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join071_valid (by decide +kernel))

private def join073 : Certificate := .splitS (5632 / 8192) subtree070 join072

private theorem join073_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ join073 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩ (5632 / 8192) subtree070 join072
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree070_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join072_valid (by decide +kernel))

private def join074 : Certificate := .splitM (3072 / 8192) subtree069 join073

private theorem join074_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩ join074 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) subtree069 join073
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree069_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 3072 / 8192, 4096 / 8192⟩) join073_valid (by decide +kernel))

private def join075 : Certificate := .splitR (3072 / 8192) join074 subtree082

private theorem join075_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join075 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join074 subtree082
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 2048 / 8192, 4096 / 8192⟩) join074_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree082_valid (by decide +kernel))

private def join076 : Certificate := .splitZ (5120 / 8192) subtree068 join075

private theorem join076_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join076 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree068 join075
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree068_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join075_valid (by decide +kernel))

private def join077 : Certificate := .splitS (5120 / 8192) subtree067 join076

private theorem join077_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ join077 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩ (5120 / 8192) subtree067 join076
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree067_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join076_valid (by decide +kernel))

private def join078 : Certificate := .splitM (2048 / 8192) subtree066 join077

private theorem join078_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join078 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) subtree066 join077
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192⟩) subtree066_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192⟩) join077_valid (by decide +kernel))

private def join079 : Certificate := .splitR (2048 / 8192) join062 join078

private theorem join079_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join079 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join062 join078
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) join062_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join078_valid (by decide +kernel))

private def join080 : Certificate := .splitZ (6144 / 8192) join079 subtree083

private theorem join080_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join080 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join079 subtree083
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join079_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree083_valid (by decide +kernel))

private def join081 : Certificate := .splitR (512 / 8192) subtree088 subtree089

private theorem join081_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join081 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (512 / 8192) subtree088 subtree089
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree088_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree089_valid (by decide +kernel))

private def join082 : Certificate := .splitZ (6656 / 8192) subtree087 join081

private theorem join082_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join082 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (6656 / 8192) subtree087 join081
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree087_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join081_valid (by decide +kernel))

private def join083 : Certificate := .splitS (6656 / 8192) subtree086 join082

private theorem join083_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join083 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (6656 / 8192) subtree086 join082
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree086_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join082_valid (by decide +kernel))

private def join084 : Certificate := .splitM (1024 / 8192) subtree085 join083

private theorem join084_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ join084 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) subtree085 join083
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree085_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join083_valid (by decide +kernel))

private def join085 : Certificate := .splitR (1024 / 8192) join084 subtree090

private theorem join085_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join085 = true := by
  exact checked_splitR ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join084 subtree090
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩) join084_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree090_valid (by decide +kernel))

private def join086 : Certificate := .splitZ (7168 / 8192) join085 subtree091

private theorem join086_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join086 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) join085 subtree091
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join085_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree091_valid (by decide +kernel))

private def join087 : Certificate := .splitM (512 / 8192) subtree093 subtree094

private theorem join087_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ join087 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) subtree093 subtree094
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩) subtree093_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree094_valid (by decide +kernel))

private def join088 : Certificate := .splitR (512 / 8192) join087 subtree095

private theorem join088_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join088 = true := by
  exact checked_splitR ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) join087 subtree095
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩) join087_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree095_valid (by decide +kernel))

private def join089 : Certificate := .splitZ (7680 / 8192) join088 subtree096

private theorem join089_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join089 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) join088 subtree096
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join088_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree096_valid (by decide +kernel))

private def join090 : Certificate := .splitS (7808 / 8192) subtree100 subtree101

private theorem join090_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ join090 = true := by
  exact checked_splitS ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩ (7808 / 8192) subtree100 subtree101
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) subtree100_valid (by decide +kernel))
    (checked_at (documented := ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) subtree101_valid (by decide +kernel))

private def join091 : Certificate := .splitR (384 / 8192) subtree102 subtree103

private theorem join091_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join091 = true := by
  exact checked_splitR ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (384 / 8192) subtree102 subtree103
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 384 / 8192, 768 / 8192, 1024 / 8192⟩) subtree102_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 384 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree103_valid (by decide +kernel))

private def join092 : Certificate := .splitZ (7808 / 8192) join091 subtree104

private theorem join092_valid : check ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join092 = true := by
  exact checked_splitZ ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (7808 / 8192) join091 subtree104
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7808 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join091_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7808 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree104_valid (by decide +kernel))

private def join093 : Certificate := .splitS (7808 / 8192) join092 subtree105

private theorem join093_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ join093 = true := by
  exact checked_splitS ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩ (7808 / 8192) join092 subtree105
    (checked_at (documented := ⟨7680 / 8192, 7808 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join092_valid (by decide +kernel))
    (checked_at (documented := ⟨7808 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) subtree105_valid (by decide +kernel))

private def join094 : Certificate := .splitM (768 / 8192) join090 join093

private theorem join094_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join094 = true := by
  exact checked_splitM ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (768 / 8192) join090 join093
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 768 / 8192⟩) join090_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192⟩) join093_valid (by decide +kernel))

private def join095 : Certificate := .splitR (256 / 8192) subtree099 join094

private theorem join095_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join095 = true := by
  exact checked_splitR ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (256 / 8192) subtree099 join094
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192⟩) subtree099_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 256 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join094_valid (by decide +kernel))

private def join096 : Certificate := .splitZ (7936 / 8192) join095 subtree106

private theorem join096_valid : check ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join096 = true := by
  exact checked_splitZ ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join095 subtree106
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 7936 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join095_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7936 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree106_valid (by decide +kernel))

private def join097 : Certificate := .splitS (7936 / 8192) join096 subtree107

private theorem join097_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ join097 = true := by
  exact checked_splitS ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩ (7936 / 8192) join096 subtree107
    (checked_at (documented := ⟨7680 / 8192, 7936 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join096_valid (by decide +kernel))
    (checked_at (documented := ⟨7936 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) subtree107_valid (by decide +kernel))

private def join098 : Certificate := .splitM (512 / 8192) subtree098 join097

private theorem join098_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ join098 = true := by
  exact checked_splitM ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) subtree098 join097
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 512 / 8192⟩) subtree098_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 512 / 8192, 1024 / 8192⟩) join097_valid (by decide +kernel))

private def join099 : Certificate := .splitR (512 / 8192) join098 subtree108

private theorem join099_valid : check ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join099 = true := by
  exact checked_splitR ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (512 / 8192) join098 subtree108
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 512 / 8192, 0 / 8192, 1024 / 8192⟩) join098_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 512 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree108_valid (by decide +kernel))

private def join100 : Certificate := .splitZ (7680 / 8192) subtree097 join099

private theorem join100_valid : check ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join100 = true := by
  exact checked_splitZ ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) subtree097 join099
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) subtree097_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join099_valid (by decide +kernel))

private def join101 : Certificate := .splitS (7680 / 8192) join089 join100

private theorem join101_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ join101 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩ (7680 / 8192) join089 join100
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join089_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join100_valid (by decide +kernel))

private def join102 : Certificate := .splitR (256 / 8192) subtree111 subtree112

private theorem join102_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join102 = true := by
  exact checked_splitR ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (256 / 8192) subtree111 subtree112
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 256 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree111_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 256 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree112_valid (by decide +kernel))

private def join103 : Certificate := .splitZ (7424 / 8192) subtree110 join102

private theorem join103_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join103 = true := by
  exact checked_splitZ ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree110 join102
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree110_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join102_valid (by decide +kernel))

private def join104 : Certificate := .splitS (7424 / 8192) subtree109 join103

private theorem join104_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ join104 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree109 join103
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree109_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join103_valid (by decide +kernel))

private def join105 : Certificate := .splitM (1536 / 8192) join104 subtree113

private theorem join105_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ join105 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩ (1536 / 8192) join104 subtree113
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192⟩) join104_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree113_valid (by decide +kernel))

private def join106 : Certificate := .splitS (7552 / 8192) subtree116 subtree117

private theorem join106_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ join106 = true := by
  exact checked_splitS ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩ (7552 / 8192) subtree116 subtree117
    (checked_at (documented := ⟨7424 / 8192, 7552 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) subtree116_valid (by decide +kernel))
    (checked_at (documented := ⟨7552 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) subtree117_valid (by decide +kernel))

private def join107 : Certificate := .splitM (1280 / 8192) join106 subtree118

private theorem join107_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩ join107 = true := by
  exact checked_splitM ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩ (1280 / 8192) join106 subtree118
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1280 / 8192⟩) join106_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1280 / 8192, 1536 / 8192⟩) subtree118_valid (by decide +kernel))

private def join108 : Certificate := .splitR (768 / 8192) join107 subtree119

private theorem join108_valid : check ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join108 = true := by
  exact checked_splitR ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (768 / 8192) join107 subtree119
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192⟩) join107_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 768 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree119_valid (by decide +kernel))

private def join109 : Certificate := .splitZ (7424 / 8192) subtree115 join108

private theorem join109_valid : check ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join109 = true := by
  exact checked_splitZ ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree115 join108
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree115_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join108_valid (by decide +kernel))

private def join110 : Certificate := .splitS (7424 / 8192) subtree114 join109

private theorem join110_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ join110 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩ (7424 / 8192) subtree114 join109
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) subtree114_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join109_valid (by decide +kernel))

private def join111 : Certificate := .splitR (768 / 8192) subtree120 subtree121

private theorem join111_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join111 = true := by
  exact checked_splitR ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (768 / 8192) subtree120 subtree121
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 768 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree120_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 768 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree121_valid (by decide +kernel))

private def join112 : Certificate := .splitZ (7424 / 8192) join111 subtree122

private theorem join112_valid : check ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join112 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (7424 / 8192) join111 subtree122
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7424 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join111_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7424 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree122_valid (by decide +kernel))

private def join113 : Certificate := .splitS (7424 / 8192) join112 subtree123

private theorem join113_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ join113 = true := by
  exact checked_splitS ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩ (7424 / 8192) join112 subtree123
    (checked_at (documented := ⟨7168 / 8192, 7424 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join112_valid (by decide +kernel))
    (checked_at (documented := ⟨7424 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) subtree123_valid (by decide +kernel))

private def join114 : Certificate := .splitM (1536 / 8192) join110 join113

private theorem join114_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join114 = true := by
  exact checked_splitM ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (1536 / 8192) join110 join113
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 1536 / 8192⟩) join110_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192⟩) join113_valid (by decide +kernel))

private def join115 : Certificate := .splitR (512 / 8192) join105 join114

private theorem join115_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join115 = true := by
  exact checked_splitR ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (512 / 8192) join105 join114
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192⟩) join105_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 512 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join114_valid (by decide +kernel))

private def join116 : Certificate := .splitZ (7680 / 8192) join115 subtree124

private theorem join116_valid : check ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join116 = true := by
  exact checked_splitZ ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join115 subtree124
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 7680 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join115_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7680 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree124_valid (by decide +kernel))

private def join117 : Certificate := .splitS (7680 / 8192) join116 subtree125

private theorem join117_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ join117 = true := by
  exact checked_splitS ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩ (7680 / 8192) join116 subtree125
    (checked_at (documented := ⟨7168 / 8192, 7680 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join116_valid (by decide +kernel))
    (checked_at (documented := ⟨7680 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) subtree125_valid (by decide +kernel))

private def join118 : Certificate := .splitM (1024 / 8192) join101 join117

private theorem join118_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ join118 = true := by
  exact checked_splitM ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join101 join117
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 1024 / 8192⟩) join101_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 1024 / 8192, 2048 / 8192⟩) join117_valid (by decide +kernel))

private def join119 : Certificate := .splitR (1024 / 8192) join118 subtree126

private theorem join119_valid : check ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join119 = true := by
  exact checked_splitR ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (1024 / 8192) join118 subtree126
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 1024 / 8192, 0 / 8192, 2048 / 8192⟩) join118_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 1024 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree126_valid (by decide +kernel))

private def join120 : Certificate := .splitZ (7168 / 8192) subtree092 join119

private theorem join120_valid : check ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join120 = true := by
  exact checked_splitZ ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) subtree092 join119
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) subtree092_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join119_valid (by decide +kernel))

private def join121 : Certificate := .splitS (7168 / 8192) join086 join120

private theorem join121_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ join121 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩ (7168 / 8192) join086 join120
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join086_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join120_valid (by decide +kernel))

private def join122 : Certificate := .splitR (512 / 8192) subtree129 subtree130

private theorem join122_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join122 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (512 / 8192) subtree129 subtree130
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 512 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree129_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 512 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree130_valid (by decide +kernel))

private def join123 : Certificate := .splitZ (6656 / 8192) subtree128 join122

private theorem join123_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join123 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree128 join122
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree128_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join122_valid (by decide +kernel))

private def join124 : Certificate := .splitS (6656 / 8192) subtree127 join123

private theorem join124_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ join124 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree127 join123
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree127_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join123_valid (by decide +kernel))

private def join125 : Certificate := .splitM (3072 / 8192) join124 subtree131

private theorem join125_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ join125 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join124 subtree131
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192⟩) join124_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree131_valid (by decide +kernel))

private def join126 : Certificate := .splitS (6400 / 8192) subtree133 subtree134

private theorem join126_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ join126 = true := by
  exact checked_splitS ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩ (6400 / 8192) subtree133 subtree134
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree133_valid (by decide +kernel))
    (checked_at (documented := ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree134_valid (by decide +kernel))

private def join127 : Certificate := .splitM (2560 / 8192) subtree132 join126

private theorem join127_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ join127 = true := by
  exact checked_splitM ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ (2560 / 8192) subtree132 join126
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree132_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) join126_valid (by decide +kernel))

private def join128 : Certificate := .splitR (1536 / 8192) join127 subtree135

private theorem join128_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join128 = true := by
  exact checked_splitR ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (1536 / 8192) join127 subtree135
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩) join127_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree135_valid (by decide +kernel))

private def join129 : Certificate := .splitZ (6656 / 8192) join128 subtree136

private theorem join129_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join129 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) join128 subtree136
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join128_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree136_valid (by decide +kernel))

private def join130 : Certificate := .splitS (6912 / 8192) subtree138 subtree139

private theorem join130_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ join130 = true := by
  exact checked_splitS ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩ (6912 / 8192) subtree138 subtree139
    (checked_at (documented := ⟨6656 / 8192, 6912 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree138_valid (by decide +kernel))
    (checked_at (documented := ⟨6912 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) subtree139_valid (by decide +kernel))

private def join131 : Certificate := .splitM (2560 / 8192) join130 subtree140

private theorem join131_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ join131 = true := by
  exact checked_splitM ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩ (2560 / 8192) join130 subtree140
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 2560 / 8192⟩) join130_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2560 / 8192, 3072 / 8192⟩) subtree140_valid (by decide +kernel))

private def join132 : Certificate := .splitR (1536 / 8192) join131 subtree141

private theorem join132_valid : check ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join132 = true := by
  exact checked_splitR ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (1536 / 8192) join131 subtree141
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192⟩) join131_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1536 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree141_valid (by decide +kernel))

private def join133 : Certificate := .splitZ (6656 / 8192) subtree137 join132

private theorem join133_valid : check ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join133 = true := by
  exact checked_splitZ ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) subtree137 join132
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) subtree137_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join132_valid (by decide +kernel))

private def join134 : Certificate := .splitS (6656 / 8192) join129 join133

private theorem join134_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ join134 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩ (6656 / 8192) join129 join133
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join129_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join133_valid (by decide +kernel))

private def join135 : Certificate := .splitZ (6272 / 8192) subtree145 subtree146

private theorem join135_valid : check ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ join135 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ (6272 / 8192) subtree145 subtree146
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6272 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree145_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6272 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree146_valid (by decide +kernel))

private def join136 : Certificate := .splitS (6272 / 8192) join135 subtree147

private theorem join136_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ join136 = true := by
  exact checked_splitS ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩ (6272 / 8192) join135 subtree147
    (checked_at (documented := ⟨6144 / 8192, 6272 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) join135_valid (by decide +kernel))
    (checked_at (documented := ⟨6272 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) subtree147_valid (by decide +kernel))

private def join137 : Certificate := .splitM (3328 / 8192) subtree144 join136

private theorem join137_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join137 = true := by
  exact checked_splitM ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (3328 / 8192) subtree144 join136
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3328 / 8192⟩) subtree144_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3328 / 8192, 3584 / 8192⟩) join136_valid (by decide +kernel))

private def join138 : Certificate := .splitR (1792 / 8192) subtree143 join137

private theorem join138_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join138 = true := by
  exact checked_splitR ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (1792 / 8192) subtree143 join137
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 1792 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree143_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1792 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join137_valid (by decide +kernel))

private def join139 : Certificate := .splitZ (6400 / 8192) join138 subtree148

private theorem join139_valid : check ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join139 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (6400 / 8192) join138 subtree148
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6400 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join138_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6400 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree148_valid (by decide +kernel))

private def join140 : Certificate := .splitS (6400 / 8192) join139 subtree149

private theorem join140_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ join140 = true := by
  exact checked_splitS ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩ (6400 / 8192) join139 subtree149
    (checked_at (documented := ⟨6144 / 8192, 6400 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join139_valid (by decide +kernel))
    (checked_at (documented := ⟨6400 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) subtree149_valid (by decide +kernel))

private def join141 : Certificate := .splitM (3584 / 8192) join140 subtree150

private theorem join141_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join141 = true := by
  exact checked_splitM ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (3584 / 8192) join140 subtree150
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 3584 / 8192⟩) join140_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3584 / 8192, 4096 / 8192⟩) subtree150_valid (by decide +kernel))

private def join142 : Certificate := .splitR (1536 / 8192) subtree142 join141

private theorem join142_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join142 = true := by
  exact checked_splitR ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (1536 / 8192) subtree142 join141
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 1536 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree142_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1536 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join141_valid (by decide +kernel))

private def join143 : Certificate := .splitZ (6656 / 8192) join142 subtree151

private theorem join143_valid : check ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join143 = true := by
  exact checked_splitZ ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (6656 / 8192) join142 subtree151
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 6656 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join142_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6656 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree151_valid (by decide +kernel))

private def join144 : Certificate := .splitS (6656 / 8192) join143 subtree152

private theorem join144_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ join144 = true := by
  exact checked_splitS ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩ (6656 / 8192) join143 subtree152
    (checked_at (documented := ⟨6144 / 8192, 6656 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join143_valid (by decide +kernel))
    (checked_at (documented := ⟨6656 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) subtree152_valid (by decide +kernel))

private def join145 : Certificate := .splitM (3072 / 8192) join134 join144

private theorem join145_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join145 = true := by
  exact checked_splitM ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (3072 / 8192) join134 join144
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 3072 / 8192⟩) join134_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192⟩) join144_valid (by decide +kernel))

private def join146 : Certificate := .splitR (1024 / 8192) join125 join145

private theorem join146_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join146 = true := by
  exact checked_splitR ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (1024 / 8192) join125 join145
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192⟩) join125_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 1024 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join145_valid (by decide +kernel))

private def join147 : Certificate := .splitZ (7168 / 8192) join146 subtree153

private theorem join147_valid : check ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join147 = true := by
  exact checked_splitZ ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join146 subtree153
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 7168 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join146_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 7168 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree153_valid (by decide +kernel))

private def join148 : Certificate := .splitS (7168 / 8192) join147 subtree154

private theorem join148_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ join148 = true := by
  exact checked_splitS ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩ (7168 / 8192) join147 subtree154
    (checked_at (documented := ⟨6144 / 8192, 7168 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join147_valid (by decide +kernel))
    (checked_at (documented := ⟨7168 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) subtree154_valid (by decide +kernel))

private def join149 : Certificate := .splitM (2048 / 8192) join121 join148

private theorem join149_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ join149 = true := by
  exact checked_splitM ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join121 join148
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192⟩) join121_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192⟩) join148_valid (by decide +kernel))

private def join150 : Certificate := .splitR (2048 / 8192) join149 subtree155

private theorem join150_valid : check ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join150 = true := by
  exact checked_splitR ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (2048 / 8192) join149 subtree155
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192⟩) join149_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree155_valid (by decide +kernel))

private def join151 : Certificate := .splitZ (6144 / 8192) subtree084 join150

private theorem join151_valid : check ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join151 = true := by
  exact checked_splitZ ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) subtree084 join150
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) subtree084_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join150_valid (by decide +kernel))

private def join152 : Certificate := .splitS (6144 / 8192) join080 join151

private theorem join152_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ join152 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩ (6144 / 8192) join080 join151
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join080_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join151_valid (by decide +kernel))

private def join153 : Certificate := .splitR (1024 / 8192) subtree158 subtree159

private theorem join153_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join153 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (1024 / 8192) subtree158 subtree159
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 1024 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree158_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 1024 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree159_valid (by decide +kernel))

private def join154 : Certificate := .splitZ (5120 / 8192) subtree157 join153

private theorem join154_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join154 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree157 join153
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree157_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join153_valid (by decide +kernel))

private def join155 : Certificate := .splitS (5120 / 8192) subtree156 join154

private theorem join155_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ join155 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree156 join154
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree156_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join154_valid (by decide +kernel))

private def join156 : Certificate := .splitM (6144 / 8192) join155 subtree160

private theorem join156_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ join156 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join155 subtree160
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192⟩) join155_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree160_valid (by decide +kernel))

private def join157 : Certificate := .splitR (2816 / 8192) subtree167 subtree168

private theorem join157_valid : check ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join157 = true := by
  exact checked_splitR ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (2816 / 8192) subtree167 subtree168
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 2816 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree167_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2816 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree168_valid (by decide +kernel))

private def join158 : Certificate := .splitZ (4864 / 8192) subtree166 join157

private theorem join158_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join158 = true := by
  exact checked_splitZ ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree166 join157
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree166_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join157_valid (by decide +kernel))

private def join159 : Certificate := .splitS (4864 / 8192) subtree165 join158

private theorem join159_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ join159 = true := by
  exact checked_splitS ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree165 join158
    (checked_at (documented := ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree165_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join158_valid (by decide +kernel))

private def join160 : Certificate := .splitM (5632 / 8192) join159 subtree169

private theorem join160_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join160 = true := by
  exact checked_splitM ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) join159 subtree169
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 5632 / 8192⟩) join159_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree169_valid (by decide +kernel))

private def join161 : Certificate := .splitR (2560 / 8192) subtree164 join160

private theorem join161_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join161 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (2560 / 8192) subtree164 join160
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 2560 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree164_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2560 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join160_valid (by decide +kernel))

private def join162 : Certificate := .splitZ (4608 / 8192) subtree163 join161

private theorem join162_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join162 = true := by
  exact checked_splitZ ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) subtree163 join161
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree163_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join161_valid (by decide +kernel))

private def join163 : Certificate := .splitS (4608 / 8192) subtree162 join162

private theorem join163_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ join163 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) subtree162 join162
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree162_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join162_valid (by decide +kernel))

private def join164 : Certificate := .splitM (5120 / 8192) subtree161 join163

private theorem join164_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ join164 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree161 join163
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree161_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) join163_valid (by decide +kernel))

private def join165 : Certificate := .splitZ (4352 / 8192) subtree173 subtree174

private theorem join165_valid : check ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ join165 = true := by
  exact checked_splitZ ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ (4352 / 8192) subtree173 subtree174
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4352 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree173_valid (by decide +kernel))
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4352 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree174_valid (by decide +kernel))

private def join166 : Certificate := .splitS (4352 / 8192) subtree172 join165

private theorem join166_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ join166 = true := by
  exact checked_splitS ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩ (4352 / 8192) subtree172 join165
    (checked_at (documented := ⟨4096 / 8192, 4352 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree172_valid (by decide +kernel))
    (checked_at (documented := ⟨4352 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) join165_valid (by decide +kernel))

private def join167 : Certificate := .splitM (5632 / 8192) subtree171 join166

private theorem join167_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ join167 = true := by
  exact checked_splitM ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) subtree171 join166
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree171_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) join166_valid (by decide +kernel))

private def join168 : Certificate := .splitR (3584 / 8192) join167 subtree175

private theorem join168_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join168 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) join167 subtree175
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) join167_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree175_valid (by decide +kernel))

private def join169 : Certificate := .splitZ (4608 / 8192) join168 subtree176

private theorem join169_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join169 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join168 subtree176
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join168_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree176_valid (by decide +kernel))

private def join170 : Certificate := .splitR (3584 / 8192) subtree177 subtree178

private theorem join170_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join170 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) subtree177 subtree178
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree177_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree178_valid (by decide +kernel))

private def join171 : Certificate := .splitZ (4864 / 8192) subtree180 subtree181

private theorem join171_valid : check ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ join171 = true := by
  exact checked_splitZ ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree180 subtree181
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 4864 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree180_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4864 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree181_valid (by decide +kernel))

private def join172 : Certificate := .splitS (4864 / 8192) subtree179 join171

private theorem join172_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ join172 = true := by
  exact checked_splitS ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩ (4864 / 8192) subtree179 join171
    (checked_at (documented := ⟨4608 / 8192, 4864 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) subtree179_valid (by decide +kernel))
    (checked_at (documented := ⟨4864 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) join171_valid (by decide +kernel))

private def join173 : Certificate := .splitM (5632 / 8192) join172 subtree182

private theorem join173_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ join173 = true := by
  exact checked_splitM ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩ (5632 / 8192) join172 subtree182
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 5632 / 8192⟩) join172_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5632 / 8192, 6144 / 8192⟩) subtree182_valid (by decide +kernel))

private def join174 : Certificate := .splitR (3584 / 8192) join173 subtree183

private theorem join174_valid : check ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join174 = true := by
  exact checked_splitR ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (3584 / 8192) join173 subtree183
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 3584 / 8192, 5120 / 8192, 6144 / 8192⟩) join173_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3584 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree183_valid (by decide +kernel))

private def join175 : Certificate := .splitZ (4608 / 8192) join170 join174

private theorem join175_valid : check ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join175 = true := by
  exact checked_splitZ ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join170 join174
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join170_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join174_valid (by decide +kernel))

private def join176 : Certificate := .splitS (4608 / 8192) join169 join175

private theorem join176_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ join176 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩ (4608 / 8192) join169 join175
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join169_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join175_valid (by decide +kernel))

private def join177 : Certificate := .splitM (5120 / 8192) subtree170 join176

private theorem join177_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join177 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree170 join176
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree170_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) join176_valid (by decide +kernel))

private def join178 : Certificate := .splitR (3072 / 8192) join164 join177

private theorem join178_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join178 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) join164 join177
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) join164_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join177_valid (by decide +kernel))

private def join179 : Certificate := .splitZ (5120 / 8192) join178 subtree184

private theorem join179_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join179 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join178 subtree184
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join178_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree184_valid (by decide +kernel))

private def join180 : Certificate := .splitM (5120 / 8192) subtree186 subtree187

private theorem join180_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join180 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) subtree186 subtree187
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree186_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree187_valid (by decide +kernel))

private def join181 : Certificate := .splitR (3072 / 8192) subtree185 join180

private theorem join181_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join181 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) subtree185 join180
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree185_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join180_valid (by decide +kernel))

private def join182 : Certificate := .splitM (4352 / 8192) subtree191 subtree192

private theorem join182_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join182 = true := by
  exact checked_splitM ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) subtree191 subtree192
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree191_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree192_valid (by decide +kernel))

private def join183 : Certificate := .splitR (2304 / 8192) subtree190 join182

private theorem join183_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join183 = true := by
  exact checked_splitR ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (2304 / 8192) subtree190 join182
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree190_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join182_valid (by decide +kernel))

private def join184 : Certificate := .splitZ (5376 / 8192) subtree189 join183

private theorem join184_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join184 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree189 join183
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree189_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join183_valid (by decide +kernel))

private def join185 : Certificate := .splitS (5376 / 8192) subtree188 join184

private theorem join185_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join185 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree188 join184
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree188_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join184_valid (by decide +kernel))

private def join186 : Certificate := .splitM (4608 / 8192) join185 subtree193

private theorem join186_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ join186 = true := by
  exact checked_splitM ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join185 subtree193
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join185_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree193_valid (by decide +kernel))

private def join187 : Certificate := .splitM (4352 / 8192) subtree196 subtree197

private theorem join187_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩ join187 = true := by
  exact checked_splitM ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) subtree196 subtree197
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree196_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree197_valid (by decide +kernel))

private def join188 : Certificate := .splitR (2816 / 8192) join187 subtree198

private theorem join188_valid : check ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join188 = true := by
  exact checked_splitR ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (2816 / 8192) join187 subtree198
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 2816 / 8192, 4096 / 8192, 4608 / 8192⟩) join187_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2816 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree198_valid (by decide +kernel))

private def join189 : Certificate := .splitZ (5376 / 8192) subtree195 join188

private theorem join189_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join189 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree195 join188
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree195_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join188_valid (by decide +kernel))

private def join190 : Certificate := .splitS (5376 / 8192) subtree194 join189

private theorem join190_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ join190 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩ (5376 / 8192) subtree194 join189
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree194_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join189_valid (by decide +kernel))

private def join191 : Certificate := .splitM (4864 / 8192) subtree199 subtree200

private theorem join191_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩ join191 = true := by
  exact checked_splitM ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩ (4864 / 8192) subtree199 subtree200
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 4864 / 8192⟩) subtree199_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4864 / 8192, 5120 / 8192⟩) subtree200_valid (by decide +kernel))

private def join192 : Certificate := .splitR (2816 / 8192) join191 subtree201

private theorem join192_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join192 = true := by
  exact checked_splitR ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (2816 / 8192) join191 subtree201
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 2816 / 8192, 4608 / 8192, 5120 / 8192⟩) join191_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2816 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree201_valid (by decide +kernel))

private def join193 : Certificate := .splitZ (5376 / 8192) join192 subtree202

private theorem join193_valid : check ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join193 = true := by
  exact checked_splitZ ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) join192 subtree202
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join192_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree202_valid (by decide +kernel))

private def join194 : Certificate := .splitZ (5376 / 8192) subtree203 subtree204

private theorem join194_valid : check ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join194 = true := by
  exact checked_splitZ ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) subtree203 subtree204
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5376 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree203_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5376 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree204_valid (by decide +kernel))

private def join195 : Certificate := .splitS (5376 / 8192) join193 join194

private theorem join195_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ join195 = true := by
  exact checked_splitS ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩ (5376 / 8192) join193 join194
    (checked_at (documented := ⟨5120 / 8192, 5376 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join193_valid (by decide +kernel))
    (checked_at (documented := ⟨5376 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join194_valid (by decide +kernel))

private def join196 : Certificate := .splitM (4608 / 8192) join190 join195

private theorem join196_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join196 = true := by
  exact checked_splitM ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join190 join195
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 4608 / 8192⟩) join190_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4608 / 8192, 5120 / 8192⟩) join195_valid (by decide +kernel))

private def join197 : Certificate := .splitR (2560 / 8192) join186 join196

private theorem join197_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join197 = true := by
  exact checked_splitR ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) join186 join196
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) join186_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join196_valid (by decide +kernel))

private def join198 : Certificate := .splitZ (5632 / 8192) join197 subtree205

private theorem join198_valid : check ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join198 = true := by
  exact checked_splitZ ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join197 subtree205
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join197_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree205_valid (by decide +kernel))

private def join199 : Certificate := .splitR (2560 / 8192) subtree206 subtree207

private theorem join199_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join199 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) subtree206 subtree207
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree206_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree207_valid (by decide +kernel))

private def join200 : Certificate := .splitS (5760 / 8192) subtree209 subtree210

private theorem join200_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ join200 = true := by
  exact checked_splitS ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩ (5760 / 8192) subtree209 subtree210
    (checked_at (documented := ⟨5632 / 8192, 5760 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree209_valid (by decide +kernel))
    (checked_at (documented := ⟨5760 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) subtree210_valid (by decide +kernel))

private def join201 : Certificate := .splitM (4352 / 8192) join200 subtree211

private theorem join201_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join201 = true := by
  exact checked_splitM ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (4352 / 8192) join200 subtree211
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4352 / 8192⟩) join200_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4352 / 8192, 4608 / 8192⟩) subtree211_valid (by decide +kernel))

private def join202 : Certificate := .splitR (2304 / 8192) subtree208 join201

private theorem join202_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join202 = true := by
  exact checked_splitR ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (2304 / 8192) subtree208 join201
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2304 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree208_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2304 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join201_valid (by decide +kernel))

private def join203 : Certificate := .splitZ (5888 / 8192) join202 subtree212

private theorem join203_valid : check ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join203 = true := by
  exact checked_splitZ ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5888 / 8192) join202 subtree212
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 5888 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join202_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5888 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree212_valid (by decide +kernel))

private def join204 : Certificate := .splitS (5888 / 8192) join203 subtree213

private theorem join204_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ join204 = true := by
  exact checked_splitS ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩ (5888 / 8192) join203 subtree213
    (checked_at (documented := ⟨5632 / 8192, 5888 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join203_valid (by decide +kernel))
    (checked_at (documented := ⟨5888 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) subtree213_valid (by decide +kernel))

private def join205 : Certificate := .splitM (4608 / 8192) join204 subtree214

private theorem join205_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ join205 = true := by
  exact checked_splitM ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩ (4608 / 8192) join204 subtree214
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 4608 / 8192⟩) join204_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4608 / 8192, 5120 / 8192⟩) subtree214_valid (by decide +kernel))

private def join206 : Certificate := .splitR (2560 / 8192) join205 subtree215

private theorem join206_valid : check ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join206 = true := by
  exact checked_splitR ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (2560 / 8192) join205 subtree215
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 2560 / 8192, 4096 / 8192, 5120 / 8192⟩) join205_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2560 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) subtree215_valid (by decide +kernel))

private def join207 : Certificate := .splitZ (5632 / 8192) join199 join206

private theorem join207_valid : check ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join207 = true := by
  exact checked_splitZ ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join199 join206
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 5632 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join199_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5632 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join206_valid (by decide +kernel))

private def join208 : Certificate := .splitS (5632 / 8192) join198 join207

private theorem join208_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ join208 = true := by
  exact checked_splitS ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩ (5632 / 8192) join198 join207
    (checked_at (documented := ⟨5120 / 8192, 5632 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join198_valid (by decide +kernel))
    (checked_at (documented := ⟨5632 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join207_valid (by decide +kernel))

private def join209 : Certificate := .splitM (5120 / 8192) join208 subtree216

private theorem join209_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ join209 = true := by
  exact checked_splitM ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join208 subtree216
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 5120 / 8192⟩) join208_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 5120 / 8192, 6144 / 8192⟩) subtree216_valid (by decide +kernel))

private def join210 : Certificate := .splitR (3072 / 8192) join209 subtree217

private theorem join210_valid : check ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join210 = true := by
  exact checked_splitR ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (3072 / 8192) join209 subtree217
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192⟩) join209_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 3072 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) subtree217_valid (by decide +kernel))

private def join211 : Certificate := .splitZ (5120 / 8192) join181 join210

private theorem join211_valid : check ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join211 = true := by
  exact checked_splitZ ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join181 join210
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join181_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join210_valid (by decide +kernel))

private def join212 : Certificate := .splitS (5120 / 8192) join179 join211

private theorem join212_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ join212 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩ (5120 / 8192) join179 join211
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join179_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join211_valid (by decide +kernel))

private def join213 : Certificate := .splitR (3584 / 8192) subtree219 subtree220

private theorem join213_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join213 = true := by
  exact checked_splitR ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (3584 / 8192) subtree219 subtree220
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 3584 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree219_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3584 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree220_valid (by decide +kernel))

private def join214 : Certificate := .splitZ (4608 / 8192) join213 subtree221

private theorem join214_valid : check ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join214 = true := by
  exact checked_splitZ ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join213 subtree221
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 4608 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join213_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4608 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree221_valid (by decide +kernel))

private def join215 : Certificate := .splitS (4608 / 8192) join214 subtree222

private theorem join215_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ join215 = true := by
  exact checked_splitS ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩ (4608 / 8192) join214 subtree222
    (checked_at (documented := ⟨4096 / 8192, 4608 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join214_valid (by decide +kernel))
    (checked_at (documented := ⟨4608 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) subtree222_valid (by decide +kernel))

private def join216 : Certificate := .splitM (7168 / 8192) join215 subtree223

private theorem join216_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join216 = true := by
  exact checked_splitM ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (7168 / 8192) join215 subtree223
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 7168 / 8192⟩) join215_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 7168 / 8192, 8192 / 8192⟩) subtree223_valid (by decide +kernel))

private def join217 : Certificate := .splitR (3072 / 8192) subtree218 join216

private theorem join217_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join217 = true := by
  exact checked_splitR ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (3072 / 8192) subtree218 join216
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 3072 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree218_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 3072 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join216_valid (by decide +kernel))

private def join218 : Certificate := .splitZ (5120 / 8192) join217 subtree224

private theorem join218_valid : check ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join218 = true := by
  exact checked_splitZ ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join217 subtree224
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 5120 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join217_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 5120 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree224_valid (by decide +kernel))

private def join219 : Certificate := .splitS (5120 / 8192) join218 subtree225

private theorem join219_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ join219 = true := by
  exact checked_splitS ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩ (5120 / 8192) join218 subtree225
    (checked_at (documented := ⟨4096 / 8192, 5120 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join218_valid (by decide +kernel))
    (checked_at (documented := ⟨5120 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) subtree225_valid (by decide +kernel))

private def join220 : Certificate := .splitM (6144 / 8192) join212 join219

private theorem join220_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join220 = true := by
  exact checked_splitM ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join212 join219
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 6144 / 8192⟩) join212_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192⟩) join219_valid (by decide +kernel))

private def join221 : Certificate := .splitR (2048 / 8192) join156 join220

private theorem join221_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join221 = true := by
  exact checked_splitR ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (2048 / 8192) join156 join220
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192⟩) join156_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join220_valid (by decide +kernel))

private def join222 : Certificate := .splitZ (6144 / 8192) join221 subtree226

private theorem join222_valid : check ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join222 = true := by
  exact checked_splitZ ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join221 subtree226
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 6144 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join221_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 6144 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree226_valid (by decide +kernel))

private def join223 : Certificate := .splitS (6144 / 8192) join222 subtree227

private theorem join223_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ join223 = true := by
  exact checked_splitS ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩ (6144 / 8192) join222 subtree227
    (checked_at (documented := ⟨4096 / 8192, 6144 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join222_valid (by decide +kernel))
    (checked_at (documented := ⟨6144 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) subtree227_valid (by decide +kernel))

private def join224 : Certificate := .splitM (4096 / 8192) join152 join223

private theorem join224_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ join224 = true := by
  exact checked_splitM ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join152 join223
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192⟩) join152_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192⟩) join223_valid (by decide +kernel))

private def join225 : Certificate := .splitR (4096 / 8192) join224 subtree228

private theorem join225_valid : check ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join225 = true := by
  exact checked_splitR ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join224 subtree228
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192⟩) join224_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) subtree228_valid (by decide +kernel))

private def join226 : Certificate := .splitZ (4096 / 8192) join050 join225

private theorem join226_valid : check ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join226 = true := by
  exact checked_splitZ ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join050 join225
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join050_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join225_valid (by decide +kernel))

private def join227 : Certificate := .splitS (4096 / 8192) join032 join226

private theorem join227_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ join227 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩ (4096 / 8192) join032 join226
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join032_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join226_valid (by decide +kernel))

private def join228 : Certificate := .splitZ (2048 / 8192) subtree230 subtree231

private theorem join228_valid : check ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join228 = true := by
  exact checked_splitZ ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) subtree230 subtree231
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree230_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree231_valid (by decide +kernel))

private def join229 : Certificate := .splitR (6144 / 8192) subtree232 subtree233

private theorem join229_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join229 = true := by
  exact checked_splitR ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (6144 / 8192) subtree232 subtree233
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 6144 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree232_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 6144 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree233_valid (by decide +kernel))

private def join230 : Certificate := .splitZ (2048 / 8192) join229 subtree234

private theorem join230_valid : check ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join230 = true := by
  exact checked_splitZ ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) join229 subtree234
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 2048 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join229_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 2048 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) subtree234_valid (by decide +kernel))

private def join231 : Certificate := .splitS (2048 / 8192) join228 join230

private theorem join231_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ join231 = true := by
  exact checked_splitS ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩ (2048 / 8192) join228 join230
    (checked_at (documented := ⟨0 / 8192, 2048 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join228_valid (by decide +kernel))
    (checked_at (documented := ⟨2048 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join230_valid (by decide +kernel))

private def join232 : Certificate := .splitM (12288 / 8192) join231 subtree235

private theorem join232_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join232 = true := by
  exact checked_splitM ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (12288 / 8192) join231 subtree235
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 12288 / 8192⟩) join231_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 12288 / 8192, 16384 / 8192⟩) subtree235_valid (by decide +kernel))

private def join233 : Certificate := .splitR (4096 / 8192) subtree229 join232

private theorem join233_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join233 = true := by
  exact checked_splitR ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) subtree229 join232
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree229_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join232_valid (by decide +kernel))

private def join234 : Certificate := .splitZ (4096 / 8192) join233 subtree236

private theorem join234_valid : check ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join234 = true := by
  exact checked_splitZ ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) join233 subtree236
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join233_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree236_valid (by decide +kernel))

private def join235 : Certificate := .splitS (4096 / 8192) join234 subtree237

private theorem join235_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ join235 = true := by
  exact checked_splitS ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩ (4096 / 8192) join234 subtree237
    (checked_at (documented := ⟨0 / 8192, 4096 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join234_valid (by decide +kernel))
    (checked_at (documented := ⟨4096 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) subtree237_valid (by decide +kernel))

private def join236 : Certificate := .splitM (8192 / 8192) join227 join235

private theorem join236_valid : check ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ join236 = true := by
  exact checked_splitM ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 16384 / 8192⟩ (8192 / 8192) join227 join235
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192⟩) join227_valid (by decide +kernel))
    (checked_at (documented := ⟨0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 0 / 8192, 8192 / 8192, 8192 / 8192, 16384 / 8192⟩) join235_valid (by decide +kernel))

def uniformCertificate : Certificate := join236

theorem uniform_certificate_valid : check rootBox uniformCertificate = true := by
  exact checked_at join236_valid (by decide +kernel)


end FrameUniformCertificate

end

theorem OMA.solution : OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1.H4 :=
  FrameDeletion.H4_of_checked FrameUniformCertificate.uniformCertificate
    FrameUniformCertificate.uniform_certificate_valid
