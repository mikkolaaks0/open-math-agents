import OMAStatements.S_arxiv_2212_04444

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

#print axioms FrameDeletion.quadraticChange_congr
#print axioms FrameDeletion.strict_competitor_correction
#print axioms FrameDeletion.transport_chosen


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

#print axioms FrameHermite.four_roots
#print axioms FrameHermite.central_minorant

#print axioms FrameHermite.power_interpolant
#print axioms FrameHermite.finite_power_lower
#print axioms FrameHermite.planar_gram_power_sum
#print axioms FrameHermite.top_coefficient_pos
