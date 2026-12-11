import Mathlib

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
