import UniformGeometryAudit
import DeletionAndHermiteAudit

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

#print axioms FrameUniformCertificate.moment_zero_principal
#print axioms FrameUniformCertificate.moment_lower_on
#print axioms FrameUniformCertificate.moment_one_covariance
#print axioms FrameUniformCertificate.small_mass_of_violation
#print axioms FrameUniformCertificate.energy_from_moments
#print axioms FrameUniformCertificate.principal_defect_correction
#print axioms FrameUniformCertificate.covariance_mass_bounds
#print axioms FrameUniformCertificate.moment_mono_domain
#print axioms FrameUniformCertificate.moment_zero_erase
#print axioms FrameUniformCertificate.energy_contradicts_competitor
#print axioms FrameUniformCertificate.principal_normalized_energy
