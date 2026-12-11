import UniformJoinAudit
import UniformMomentsAudit
import OMAReductions.R_arxiv_2212_04444_R1_H1_R2_H2_R1

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

#print axioms FrameDeletion.H4_of_checked
