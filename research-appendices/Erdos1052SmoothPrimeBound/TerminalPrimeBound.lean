import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


/-!
Use the geometric series on the primes 2, 17 and 29. Each admissible p
uses two distinct terms, (p+1)/2 and p+1, in different classes modulo 3.
Ten further terms are forbidden. This gives a margin of 7 / 709920.
-/

namespace TerminalPrimeBound

open Finset

private def exponents (d : ℕ) : ℕ × ℕ × ℕ :=
  (d.factorization 2, d.factorization 17, d.factorization 29)

private def value (t : ℕ × ℕ × ℕ) : ℕ := 2 ^ t.1 * (17 ^ t.2.1 * 29 ^ t.2.2)

private def smooth (d : ℕ) : Prop :=
  0 < d ∧ d.primeFactors ⊆ ({2,17,29} : Finset ℕ)

private theorem reconstruct {d : ℕ} (h : smooth d) : value (exponents d) = d := by
  have enlarge : (∏ p ∈ d.primeFactors, p ^ d.factorization p) =
      ∏ p ∈ ({2,17,29} : Finset ℕ), p ^ d.factorization p := by
    apply Finset.prod_subset h.2
    intro p _ hn
    have hp : d.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hn
    rw [hp, pow_zero]
  have hprod := (Nat.prod_primeFactors_pow_factorization h.1.ne').trans enlarge
  simpa [value, exponents] using hprod.symm

private theorem geometric (a : ℚ) (ha : 1 < a) (n : ℕ) :
    ∑ i ∈ range n, (1 / a) ^ i ≤ a / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have he := geom_sum_mul_neg (1/a) n
  have hn : 0 ≤ (1/a)^n := by positivity
  field_simp [ha0] at he
  apply (le_div_iff₀ (by linarith : 0 < a - 1)).mpr
  nlinarith only [he, mul_nonneg ha0.le hn]

private theorem smooth_bound (U : Finset ℕ) (hu : ∀ d ∈ U, smooth d) :
    ∑ d ∈ U, (1:ℚ) / d ≤ 2 * (17 / 16 * (29 / 28)) := by
  let box (p : ℕ) := range (U.sup (fun d => d.factorization p) + 1)
  let W (t : ℕ × ℕ × ℕ) : ℚ :=
    (1/2)^t.1 * ((1/17)^t.2.1 * (1/29)^t.2.2)
  have lift (d : ℕ) (hd : d ∈ U) (p : ℕ) : d.factorization p ∈ box p :=
    mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun x => x.factorization p) hd))
  have inc : U.image exponents ⊆ box 2 ×ˢ box 17 ×ˢ box 29 := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨lift d hd 2,mem_product.mpr ⟨lift d hd 17,lift d hd 29⟩⟩
  have inj : Set.InjOn exponents U := by
    intro x hx y hy he
    exact (reconstruct (hu x hx)).symm.trans ((congrArg value he).trans (reconstruct (hu y hy)))
  calc
    ∑ d ∈ U, (1:ℚ) / d = ∑ t ∈ U.image exponents, W t := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro d hd
      conv_lhs => rw [← reconstruct (hu d hd)]
      simp [W,value,one_div,mul_comm]
    _ ≤ ∑ t ∈ box 2 ×ˢ box 17 ×ˢ box 29, W t := by
      exact sum_le_sum_of_subset_of_nonneg inc (fun t _ _ => by dsimp [W]; positivity)
    _ = (∑ i ∈ box 2, (1/2:ℚ)^i) *
        ((∑ i ∈ box 17, (1/17:ℚ)^i) * (∑ i ∈ box 29, (1/29:ℚ)^i)) := by
      simp only [sum_product, W, ← mul_sum, ← sum_mul]
    _ ≤ _ := by
      have h₂ : (∑ i ∈ box 2, (1/2:ℚ)^i) ≤ 2 := by
        simpa [box, show (2:ℚ)-1 = 1 by norm_num] using
          geometric 2 (by norm_num) (U.sup (fun d => d.factorization 2) + 1)
      have h₁₇ : (∑ i ∈ box 17, (1/17:ℚ)^i) ≤ 17/16 := by
        simpa [box, show (17:ℚ)-1 = 16 by norm_num] using
          geometric 17 (by norm_num) (U.sup (fun d => d.factorization 17) + 1)
      have h₂₉ : (∑ i ∈ box 29, (1/29:ℚ)^i) ≤ 29/28 := by
        simpa [box, show (29:ℚ)-1 = 28 by norm_num] using
          geometric 29 (by norm_num) (U.sup (fun d => d.factorization 29) + 1)
      exact mul_le_mul h₂ (mul_le_mul h₁₇ h₂₉ (by positivity) (by norm_num))
        (by positivity) (by norm_num)

private def reserved : Finset ℕ := {1,2,4,8,17,29,58,116,256,512}

private theorem reserved_smooth : ∀ d ∈ reserved, smooth d := by
  unfold smooth reserved
  decide +kernel

private theorem reserved_sum : ∑ d ∈ reserved, (1:ℚ) / d = 504839 / 252416 := by
  norm_num [reserved]

private theorem excluded : ∀ d ∈ reserved,
    ¬ (31 ≤ d-1 ∧ (d-1).Prime ∧ (d-1)%3 = 1) ∧
    ¬ (31 ≤ 2*d-1 ∧ (2*d-1).Prime ∧ (2*d-1)%3 = 1) := by
  unfold reserved
  decide +kernel

private theorem small : ∀ p ∈ range 31, p.Prime → 7 < p → p%3=1 →
    (p+1).primeFactors ⊆ ({2,17,29} : Finset ℕ) → False := by
  decide +kernel

theorem bound (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 7 < p ∧ p%3=1 ∧ (p+1).primeFactors ⊆ {2,17,29}) :
    ∑ p ∈ T, (1:ℚ)/(p-1:ℚ) ≤ 354911/4969440 := by
  let f (p : ℕ) := p+1
  let g (p : ℕ) := (p+1)/2
  have lower (p : ℕ) (hp : p ∈ T) : 31 ≤ p := by
    obtain ⟨h,h7,h3,hf⟩ := ht p hp
    exact le_of_not_gt (fun hl => small p (mem_range.mpr hl) h h7 h3 hf)
  have parity (p : ℕ) (hp : p ∈ T) : 2*g p = p+1 := by
    obtain ⟨h,h7,_⟩ := ht p hp
    obtain ⟨u,hu⟩ := h.odd_of_ne_two (by omega)
    dsimp [g]
    omega
  have dp : Disjoint (T.image f) (T.image g) := by
    rw [disjoint_left]
    intro d hd he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨q,hq,hq'⟩ := mem_image.mp he
    have := parity q hq
    have h₁ := (ht p hp).2.2.1
    have h₂ := (ht q hq).2.2.1
    dsimp [f] at hq'
    omega
  have de : Disjoint (T.image f ∪ T.image g) reserved := by
    rw [disjoint_left]
    intro d hd he
    rcases mem_union.mp hd with h | h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      apply (excluded _ he).1
      simpa [f] using And.intro (lower p hp) (And.intro (ht p hp).1 (ht p hp).2.2.1)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      apply (excluded _ he).2
      rw [parity p hp, Nat.add_sub_cancel]
      exact ⟨lower p hp,(ht p hp).1,(ht p hp).2.2.1⟩
  have hu : ∀ d ∈ T.image f ∪ T.image g ∪ reserved, smooth d := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact ⟨Nat.succ_pos p,(ht p hp).2.2.2⟩
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        have he := parity p hp
        have hdv : g p ∣ p+1 := ⟨2,by omega⟩
        exact ⟨by omega,(Nat.primeFactors_mono hdv (by omega)).trans (ht p hp).2.2.2⟩
    · exact reserved_smooth d h
  have h := smooth_bound _ hu
  have fi : Set.InjOn f T := by intro x _ y _ he; dsimp [f] at he; omega
  have gi : Set.InjOn g T := by
    intro x hx y hy he
    have h₁ := parity x hx
    have h₂ := parity y hy
    omega
  rw [sum_union de, sum_union dp, reserved_sum, sum_image fi, sum_image gi, ← sum_add_distrib] at h
  have cmp : (45/16:ℚ) * (∑ p ∈ T, (1:ℚ)/(p-1:ℚ)) ≤
      ∑ p ∈ T, ((1:ℚ)/(f p) + 1/(g p)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' : (31:ℚ) ≤ p := by exact_mod_cast lower p hp
    have h₁ : (0:ℚ) < p-1 := by linarith
    have h₂ : (0:ℚ) < p+1 := by linarith
    have hg : (g p:ℚ) = (p+1:ℚ)/2 := by
      have e : (2:ℚ)*g p = p+1 := by exact_mod_cast parity p hp
      linarith
    rw [hg, show (f p:ℚ) = p+1 by simp [f]]
    field_simp
    linarith
  linarith only [h,cmp]

end TerminalPrimeBound

#print axioms TerminalPrimeBound.bound
