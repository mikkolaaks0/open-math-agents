import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R1.H2.R4.H2.lean (via LTS Wiki)

/-
Erdos 142, step lower.R1.H2.R3.H1.R3.H2.R1.H2.R4.H2 (reduction by @drdedge): for k >= 3 and S in
[1, M], if twice the number of pairs (a, d), 1 <= d <= M, with a + i d in S for all i < k - 1 is
at most |S|, then |S| <= 2 r_(k-1)(M). A deletion argument.

Proof. Delete from S the first term a of every such pair. What remains has no (k-1)-term
progression of positive step (its first term would have been deleted), so it has at most
r_(k-1)(M) elements (`le_r`), and at most as many elements were deleted as there are pairs
(`delk`). So |S| <= r_(k-1)(M) + |S|/2.

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) was previously
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is from the credited source.
`le_r` is from the same author’s filing for step lower.R1.H2.R3.H1.R3.H1.R3.H2.R4.H1.
-/
section
namespace xl
open Erdos142 Finset
/-- Use the image of the index interval directly. Positive steps give an
injective map, while a zero step gives a subsingleton. -/
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd terms
    have j : Function.Injective (fun i : ℕ => a + i * d) :=
      fun _ _ e => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
    have hl : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k from hk)
    refine hl.not_ge (h ((fun i : ℕ => a + i * d) '' Set.Iio k) ?_ ⟨a, d, ?_, ?_⟩)
    · rintro _ ⟨i, hi, rfl⟩
      exact terms i hi
    · exact (j.encard_image _).trans (by simp [Set.encard])
    · ext; simp [smul_eq_mul]
  · rintro h t ht ⟨a, d, hc, he⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [← hc]
      change t.encard ≤ 1
      refine Set.encard_le_one_iff.mpr ?_
      rw [he]
      rintro _ _ ⟨i, _, rfl⟩ ⟨j, _, rfl⟩
      simp
    · exact (h a d hd fun i hi => ht (he.ge ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩)).elim
end xl
end

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- Deleting the first term of every j-term progression leaves a j-progression-free set. -/
theorem delk (j M : ℕ) (hj : 2 ≤ j) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M) :
    S.card ≤ r j M + ((Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < j → p.1 + i * p.2 ∈ S)).card := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ), T = (Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter
      (fun p => ∀ i : ℕ, i < j → p.1 + i * p.2 ∈ S) := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℕ, S' = S \ T.image Prod.fst := ⟨_, rfl⟩
  have hsub : S' ⊆ S := by
    rw [hS']
    exact Finset.sdiff_subset
  have hfree : (S' : Set ℕ).IsAPOfLengthFree ((j : ℕ) : ℕ∞) := by
    rw [xl.Dp hj]
    intro a d hd hall
    have h0 : a ∈ S' := by
      have h := Finset.mem_coe.mp (hall 0 (by omega))
      have e : a + 0 * d = a := by omega
      rw [e] at h
      exact h
    have h1 : a + d ∈ S' := by
      have h := Finset.mem_coe.mp (hall 1 (by omega))
      have e : a + 1 * d = a + d := by omega
      rw [e] at h
      exact h
    have ha := Finset.mem_Icc.mp (hS (hsub h0))
    have hb := Finset.mem_Icc.mp (hS (hsub h1))
    have hin : (a, d) ∈ T := by
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, ?_⟩
      intro i hi
      exact hsub (Finset.mem_coe.mp (hall i hi))
    have hmem : a ∈ T.image Prod.fst := Finset.mem_image.mpr ⟨(a, d), hin, rfl⟩
    rw [hS'] at h0
    exact (Finset.mem_sdiff.mp h0).2 hmem
  have h1 := le_r j M S' (hsub.trans hS) hfree
  have h2 : S.card ≤ S'.card + (T.image Prod.fst).card := by
    rw [hS']
    exact Finset.card_le_card_sdiff_add_card
  have h3 : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
  omega

end OMADel

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4.H2 := by
  intro k M S hk hS hT
  have h := OMADel.delk (k - 1) M (by omega) S hS
  omega
