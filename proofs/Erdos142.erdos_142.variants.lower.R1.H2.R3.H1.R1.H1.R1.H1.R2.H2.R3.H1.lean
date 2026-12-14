import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H2.R3.H1.lean (via LTS Wiki)

/-!
# A set with no k-term progression in [1, M] has at most r_k(M) elements

Step H1 of reduction R1.H2.R3.H1.R1.H1.R1.H1.R2.H2.R3 of Erdős 142 (reduction by @SSmurf): for k ≥
2, every S ⊆ [1, M] containing no a + i d, i < k, with d > 0 has |S| ≤ r_k(M). This unfolds the
definition of r_k.

Proof. S is progression-free in the sense of the definition of r_k (lemma xl.Dp), and r_k(M) is
the supremum of the sizes of such subsets of [1, M], a set of numbers bounded by M (lemma le_r).
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) was previously taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). The lemma le_r after it is from the same author’s earlier filings.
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

end OMADel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3.H1 := by
  intro k M hk S hS hno
  exact OMADel.le_r k M S hS ((xl.Dp hk _).2
    (fun a d hd hall => hno ⟨a, d, hd, fun i hi => Finset.mem_coe.mp (hall i hi)⟩))
