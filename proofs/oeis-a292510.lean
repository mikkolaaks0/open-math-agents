import OMAStatements.S_oeis_a292510

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a292510.lean#L7-L7 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a292510.lean#L8-L8 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a292510.lean#L11-L14 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a292510.lean#L16-L22 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a292510.lean#L24-L41 (via LTS Wiki)
-- Seiichi Manyama’s A292510. The seven-term split is in the OEIS entry.
-- First formal proof in PR #15450, earlier shortening in PR #32372.
open Finset OMA.S_oeis_a292510

private def slope (S : Finset ℕ) := ∑ i ∈ S, i.choose 2
private def base (S : Finset ℕ) := 4 * slope S + ∑ i ∈ S, i

-- At n = 6 the larger side also has at least as large a slope.
private theorem ordered : ∀ k ∈ Icc 1 6, ∀ A ∈ (Icc 1 k).powerset,
    let B := Icc 1 k \ A
    (base A < base B ∧ slope A ≤ slope B) ∨
    (base B < base A ∧ slope B ≤ slope A) := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a292510.main := by
  intro n hn
  unfold a
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, {1,2,4,7}, by decide, ?_⟩
    rw [show Icc 1 7 \ {1,2,4,7} = ({3,5,6} : Finset ℕ) by decide]
    simp [p, Nat.choose]
    ring
  · rintro k ⟨hk,A,hA,eq⟩
    by_contra! h
    have q := ordered k (mem_Icc.mpr ⟨hk, by omega⟩) A (mem_powerset.mpr hA)
    simp only [base, slope] at q
    simp only [p, sum_add_distrib, ← mul_sum, show n-2 = 4+(n-6) by omega, add_mul] at eq
    rcases q with ⟨_,hs⟩ | ⟨_,hs⟩ <;> have := Nat.mul_le_mul_left (n-6) hs <;> omega
