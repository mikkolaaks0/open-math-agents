import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R1.H2.R2.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/reductions/Erdos1052.erdos_1052.R1.lean (via LTS Wiki)
open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R1_H2_R2.H1 := by
  intro n hn hnsq
  dsimp only
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  -- The product formula determines the total 2-adic valuation.
  have val := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1 (n.factorization 2)] at val
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hP : ∑ p ∈ P, (p + 1).factorization 2 =
        ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_congr rfl fun p hp => by
        rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm p]
    have split := Finset.sum_filter_add_sum_filter_not (n.primeFactors.erase 2)
      (fun p => n.factorization p = 1) (fun p => (1 + p ^ n.factorization p).factorization 2)
    simp only [← Finset.filter_ne', Finset.filter_filter] at split
    rw [hP, ← Nat.factorization_def n Nat.prime_two, ← val]
    -- Only the prime 2 is absent from both filters. Its summand is zero.
    refine split.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
    intro p hp hnot
    have h2 : p = 2 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
    subst p
    have ha := Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.factorization_eq_zero_of_not_dvd
      (even_iff_two_dvd.mpr (dvd_pow_self 2 ha.ne')).one_add.not_two_dvd_nat
  · -- A repeated prime of the odd part witnesses nonemptiness directly.
    rw [← Nat.factorization_def n Nat.prime_two] at hnsq
    have hd := Nat.ordProj_dvd n 2
    have hm := Nat.div_pos (Nat.le_of_dvd hpos hd) (by positivity)
    rw [Nat.squarefree_iff_factorization_le_one hm.ne'] at hnsq
    obtain ⟨p, hp⟩ := not_forall.mp hnsq
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_apply] at hp
    have h2 : p ≠ 2 := by rintro rfl; simp at hp
    rw [if_neg h2.symm] at hp
    refine Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, h2, by omega⟩⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  · intro p hp
    obtain ⟨hm, _, hne⟩ := Finset.mem_filter.mp hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
    omega
  · intro p hp
    obtain ⟨hm, h2, _⟩ := Finset.mem_filter.mp hp
    have odd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two h2).pow
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp odd.one_add)
