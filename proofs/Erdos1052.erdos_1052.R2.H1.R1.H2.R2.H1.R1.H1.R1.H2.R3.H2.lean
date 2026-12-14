import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2.R3.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/reductions/Erdos1052.erdos_1052.R2.lean (via LTS Wiki)
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R3.H2 := by
  intro n hn
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  -- The product formula determines the total 2-adic valuation.
  have val := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1 (n.factorization 2)] at val
  have bound : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    rw [← val, ← Finset.filter_ne', Finset.card_filter]
    refine Finset.sum_le_sum fun p hp => ?_
    by_cases h : p ≠ 2
    · rw [if_pos h]
      have odd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h).pow
      exact Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp odd.one_add)
    rw [if_neg h]
    exact Nat.zero_le _
  -- In the odd case there could be at most one prime divisor.
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hz : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rw [Finset.erase_eq_of_notMem h2, hz] at bound
    have hself := prod_primeFactors_pow_self hpos.ne'
    have hlarge : n ≠ 1 := by
      rintro rfl
      simp at hprod
    have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1 < n))
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    rw [hp, Finset.prod_singleton] at hprod hself
    omega
  have hpow := Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h2mem)
  refine ⟨hpow, ?_⟩
  have odd : Odd (2 ^ n.factorization 2 + 1) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 hpow.ne')).add_one
  apply ((Nat.coprime_two_right.mpr odd).pow_right (n.factorization 2 + 1)).dvd_of_dvd_mul_left
  rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2), ← hprod,
    add_comm (2 ^ n.factorization 2)]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
