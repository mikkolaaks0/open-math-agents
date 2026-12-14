import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R3.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/reductions/Erdos1052.erdos_1052.R2.lean (via LTS Wiki)
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R3.H3 := by
  intro n hn
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  -- The product formula determines the total 2-adic valuation.
  have val := congrArg (fun m : ℕ => m.factorization 2) hprod
  have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm 1 (n.factorization 2)] at val
  -- Each odd prime contributes at least one, or two in the indicated residue class.
  rw [← val, ← Finset.filter_ne', Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases h : p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3
  · rw [if_pos h, if_pos h.1, h.2.1, pow_one]
    have h4 : 2 ^ 2 ∣ 1 + p := Nat.dvd_of_mod_eq_zero (by have := h.2.2; omega)
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + p ≠ 0)).mp h4
  rw [if_neg h, zero_add]
  by_cases h2 : p ≠ 2
  · rw [if_pos h2]
    have odd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2).pow
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (even_iff_two_dvd.mp odd.one_add)
  rw [if_neg h2]
  exact Nat.zero_le _
