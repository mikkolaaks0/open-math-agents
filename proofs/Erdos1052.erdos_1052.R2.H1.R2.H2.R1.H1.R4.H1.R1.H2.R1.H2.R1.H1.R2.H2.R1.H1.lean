import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/Erdos1052.erdos_1052.R2.lean (via LTS Wiki)
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro n hn q _ hq
  obtain ⟨pos, prod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod pos.ne'] at prod
  have nz : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ≠ 0 := fun _ _ => by omega
  have eq := congrArg (fun m : ℕ => m.factorization q) prod
  have htwo : (2 : ℕ).factorization q = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg hq.symm]
  rw [Nat.factorization_prod nz, Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) pos.ne', Finsupp.add_apply,
    htwo, zero_add] at eq
  exact eq.symm.trans (Finset.sum_congr rfl fun r _ => by rw [add_comm 1])
