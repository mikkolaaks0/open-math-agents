import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/proofs/Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R4.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/Erdos396.erdos_396.R2.lean (via LTS Wiki)
open Finset OMA.R_Erdos396_erdos_396_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4.H2 := by
  intro B Y T hB
  have bound : ∑ p ∈ Ioc B Y, (T / p ^ 2 + 1) ≤ T / B + (Y - B) := by
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
    simpa only [add_right_comm B 1] using
      (Nat.le_add_right _ _).trans (telescoping_count T B (Y-B) hB)
  refine le_trans ?_ (Nat.mul_le_mul_left ((Y+1)/2) bound)
  rw [mul_sum]
  refine le_trans (b := ∑ p ∈ (Ioc B Y).filter Nat.Prime,
      ((Y+1)/2) * (T / p ^ 2 + 1)) (sum_le_sum fun p hp => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.add_le_add_right
    (mem_Ioc.mp (mem_filter.mp hp).1).2 1))
