import OMAStatements.S_oeis_a273871

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a273871.lean (via LTS Wiki)
-- The second modulus is the Fermat number F_(m+1), one factor of F_(2^m+1) - 2.
open Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a273871.main := by
  refine ⟨fun p => ⟨fun ⟨hp,d⟩ => ⟨hp, fun k =>
    pow_right_comm 4 _ k ▸ d.trans (Nat.sub_one_dvd_pow_sub_one _ k)⟩,
    fun ⟨hp,d⟩ => ⟨hp, pow_one 4 ▸ d 1⟩⟩, fun m hm => ⟨hm, ?_⟩⟩
  rw [← fermatNumber_succ]
  have d := dvd_prod_of_mem fermatNumber
    (mem_range.mpr (succ_lt_succ (m.lt_two_pow_self)))
  rw [prod_fermatNumber] at d
  unfold fermatNumber at d ⊢
  rw [pow_succ' 2 (2 ^ m), pow_mul] at d
  rw [Nat.add_sub_cancel]
  exact d
