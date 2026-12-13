import OMAStatements.S_oeis_a362559

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a362559.lean (via LTS Wiki)
-- Credit: Gus Wiseman for the conjecture, @rorcores for the statement,
-- and PR #10094 for the first Lean proof and complementary-weight identity.
-- Reflect the indices directly in the two sums. Every part then
-- carries the same total weight, independently of the ordering.
open OMA.S_oeis_a362559 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a362559.main := by
  rintro n y _ ⟨_, _, rfl⟩
  have hd : y.sum ∣ weightedSum y + weightedSum y.reverse := by
    refine ⟨y.length + 1, ?_⟩
    let e := Fin.revPerm.trans (finCongr y.length_reverse.symm)
    have total : ∑ i : Fin y.length, y[i.val] = y.sum := by
      rw [← List.sum_ofFn, List.ofFn_getElem (xs := y)]
    simp only [weightedSum, Fin.getElem_fin]
    rw [← Equiv.sum_comp e, ← sum_add_distrib, ← total, sum_mul]
    apply sum_congr rfl
    intro i _
    have h : y.reverse[(e i).val] = y[i.val] := by
      rw [List.getElem_reverse]
      congr 1
      change y.length - 1 - (y.length - (i.val + 1)) = i.val
      omega
    rw [h, ← Nat.add_mul, Nat.mul_comm]
    congr 1
    change i.val + 1 + (y.length - (i.val + 1) + 1) = _
    omega
  exact ⟨fun h => (Nat.dvd_add_right h).mp hd, fun h => (Nat.dvd_add_left h).mp hd⟩
