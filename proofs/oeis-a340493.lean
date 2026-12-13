import OMAStatements.S_oeis_a340493

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a340493.lean (via LTS Wiki)
open OMA.S_oeis_a340493 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  rintro (_ | n) hn
  · omega
  let f (p : Nat.Partition n) : Nat.Partition (n + 1) :=
    ⟨1 ::ₘ p.parts, fun {_} h => (Multiset.mem_cons.mp h).elim (by omega) p.parts_pos,
      by simp [p.parts_sum, add_comm]⟩
  have hf : Function.Injective f := fun _ _ h =>
    Nat.Partition.ext ((Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts h))
  rw [OMA.S_oeis_a340493.sequence, sectionCells, Nat.succ_sub_one, card_sdiff_of_subset]
  · simp [cumulative, table]
  exact product_subset_product (range_subset_range.mpr (Fintype.card_le_of_injective f hf))
    (range_subset_range.mpr (by simp [columnCount, sum_range_succ]))
