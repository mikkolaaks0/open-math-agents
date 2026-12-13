import OMAStatements.S_oeis_a274121

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a274121.lean (via LTS Wiki)
-- A finite collection of kth occurrences would bound the corresponding gaps.
open OMA.S_oeis_a274121 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274121.main := by
  rintro h (_ | k) hk
  · omega
  intro fin
  obtain ⟨B, bound⟩ := (fin.image gap).bddAbove
  have inf := h (2 * (B+1)) (by omega) (even_two.mul_right _)
  let i := Nat.nth (fun j => gap j = 2 * (B+1)) k
  have e : gap i = 2 * (B+1) := Nat.nth_mem_of_infinite inf k
  have hit : occurrence i = k+1 := by
    unfold occurrence
    rw [e]
    exact Nat.count_nth_succ_of_infinite inf k
  have : gap i ≤ B := bound ⟨i, hit, rfl⟩
  omega
