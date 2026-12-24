import OMAStatements.S_oeis_a140427

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a140427.lean (via LTS Wiki)

open OMA.S_oeis_a140427 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a140427.main := ⟨23, by decide +kernel, fun n => by
  induction n using kappa.induct <;> try decide +kernel
  rename_i n ih
  change _ = (range (n+8)).sum _
  rw [kappa, ih, Nat.add_comm n 8, sum_range_add, show ∑ i ∈ range 8, digit 23 i = 4 by decide]
  simp [digit, Nat.add_mod, add_comm]⟩
