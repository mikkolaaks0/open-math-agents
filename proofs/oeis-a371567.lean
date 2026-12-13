import OMAStatements.S_oeis_a371567

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a371567.lean (via LTS Wiki)
-- Credit: @oceancheol for the weighted Dyck path argument, @kristianstoyl
-- for the statement. A down-step allows the next up-step at any lower height.
open OMA.S_oeis_a371567 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a371567.main := by
  have up (n k : ℕ) : table n k = walk n (k + 1) true := by
    induction n generalizing k with
    | zero =>
      have z (h) : walk 0 h false = 1 := by induction h <;> simp [walk, *]
      simp [table, walk, z]
    | succ n ih =>
      have down (h) : walk (n + 1) h false = ∑ j ∈ range (h + 1), table n j := by
        induction h with
        | zero => simp [walk, ih]
        | succ h H =>
          rw [walk, H, sum_range_succ (n := h + 1), ih (h + 1)]
          simp
          exact add_comm _ _
      simp [table, walk, down, ih]
  intro n
  rw [a, walk, up]
