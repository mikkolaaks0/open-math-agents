import OMAStatements.S_oeis_a245691

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a245691.lean (via LTS Wiki)

open OMA.S_oeis_a245691 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245691.main := by
  intro n hn k
  have t (j : ℕ) : let x := step^[j] (3*n); 1 < x ∧ (if x % 3 = 0 then collatz (x/3) else x) = collatz^[j+1] n := by
    dsimp only
    induction j with
    | zero => simp [collatz]; omega
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
      have := ih.1
      generalize step^[j] (3 * n) = x at *
      unfold step collatz; split_ifs <;> omega
  refine iff_of_eq (congrArg (fun s => IsLeast s k) ?_)
  ext (_ | j)
  · simp; omega
  · simp only [Set.mem_setOf_eq, T, ← (t j).2]
    have := (t j).1
    generalize step^[j] (3 * n) = x at *
    unfold collatz; split_ifs <;> omega
