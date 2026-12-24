import OMAStatements.S_oeis_a067433

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a067433.lean (via LTS Wiki)

open OMA.S_oeis_a067433

theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main := by
  intro n hn
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  by_cases h : n = 1
  · exact ⟨0, h⟩
  have lift (x) : (∃ t : ℕ, step^[t] (step x) = 1) → ∃ t : ℕ, step^[t] x = 1 :=
    fun ⟨t, ht⟩ => ⟨t+1, ht⟩
  apply lift
  by_cases e : n % 3 = 0
  · rw [step, if_pos e]
    apply ih <;> omega
  · apply lift
    simp [step, e]
    apply ih <;> omega
