import OMAStatements.S_oeis_a260407

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a260407.lean#L3-L11 (via LTS Wiki)
-- Exchange the two exponents and use x − 1 ∣ x^k − 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a260407.main := by
  intro n _
  constructor
  · intro h k _
    rw [pow_right_comm]
    exact h.trans (Nat.sub_one_dvd_pow_sub_one _ k)
  · intro h
    simpa using h 1 le_rfl
