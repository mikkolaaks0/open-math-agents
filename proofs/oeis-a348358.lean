import OMAStatements.S_oeis_a348358

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a348358.lean#L9-L12 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a348358.lean#L15-L20 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a348358.lean#L24-L31 (via LTS Wiki)
-- OEIS A348358. Statement credit: @avivorly.
-- In base b = (p−3)/2 the two prime digits are 2 and 3.
theorem OMA.solution : type_of% @OMA.S_oeis_a348358.main := by
  intro p hp h7
  have := hp.eq_two_or_odd
  have h9 : p ≠ 9 := by rintro rfl; exact absurd hp (by decide)
  let b := (p - 3) / 2
  have e : p = 3 + b * 2 := by dsimp [b]; omega
  refine ⟨b, by omega, [[3], [2]], ?_, ?_⟩
  · change [3, 2] = Nat.digits b p
    rw [e, Nat.digits_add b (by omega) 3 2 (by omega) (by decide),
      Nat.digits_of_lt b 2 (by decide) (by omega)]
  · simp [Nat.ofDigits_singleton, Nat.prime_two, Nat.prime_three] <;> omega
