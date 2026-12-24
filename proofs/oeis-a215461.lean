import OMAStatements.S_oeis_a215461

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a215461.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a215461.main := by
  intro n h
  refine ⟨2*(n%3)+3,3*(2*(n/3)-1),⟨n%3+1,?_⟩,
    ⟨3*(n/3)-2,?_⟩,?_,Nat.not_prime_mul (?_) (?_),?_⟩ <;> try omega
  have : n%3 < 3 := by omega
  interval_cases n%3 <;> decide
