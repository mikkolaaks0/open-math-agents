import OMAStatements.S_oeis_a007062

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a007062.lean (via LTS Wiki)

open OMA.S_oeis_a007062

-- By induction on m: PSA m (i + 1) = PSB m i + 1 for i >= 1, since P(m) of A007062 is P(m) of A057030 shifted by one.
lemma s : ∀ m i, 1 ≤ i → PSA m (i + 1) = PSB m i + 1
  | 0, _, _ | 1, _, _ => rfl
  | m + 2, i, hi => by
    simp [PSA,PSB,PA,PB,Nat.sub_sub, ← add_assoc]
    split_ifs <;> rw [← s] <;> grind

theorem OMA.solution : type_of% @OMA.S_oeis_a007062.main :=
  ⟨rfl, fun | k + 2, _ => by simp [a007062, a057030, PSA, PA, s]⟩
