import OMAStatements.S_oeis_a112000

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a112000.lean (via LTS Wiki)

open OMA.S_oeis_a112000

theorem e0 (m : ℕ) : T (m + 2) 0 = -(2 * ((m : ℤ) + 2) - 1) * T (m + 1) 0 := rfl

theorem L1 (m : ℕ) : 3 * T (m + 1) 1 = 2 * (m : ℤ) * T (m + 1) 0 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [T, T, if_neg (by omega)]
    push_cast
    linear_combination -(2 * j + 2) * ih

theorem L2 (m : ℕ) :
    9 * T (m + 2) 2 = -((m : ℤ) + 1) * (m : ℤ) * (4 * (m : ℤ) + 5) * T (m + 1) 0 := by
  induction m with
  | zero => rfl
  | succ j ih =>
    have l1 := L1 (j + 1)
    rw [T, T, if_neg (by omega)]
    push_cast at l1 ⊢
    linear_combination -(2 * j + 3) * (ih + 3 * l1 + 6 * (j + 1) * e0 j)

theorem OMA.solution : type_of% @OMA.S_oeis_a112000.main := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have x := L2 (j+2)
  have y := L2 (j+1)
  have z := e0 (j+1)
  unfold a
  qify at x y z
  push_cast at x y z ⊢
  linear_combination 1 / 18 * ((j + 1) * (4 * j + 9) * x
    + (2 * j + 5) * (j + 3) * (4 * j + 13) * y
    - (j + 1) * (4 * j + 9) * (j + 3) * (j + 2) * (4 * j + 13) * z)
