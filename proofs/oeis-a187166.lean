import OMAStatements.S_oeis_a187166

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a187166.lean (via LTS Wiki)

open OMA.S_oeis_a187166

theorem T (L : List Profile) (m : ℕ) (hm : 4 ≤ m)
    (h : L.all fun w => w.2.1 ≤ 4 ∧ w.2.2.1 ≤ 4 ∧ w.2.2.2 ≤ 4) :
    (L.map (placed (m + 4))).sum = 4 * (L.map (placed (m + 3))).sum -
      6 * (L.map (placed (m + 2))).sum + 4 * (L.map (placed (m + 1))).sum -
      (L.map (placed m)).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, placed, Nat.sub_add_comm (h.1.1.trans hm),
      Nat.sub_add_comm (h.1.2.1.trans hm), Nat.sub_add_comm (h.1.2.2.trans hm)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a187166.main := by
  have R (k : ℕ) := T shapes (k + 4) (by omega) (by decide +kernel)
  refine ⟨fun n => ?_, R⟩
  rcases lt_or_ge n 8 with h | h
  · interval_cases n <;> decide +kernel
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := R k
    simp [lag, numerator, OMA.S_oeis_a187166.sequence]
    linarith
