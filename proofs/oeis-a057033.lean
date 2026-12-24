import OMAStatements.S_oeis_a057033

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a057033.lean (via LTS Wiki)

open OMA.S_oeis_a057033

lemma shift (r i) : afterStages 1 r (i+1) = afterStages 0 r i + 1 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [afterStages, afterStages, ← ih]
    congr 1
    simp only [sourcePosition, Nat.add_zero, Nat.add_sub_add_right]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a057033.main := by
  rintro (_|k) h
  · omega
  change _ = afterStages 1 (k+2) (k+1) - 1
  rw [afterStages, sourcePosition, if_pos (by omega), shift, Nat.add_sub_cancel]
  rfl
