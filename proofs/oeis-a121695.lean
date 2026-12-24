import OMAStatements.S_oeis_a121695
import Mathlib

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a121695.lean (via LTS Wiki)

open OMA.S_oeis_a121695 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121695.main := by
  have S (i : ℕ) : a (2*i+1) + a (2*i+2) = (2*i).factorial * ((2*i+1)*(i+1)) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      simp [a, mul_add, add_assoc, Nat.factorial_succ, Nat.mul_add_div] at ih ⊢
      linear_combination ih
  refine fun | k + 5, _ => ?_
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp [b, a, add_assoc, Nat.factorial_succ, Nat.mul_add_div]
  · linear_combination (8*i^2+26*i+20:ℤ) * S i
  · linear_combination (8*i^2+34*i+35:ℤ) * S i
