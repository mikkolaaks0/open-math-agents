import OMAStatements.S_oeis_a203159
import Mathlib

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a203159.lean (via LTS Wiki)

open OMA.S_oeis_a203159 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203159.main := fun
  | m + 3, _ => by simp [a, products]; ring
