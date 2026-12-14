import OMAReductions.R_mo_514297_R1
import Mathlib.Data.ZMod.Basic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/mo-514297.R1.H2.lean (via LTS Wiki)
-- Over the residue field the only triple satisfying the equation is the zero triple.
-- Lifting this fact to the naturals lets us descend by a common factor of five.
theorem OMA.solution : OMA.R_mo_514297_R1.H2 := by
  have zero : ∀ x y z : ZMod 5, x ^ 4 + y ^ 4 = 3 * z ^ 4 → x = 0 ∧ y = 0 ∧ z = 0 := by
    decide
  intro a b c
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    intro hc heq
    have hm := congrArg (Nat.cast : ℕ → ZMod 5) heq
    push_cast at hm
    have h := zero a b c hm
    simp only [ZMod.natCast_eq_zero_iff] at h
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ := h
    apply ih w (by omega) u v (by omega)
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 ^ 4 by decide)
    linear_combination heq
