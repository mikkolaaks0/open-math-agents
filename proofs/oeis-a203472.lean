import OMAStatements.S_oeis_a203472
import Mathlib.Data.Nat.Factorial.BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a203472.lean (via LTS Wiki)
-- Index both products from zero. Row k consists of k consecutive integers.
open Finset OMA.S_oeis_a203472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203472.main := by
  intro n hn
  rw [← Nat.prod_range_succ_factorial, Nat.sub_add_cancel hn, a, ← Ico_add_one_right_eq_Icc,
    prod_Ico_eq_prod_range, show n + 2 + 1 - 3 = n by omega]
  refine prod_dvd_prod_of_dvd _ _ fun k _ => ?_
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  convert Nat.factorial_dvd_ascFactorial (k + 6) k using 1 <;> try rfl
  rw [Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl fun i _ => by omega
