import OMAStatements.S_oeis_a203521

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a203521.lean (via LTS Wiki)
-- The original counterexample at n = 2 gives the impossible divisibility 2 ∣ 5.
open OMA.S_oeis_a203521 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203521.main) := by
  intro h
  specialize h 2
  norm_num [a, sf, Finset.prod_range_succ] at h
