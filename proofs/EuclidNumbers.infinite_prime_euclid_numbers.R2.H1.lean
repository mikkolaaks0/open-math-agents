import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/EuclidNumbers.infinite_prime_euclid_numbers.R2.H1.lean (via LTS Wiki)
-- Credit to @muhuuh for the original argument.
-- Every requested lower bound would also bound the cardinality of the whole finite set from below.
theorem OMA.solution : OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2.H1 := by
  intro h hf
  have bound (m : ℕ) := (h m).elim fun _ hm => hm.trans (Set.ncard_le_ncard Set.inter_subset_left hf)
  exact (Nat.not_succ_le_self _) (bound (_ + 1))
