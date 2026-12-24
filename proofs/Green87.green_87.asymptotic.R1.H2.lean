import OMAReductions.R_Green87_green_87_asymptotic_R1

-- Credit: @mikkolaaks0
-- A limit of these proportions is at most one for every k.
-- Thus the second branch of this split cannot occur.
open Green87

theorem OMA.solution : OMA.R_Green87_green_87_asymptotic_R1.H2 := by
  intro p h hp
  have bound (k : ℕ) : p k ≤ 1 := by
    refine le_of_tendsto' (hp k) fun n => ?_
    unfold i
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finite.card_subtype_le _)) (Nat.cast_nonneg _)
  exact (h.not_ge (bound 0)).elim
