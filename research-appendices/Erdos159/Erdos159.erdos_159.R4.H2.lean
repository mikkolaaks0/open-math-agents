import OMAReductions.R_Erdos159_erdos_159_R4

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4.H2 := by
  let R (n : ℕ) : ℝ := SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
    (SimpleGraph.completeGraph (Fin n))
  refine ⟨max 0 (max (R 1) (max (R 2) (R 3))), le_max_left .., ?_⟩
  intro n hn hu
  change R n ≤ _
  apply le_trans _ (le_max_right ..)
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · exact le_max_left ..
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)
