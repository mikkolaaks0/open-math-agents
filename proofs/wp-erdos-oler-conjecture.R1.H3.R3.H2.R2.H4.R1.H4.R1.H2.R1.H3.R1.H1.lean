import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1

-- Credit: @mikkolaaks0
-- A four-set containing the vertex of weight two must span at least four
-- edges. Among triangle-free four-vertex graphs this forces degree two
-- there. The six edge indicators suffice for this local calculation.

private def edge (b : Bool) : ℕ := if b then 1 else 0

set_option maxHeartbeats 500000 in
private theorem localDegree : ∀ u v w i j k : Bool,
    (u → i → v → False) → (u → j → w → False) →
    (v → k → w → False) → (i → k → j → False) →
    8 ≤ 2 * (edge u + edge v + edge w + edge i + edge j + edge k) →
    edge u + edge v + edge w = 2 := by
  intro u v w i j k
  cases u <;> cases v <;> cases w <;> cases i <;> cases j <;> cases k <;> simp [edge]

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  rintro ⟨x, A, sym, diag, tri, dens⟩
  have D (a b c : Fin 5) (hd : [x,a,b,c].Nodup) :
      edge (A x a) + edge (A x b) + edge (A x c) = 2 := by
    have H := dens _ hd
    refine localDegree _ _ _ (A a b) (A a c) (A b c)
      (by simpa only [sym b x] using tri x a b)
      (by simpa only [sym c x] using tri x a c)
      (by simpa only [sym c x] using tri x b c)
      (by simpa only [sym c a] using tri a b c) ?_
    simp at hd
    have ha : a ≠ x := by grind
    have hb : b ≠ x := by grind
    have hc : c ≠ x := by grind
    simp [ha, hb, hc, List.countP_cons, diag, sym a x, sym b x, sym c x,
      sym b a, sym c a, sym c b] at H
    unfold edge
    omega
  have choose : ∀ z : Fin 5, ∃ a b c d : Fin 5, [z,a,b,c,d].Nodup := by decide
  obtain ⟨a,b,c,d,hn⟩ := choose x
  simp at hn
  have := D a b c (by simp; grind)
  have := D a b d (by simp; grind)
  have := D a c d (by simp; grind)
  have := D b c d (by simp; grind)
  -- Each indicator occurs three times, whereas the four sums add to eight.
  omega
