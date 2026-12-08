import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R1

-- Credit: @mikkolaaks0

open OMA.S_opg_decomposing_an_even_tournament_in_directed_paths

private def vertexAt {V : Type} (l : List V) (hl : 2 ≤ l.length)
    (i : Fin (l.length - 1 + 1)) : V := l[i.val]'(by have := i.isLt; omega)

private theorem arc_iff {V : Type} (l : List V) (hl : 2 ≤ l.length) (u v : V) :
    OnPath (vertexAt l hl) u v ↔ (u,v) ∈ l.zip l.tail := by
  constructor
  · rintro ⟨i, rfl, rfl⟩
    have hi := i.isLt
    have hzip : i.val < (l.zip l.tail).length := by
      simp only [List.length_zip, List.length_tail]; omega
    exact List.mem_iff_getElem.mpr ⟨i.val, hzip, by simp [vertexAt]⟩
  · intro hm
    obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp hm
    have hi' : i < l.length - 1 := by
      simp only [List.length_zip, List.length_tail] at hi; omega
    refine ⟨⟨i,hi'⟩, ?_, ?_⟩
    · simpa [vertexAt] using congrArg Prod.fst hpair
    · simpa [vertexAt] using congrArg Prod.snd hpair

theorem OMA.solution : OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1.H2 := by
  intro V _ _ D _ L hn hp hu hc
  rw [← hc]
  let lengthOf (j : Fin L.length) := (L.get j).length - 1
  have hlen (j : Fin L.length) : 2 ≤ (L.get j).length := (hp _ (L.get_mem j)).1
  let path (j : Fin L.length) : Fin (lengthOf j + 1) → V := vertexAt (L.get j) (hlen j)
  refine ⟨lengthOf, path, ?_, ?_⟩
  · intro j
    have h := hp _ (L.get_mem j)
    have lower : 1 ≤ (L.get j).length - 1 := by have := hlen j; omega
    refine ⟨lower, ?_, ?_⟩
    · intro a b hab
      apply Fin.ext
      exact h.2.1.getElem_inj_iff.mp hab
    · intro i
      apply h.2.2 (path j i.castSucc, path j i.succ)
      exact (arc_iff _ (hlen j) _ _).mp ⟨i,rfl,rfl⟩
  · intro u v huv
    obtain ⟨l, ⟨hl, ha⟩, unique⟩ := hu u v huv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hl
    refine ⟨j, (arc_iff _ (hlen j) _ _).mpr ha, ?_⟩
    intro j' hj'
    exact hn.injective_get (unique _ ⟨L.get_mem j', (arc_iff _ (hlen j') _ _).mp hj'⟩)
