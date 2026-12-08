import TriangleCodeDefs
import TriangleBijection

namespace TriangleRecords

private def encode (i u v : ℕ) : ℕ := (v*300+u)*110+i

private theorem decode_encode {i u : ℕ} (hi : i < 110) (hu : u < 300) (v : ℕ) :
    codeArea (encode i u v) = gapArea (i+1) u v := by
  unfold codeArea encode
  congr 1 <;> omega

private def domain : List ℕ :=
  (List.range 110).flatMap fun i => (List.range 300).flatMap fun u =>
    (List.range (countTo limit (i+1) u)).map (encode i u)

private theorem domain_length : domain.length = totalCount := by
  simp [domain, totalCount, List.length_flatMap]

private theorem mem_domain {c : ℕ} (hc : codeArea c ≤ limit) : c ∈ domain := by
  let i := c % 110
  let u := c / 110 % 300
  let v := c / (110*300)
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr (Nat.mod_lt _ (by decide)), List.mem_flatMap.mpr ?_⟩
  refine ⟨u, List.mem_range.mpr (Nat.mod_lt _ (by decide)), List.mem_map.mpr ?_⟩
  refine ⟨v, List.mem_range.mpr ((lt_countTo_iff (by omega)).mpr hc), ?_⟩
  dsimp [encode, i, u, v]
  omega

private theorem count_row {A i u : ℕ} (hi : i < 110) (hu : u < 300) (hA : A ≤ limit) :
    ((List.range (vCount (i+1) u)).map (gapArea (i+1) u)).count A ≤
    (((List.range (countTo limit (i+1) u)).map (encode i u)).map codeArea).count A := by
  have hg : StrictMono (gapArea (i+1) u) := by
    intro a b hab
    unfold gapArea
    gcongr
  have hn : ((List.range (vCount (i+1) u)).map (gapArea (i+1) u)).Nodup :=
    List.nodup_range.map hg.injective
  rw [hn.count]
  split_ifs with h
  · apply List.count_pos_iff.mpr
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    apply List.mem_map.mpr
    exact ⟨encode i u v, List.mem_map.mpr ⟨v, List.mem_range.mpr
      ((lt_countTo_iff (by omega)).mpr hA), rfl⟩, decode_encode hi hu v⟩
  · exact Nat.zero_le _

theorem domain_complete (codes : List ℕ) (hn : codes.Nodup) (hb : ∀ c ∈ codes, codeArea c ≤ limit)
    (hcard : codes.length = totalCount) {A : ℕ} (hA : A ≤ limit) :
    areas.count A ≤ (codes.map codeArea).count A := by
  have hsub : codes ⊆ domain := fun c hc => mem_domain (hb c hc)
  obtain ⟨l, hl, hs⟩ := List.subperm_iff.mp (hn.subperm hsub)
  have hl' : codes = l := hs.eq_of_length (hcard.trans (domain_length.symm.trans hl.length_eq.symm))
  have hperm : codes.Perm domain := hl' ▸ hl
  rw [(hperm.map codeArea).count_eq A]
  unfold areas domain
  simp only [List.map_flatMap, List.count_flatMap, Function.comp_def]
  apply List.sum_le_sum
  intro i hi
  apply List.sum_le_sum
  intro u hu
  exact count_row (List.mem_range.mp hi) (List.mem_range.mp hu) hA

end TriangleRecords
