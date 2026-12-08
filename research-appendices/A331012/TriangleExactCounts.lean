import TriangleCutoff
import TriangleRecordTable

namespace TriangleRecords

private def row (A x u : ℕ) : ℕ :=
  if x * (x+2*u) ∣ A then
    let v := countTo A x u - 1
    if v < vCount x u ∧ gapArea x u v = A then 1 else 0
  else 0

private def exactCount (A : ℕ) : ℕ :=
  ((List.range 110).map fun i =>
    if i+1 ∣ A then ((List.range 300).map fun u => row A (i+1) u).sum
    else 0).sum

private theorem strict_area {x u : ℕ} (hx : 0 < x) : StrictMono (gapArea x u) := by
  intro a b hab
  unfold gapArea
  have hz : x+2*u+2*a < x+2*u+2*b := by omega
  have h₁ : x*(x+2*u)*(x+2*u+2*a) < x*(x+2*u)*(x+2*u+2*b) :=
    Nat.mul_lt_mul_of_pos_left hz (by positivity)
  calc
    _ < x*(x+2*u)*(x+2*u+2*b)*(3*x+4*u+2*a) :=
      Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem count_row (A i u : ℕ) :
    ((List.range (vCount (i+1) u)).map (gapArea (i+1) u)).count A = row A (i+1) u := by
  let x := i+1
  let l := (List.range (vCount x u)).map (gapArea x u)
  change l.count A = row A x u
  have hx : 0 < x := Nat.succ_pos i
  have hd : l.Nodup := List.nodup_range.map (strict_area hx).injective
  let w := countTo A x u-1
  have hm : A ∈ l ↔ x*(x+2*u) ∣ A ∧ w < vCount x u ∧ gapArea x u w = A := by
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := List.mem_map.mp h
      have hv' := List.mem_range.mp hv
      have hc := (lt_countTo_iff hx).mpr he.le
      have hh := strict_area (u := u) hx (Nat.lt_succ_self v)
      have hs : ¬ v+1 < countTo A x u := by
        intro hs
        exact hh.not_ge (((lt_countTo_iff hx).mp hs).trans he.ge)
      have hw : w = v := by dsimp [w]; omega
      refine ⟨?_,hw ▸ hv',hw ▸ he⟩
      rw [← he]
      refine ⟨(x+2*u+2*v)*(3*x+4*u+2*v), ?_⟩
      unfold gapArea
      ring
    · rintro ⟨_,hv,he⟩
      exact List.mem_map.mpr ⟨w,List.mem_range.mpr hv,he⟩
  by_cases h : A ∈ l
  · obtain ⟨h₁,h₂⟩ := hm.mp h
    rw [List.count_eq_one_of_mem hd h]
    simp only [row,if_pos h₁,if_pos h₂,w]
  · rw [List.count_eq_zero_of_not_mem h]
    have hn := hm.not.mp h
    by_cases h₁ : x*(x+2*u) ∣ A
    · have h₂ : ¬ (w < vCount x u ∧ gapArea x u w = A) := fun hh => hn ⟨h₁,hh⟩
      simp only [row,if_pos h₁,if_neg h₂,w]
    · simp only [row,if_neg h₁]

private theorem count_formula (A : ℕ) : areas.count A = exactCount A := by
  simp only [areas,List.count_flatMap,Function.comp_def,count_row,exactCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  split_ifs with h
  · rfl
  · have hn (u : ℕ) : ¬ (i+1)*(i+1+2*u) ∣ A :=
      fun hd => h (dvd_trans (dvd_mul_right (i+1) _) hd)
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
    exact if_neg (hn u)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem count_3 : exactCount 3 = 1 := by decide +kernel
private theorem count_63 : exactCount 63 = 2 := by decide +kernel
private theorem count_1575 : exactCount 1575 = 3 := by decide +kernel
private theorem count_5760 : exactCount 5760 = 4 := by decide +kernel
private theorem count_24255 : exactCount 24255 = 5 := by decide +kernel
private theorem count_51975 : exactCount 51975 = 6 := by decide +kernel
private theorem count_80640 : exactCount 80640 = 7 := by decide +kernel
private theorem count_172800 : exactCount 172800 = 8 := by decide +kernel
private theorem count_322560 : exactCount 322560 = 9 := by decide +kernel
private theorem count_403200 : exactCount 403200 = 11 := by decide +kernel
private theorem count_1209600 : exactCount 1209600 = 13 := by decide +kernel
private theorem count_2822400 : exactCount 2822400 = 15 := by decide +kernel
private theorem count_4435200 : exactCount 4435200 = 17 := by decide +kernel
private theorem count_8870400 : exactCount 8870400 = 19 := by decide +kernel
private theorem count_15523200 : exactCount 15523200 = 20 := by decide +kernel
private theorem count_17740800 : exactCount 17740800 = 26 := by decide +kernel
private theorem count_53222400 : exactCount 53222400 = 30 := by decide +kernel
private theorem count_125798400 : exactCount 125798400 = 34 := by decide +kernel
private theorem count_146764800 : exactCount 146764800 = 35 := by decide +kernel
private theorem count_226195200 : exactCount 226195200 = 42 := by decide +kernel
private theorem count_230630400 : exactCount 230630400 = 52 := by decide +kernel
private theorem count_372556800 : exactCount 372556800 = 55 := by decide +kernel

theorem record_exact (p : ℕ × ℕ) (hp : p ∈ recordTable) : areas.count p.1 = p.2 := by
  rw [count_formula]
  simp only [recordTable,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact count_3
  · exact count_63
  · exact count_1575
  · exact count_5760
  · exact count_24255
  · exact count_51975
  · exact count_80640
  · exact count_172800
  · exact count_322560
  · exact count_403200
  · exact count_1209600
  · exact count_2822400
  · exact count_4435200
  · exact count_8870400
  · exact count_15523200
  · exact count_17740800
  · exact count_53222400
  · exact count_125798400
  · exact count_146764800
  · exact count_226195200
  · exact count_230630400
  · exact count_372556800

end TriangleRecords
