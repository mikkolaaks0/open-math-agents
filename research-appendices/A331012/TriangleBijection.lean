import TriangleAreas

namespace TriangleRecords

open OMA.S_oeis_a331012

private def pairs {α β : Type} (xs : List α) (f : α → List β) : List (α×β) :=
  xs.flatMap fun a => (f a).map (Prod.mk a)

private theorem mem_pairs {α β : Type} {xs : List α} {f : α → List β} {a : α} {b : β} :
    (a,b) ∈ pairs xs f ↔ a ∈ xs ∧ b ∈ f a := by
  simp [pairs]

private theorem distinct_pairs {α β : Type} {xs : List α} (h : xs.Nodup)
    (f : α → List β) (hf : ∀ a, (f a).Nodup) : (pairs xs f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => (hf a).map (fun _ _ e => congrArg Prod.snd e), ?_⟩
  apply h.imp
  intro a b hab t ht ht'
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨v,_,he⟩ := List.mem_map.mp ht'
  exact hab (congrArg Prod.fst he.symm)

private def indices : List (ℕ × ℕ × ℕ) :=
  pairs (List.range 110) fun i => pairs (List.range 300) fun u => List.range (vCount (i+1) u)

private def areaAt (t : ℕ × ℕ × ℕ) : ℕ := gapArea (t.1+1) t.2.1 t.2.2

private theorem area_list : areas = indices.map areaAt := by
  simp [areas, indices, pairs, List.map_flatMap, List.map_map, Function.comp_def, areaAt]

private theorem index_mem {i u v : ℕ} : (i,u,v) ∈ indices ↔
    i < 110 ∧ u < 300 ∧ v < vCount (i+1) u := by
  simp only [indices, mem_pairs, List.mem_range]

private theorem index_nodup : indices.Nodup :=
  distinct_pairs List.nodup_range _ fun _ => distinct_pairs List.nodup_range _ fun _ => List.nodup_range

private def side (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let x := t.1+1
  let u := t.2.1
  let v := t.2.2
  (x+u, x+u+v, x+2*u+v)

private def idx (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  (i+j-k-1, k-j, j-i)

private theorem idx_side (t : ℕ × ℕ × ℕ) : idx (side t) = t := by
  rcases t with ⟨i,u,v⟩
  simp [idx,side,Prod.ext_iff]
  omega

private theorem side_idx (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (htri : k < i + j) :
    side (idx (i,j,k)) = (i,j,k) := by
  simp [idx,side,Prod.ext_iff]
  omega

private def heron (t : ℕ × ℕ × ℕ) : ℤ :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  ((i+j+k:ℕ):ℤ)*(-(i:ℤ)+j+k)*((i:ℤ)-j+k)*((i:ℤ)+j-k)

private theorem heron_side (t : ℕ × ℕ × ℕ) : heron (side t) = (areaAt t : ℤ) := by
  rcases t with ⟨i,u,v⟩
  dsimp [heron,side,areaAt,gapArea]
  ring

private theorem index_bounds {i u v : ℕ} (h : gapArea (i+1) u v ≤ limit) :
    (i,u,v) ∈ indices := by
  apply index_mem.mpr
  have hx : i < 110 := by
    by_contra! hi
    have h' : 111*111*111*333 ≤ gapArea (i+1) u v := by
      unfold gapArea
      gcongr <;> omega
    unfold limit at h
    omega
  have hu : u < 300 := by
    by_contra! huv
    have h' : 1*600*600*1200 ≤ gapArea (i+1) u v := by
      unfold gapArea
      gcongr <;> omega
    unfold limit at h
    omega
  refine ⟨hx,hu,?_⟩
  let x := i+1
  let y := x+2*u
  let z := y+2*v
  have hxy : 0 < x*y := by dsimp [x,y]; positivity
  have hz : z ≤ (limit / (x*y)).sqrt := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hxy).mpr
    calc
      z*z*(x*y) = x*y*z*z := by ring
      _ ≤ gapArea (i+1) u v := by
        change x*y*z*z ≤ x*y*z*(3*x+4*u+2*v)
        gcongr
        dsimp [z,y]
        omega
      _ ≤ _ := h
  change v < ((limit / (x*y)).sqrt - y)/2 + 1
  dsimp [z] at hz
  omega

theorem v_lt_vCount {x u v : ℕ} (hx : 0 < x) (h : gapArea x u v ≤ limit) :
    v < vCount x u := by
  cases x with
  | zero => omega
  | succ i => exact (index_mem.mp (index_bounds h)).2.2

private def triangles (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 A ×ˢ Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1+t.2.1 ∧ heron t = A)

private theorem triangle_mem {A i j k : ℕ} : (i,j,k) ∈ triangles A ↔
    1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ A ∧ k < i+j ∧ heron (i,j,k) = A := by
  simp only [triangles,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  omega

private theorem side_ok {A : ℕ} {t : ℕ × ℕ × ℕ} (ht : areaAt t = A) :
    side t ∈ triangles A := by
  rcases t with ⟨i,u,v⟩
  let x := i+1
  have hb : x+2*u+v ≤ gapArea x u v := by
    calc
      x+2*u+v ≤ 3*x+4*u+2*v := by omega
      _ = 1*(3*x+4*u+2*v) := by omega
      _ ≤ _ := by
        unfold gapArea
        apply Nat.mul_le_mul_right
        dsimp [x]
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : heron (side (i,u,v)) = (A:ℤ) := (heron_side _).trans (by rw [ht])
  apply triangle_mem.mpr
  refine ⟨?_,?_,?_,?_,?_,hs⟩ <;> dsimp [side]
  · omega
  · omega
  · omega
  · exact hb.trans_eq ht
  · omega

private def fiber (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (indices.filter (fun t => areaAt t == A)).toFinset

private theorem mem_fiber {t : ℕ × ℕ × ℕ} {A : ℕ} :
    t ∈ fiber A ↔ t ∈ indices ∧ areaAt t = A := by
  simp [fiber]

theorem f_eq_count {A : ℕ} (hA : A ≤ limit) :
    f A = areas.count A := by
  have hcard : (triangles A).card = (fiber A).card := by
    apply Finset.card_bij' (fun t _ => idx t) (fun t _ => side t)
    · rintro ⟨i,j,k⟩ ht
      obtain ⟨_,hij,hjk,_,htri,hh⟩ := triangle_mem.mp ht
      have hs := side_idx i j k hij hjk htri
      have harea : areaAt (idx (i,j,k)) = A := by
        exact_mod_cast (heron_side _).symm.trans ((congrArg heron hs).trans hh)
      exact mem_fiber.mpr ⟨index_bounds (harea.trans_le hA),harea⟩
    · exact fun _ ht => side_ok (mem_fiber.mp ht).2
    · rintro ⟨i,j,k⟩ ht
      obtain ⟨_,hij,hjk,_,htri,_⟩ := triangle_mem.mp ht
      exact side_idx _ _ _ hij hjk htri
    · exact fun t _ => idx_side t
  change (triangles A).card = _
  rw [hcard, area_list, List.count_eq_length_filter, List.filter_map, List.length_map]
  exact List.toFinset_card_of_nodup (index_nodup.filter _)

end TriangleRecords
