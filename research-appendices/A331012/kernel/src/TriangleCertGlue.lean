import TriangleCodeDefs
import TriangleRecordTable

namespace TriangleRecords

def WitnessBin (lo hi n : ℕ) : Prop :=
  ∃ codes : List ℕ, codes.length=n ∧ codes.Nodup ∧
    (∀ c∈codes, lo < codeArea c ∧ codeArea c ≤hi) ∧
    (∀ A, (codes.map codeArea).count A ≤ recordCap A)

private theorem fold_max_le (xs : List ℕ) (s b : ℕ) :
    xs.foldl max s ≤ b ↔ s ≤ b ∧ ∀ v ∈ xs, v ≤ b := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,max_le_iff,List.mem_cons,forall_eq_or_imp]
    tauto

theorem recordCap_mono : Monotone recordCap := by
  intro a b hab
  unfold recordCap
  apply (fold_max_le _ _ _).mpr
  refine ⟨Nat.zero_le _,?_⟩
  intro v hv
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
  have h' := List.mem_filter.mp hp
  have hh : p.1 ≤ b := (of_decide_eq_true h'.2).trans hab
  have hh' : p ∈ recordTable.filter fun p => decide (p.1 ≤ b) :=
    List.mem_filter.mpr ⟨h'.1,decide_eq_true hh⟩
  exact ((fold_max_le _ _ _).mp (le_refl _)).2 _ (List.mem_map.mpr ⟨p,hh',rfl⟩)

private theorem count_zero_of_outside {cs : List ℕ} {lo hi A : ℕ}
    (hv : ∀ c ∈ cs, lo < codeArea c ∧ codeArea c ≤ hi)
    (ha : A ≤ lo ∨ hi < A) : (cs.map codeArea).count A = 0 := by
  apply List.count_eq_zero.mpr
  intro hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  obtain ⟨_,_⟩ := hv c hc
  omega

theorem witness_bin_of_counts {lo hi n cap : ℕ} {codes : List ℕ}
    (h : codes.length=n ∧ codes.Nodup ∧
      (∀ c∈codes, lo < codeArea c ∧ codeArea c ≤hi) ∧
      (∀ A, (codes.map codeArea).count A ≤ cap))
    (hcap : cap ≤ recordCap (lo+1)) : WitnessBin lo hi n := by
  obtain ⟨hlen,hno,hv,hcount⟩ := h
  refine ⟨codes,hlen,hno,hv,fun A => ?_⟩
  by_cases ha : A ≤ lo
  · rw [count_zero_of_outside hv (Or.inl ha)]
    exact Nat.zero_le _
  · exact (hcount A).trans (hcap.trans (recordCap_mono (by omega)))

theorem witness_join {lo mi hi m n : ℕ} (hlo : lo ≤ mi) (hhi : mi ≤ hi) :
    WitnessBin lo mi m → WitnessBin mi hi n → WitnessBin lo hi (m+n) := by
  rintro ⟨xs,hxlen,hxn,hxv,hxc⟩ ⟨ys,hylen,hyn,hyv,hyc⟩
  refine ⟨xs++ys,by simp [hxlen,hylen],?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨hxn,hyn,?_⟩
    intro x hx y hy he
    subst y
    exact (hyv x hy).1.not_ge (hxv x hx).2
  · intro c hc
    rcases List.mem_append.mp hc with hx | hy
    · exact ⟨(hxv c hx).1, (hxv c hx).2.trans hhi⟩
    · exact ⟨lt_of_le_of_lt hlo (hyv c hy).1, (hyv c hy).2⟩
  · intro A
    rw [List.map_append,List.count_append]
    by_cases hm : A ≤ mi
    · simpa only [count_zero_of_outside hyv (Or.inl hm),Nat.add_zero] using hxc A
    · simpa only [count_zero_of_outside hxv (Or.inr (lt_of_not_ge hm)),Nat.zero_add] using hyc A

end TriangleRecords
