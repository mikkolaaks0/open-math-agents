import OMAStatements.S_oeis_a331012

namespace HeronRanking
open OMA.S_oeis_a331012

def table : List (ℕ × ℕ) := [
  (3,1),(63,2),(1575,3),(5760,4),(24255,5),(51975,6),(80640,7),
  (172800,8),(322560,9),(403200,11),(1209600,13),(2822400,15),
  (4435200,17),(8870400,19),(15523200,20),(17740800,26),(53222400,30),
  (125798400,34),(146764800,35),(226195200,42),(230630400,52),(372556800,55)]

private lemma fold_le {l : List ℕ} {b c : ℕ} (hc : c ≤ b) (h : ∀ x ∈ l, x ≤ b) :
    l.foldl max c ≤ b := by
  induction l generalizing c with
  | nil => exact hc
  | cons x l ih =>
    apply ih (max_le hc (h x (by simp)))
    exact fun y hy => h y (by simp [hy])

theorem records
    (exact_at : ∀ p ∈ table, f p.1 = p.2)
    (upper : ∀ A ≤ 372556800,
      f A ≤ ((table.filter fun p => p.1 ≤ A).map Prod.snd).foldl max 0)
    {A : ℕ} (ha : A ≤ 372556800) : IsRecord A ↔ A ∈ table.map Prod.fst := by
  have inc : ∀ p ∈ table, ∀ q ∈ table, p.1 < q.1 → p.2 < q.2 := by decide +kernel
  have pos : ∀ p ∈ table, 0 < p.1 ∧ 0 < p.2 := by decide +kernel
  constructor
  · intro h
    by_contra hnot
    have hf : 0 < f A := lt_of_le_of_lt (Nat.zero_le _) (h.2 0 h.1)
    have ub := upper A ha
    have hh : ((table.filter fun p => p.1 ≤ A).map Prod.snd).foldl max 0 ≤ f A - 1 := by
      apply fold_le (Nat.zero_le _)
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hp,hle⟩ := List.mem_filter.mp hp
      have hlt : p.1 < A := by
        have hne : p.1 ≠ A := by
          intro he; exact hnot (List.mem_map.mpr ⟨p,hp,he⟩)
        exact lt_of_le_of_ne (by simpa using hle) hne
      have hz := h.2 _ hlt
      rw [exact_at p hp] at hz
      omega
    omega
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    refine ⟨(pos p hp).1, fun B hB => ?_⟩
    have ub := upper B (by omega)
    have hh : ((table.filter fun q => q.1 ≤ B).map Prod.snd).foldl max 0 ≤ p.2-1 := by
      apply fold_le (Nat.zero_le _)
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hq,hle⟩ := List.mem_filter.mp hq
      have hz := inc q hq p hp (lt_of_le_of_lt (by simpa using hle) hB)
      omega
    rw [exact_at p hp]
    have := (pos p hp).2
    omega

private theorem indexed
    (hr : ∀ x ≤ 372556800, IsRecord x ↔ x ∈ table.map Prod.fst)
    (k x : ℕ) (hx : x ≤ 372556800) (hm : x ∈ table.map Prod.fst)
    (hc : ((table.map Prod.fst).toFinset.filter fun b => b < x).card = k) :
    Nat.nth IsRecord k = x := by
  classical
  have he : (Finset.range x).filter IsRecord = (table.map Prod.fst).toFinset.filter (· < x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hb,hrb⟩; exact ⟨(hr b (by omega)).1 hrb, hb⟩
    · rintro ⟨ht,hb⟩; exact ⟨hb,(hr b (by omega)).2 ht⟩
  have hc' : Nat.count IsRecord x = k := by
    rw [Nat.count_eq_card_filter_range, he, hc]
  rw [← hc']
  exact Nat.nth_count ((hr x hx).2 hm)

theorem finish (exact_at : ∀ p ∈ table, f p.1 = p.2)
    (upper : ∀ A ≤ 372556800, f A ≤ ((table.filter fun p => p.1 ≤ A).map Prod.snd).foldl max 0) :
    (a 20=226195200 ∧ f 226195200=42) ∧ (a 21=230630400 ∧ f 230630400=52) ∧
    (a 22=372556800 ∧ f 372556800=55) := by
  have hr := fun x hx => records exact_at upper (A:=x) hx
  refine ⟨⟨?_,exact_at (226195200,42) (by decide)⟩,
      ⟨?_,exact_at (230630400,52) (by decide)⟩, ⟨?_,exact_at (372556800,55) (by decide)⟩⟩
  all_goals unfold a; apply indexed hr <;> decide +kernel

end HeronRanking
