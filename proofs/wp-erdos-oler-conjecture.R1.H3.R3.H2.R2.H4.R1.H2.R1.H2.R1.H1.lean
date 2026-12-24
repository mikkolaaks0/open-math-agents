import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
open Finset

-- We count ordered pairs, so any four undirected edges contribute eight.
-- In a triangle-free graph these edges must constitute a four-cycle.
private def edge (b : Bool) : ℕ := if b then 1 else 0

set_option maxHeartbeats 600000 in
private theorem chooseCycle : ∀ u v w i j k : Bool,
    (u → i → v → False) → (u → j → w → False) →
    (v → k → w → False) → (i → k → j → False) →
    8 ≤ 2 * (edge u + edge v + edge w + edge i + edge j + edge k) →
    (u ∧ i ∧ k ∧ w) ∨ (u ∧ j ∧ k ∧ v) ∨ (v ∧ i ∧ j ∧ w) := by
  intro u v w i j k
  cases u <;> cases v <;> cases w <;> cases i <;> cases j <;> cases k <;> simp [edge]

set_option maxHeartbeats 650000 in

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro V inst S A hs sym no h
  have diag (x) (hx : x ∈ S) : A x x = 0 := by
    by_contra ht
    have e := Nat.pos_of_ne_zero ht
    exact no x hx x hx x hx e e e
  have sub : (S ×ˢ S).filter (fun p => 0 < A p.1 p.2) ⊆ S.offDiag := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hm, ha⟩ := mem_filter.mp hab
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    refine mem_offDiag.mpr ⟨h₁,h₂,?_⟩
    change a ≠ b
    rintro rfl
    exact (diag a h₁).not_gt ha
  have four : S.card = 4 := by
    have ht := h.trans (card_le_card sub)
    rw [offDiag_card] at ht
    interval_cases S.card <;> omega
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp four
  have ma : a ∈ ({a,b,c,d} : Finset V) := by simp
  have mb : b ∈ ({a,b,c,d} : Finset V) := by simp
  have mc : c ∈ ({a,b,c,d} : Finset V) := by simp
  have md : d ∈ ({a,b,c,d} : Finset V) := by simp
  rw [card_filter, sum_product] at h
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, not_false_eq_true,
    or_false, lt_self_iff_false, if_false, hab,hac,had,hbc,hbd,hcd,diag a ma,diag b mb,diag c mc,diag d md,
    sym b a,sym c a,sym d a,sym c b,sym d b,sym d c] at h
  have abc := no a ma b mb c mc
  have abd := no a ma b mb d md
  have acd := no a ma c mc d md
  have bcd := no b mb c mc d md
  rw [sym c a] at abc
  rw [sym d a] at abd acd
  rw [sym d b] at bcd
  have cycles :
      (0 < A a b ∧ 0 < A b c ∧ 0 < A c d ∧ 0 < A a d) ∨
      (0 < A a b ∧ 0 < A b d ∧ 0 < A c d ∧ 0 < A a c) ∨
      (0 < A a c ∧ 0 < A b c ∧ 0 < A b d ∧ 0 < A a d) := by
    have H := chooseCycle (decide (0 < A a b)) (decide (0 < A a c))
      (decide (0 < A a d)) (decide (0 < A b c)) (decide (0 < A b d)) (decide (0 < A c d))
    simp only [edge, decide_eq_true_eq] at H
    exact H abc abd acd bcd (by omega)
  rcases cycles with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
  · exact ⟨a,b,c,d,by simp [hab,hac,had,hbc,hbd,hcd],rfl,u,v,w,by rwa [sym d a]⟩
  · exact ⟨a,b,d,c,by simp [hab,hac,had,hbc,hbd,hcd,hbc.symm,hcd.symm],by ext; simp [or_comm, or_left_comm, or_assoc],u,v,by rwa [sym d c],by rwa [sym c a]⟩
  · exact ⟨a,c,b,d,by simp [hab,hac,had,hbc,hbd,hcd,hbc.symm,hcd.symm],by ext; simp [or_comm, or_left_comm, or_assoc],u,by rwa [sym c b],w,by rwa [sym d a]⟩
