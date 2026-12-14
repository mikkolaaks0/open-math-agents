import OMAReductions.R_mse_4941096_R4

/-!
# Finite bottlenecks and a Hall obstruction on every return path

Reduction of mse-4941096.R4.H3. Credit: @mikkolaaks0.
Original question by Archr, https://math.stackexchange.com/questions/4941096.
The local matching condition is the one studied by Bai, Li and Park
(arXiv:2607.18047). The external boundary function here is submodular,
as in Bourneuf, Charbit, Coulomb and Thomassé (arXiv:2611.32872).

Write d for the minimum outdegree, and b(A) for the size of the external
out-boundary of A. If some nonempty finite set has boundary smaller than d,
we pass to a smallest minimizer and constrain its internal degrees.

Otherwise an out-neighbourhood of size d already minimizes b. From a set
of minimum boundary we can add the out-neighbours of any of its vertices
satisfying Hall's condition, preserving minimality. Following a path this
way cannot get us back to the original vertex. In particular every directed
cycle through a minimum-degree vertex has a vertex of higher degree where
Hall's condition fails. This excludes the entire regular case with b ≥ d.
-/

namespace OMA.R_mse_4941096_R4_H3_R1

open OMA.S_mse_4941096 Finset

/-- A smallest finite nonempty boundary minimizer with boundary k below d.
Every internal outdegree is at least d−k. -/
def H1 : Prop := ∀ o : ℤ → Finset ℤ, exampleGraph o →
  ∀ d : ℕ, 3 ≤ d → (∀ u, d ≤ (o u).card) → (∃ v, (o v).card = d) →
  ∀ (A : Finset ℤ) (k : ℕ), A.Nonempty → 0 < k → k < d →
    (A.biUnion o \ A).card = k →
    (∀ S : Finset ℤ, S.Nonempty → k ≤ (S.biUnion o \ S).card) →
    (∀ S : Finset ℤ, S.Nonempty → S ⊂ A → k < (S.biUnion o \ S).card) →
    (∀ x ∈ A, d-k ≤ (o x ∩ A).card) →
    (∀ S : Finset ℤ, S.Nonempty → S ⊂ A → ∃ x ∈ S, ∃ y ∈ A, y ∉ S ∧ y ∈ o x) →
    False

/-- Without a bottleneck, all returns to a minimum-degree vertex
require a step from a vertex failing Hall's condition. -/
def H2 : Prop := ∀ o : ℤ → Finset ℤ, exampleGraph o →
  ∀ d : ℕ, 3 ≤ d → (∀ u, d ≤ (o u).card) → (∃ v, (o v).card = d) →
    (∀ S : Finset ℤ, S.Nonempty → d ≤ (S.biUnion o \ S).card) →
    (∃ w, d < (o w).card ∧ ∃ T : Finset ℤ, T ⊆ o w ∧ (T.biUnion o \ o w).card < T.card) →
    (∀ v, (o v).card = d → ∀ u ∈ o v,
      ¬ Relation.ReflTransGen (fun i j => j ∈ o i ∧
        ∀ T : Finset ℤ, T ⊆ o i → T.card ≤ (T.biUnion o \ o i).card) u v) →
    False

/-- The order-independent inequality for the external out-boundary. -/
theorem boundary_submodular {α : Type*} [DecidableEq α] (o : α → Finset α)
    (S T : Finset α) :
    ((S ∪ T).biUnion o \ (S ∪ T)).card + ((S ∩ T).biUnion o \ (S ∩ T)).card ≤
    (S.biUnion o \ S).card + (T.biUnion o \ T).card := by
  let C (A : Finset α) := A.biUnion o ∪ A
  have monotone : ∀ A B : Finset α, A ⊆ B → C A ⊆ C B :=
    fun _ _ h => union_subset_union (biUnion_subset_biUnion_of_subset_left o h) h
  have sub : C (S ∩ T) ⊆ C S ∩ C T := by
    intro x hx
    exact mem_inter.mpr ⟨monotone _ _ inter_subset_left hx, monotone _ _ inter_subset_right hx⟩
  have add : C (S ∪ T) ⊆ C S ∪ C T := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
      rcases mem_union.mp hy with hS | hT
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨y,hS,he⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨y,hT,he⟩))
    · rcases mem_union.mp h with hS | hT
      · exact mem_union_left _ (mem_union_right _ hS)
      · exact mem_union_right _ (mem_union_right _ hT)
  have size (A : Finset α) : (A.biUnion o \ A).card + A.card = (C A).card :=
    card_sdiff_add_card _ _
  have s₁ := size S
  have s₂ := size T
  have s₃ := size (S ∪ T)
  have s₄ := size (S ∩ T)
  have h₁ := card_le_card sub
  have h₂ := card_le_card add
  have h₃ := card_union_add_card_inter (C S) (C T)
  have h₄ := card_union_add_card_inter S T
  omega

/-- The exact identity behind Hall's condition. For T in the first
neighbourhood of w, its ordinary targets outside o(w) are strict second
neighbours. Replacing T by its union with {w} adds the remaining first
neighbours to the boundary. -/
theorem hall_boundary {α : Type*} [DecidableEq α] (o : α → Finset α)
    (loop : ∀ i, i ∉ o i) (no : ∀ i j, j ∈ o i → i ∉ o j)
    (w : α) (T : Finset α) (sub : T ⊆ o w) :
    ((insert w T).biUnion o \ insert w T).card + T.card =
    (T.biUnion o \ o w).card + (o w).card := by
  have eq : (insert w T).biUnion o \ insert w T = (T.biUnion o ∪ o w) \ T := by
    rw [biUnion_insert]
    ext x
    constructor
    · intro hx
      obtain ⟨h,n⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨by rwa [union_comm], fun ht => n (mem_insert_of_mem ht)⟩
    · intro hx
      obtain ⟨h,n⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨by rwa [union_comm], ?_⟩
      intro hi
      rcases mem_insert.mp hi with rfl | hi
      · rcases mem_union.mp h with h | h
        · obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
          exact no _ _ (sub hy) he
        · exact loop _ h
      · exact n hi
  rw [eq, card_sdiff_add_card_eq_card (show T ⊆ T.biUnion o ∪ o w from
    fun _ h => mem_union_right _ (sub h)), card_sdiff_add_card]

/-- At every vertex of minimum degree, a small Hall witness would
itself yield a finite bottleneck. -/
theorem hall_of_minimum {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    {d : ℕ} (lower : ∀ S : Finset ℤ, S.Nonempty → d ≤ (S.biUnion o \ S).card)
    (w : ℤ) (hw : (o w).card = d) (T : Finset ℤ) (sub : T ⊆ o w) :
    T.card ≤ (T.biUnion o \ o w).card := by
  have c := hall_boundary o hg.1 hg.2.1 w T sub
  have ge := lower (insert w T) ⟨w,mem_insert_self _ _⟩
  omega

/-- Growth through a Hall vertex cannot increase the boundary of a
finite set containing it. We only need Hall on the part of its
out-neighbourhood already inside the set. -/
theorem expand_at_hall {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    (F : Finset ℤ) (w : ℤ) (hw : w ∈ F)
    (hall : ∀ T : Finset ℤ, T ⊆ o w → T.card ≤ (T.biUnion o \ o w).card) :
    ((F ∪ insert w (o w)).biUnion o \ (F ∪ insert w (o w))).card ≤
      (F.biUnion o \ F).card := by
  let T := F ∩ o w
  have meet : F ∩ insert w (o w) = insert w T := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,h⟩ := mem_inter.mp h
      rcases mem_insert.mp h with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hx,h⟩)
    · intro h
      rcases mem_insert.mp h with rfl | h
      · exact mem_inter.mpr ⟨hw, mem_insert_self _ _⟩
      · obtain ⟨hx,hy⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨hx, mem_insert_of_mem hy⟩
  have h := boundary_submodular o F (insert w (o w))
  rw [meet] at h
  have big := hall_boundary o hg.1 hg.2.1 w (o w) (Subset.refl _)
  have tight : (o w).card = ((o w).biUnion o \ o w).card := hg.2.2.2.2 w
  have small := hall_boundary o hg.1 hg.2.1 w T inter_subset_right
  have ge := hall T inter_subset_right
  omega

/-- Adding a missing boundary point that sends every arc back into F
would decrease the boundary. This cannot happen at a minimum. -/
theorem no_return_to_boundary {α : Type*} [DecidableEq α] (o : α → Finset α)
    (d : ℕ) (lower : ∀ S : Finset α, S.Nonempty → d ≤ (S.biUnion o \ S).card)
    (F : Finset α) (size : (F.biUnion o \ F).card ≤ d)
    (v : α) (hv : v ∉ F) (sub : o v ⊆ F) : v ∉ F.biUnion o := by
  intro hit
  have drop := card_erase_lt_of_mem (mem_sdiff.mpr ⟨hit,hv⟩)
  have upper : (insert v F).biUnion o \ insert v F ⊆ (F.biUnion o \ F).erase v := by
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    have ne : x ≠ v := fun eq => n (mem_insert.mpr (Or.inl eq))
    have no : x ∉ F := fun h => n (mem_insert_of_mem h)
    refine mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨?_,no⟩⟩
    rw [biUnion_insert] at h
    exact (mem_union.mp h).resolve_left (fun hx => no (sub hx))
  have ge := lower (insert v F) ⟨v,mem_insert_self _ _⟩
  exact (not_le_of_gt drop) ((size.trans ge).trans (card_le_card upper))

/-- The Hall vertices cannot carry a return from any first neighbour
to the minimum-degree vertex. The proof follows the path, preserving
a finite set of minimum boundary containing its current vertex. -/
theorem no_hall_return {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    {d : ℕ} (lower : ∀ S : Finset ℤ, S.Nonempty → d ≤ (S.biUnion o \ S).card)
    {v u : ℤ} (hv : (o v).card = d) (hu : u ∈ o v) :
    ¬ Relation.ReflTransGen (fun i j => j ∈ o i ∧
        ∀ T : Finset ℤ, T ⊆ o i → T.card ≤ (T.biUnion o \ o i).card) u v := by
  let R (i j : ℤ) := j ∈ o i ∧
      ∀ T : Finset ℤ, T ⊆ o i → T.card ≤ (T.biUnion o \ o i).card
  have follow (w : ℤ) (path : Relation.ReflTransGen R u w) :
      ∃ F : Finset ℤ, w ∈ F ∧ o v ⊆ F ∧ v ∉ F ∧ (F.biUnion o \ F).card ≤ d := by
    induction path with
    | refl =>
      refine ⟨o v, hu, Subset.refl _, hg.1 _, ?_⟩
      change (second o v).card ≤ d
      rw [← hg.2.2.2.2 v, hv]
    | @tail x y _ edge ih =>
      obtain ⟨F,hx,sub,hout,small⟩ := ih
      have missed := no_return_to_boundary o d lower F small v hout sub
      refine ⟨F ∪ insert x (o x), mem_union_right _ (mem_insert_of_mem edge.1),
        fun _ h => mem_union_left _ (sub h), ?_, (expand_at_hall hg F x hx edge.2).trans small⟩
      intro h
      rcases mem_union.mp h with hin | hin
      · exact hout hin
      rcases mem_insert.mp hin with eq | hy
      · exact hout (eq.symm ▸ hx)
      · exact missed (mem_biUnion.mpr ⟨x,hx,hy⟩)
  intro h
  obtain ⟨_,hin,_,hout,_⟩ := follow v h
  exact hout hin

/-- In particular the minimum-degree induced graph is acyclic in
the high-boundary case. -/
theorem no_minimum_return {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    {d : ℕ} (lower : ∀ S : Finset ℤ, S.Nonempty → d ≤ (S.biUnion o \ S).card)
    {v u : ℤ} (hv : (o v).card = d) (hu : u ∈ o v) :
    ¬ Relation.ReflTransGen (fun i j => j ∈ o i ∧ (o i).card = d) u v := by
  intro path
  apply no_hall_return hg lower hv hu
  refine Relation.ReflTransGen.mono (r := fun i j => j ∈ o i ∧ (o i).card = d) ?_ u v path
  exact fun i _ h => ⟨h.1,hall_of_minimum hg lower i h.2⟩

/-- No nonempty finite set is closed in a strongly connected graph
with vertex set ℤ. -/
theorem boundary_pos {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    (A : Finset ℤ) (ne : A.Nonempty) : 0 < (A.biUnion o \ A).card := by
  by_contra! h
  obtain ⟨v,hv⟩ := ne
  have ne : A.Nonempty := ⟨v,hv⟩
  have inside (w : ℤ) (p : Relation.ReflTransGen (fun i j => j ∈ o i) v w) : w ∈ A := by
    induction p with
    | refl => exact hv
    | @tail x y _ e ih =>
      by_contra hy
      have pos : 0 < (A.biUnion o \ A).card :=
        card_pos.mpr ⟨y,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,ih,e⟩,hy⟩⟩
      omega
  have large := inside (A.max' ne + 1) (hg.2.2.1 v _)
  have := A.le_max' _ large
  omega

/-- A smallest minimizer is internally strongly connected in the cut
formulation. Otherwise a closed part has no larger boundary. -/
theorem boundary_atom {α : Type*} [DecidableEq α] (o : α → Finset α)
    (A : Finset α)
    (minimal : ∀ S : Finset α, S.Nonempty → S ⊂ A →
      (A.biUnion o \ A).card < (S.biUnion o \ S).card)
    (S : Finset α) (ne : S.Nonempty) (lt : S ⊂ A) :
    ∃ x ∈ S, ∃ y ∈ A, y ∉ S ∧ y ∈ o x := by
  by_contra no
  apply (minimal S ne lt).not_ge
  apply card_le_card
  intro y hy
  obtain ⟨h,n⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,e⟩ := mem_biUnion.mp h
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,lt.1 hx,e⟩, fun h => no ⟨x,hx,y,h,n,e⟩⟩

/-- Pick first a minimum boundary and then a minimum-cardinality set
realizing it. Both choices are over natural numbers. -/
private theorem bottleneck (h : H1) {o : ℤ → Finset ℤ} (hg : exampleGraph o)
    (d : ℕ) (hd : 3 ≤ d) (low : ∀ u, d ≤ (o u).card) (hit : ∃ v, (o v).card = d) :
    ∀ S : Finset ℤ, S.Nonempty → d ≤ (S.biUnion o \ S).card := by
  classical
  intro S hs
  by_contra! small
  have p : ∃ k : ℕ, ∃ T : Finset ℤ, T.Nonempty ∧ (T.biUnion o \ T).card = k :=
    ⟨_,S,hs,rfl⟩
  let k := Nat.find p
  have ks : k ≤ (S.biUnion o \ S).card := Nat.find_min' p ⟨S,hs,rfl⟩
  have lo (T : Finset ℤ) (hT : T.Nonempty) : k ≤ (T.biUnion o \ T).card :=
    Nat.find_min' p ⟨T,hT,rfl⟩
  have r : ∃ n : ℕ, ∃ T : Finset ℤ, T.Nonempty ∧ (T.biUnion o \ T).card = k ∧ T.card = n := by
    obtain ⟨T,hT,eq⟩ := Nat.find_spec p
    exact ⟨_,T,hT,eq,rfl⟩
  obtain ⟨A,ne,eq,sz⟩ := Nat.find_spec r
  have proper (T : Finset ℤ) (hT : T.Nonempty) (sub : T ⊂ A) : k < (T.biUnion o \ T).card := by
    apply lt_of_le_of_ne (lo T hT)
    intro same
    have le := Nat.find_min' r ⟨T,hT,same.symm,rfl⟩
    have lt := card_lt_card sub
    omega
  have pos := boundary_pos hg A ne
  apply h o hg d hd low hit A k ne (by omega) (by omega) eq lo proper
  · intro x hx
    have smallExt : (o x \ A).card ≤ (A.biUnion o \ A).card := by
      apply card_le_card
      intro y hy
      obtain ⟨he,hout⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,he⟩,hout⟩
    have tot := card_sdiff_add_card_inter (o x) A
    have := low x
    omega
  · apply boundary_atom o A
    rw [eq]
    exact proper

theorem main : H1 → H2 → OMA.R_mse_4941096_R4.H3 := by
  intro h₁ h₂ o hg _ _ _ _ v low _ hd _
  let d := (o v).card
  have lower := bottleneck h₁ hg d hd low ⟨v,rfl⟩
  apply h₂ o hg d hd low ⟨v,rfl⟩ lower
  · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (o v).card by omega)
    by_contra no
    apply no_hall_return hg lower (v := v) rfl hw
    refine Relation.ReflTransGen.mono (r := fun i j => j ∈ o i) ?_ w v (hg.2.2.1 w v)
    intro i j he
    refine ⟨he,?_⟩
    intro T sub
    rcases (low i).eq_or_lt with same | lt
    · exact hall_of_minimum hg lower i same.symm T sub
    · exact le_of_not_gt fun bad => no ⟨i,lt,T,sub,bad⟩
  · exact fun _ hv _ hu => no_hall_return hg lower hv hu

end OMA.R_mse_4941096_R4_H3_R1
