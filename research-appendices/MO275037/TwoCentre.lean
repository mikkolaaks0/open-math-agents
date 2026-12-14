import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Zorn
import Mathlib.Data.Set.Pairwise.Lattice
/-!
# Full-size intersections in infinite 3-chromatic hypergraphs

Source: https://mathoverflow.net/questions/275037
Author: Dominic van der Zypen

Edges are sets of vertices. A coloring is proper when every edge
contains two vertices of different colors. All edges have the same
infinite cardinality, and every pair of edges meets.
-/

-- Left to Solve statements/mo-275037.lean at f15c4f4ea46d792de2b262525300bf16157645b4
namespace HypergraphQuestion

universe u

def Colorable {V : Type u} (edges : Set (Set V)) (k : ℕ) : Prop :=
  ∃ color : V → Fin k, ∀ e ∈ edges,
    ∃ x ∈ e, ∃ y ∈ e, color x ≠ color y

/-- The project statement, quoted as a proposition. -/
def Problem : Prop :=
    ∀ (V : Type u) (edges : Set (Set V)) (κ : Cardinal.{u}),
      Cardinal.aleph0 ≤ κ →
      (∀ e ∈ edges, Cardinal.mk e = κ) →
      (∀ e ∈ edges, ∀ f ∈ edges, (e ∩ f).Nonempty) →
      Colorable edges 3 → ¬ Colorable edges 2 →
      ∃ e ∈ edges, ∃ f ∈ edges,
        e ≠ f ∧ Cardinal.mk (e ∩ f : Set V) = κ

end HypergraphQuestion

/-!
# A two-centre obstruction for singular uniformities

Credit: @mikkolaaks0. Problem of Dominic van der Zypen
https://mathoverflow.net/questions/275037/infinite-3-chromatic-hypergraphs

We build on Erdős and Shelah, Separability properties of almost-disjoint
families of sets, Israel J. Math. 12 (1972), Theorem 2.1, pp. 209–210,
https://users.renyi.hu/~p_erdos/1972-21.pdf and the Left to Solve research
notes of @Qianfanshuihe on small covers and large neighbourhoods (#2583232)
and @mariebks on petal matchings and prescribed traces (#2577277, #2577636).

The new obstruction is local. For any host A, any two prescribed centres
on A and any small exceptional set off A, one centre carries a small
star avoiding that set. Its total trace on A is small, its parts off A
are disjoint, and their union captures κ points of a single further edge.
This rules out all regular κ, and also the singular cases without such
concentrations. Both unproved steps concern only the singular case.
-/

namespace HypergraphStars

open HypergraphQuestion
open Cardinal Set

universe u

/-- Force many edges having more than κ neighbours at every threshold.
The argument proposed in the project notes thins simultaneously many
pools in a graph with bounded local degrees, then prescribes marks. -/
def H1 : Prop :=
  ∀ (V : Type u) (E : Set (Set V)) (κ : Cardinal.{u}),
    κ.IsSingular →
    (∀ X ∈ E, #X = κ) →
    (∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ) →
    (∀ X ∈ E, ∀ Y ∈ E, (X ∩ Y).Nonempty) →
    (∀ S : Set V, (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ) →
    κ < #({X ∈ E | ∀ μ : Cardinal.{u}, μ < κ →
      κ < #({Y ∈ E | μ ≤ #(X ∩ Y : Set V)} : Set (Set V))} : Set (Set V))

/-- At singular κ exclude the configuration with both high degrees
and the two-centre obstruction proved here. -/
def H2 : Prop :=
  ∀ (V : Type u) (E : Set (Set V)) (κ : Cardinal.{u}),
    κ.IsSingular →
    (∀ X ∈ E, #X = κ) →
    (∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ) →
    (∀ X ∈ E, ∀ Y ∈ E, (X ∩ Y).Nonempty) →
    (∀ S : Set V, (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ) →
    (κ < #({X ∈ E | ∀ μ : Cardinal.{u}, μ < κ →
      κ < #({Y ∈ E | μ ≤ #(X ∩ Y : Set V)} : Set (Set V))} : Set (Set V))) →
    (∀ A ∈ E, ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ∀ W : Set V, #W < κ → Disjoint W A →
      ∃ (c : V) (F : Set (Set V)) (X : Set V),
        c ∈ ({a,b} : Set V) ∧ F ⊆ E ∧ #F < κ ∧
        (∀ Y ∈ F, c ∈ Y ∧ Disjoint Y W) ∧
        (∀ Y ∈ F, ∀ Z ∈ F, Y ≠ Z → Y ∩ Z ⊆ A) ∧
        #(A ∩ ⋃₀ F : Set V) < κ ∧ X ∈ E ∧ X ∉ F ∧
        #((X ∩ ⋃₀ F) \ A : Set V) = κ) → False

variable {V : Type u} {E : Set (Set V)} {κ : Cardinal.{u}}

private theorem alt_of_no_two (hn : ¬ Colorable E 2) (S : Set V) :
    (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ := by
  classical
  by_contra h
  apply hn
  refine ⟨fun x => if x ∈ S then 0 else 1, ?_⟩
  intro X hX
  have h₀ : ¬ X ⊆ S := fun hs => h (.inl ⟨X,hX,hs⟩)
  have h₁ : ¬ X ⊆ Sᶜ := fun hs => h (.inr ⟨X,hX,hs⟩)
  obtain ⟨x,hx,hxs⟩ := Set.not_subset.mp h₀
  obtain ⟨y,hy,hys⟩ := Set.not_subset.mp h₁
  have hys' : y ∈ S := by simpa using hys
  exact ⟨x,hx,y,hy,by simp [hxs, hys']⟩

private theorem small_union (hk : ℵ₀ ≤ κ) {S T : Set V} (hs : #S < κ) (ht : #T < κ) :
    #(S ∪ T : Set V) < κ :=
  (mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hk hs ht)

private theorem small_insert (hk : ℵ₀ ≤ κ) {S : Set V} (hs : #S < κ) (x : V) :
    #(insert x S : Set V) < κ :=
  mk_insert_le.trans_lt (Cardinal.add_one_lt_of_lt hk hs)

/-- A guard through a prescribed point, meeting the host only there. -/
private theorem guard_exists
    (hu : ∀ X ∈ E, #X = κ)
    (ht : ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ)
    (hm : ∀ X ∈ E, ∀ Y ∈ E, (X ∩ Y).Nonempty)
    (ha : ∀ S : Set V, (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ)
    {A : Set V} (hA : A ∈ E) {x : V} (hx : x ∈ A) :
    ∃ G ∈ E, x ∈ G ∧ ∀ z ∈ G, z ∈ A → z = x := by
  rcases ha (A \ {x}) with ⟨X,hX,hsub⟩|⟨G,hG,hsub⟩
  · have hne : X ≠ A := by
      rintro rfl
      exact (hsub hx).2 rfl
    have hlt := ht X hX A hA hne
    have hh : X ⊆ X ∩ A := fun _ hz => ⟨hz, (hsub hz).1⟩
    exact ((mk_le_mk_of_subset hh).trans_lt hlt).ne (hu X hX) |>.elim
  · have haux : ∀ z ∈ G, z ∈ A → z = x := by
      intro z hz hza
      by_contra hne
      exact hsub hz ⟨hza,hne⟩
    obtain ⟨z,hz,hza⟩ := hm G hG A hA
    exact ⟨G,hG,haux z hz hza ▸ hz,haux⟩

/-- One step, given two existing small families. We prescribe the two
marks c and y, allow other points of S, and avoid every old off-A part.
The hypothesis hs excludes a concentrated star from either old family. -/
private theorem two_marks
    (hk : ℵ₀ ≤ κ)
    (hu : ∀ X ∈ E, #X = κ)
    (ht : ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ)
    (hm : ∀ X ∈ E, ∀ Y ∈ E, (X ∩ Y).Nonempty)
    (ha : ∀ S : Set V, (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ)
    {A : Set V} (hA : A ∈ E) {W : Set V} (hW : #W < κ)
    (hd : Disjoint W A)
    {S : Set V} (hSA : S ⊆ A)
    {c y : V} (hc : c ∈ S) (hy : y ∈ S)
    {F G : Set (Set V)}
    (hF : ∀ Y ∈ F, (Y ∩ S).Nonempty)
    (hG : ∀ Y ∈ G, (Y ∩ S).Nonempty)
    (hs : ∀ X ∈ E, X ∉ F → X ∉ G →
        #((X ∩ ⋃₀ F) \ A : Set V) < κ ∧ #((X ∩ ⋃₀ G) \ A : Set V) < κ) :
    ∃ B ∈ E, c ∈ B ∧ y ∈ B ∧ B ∩ A ⊆ S ∧ Disjoint B W ∧
      (∀ Z ∈ F, B ∩ Z ⊆ A) ∧ ∀ Z ∈ G, B ∩ Z ⊆ A := by
  classical
  obtain ⟨C,hC,hcC,hCt⟩ := guard_exists hu ht hm ha hA (hSA hc)
  obtain ⟨D,hD,hyD,hDt⟩ := guard_exists hu ht hm ha hA (hSA hy)
  let U := (A ∪ C ∪ D ∪ W ∪ ⋃₀ F ∪ ⋃₀ G) \ S
  rcases ha U with ⟨X,hX,hsub⟩|⟨B,hB,hsub⟩
  · have hmiss : ∀ x ∈ X, x ∉ S := fun _ hx => (hsub hx).2
    have nA : X ≠ A := fun e => hmiss c (e.symm ▸ hSA hc) hc
    have nC : X ≠ C := fun e => hmiss c (e.symm ▸ hcC) hc
    have nD : X ≠ D := fun e => hmiss y (e.symm ▸ hyD) hy
    have nF : X ∉ F := by
      intro e
      obtain ⟨x,hx,hxs⟩ := hF X e
      exact hmiss _ hx hxs
    have nG : X ∉ G := by
      intro e
      obtain ⟨x,hx,hxs⟩ := hG X e
      exact hmiss _ hx hxs
    obtain ⟨f,g⟩ := hs X hX nF nG
    have hsmall := small_union hk
      (small_union hk (small_union hk (small_union hk (small_union hk
        (ht X hX A hA nA) (ht X hX C hC nC)) (ht X hX D hD nD)) hW) f) g
    apply False.elim
    apply (hu X hX).not_lt
    refine (mk_le_mk_of_subset ?_).trans_lt hsmall
    intro x hx
    by_cases hxa : x ∈ A
    · exact .inl (.inl (.inl (.inl (.inl ⟨hx,hxa⟩))))
    rcases (hsub hx).1 with ((((h|h)|h)|h)|h)|h
    · exact (hxa h).elim
    · exact .inl (.inl (.inl (.inl (.inr ⟨hx,h⟩))))
    · exact .inl (.inl (.inl (.inr ⟨hx,h⟩)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr ⟨⟨hx,h⟩,hxa⟩)
    · exact .inr ⟨⟨hx,h⟩,hxa⟩
  · have hall : ∀ x ∈ B, x ∈ A ∪ C ∪ D ∪ W ∪ ⋃₀ F ∪ ⋃₀ G → x ∈ S := by
      intro x hx h
      by_contra hno
      exact hsub hx ⟨h,hno⟩
    obtain ⟨x,hx,hxC⟩ := hm B hB C hC
    obtain ⟨z,hz,hzD⟩ := hm B hB D hD
    have hxS := hall x hx (.inl (.inl (.inl (.inl (.inr hxC)))))
    have hzS := hall z hz (.inl (.inl (.inl (.inr hzD))))
    refine ⟨B,hB,hCt x hxC (hSA hxS) ▸ hx,hDt z hzD (hSA hzS) ▸ hz,?_,?_,?_,?_⟩
    · exact fun _ h => hall _ h.1 (.inl (.inl (.inl (.inl (.inl h.2)))))
    · rw [Set.disjoint_left]
      exact fun _ h w => Set.disjoint_left.mp hd w
        (hSA (hall _ h (.inl (.inl (.inr w)))))
    · exact fun _ hZ _ h => hSA (hall _ h.1
        (.inl (.inr (Set.mem_sUnion_of_mem h.2 hZ))))
    · exact fun _ hZ _ h => hSA (hall _ h.1
        (.inr (Set.mem_sUnion_of_mem h.2 hZ)))

set_option maxHeartbeats 3200000 in
/-- Simultaneous construction of the two thin stars.  The entries of
an element of I are ((y, B), (z, C)).  A mark y is the one red point
on B, a mark z the one blue point on C.  We only enforce colours on
the selected edges. -/
theorem two_centre_star
    (hk : ℵ₀ ≤ κ)
    (hu : ∀ X ∈ E, #X = κ)
    (ht : ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ)
    (hm : ∀ X ∈ E, ∀ Y ∈ E, (X ∩ Y).Nonempty)
    (ha : ∀ S : Set V, (∃ X ∈ E, X ⊆ S) ∨ ∃ X ∈ E, X ⊆ Sᶜ)
    (A : Set V) (hA : A ∈ E) (a : V) (haA : a ∈ A)
    (b : V) (hbA : b ∈ A) (hab : a ≠ b)
    (W : Set V) (hW : #W < κ) (hd : Disjoint W A) :
    ∃ (c : V) (F : Set (Set V)) (X : Set V),
      c ∈ ({a,b} : Set V) ∧ F ⊆ E ∧ #F < κ ∧
      (∀ Y ∈ F, c ∈ Y ∧ Disjoint Y W) ∧
      (∀ Y ∈ F, ∀ Z ∈ F, Y ≠ Z → Y ∩ Z ⊆ A) ∧
      #(A ∩ ⋃₀ F : Set V) < κ ∧ X ∈ E ∧ X ∉ F ∧
      #((X ∩ ⋃₀ F) \ A : Set V) = κ := by
  classical
  by_contra hno
  have bound : ∀ c ∈ ({a,b} : Set V), ∀ F : Set (Set V), F ⊆ E →
      #F < κ → (∀ Y ∈ F, c ∈ Y ∧ Disjoint Y W) →
      (∀ Y ∈ F, ∀ Z ∈ F, Y ≠ Z → Y ∩ Z ⊆ A) →
      #(A ∩ ⋃₀ F : Set V) < κ →
      ∀ X ∈ E, X ∉ F → #((X ∩ ⋃₀ F) \ A : Set V) < κ := by
    intro c hc F hF hs hw hd' ht' X hX hn
    have le : #((X ∩ ⋃₀ F) \ A : Set V) ≤ κ :=
      (mk_le_mk_of_subset (show (X ∩ ⋃₀ F) \ A ⊆ X from fun _ h => h.1.1)).trans_eq (hu X hX)
    exact le.lt_of_ne (fun eq => hno ⟨c,F,X,hc,hF,hs,hw,hd',ht',hX,hn,eq⟩)
  let T := (V × Set V) × (V × Set V)
  let y : T → V := fun p => p.1.1
  let z : T → V := fun p => p.2.1
  let B : T → Set V := fun p => p.1.2
  let C : T → Set V := fun p => p.2.2
  let ok : T → Prop := fun p =>
    y p ∈ A ∧ z p ∈ A ∧ y p ≠ z p ∧
    y p ≠ a ∧ y p ≠ b ∧ z p ≠ a ∧ z p ≠ b ∧
    B p ∈ E ∧ C p ∈ E ∧ b ∈ B p ∧ a ∈ C p ∧ y p ∈ B p ∧ z p ∈ C p ∧
    Disjoint (B p) W ∧ Disjoint (C p) W ∧ B p ∩ C p ⊆ A
  let fit : T → T → Prop := fun p q =>
    y p ≠ y q ∧ z p ≠ z q ∧ y p ≠ z q ∧ z p ≠ y q ∧
    B p ∩ B q ⊆ A ∧ C p ∩ C q ⊆ A ∧ B p ∩ C q ⊆ A ∧ C p ∩ B q ⊆ A
  let sys : Set (Set T) := {I |
    (∀ p ∈ I, ok p) ∧ I.Pairwise fit ∧
    (∀ p ∈ I, B p ∩ A ⊆ insert (y p) (insert b (z '' I))) ∧
    (∀ p ∈ I, C p ∩ A ⊆ insert (z p) (insert a (y '' I)))}
  have hub : ∀ L ⊆ sys, IsChain (· ⊆ ·) L →
      ∃ U ∈ sys, ∀ J ∈ L, J ⊆ U := by
    intro L hL hch
    refine ⟨⋃₀ L, ⟨?_, ?_, ?_, ?_⟩, fun _ hj => Set.subset_sUnion_of_mem hj⟩
    · rintro p ⟨J,hJ,hp⟩
      exact (hL hJ).1 _ hp
    · exact (Set.pairwise_sUnion hch.directedOn).mpr (fun _ hj => (hL hj).2.1)
    · rintro p ⟨J,hJ,hp⟩ x hx
      rcases (hL hJ).2.2.1 _ hp hx with h|h|⟨q,hq,rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨q,Set.mem_sUnion_of_mem hq hJ,rfl⟩)
    · rintro p ⟨J,hJ,hp⟩ x hx
      rcases (hL hJ).2.2.2 _ hp hx with h|h|⟨q,hq,rfl⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨q,Set.mem_sUnion_of_mem hq hJ,rfl⟩)
  obtain ⟨I,hI,hmax⟩ := zorn_subset sys hub
  obtain ⟨hok,hfit,hB,hC⟩ := hI
  let F := B '' I
  let G := C '' I
  let Y := y '' I
  let Z := z '' I
  have hy : ∀ p ∈ I, y p ∈ A := fun _ h => (hok _ h).1
  have hz : ∀ p ∈ I, z p ∈ A := fun _ h => (hok _ h).2.1
  have hy' : ∀ p ∈ I, y p ≠ a ∧ y p ≠ b := by
    intro p hp
    obtain ⟨_,_,_,ha',hb',_⟩ := hok _ hp
    exact ⟨ha',hb'⟩
  have hz' : ∀ p ∈ I, z p ≠ a ∧ z p ≠ b := by
    intro p hp
    obtain ⟨_,_,_,_,_,ha',hb',_⟩ := hok _ hp
    exact ⟨ha',hb'⟩
  have hYZ : ∀ p ∈ I, ∀ q ∈ I, y p ≠ z q := by
    intro p hp q hq
    by_cases h : p = q
    · subst q
      exact (hok p hp).2.2.1
    exact (hfit hp hq h).2.2.1
  have hBe : ∀ p ∈ I, B p ∈ E ∧ b ∈ B p ∧ y p ∈ B p ∧ Disjoint (B p) W := by
    intro p hp
    obtain ⟨_,_,_,_,_,_,_,he,_,h₁,_,h₂,_,hw,_⟩ := hok _ hp
    exact ⟨he,h₁,h₂,hw⟩
  have hCe : ∀ p ∈ I, C p ∈ E ∧ a ∈ C p ∧ z p ∈ C p ∧ Disjoint (C p) W := by
    intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,he,_,h₁,_,h₂,_,hw,_⟩ := hok _ hp
    exact ⟨he,h₁,h₂,hw⟩
  have hBC : ∀ p ∈ I, ∀ q ∈ I, B p ∩ C q ⊆ A := by
    intro p hp q hq
    by_cases h : p = q
    · subst q
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hbc⟩ := hok _ hp
      exact hbc
    obtain ⟨_,_,_,_,_,_,hbc,_⟩ := hfit hp hq h
    exact hbc
  -- Any monochromatic edge must contain an entire set of distinct marks.
  have hi : #I < κ := by
    let R : Set V := insert a (Y ∪ ((⋃₀ G) \ A))
    have har : a ∈ R := .inl rfl
    have hbr : b ∉ R := by
      rintro (e|⟨q,hq,eq⟩|h)
      · exact hab e.symm
      · exact (hy' _ hq).2 eq
      · exact h.2 hbA
    have hzr : ∀ p ∈ I, z p ∉ R := by
      rintro p hp (e|⟨q,hq,eq⟩|h)
      · exact (hz' p hp).1 e
      · exact hYZ q hq p hp eq
      · exact h.2 (hz p hp)
    rcases ha R with ⟨X,hX,hsub⟩|⟨X,hX,hsub⟩
    · have hne : X ≠ A := fun e => hbr (hsub (e.symm ▸ hbA))
      have sy : y '' I ⊆ X ∩ A := by
        rintro _ ⟨p,hp,rfl⟩
        obtain ⟨x,hx,hxb⟩ := hm X hX (B p) (hBe _ hp).1
        have hxa : x ∈ A := by
          rcases hsub hx with rfl|⟨q,hq,rfl⟩|h
          · exact haA
          · exact hy _ hq
          · obtain ⟨_,⟨q,hq,rfl⟩,hxq⟩ := h.1
            exact hBC p hp q hq ⟨hxb,hxq⟩
        have eq : x = y p := by
          rcases hB p hp ⟨hxb,hxa⟩ with e|e|⟨q,hq,eq⟩
          · exact e
          · exact (hbr (e ▸ hsub hx)).elim
          · exact (hzr q hq (eq.symm ▸ hsub hx)).elim
        exact ⟨eq ▸ hx,hy _ hp⟩
      have inj : Set.InjOn y I := by
        intro p hp q hq he
        by_contra hn
        exact (hfit hp hq hn).1 he
      rw [← mk_image_eq_of_injOn y I inj]
      exact (mk_le_mk_of_subset sy).trans_lt (ht _ hX _ hA hne)
    · have hne : X ≠ A := fun e => hsub (e.symm ▸ haA) har
      have sz : z '' I ⊆ X ∩ A := by
        rintro _ ⟨p,hp,rfl⟩
        obtain ⟨x,hx,hxc⟩ := hm X hX (C p) (hCe _ hp).1
        have hxa : x ∈ A := by
          by_contra hh
          exact hsub hx (.inr (.inr ⟨Set.mem_sUnion_of_mem hxc ⟨p,hp,rfl⟩,hh⟩))
        have eq : x = z p := by
          rcases hC p hp ⟨hxc,hxa⟩ with e|e|h
          · exact e
          · exact (hsub hx (.inl e)).elim
          · exact (hsub hx (.inr (.inl h))).elim
        exact ⟨eq ▸ hx,hz _ hp⟩
      have inj : Set.InjOn z I := by
        intro p hp q hq he
        by_contra hn
        exact (hfit hp hq hn).2.1 he
      rw [← mk_image_eq_of_injOn z I inj]
      exact (mk_le_mk_of_subset sz).trans_lt (ht _ hX _ hA hne)
  have hY : #Y < κ := mk_image_le.trans_lt hi
  have hZ : #Z < κ := mk_image_le.trans_lt hi
  have hyA : Y ⊆ A := by
    rintro _ ⟨p,hp,rfl⟩
    exact hy p hp
  have hzA : Z ⊆ A := by
    rintro _ ⟨p,hp,rfl⟩
    exact hz p hp
  have hF : F ⊆ E := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hBe _ hp).1
  have hG : G ⊆ E := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hCe _ hp).1
  have hFb : ∀ L ∈ F, b ∈ L ∧ Disjoint L W := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hBe _ hp).2.1,(hBe _ hp).2.2.2⟩
  have hGa : ∀ L ∈ G, a ∈ L ∧ Disjoint L W := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hCe _ hp).2.1,(hCe _ hp).2.2.2⟩
  have hFF : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → L ∩ M ⊆ A := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    obtain ⟨_,_,_,_,h,_⟩ := hfit hp hq (fun e => ne (congrArg B e))
    exact h
  have hGG : ∀ L ∈ G, ∀ M ∈ G, L ≠ M → L ∩ M ⊆ A := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne
    obtain ⟨_,_,_,_,_,h,_⟩ := hfit hp hq (fun e => ne (congrArg C e))
    exact h
  have fsmall : #(A ∩ ⋃₀ F : Set V) < κ := by
    refine (mk_le_mk_of_subset ?_).trans_lt (small_insert hk (small_union hk hY hZ) b)
    rintro x ⟨hx,_,⟨p,hp,rfl⟩,hxb⟩
    rcases hB p hp ⟨hxb,hx⟩ with e|e|h
    · exact .inr (.inl ⟨p,hp,e.symm⟩)
    · exact .inl e
    · exact .inr (.inr h)
  have gsmall : #(A ∩ ⋃₀ G : Set V) < κ := by
    refine (mk_le_mk_of_subset ?_).trans_lt (small_insert hk (small_union hk hY hZ) a)
    rintro x ⟨hx,_,⟨p,hp,rfl⟩,hxc⟩
    rcases hC p hp ⟨hxc,hx⟩ with e|e|h
    · exact .inr (.inr ⟨p,hp,e.symm⟩)
    · exact .inl e
    · exact .inr (.inl h)
  have fk : #F < κ := mk_image_le.trans_lt hi
  have gk : #G < κ := mk_image_le.trans_lt hi
  have fb := bound b (.inr rfl) F hF fk hFb hFF fsmall
  have gb := bound a (.inl rfl) G hG gk hGa hGG gsmall
  -- Pick both marks in advance. No old trace uses either one.
  let U := insert a (insert b (Y ∪ Z))
  have small : #U < κ := small_insert hk
    (small_insert hk (small_union hk hY hZ) b) a
  obtain ⟨u,huA,huU⟩ := sdiff_nonempty_of_mk_lt_mk (small.trans_eq (hu A hA).symm)
  obtain ⟨v,hvA,hvU⟩ := sdiff_nonempty_of_mk_lt_mk
    ((small_insert hk small u).trans_eq (hu A hA).symm)
  have vn : v ∉ U := fun h => hvU (.inr h)
  have uv : u ≠ v := fun e => hvU (.inl e.symm)
  have ua : u ≠ a := fun e => huU (.inl e)
  have ub : u ≠ b := fun e => huU (.inr (.inl e))
  have va : v ≠ a := fun e => vn (.inl e)
  have vb : v ≠ b := fun e => vn (.inr (.inl e))
  have uy : ∀ p ∈ I, u ≠ y p := fun p hp e => huU (.inr (.inr (.inl ⟨p,hp,e.symm⟩)))
  have uz : ∀ p ∈ I, u ≠ z p := fun p hp e => huU (.inr (.inr (.inr ⟨p,hp,e.symm⟩)))
  have vy : ∀ p ∈ I, v ≠ y p := fun p hp e => vn (.inr (.inr (.inl ⟨p,hp,e.symm⟩)))
  have vz : ∀ p ∈ I, v ≠ z p := fun p hp e => vn (.inr (.inr (.inr ⟨p,hp,e.symm⟩)))
  let S := insert u (insert b Z)
  have sA : S ⊆ A := by
    rintro x (rfl|rfl|h)
    · exact huA
    · exact hbA
    · exact hzA h
  have fS : ∀ L ∈ F, (L ∩ S).Nonempty :=
    fun L h => ⟨b, (hFb L h).1, .inr (.inl rfl)⟩
  have gS : ∀ L ∈ G, (L ∩ S).Nonempty := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨z p,(hCe p hp).2.2.1,.inr (.inr ⟨p,hp,rfl⟩)⟩
  obtain ⟨D,hD,hbD,huD,hDS,hdD,hDF,hDG⟩ :=
    two_marks hk hu ht hm ha hA hW hd sA (c := b) (.inr (.inl rfl))
      (y := u) (.inl rfl) fS gS (fun X hX nF nG => ⟨fb X hX nF,gb X hX nG⟩)
  let F' := insert D F
  have fsmall' : #(A ∩ ⋃₀ F' : Set V) < κ := by
    refine (mk_le_mk_of_subset ?_).trans_lt
      (small_union hk fsmall (small_insert hk (small_insert hk hZ b) u))
    rintro x ⟨hx,L,(rfl|hL),hxl⟩
    · exact .inr (hDS ⟨hxl,hx⟩)
    · exact .inl ⟨hx,Set.mem_sUnion_of_mem hxl hL⟩
  have fsub' : F' ⊆ E := Set.insert_subset hD hF
  have hFb' : ∀ L ∈ F', b ∈ L ∧ Disjoint L W := by
    rintro L (rfl|hL)
    · exact ⟨hbD,hdD⟩
    · exact hFb L hL
  have hFF' : ∀ L ∈ F', ∀ M ∈ F', L ≠ M → L ∩ M ⊆ A := by
    rintro L (rfl|hL) M (rfl|hM) h
    · exact (h rfl).elim
    · exact hDF M hM
    · rw [inter_comm]
      exact hDF L hL
    · exact hFF L hL M hM h
  have fb' := bound b (.inr rfl) F' fsub' (small_insert hk fk D) hFb' hFF' fsmall'
  let S' := insert v (insert a (insert u Y))
  have sA' : S' ⊆ A := by
    rintro x (rfl|rfl|rfl|h)
    · exact hvA
    · exact haA
    · exact huA
    · exact hyA h
  have fS' : ∀ L ∈ F', (L ∩ S').Nonempty := by
    rintro _ (rfl|⟨p,hp,rfl⟩)
    · exact ⟨u,huD,.inr (.inr (.inl rfl))⟩
    · exact ⟨y p,(hBe p hp).2.2.1,.inr (.inr (.inr ⟨p,hp,rfl⟩))⟩
  have gS' : ∀ L ∈ G, (L ∩ S').Nonempty :=
    fun L h => ⟨a,(hGa L h).1,.inr (.inl rfl)⟩
  obtain ⟨J,hJ,haJ,hvJ,hJS,hdJ,hJF,hJG⟩ :=
    two_marks hk hu ht hm ha hA hW hd sA' (c := a) (.inr (.inl rfl))
      (y := v) (.inl rfl) fS' gS' (fun X hX nF nG => ⟨fb' X hX nF,gb X hX nG⟩)
  -- Add the pair, contradicting maximality.
  let p : T := ((u,D),(v,J))
  have hDJ : D ∩ J ⊆ A := by
    rw [inter_comm]
    exact hJF _ (.inl rfl)
  have hp : ok p := ⟨huA,hvA,uv,ua,ub,va,vb,hD,hJ,hbD,haJ,huD,hvJ,hdD,hdJ,hDJ⟩
  have hpI : insert p I ∈ sys := by
    refine ⟨?_,hfit.insert ?_,?_,?_⟩
    · rintro q (rfl|hq)
      · exact hp
      · exact hok _ hq
    · intro q hq _
      have dB := hDF (B q) ⟨q,hq,rfl⟩
      have dC := hDG (C q) ⟨q,hq,rfl⟩
      have jB := hJF (B q) (.inr ⟨q,hq,rfl⟩)
      have jC := hJG (C q) ⟨q,hq,rfl⟩
      exact ⟨⟨uy _ hq,vz _ hq,uz _ hq,vy _ hq,dB,jC,dC,jB⟩,
        ⟨(uy _ hq).symm,(vz _ hq).symm,(vy _ hq).symm,(uz _ hq).symm,
         fun _ h => dB ⟨h.2,h.1⟩, fun _ h => jC ⟨h.2,h.1⟩,
         fun _ h => jB ⟨h.2,h.1⟩, fun _ h => dC ⟨h.2,h.1⟩⟩⟩
    · rintro q (rfl|hq) x hx
      · rcases hDS hx with h|h|⟨r,hr,e⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨r,.inr hr,e⟩)
      · rcases hB _ hq hx with h|h|⟨r,hr,e⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨r,.inr hr,e⟩)
    · rintro q (rfl|hq) x hx
      · rcases hJS hx with h|h|h|⟨r,hr,e⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨p,.inl rfl,h.symm⟩)
        · exact .inr (.inr ⟨r,.inr hr,e⟩)
      · rcases hC _ hq hx with h|h|⟨r,hr,e⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨r,.inr hr,e⟩)
  have pp : p ∈ I := hmax hpI (Set.subset_insert p I) (Set.mem_insert p I)
  exact uy _ pp rfl

/-- No concentration from a small family can occur at regular κ. -/
theorem regular_no_capture (hr : κ.IsRegular)
    (ht : ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ)
    {F : Set (Set V)} (hf : F ⊆ E) (hk : #F < κ) {X : Set V} (hx : X ∈ E)
    (hn : X ∉ F) (A : Set V) : #((X ∩ ⋃₀ F) \ A : Set V) < κ := by
  let f : F → Set V := fun Y => X ∩ Y.1
  have sm : #(⋃ Y, f Y) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hr hk).mpr (fun Y =>
      ht _ hx Y.1 (hf Y.2) (fun e => hn (e.symm ▸ Y.2)))
  refine (mk_le_mk_of_subset ?_).trans_lt sm
  rintro x ⟨⟨hx',Y,hY,hy⟩,_⟩
  exact mem_iUnion.mpr ⟨⟨Y,hY⟩,hx',hy⟩

-- Explicit universe instantiation keeps both steps at the universe of the problem.
theorem main : H1.{u} → H2.{u} → HypergraphQuestion.Problem.{u} := by
  intro dense obstruction V E κ hk hu hm _ hn
  by_contra no
  have ht : ∀ X ∈ E, ∀ Y ∈ E, X ≠ Y → #(X ∩ Y : Set V) < κ := by
    intro X hX Y hY ne
    have le : #(X ∩ Y : Set V) ≤ κ :=
      (mk_le_mk_of_subset Set.inter_subset_left).trans_eq (hu X hX)
    exact le.lt_of_ne (fun eq => no ⟨X,hX,Y,hY,ne,eq⟩)
  have ha := alt_of_no_two hn
  have stars := two_centre_star hk hu ht hm ha
  have singular : κ.IsSingular := by
    apply IsSingular.of_not_isRegular hk
    intro hr
    obtain ⟨A,hA⟩ : E.Nonempty := by
      rcases ha ∅ with ⟨X,hX,_⟩|⟨X,hX,_⟩ <;> exact ⟨X,hX⟩
    have h₀ : #(∅ : Set V) < κ := by simpa using (Cardinal.aleph0_pos.trans_le hk)
    obtain ⟨a,haA,_⟩ := sdiff_nonempty_of_mk_lt_mk (h₀.trans_eq (hu A hA).symm)
    have h₁ : #({a} : Set V) < κ := by
      rw [mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le hk
    obtain ⟨b,hbA,ne⟩ := sdiff_nonempty_of_mk_lt_mk (h₁.trans_eq (hu A hA).symm)
    obtain ⟨_,F,X,_,hf,fl,_,_,_,hx,xn,eq⟩ :=
      stars A hA a haA b hbA (fun e => ne e.symm) ∅ h₀ (by simp)
    exact (regular_no_capture hr ht hf fl hx xn A).ne eq
  exact obstruction V E κ singular hu ht hm ha
    (dense V E κ singular hu ht hm ha) stars

end HypergraphStars
#print axioms HypergraphStars.main
#print axioms HypergraphStars.two_centre_star
