import OMAReductions.R_mse_4941096_R4

/-!
# Saturated periodic words for the integer-line digraph

Count each possible undirected edge by its left endpoint modulo the period
and its positive length in ℤ. Keeping the length matters for short periods.
Saturation orients every edge and makes every degree exactly W.

Two out-neighbours at distance at least 2W−1 would have almost disjoint
out-neighbourhoods. The two-step bound prohibits this. First this forces
all length-W edges to point the same way, then it rules out even a single
edge pointing the other way by considering the longest such edge.
-/

open Finset
open OMA.S_mse_4941096

namespace WidthObstruction

/-- Count edge slots, retaining their true integer lengths even if q = 1. -/
private theorem saturate {q W : ℕ} [NeZero q] (s : ZMod q → Finset ℤ)
    (bounds : ∀ i, ∀ d ∈ s i, -(W : ℤ) ≤ d ∧ d ≤ W ∧ d ≠ 0)
    (orient : ∀ i, ∀ d ∈ s i, -d ∉ s (i + (d : ZMod q)))
    (large : ∀ i, W ≤ (s i).card) :
    (∀ i, (s i).card = W) ∧
    ∀ i, ∀ d : ℤ, 1 ≤ d → d ≤ W → d ∈ s i ∨ -d ∈ s (i + (d : ZMod q)) := by
  classical
  let E := (univ : Finset (ZMod q)).sigma (fun i => s i)
  let T := (univ : Finset (ZMod q)) ×ˢ Icc (1 : ℤ) (W : ℤ)
  let f : (Σ _ : ZMod q, ℤ) → ZMod q × ℤ :=
    fun e => if 0 < e.2 then (e.1, e.2) else (e.1 + (e.2 : ZMod q), -e.2)
  have incl : E.image f ⊆ T := by
    intro x hx
    obtain ⟨⟨i,d⟩,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hu,hn⟩ := bounds i d (mem_sigma.mp hd).2
    dsimp [f]
    split <;> apply mem_product.mpr <;> exact ⟨mem_univ _, mem_Icc.mpr (by omega)⟩
  have inj : Set.InjOn f (E : Set (Σ _ : ZMod q, ℤ)) := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb he
    have hi : a ∈ s i := (mem_sigma.mp ha).2
    have hj : b ∈ s j := (mem_sigma.mp hb).2
    dsimp [f] at he
    split_ifs at he <;> obtain ⟨h,u⟩ := Prod.mk.inj he
    · subst j; subst b; rfl
    · exfalso
      exact orient j b hj (by rw [← h, ← u]; exact hi)
    · exfalso
      exact orient i a hi (by rw [h, u]; exact hj)
    · have eq : a = b := by omega
      subst b
      have eq := add_right_cancel h
      subst j
      rfl
  have cE : (E.image f).card = ∑ i, (s i).card := by
    rw [card_image_of_injOn inj]
    exact card_sigma _ _
  have cT : T.card = ∑ _ : ZMod q, W := by
    dsimp [T]
    rw [card_product, Int.card_Icc, sum_const, smul_eq_mul]
    simp
  have exactly : E.image f = T := by
    apply eq_of_subset_of_card_le incl
    rw [cE, cT]
    exact sum_le_sum fun i _ => large i
  constructor
  · intro i
    apply le_antisymm _ (large i)
    by_contra! h
    have lt : (∑ _ : ZMod q, W) < ∑ j, (s j).card :=
      sum_lt_sum (fun j _ => large j) ⟨i, mem_univ _, h⟩
    rw [← cE, exactly, cT] at lt
    exact (lt_irrefl _ lt)
  · intro i d hd hw
    have haveSlot : (i,d) ∈ E.image f := by
      rw [exactly]
      exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨hd,hw⟩⟩
    obtain ⟨⟨j,a⟩,ha,eq⟩ := mem_image.mp haveSlot
    have hj : a ∈ s j := (mem_sigma.mp ha).2
    dsimp [f] at eq
    split at eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    · exact Or.inl hj
    · right
      simpa using hj

/-- Each of the two first neighbours is missed by both their out-sets.
Consequently those out-sets must have at least two common points. -/
private theorem overlap {W : ℕ} {o : ℤ → Finset ℤ}
    (deg : ∀ v, (o v).card = W) (tight : ∀ v, (o v).card = (second o v).card)
    (loop : ∀ v, v ∉ o v) {v a b : ℤ} (ha : a ∈ o v) (hb : b ∈ o v)
    (hne : a ≠ b) (hab : b ∉ o a) (hba : a ∉ o b) :
    1 < (o a ∩ o b).card := by
  let U := (o v).biUnion o
  have cu : (U ∪ o v).card = W + W := by
    rw [← card_sdiff_add_card]
    change (second o v).card + (o v).card = _
    rw [← tight, deg]
  have sub : insert a (insert b (o a ∪ o b)) ⊆ U ∪ o v := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ ha
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ hb
    apply mem_union_left
    rcases mem_union.mp hx with h | h
    · exact mem_biUnion.mpr ⟨a,ha,h⟩
    · exact mem_biUnion.mpr ⟨b,hb,h⟩
  have an : a ∉ insert b (o a ∪ o b) := by simp [hne, loop, hba]
  have bn : b ∉ o a ∪ o b := by simp [hab, loop]
  have c := card_le_card sub
  rw [card_insert_of_notMem an, card_insert_of_notMem bn, cu] at c
  have z := card_union_add_card_inter (o a) (o b)
  rw [deg, deg] at z
  omega

/-- Near the extreme possible separation, the common interval has
at most two points, one of which is the forbidden return to v. -/
private theorem close {W : ℕ} {o : ℤ → Finset ℤ}
    (deg : ∀ v, (o v).card = W) (tight : ∀ v, (o v).card = (second o v).card)
    (loop : ∀ v, v ∉ o v) (no : ∀ v w, w ∈ o v → v ∉ o w)
    (bound : ∀ v w, w ∈ o v → v-W ≤ w ∧ w ≤ v+W) (hw : 4 ≤ W)
    {v a b : ℤ} (ha : a ∈ o v) (hb : b ∈ o v) : b-a < 2*(W : ℤ)-1 := by
  by_contra! h
  have va := bound _ _ ha
  have vb := bound _ _ hb
  have c := overlap deg tight loop ha hb (by omega)
    (fun x => by have := bound _ _ x; omega) (fun x => by have := bound _ _ x; omega)
  apply (not_le_of_gt c)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  have i₁ := bound _ _ ia
  have i₂ := bound _ _ ib
  have j₁ := bound _ _ ja
  have j₂ := bound _ _ jb
  have iv : i ≠ v := fun eq => no _ _ ha (eq ▸ ia)
  have jv : j ≠ v := fun eq => no _ _ ha (eq ▸ ja)
  omega


/-- The longest positive and negative steps cannot start at the same vertex. -/
private theorem ends {W : ℕ} {o : ℤ → Finset ℤ}
    (deg : ∀ v, (o v).card = W) (tight : ∀ v, (o v).card = (second o v).card)
    (loop : ∀ v, v ∉ o v) {B F : ℤ} (hB : 0 < B) (hF : 0 < F)
    (bounds : ∀ v w, w ∈ o v → v-B ≤ w ∧ w ≤ v+F)
    {v : ℤ} (ha : v-B ∈ o v) (hb : v+F ∈ o v) : False := by
  have c := overlap deg tight loop ha hb (by omega)
    (fun x => by have := bounds _ _ x; omega) (fun x => by have := bounds _ _ x; omega)
  apply (not_le_of_gt c)
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  have i₁ := bounds _ _ ia
  have i₂ := bounds _ _ ib
  have j₁ := bounds _ _ ja
  have j₂ := bounds _ _ jb
  omega

/-- If one positive W-step occurs then the separation bound forces more of them.
Starting at v, it gives steps at v+W and at v+1−2W. Thus the set of starts
is closed under adding one, and the negative shift gives all earlier starts. -/
private theorem force {q W : ℕ} (hq : 0 < q) {o : ℤ → Finset ℤ} (hw : 4 ≤ W)
    (full : ∀ a b : ℤ, a < b → b ≤ a+W → b ∈ o a ∨ a ∈ o b)
    (sep : ∀ v a b : ℤ, a ∈ o v → b ∈ o v → b-a < 2*(W : ℤ)-1)
    (periodic : ∀ i : ℤ, i+W ∈ o i → i+q+W ∈ o (i+q))
    {v : ℤ} (h : v+W ∈ o v) : ∀ i : ℤ, i+W ∈ o i := by
  let P (x : ℤ) := x+W ∈ o x
  have forward (x : ℤ) (hx : P x) : P (x+W) := by
    have step (i : ℤ) (h : i+W ∈ o i) : i ∈ o (i-W) := by
      rcases full (i-W) i (by omega) (by omega) with H | H
      · exact H
      · have := sep _ _ _ H h
        omega
    have chain (n : ℕ) : P (x - (n:ℤ)*W) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, sub_zero]
        exact hx
      | succ n ih =>
        have prev := step (x - (n:ℤ)*W) ih
        rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
        unfold P
        rw [sub_add_cancel]
        exact prev
    have H := chain (q-1)
    have eq : x - ((q-1:ℕ):ℤ)*W + (q:ℤ)*W = x+W := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, sub_mul, one_mul]
      omega
    have Pper (y : ℤ) (hn : P y) (m : ℕ) : P (y + (m:ℤ)*q) := by
      induction m with
      | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hn
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        exact periodic (y+(m:ℤ)*q) ih
    have K := Pper _ H W
    rw [mul_comm (W : ℤ) (q : ℤ), eq] at K
    exact K
  have back (x : ℤ) (hx : P x) : P (x+1-2*W) := by
    let u : ℤ := x+1-W
    have ux : x ∈ o u := by
      rcases full u x (by dsimp [u]; omega) (by dsimp [u]; omega) with z | z
      · exact z
      · have := sep _ _ _ z (show x+W ∈ o x from hx)
        dsimp [u] at this
        omega
    have prev : u ∈ o (u-W) := by
      rcases full (u-W) u (by omega) (by omega) with z | z
      · exact z
      · have := sep _ _ _ z ux
        dsimp [u] at this
        omega
    change x+1-2*(W : ℤ)+W ∈ o (x+1-2*(W : ℤ))
    rw [show x+1-2*(W : ℤ)+W = u by dsimp [u]; omega,
        show x+1-2*(W : ℤ) = u-W by dsimp [u]; omega]
    exact prev
  have succ (x : ℤ) (hx : P x) : P (x+1) := by
    have H := forward _ (forward _ (back x hx))
    rwa [show x+1-2*(W : ℤ)+W+W = x+1 by omega] at H
  have reach (x : ℤ) (hx : P x) (n : ℕ) : P (x+n) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using hx
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact succ _ ih
  have pred (x : ℤ) (hx : P x) : P (x-1) := by
    have H := reach _ (back x hx) (2*W-2)
    rwa [show x+1-2*(W : ℤ)+((2*W-2 : ℕ) : ℤ) = x-1 by omega] at H
  have down (n : ℕ) : P (v-n) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, sub_zero]
      exact h
    | succ n ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact pred _ ih
  intro i
  rcases le_total i v with le | le
  · have H := down (v-i).toNat
    rw [show v-((v-i).toNat : ℤ) = i by omega] at H
    exact H
  · have H := reach v h (i-v).toNat
    rw [show v+((i-v).toNat : ℤ) = i by omega] at H
    exact H

/-- The two crossing directions supply positive and negative steps. -/
private theorem impossible {W q : ℕ} (hw : 4 ≤ W) (hq : 0 < q)
    (o : ℤ → Finset ℤ)
    (deg : ∀ v, (o v).card = W) (tight : ∀ v, (o v).card = (second o v).card)
    (loop : ∀ v, v ∉ o v) (no : ∀ v w, w ∈ o v → v ∉ o w)
    (bound : ∀ v w, w ∈ o v → v-W ≤ w ∧ w ≤ v+W)
    (full : ∀ a b : ℤ, a < b → b ≤ a+W → b ∈ o a ∨ a ∈ o b)
    (periodic : ∀ i : ℤ, i+W ∈ o i → i+q+W ∈ o (i+q))
    (pos : ∃ v w : ℤ, v < w ∧ w ∈ o v)
    (neg : ∃ v w : ℤ, w < v ∧ w ∈ o v) : False := by
  classical
  let S := (Icc (-(W:ℤ)) W).filter fun d => ∃ v : ℤ, v+d ∈ o v
  have step (v w : ℤ) (h : w ∈ o v) : w-v ∈ S := by
    have := bound v w h
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), v, by rwa [show v+(w-v)=w by omega]⟩
  obtain ⟨u,v,hu,huv⟩ := pos
  obtain ⟨x,y,hx,hxy⟩ := neg
  have ne : S.Nonempty := ⟨v-u,step u v huv⟩
  by_cases right : ∃ i : ℤ, i+W ∈ o i
  · obtain ⟨i,hi⟩ := right
    have all := force hq hw full (fun _ _ _ a b => close deg tight loop no bound hw a b)
      periodic hi
    let B := -S.min' ne
    have Bpos : 0 < B := by
      have := S.min'_le _ (step x y hxy)
      dsimp [B]
      omega
    obtain ⟨j,hj⟩ := (mem_filter.mp (S.min'_mem ne)).2
    have back : j-B ∈ o j := by simpa [B] using hj
    apply ends deg tight loop Bpos (show (0:ℤ) < W by omega) _ back (all j)
    intro a b h
    have lower := S.min'_le _ (step a b h)
    have := (bound a b h).2
    dsimp [B]
    omega
  · let F := S.max' ne
    have Fpos : 0 < F := by
      have := S.le_max' _ (step u v huv)
      dsimp [F]
      omega
    obtain ⟨j,hj⟩ := (mem_filter.mp (S.max'_mem ne)).2
    have back : j-W ∈ o j := by
      rcases full (j-W) j (by omega) (by omega) with z | z
      · exact False.elim (right ⟨j-W, by rwa [sub_add_cancel]⟩)
      · exact z
    apply ends deg tight loop (show (0:ℤ) < W by omega) Fpos _ back hj
    intro a b h
    have upper := S.le_max' _ (step a b h)
    have := (bound a b h).1
    dsimp [F]
    omega


/-- Translate a local window by k. In the two-step row, x.toNat can be
undone because every first neighbour is a nonnegative window index. -/
private theorem window {o : ℤ → Finset ℤ} {W : ℕ} (k : ℤ) (r : ℕ → Finset ℤ)
    (bounds : ∀ v w, w ∈ o v → v-W ≤ w ∧ w ≤ v+W)
    (mem : ∀ i : ℕ, ∀ x : ℤ, x ∈ r i ↔ k+x ∈ o (k+i))
    (ok : W ≤ (r W).card ∧ (W : ℤ) ∉ r W ∧
      (∀ x ∈ r W, (W : ℤ) ∉ r x.toNat) ∧
      (r W).card = ((r W).biUnion (fun x => r x.toNat) \ r W).card ∧
      (∃ u v : Fin (2*W+1), u.val ≤ W ∧ W < v.val ∧ (v.val : ℤ) ∈ r u.val) ∧
      (∃ u v : Fin (2*W+1), W < u.val ∧ v.val ≤ W ∧ (v.val : ℤ) ∈ r u.val)) :
    W ≤ (o (k+W)).card ∧ k+W ∉ o (k+W) ∧
      (∀ w ∈ o (k+W), k+W ∉ o w) ∧
      (o (k+W)).card = (second o (k+W)).card ∧
      (∃ v w : ℤ, v < w ∧ w ∈ o v) ∧ (∃ v w : ℤ, w < v ∧ w ∈ o v) := by
  obtain ⟨hd,hl,hn,ht,⟨u,v,hu,hv,he⟩,⟨a,b,ha,hb,hf⟩⟩ := ok
  have shift (S T : Finset ℤ) (eq : ∀ z, z ∈ S ↔ k+z ∈ T) : S.card = T.card := by
    have same : S.image (k+·) = T := by
      ext z
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (eq i).mp hi
      · intro hz
        exact mem_image.mpr ⟨z-k,(eq _).mpr (by rwa [show k+(z-k)=z by omega]), by omega⟩
    rw [← same, card_image_of_injective _ (add_right_injective k)]
  have nonneg {x : ℤ} (h : x ∈ r W) : 0 ≤ x := by
    have := bounds _ _ ((mem W _).mp h)
    omega
  have go {x : ℤ} (h : x ∈ r W) (z : ℤ) : z ∈ r x.toNat ↔ k+z ∈ o (k+x) := by
    rw [mem, Int.toNat_of_nonneg (nonneg h)]
  have card := shift _ _ (mem W)
  rw [card] at hd ht
  refine ⟨hd, fun h => hl ((mem _ _).mpr h), ?_, ht.trans ?_,
    ⟨k+u.val,k+v.val,by omega,(mem _ _).mp he⟩,
    ⟨k+a.val,k+b.val,by omega,(mem _ _).mp hf⟩⟩
  · intro w hw h
    have hw' : w-k ∈ r W := (mem _ _).mpr (by rwa [show k+(w-k)=w by omega])
    apply hn _ hw'
    apply (go hw' _).mpr
    rwa [show k+(w-k)=w by omega]
  · apply shift
    intro z
    simp only [second, mem_sdiff, mem_biUnion]
    rw [mem W z]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨x,hx,hz⟩
      exact ⟨k+x,(mem _ _).mp hx,(go hx _).mp hz⟩
    · rintro ⟨w,hw,hz⟩
      have hw' : w-k ∈ r W := (mem _ _).mpr (by rwa [show k+(w-k)=w by omega])
      exact ⟨w-k,hw',(go hw' _).mpr (by rwa [show k+(w-k)=w by omega])⟩

/-- Saturation and separation apply on the lift of any word to ℤ. -/
private theorem liftWord {q W : ℕ} (hw : 4 ≤ W) (hq : 0 < q) [NeZero q]
    (s : ZMod q → Finset ℤ) (o : ℤ → Finset ℤ)
    (arcs : ∀ v w : ℤ, w ∈ o v ↔ w-v ∈ s (v : ZMod q))
    (bounds : ∀ v w, w ∈ o v → v-W ≤ w ∧ w ≤ v+W)
    (ok : ∀ i : ℤ, W ≤ (o i).card ∧ i ∉ o i ∧ (∀ w ∈ o i, i ∉ o w) ∧
      (o i).card = (second o i).card ∧
      (∃ v w : ℤ, v < w ∧ w ∈ o v) ∧ (∃ v w : ℤ, w < v ∧ w ∈ o v)) : False := by
  have rep (i : ZMod q) : ((i.val : ℤ) : ZMod q) = i := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have arc (i : ZMod q) (d : ℤ) (h : d ∈ s i) : (i.val:ℤ)+d ∈ o i.val := by
    rw [arcs, rep, add_sub_cancel_left]
    exact h
  have cards (v : ℤ) : (o v).card = (s (v : ZMod q)).card := by
    have eq : (o v).image (· - v) = s (v : ZMod q) := by
      ext z
      constructor
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_image.mp h
        exact (arcs _ _).mp hw
      · intro hz
        exact mem_image.mpr ⟨v+z, (arcs _ _).mpr (by rwa [add_sub_cancel_left]),
          add_sub_cancel_left _ _⟩
    have inj : Function.Injective (fun w : ℤ => w-v) := by
      intro a b h
      change a-v = b-v at h
      omega
    rw [← eq, card_image_of_injective _ inj]
  have lt (i : ZMod q) (d : ℤ) (hd : d ∈ s i) : -(W : ℤ) ≤ d ∧ d ≤ W ∧ d ≠ 0 := by
    have h := arc i d hd
    have := bounds _ _ h
    refine ⟨by omega,by omega,?_⟩
    rintro rfl
    rw [add_zero] at h
    exact (ok _).2.1 h
  have orient (i : ZMod q) (d : ℤ) (hd : d ∈ s i) : -d ∉ s (i + (d : ZMod q)) := by
    intro h
    apply (ok i.val).2.2.1 _ (arc i d hd)
    rw [arcs, show (i.val:ℤ)-(i.val+d) = -d by omega, Int.cast_add, rep]
    exact h
  have large (i : ZMod q) : W ≤ (s i).card := by
    have le := (ok i.val).1
    rwa [cards, rep] at le
  obtain ⟨eq,full⟩ := saturate s lt orient large
  have deg (i : ℤ) : (o i).card = W := (cards i).trans (eq _)
  apply impossible hw hq o deg (fun i => (ok i).2.2.2.1)
    (fun i => (ok i).2.1) (fun i => (ok i).2.2.1) bounds _ _
    (ok 0).2.2.2.2.1 (ok 0).2.2.2.2.2
  · intro a b hab hw'
    rw [arcs, arcs b]
    rcases full (a : ZMod q) (b-a) (by omega) (by omega) with h | h
    · exact Or.inl h
    · rw [neg_sub, Int.cast_sub, show (a : ZMod q)+((b : ZMod q)-a) = (b : ZMod q) by
            rw [add_comm, sub_add_cancel]] at h
      exact Or.inr h
  · intro i h
    rw [arcs, add_sub_cancel_left] at h
    rw [arcs, add_sub_cancel_left, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
    exact h

end WidthObstruction

open WidthObstruction

theorem OMA.solution : OMA.R_mse_4941096_R4.H2 := by
  classical
  intro W hw q hq _ word
  let _ : NeZero q := ⟨hq.ne'⟩
  let s (i : ZMod q) : Finset ℤ :=
    (word ⟨i.val,i.val_lt⟩).image (fun d => (d.val : ℤ) - W)
  let o (v : ℤ) := (s (v : ZMod q)).image (v+·)
  have arcs (v w : ℤ) : w ∈ o v ↔ w-v ∈ s (v : ZMod q) := by
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      rwa [add_sub_cancel_left]
    · intro h
      exact mem_image.mpr ⟨w-v,h, by omega⟩
  have bound (v w : ℤ) (h : w ∈ o v) : v-W ≤ w ∧ w ≤ v+W := by
    obtain ⟨d,_,he⟩ := mem_image.mp ((arcs v w).mp h)
    change (d.val:ℤ)-W = w-v at he
    have := d.isLt
    omega
  by_contra fail
  apply liftWord hw hq s o arcs bound
  intro v
  let k := v - W
  let j : Fin q := ⟨(k : ZMod q).val, (k : ZMod q).val_lt⟩
  let row (i : ℕ) := (word ⟨(j.val+i)%q,Nat.mod_lt _ hq⟩).image
    (fun d => (i : ℤ) + d.val - W)
  have mem (i : ℕ) (x : ℤ) : x ∈ row i ↔ k+x ∈ o (k+i) := by
    have idx : (⟨(j.val+i)%q,Nat.mod_lt _ hq⟩ : Fin q) =
        ⟨((k+(i:ℤ):ℤ) : ZMod q).val, ZMod.val_lt _⟩ := by
      apply Fin.ext
      change (j.val+i)%q = ((k+(i:ℤ):ℤ) : ZMod q).val
      rw [← ZMod.val_natCast, Nat.cast_add, Int.cast_add, Int.cast_natCast]
      dsimp [j]
      rw [ZMod.natCast_zmod_val]
    rw [arcs]
    dsimp only [row,s]
    rw [idx]
    constructor
    · intro hx
      obtain ⟨d,hd,he⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨d, hd, by omega⟩
    · intro hx
      obtain ⟨d,hd,he⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨d, hd, by omega⟩
  have all := window k row bound mem (of_not_not (fun h => fail ⟨j,h⟩))
  rwa [show k+(W:ℤ)=v by dsimp [k]; omega] at all
