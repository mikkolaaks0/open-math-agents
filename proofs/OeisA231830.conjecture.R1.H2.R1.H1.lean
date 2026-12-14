import OMAReductions.R_OeisA231830_conjecture_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

-- Credit: @mikkolaaks0
-- On the orbit for A231830, a hit at -1 forces the next state to be zero.
-- Hence no state can repeat up to the hit, and each occupies a pair of
-- nonzero square roots in the field. This gives a bound on the hit index.
theorem OMA.solution : OMA.R_OeisA231830_conjecture_R1_H2_R1.H1 := by
  intro p hp hmod _ r r0 step n hit
  let : Fact p.Prime := ⟨hp⟩
  let u (i : ℕ) : ZMod p := r i
  have next (i : ℕ) : u (i+1) = u i * (u i + 1) ^ 2 := by
    unfold u
    rw [step, ZMod.natCast_mod]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have last : u n + 1 = 0 := by
    rw [show u n = (r n : ZMod p) from rfl, ← Nat.cast_add_one, hit, ZMod.natCast_self]
  have equal (i j k : ℕ) (e : u i = u j) : u (i+k) = u (j+k) := by
    induction k with
    | zero => exact e
    | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, next, next (j+k), ih]
  have absorb (i j : ℕ) (le : i ≤ j) (z : u i = 0) : u j = 0 := by
    induction j, le using Nat.le_induction with
    | base => exact z
    | succ j _ ih => rw [next, ih, zero_mul]
  have alive (i : ℕ) (le : i ≤ n) : u i ≠ 0 := by
    intro z
    have := absorb i n le z
    rw [this, zero_add] at last
    exact one_ne_zero last
  have fresh (i j : ℕ) (ij : i < j) (jn : j ≤ n) (e : u i = u j) : False := by
    have en := equal i j (n-j) e
    rw [show j + (n-j) = n by omega] at en
    have z : u (i+(n-j)+1) = 0 := by rw [next, en, last, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact alive _ (by omega) z
  have roots (i : ℕ) : ∃ x : ZMod p, x ^ 2 = u i := by
    induction i with
    | zero => exact ⟨2, by unfold u; rw [r0]; norm_num⟩
    | succ i ih =>
      obtain ⟨x,hx⟩ := ih
      exact ⟨x * (u i + 1), by rw [mul_pow, hx, next]⟩
  choose x hx using roots
  let f (z : Bool × Fin (n+1)) := if z.1 then x z.2 else -x z.2
  have sq (z : Bool × Fin (n+1)) : f z ^ 2 = u z.2 := by
    unfold f
    split <;> simp only [neg_sq, hx]
  have avoids : (0 : ZMod p) ∉ Set.range f := by
    rintro ⟨z,h⟩
    apply alive z.2 (Nat.le_of_lt_succ z.2.isLt)
    rw [← sq, h, zero_pow (by decide : 2 ≠ 0)]
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have eu : u ↑i = u ↑j := by rw [← sq (b,i), ← sq (c,j), h]
    have eq : i = j := by
      rcases lt_trichotomy i.val j.val with l | e | l
      · exact (fresh i j l (Nat.le_of_lt_succ j.isLt) eu).elim
      · exact Fin.ext e
      · exact (fresh j i l (Nat.le_of_lt_succ i.isLt) eu.symm).elim
    subst j
    have diff : -x i ≠ x i := by
      intro he
      rcases (ZMod.neg_eq_self_iff _).mp he with hz | hd
      · exact alive i (Nat.le_of_lt_succ i.isLt) (by rw [← hx, hz]; simp)
      · omega
    cases b <;> cases c
    · rfl
    · exact (diff h).elim
    · exact (diff h.symm).elim
    · rfl
  have bound := Fintype.card_lt_of_injective_of_notMem f inj avoids
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card] at bound
  omega
