import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.Basic

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A297844

/-!
For even m, split 32^m - 1 as a difference of squares. For odd m, split
(2^m)^5 - 1 into the linear and cyclotomic factors. Each split is coprime
and at least one factor has to be a fifth power. But a fifth power of an
odd number congruent to ±1 modulo 2^n has its base congruent to the same
sign. The sizes of our factors rule this out.
-/

namespace PowerBlock297844

lemma extract {a b y : ℕ} (hab : a.Coprime b) (hb : 31 ∣ b)
    (h : a * b = 31 * y ^ 5) : ∃ t : ℕ, a = t ^ 5 := by
  obtain ⟨c, hc⟩ := hb
  subst b
  rw [← mul_assoc, mul_comm a, mul_assoc] at h
  have hc := hab.of_dvd_right (dvd_mul_left c 31)
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31) h)

/-- An odd cofactor can be cancelled in a divisibility by a power of two. -/
lemma cancelOdd {a b n : ℕ} (hb : b % 2 = 1) (h : 2 ^ n ∣ a * b) : 2 ^ n ∣ a := by
  have hc := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hb)).symm.pow_left n
  exact hc.dvd_of_dvd_mul_right h

lemma plus {n t : ℕ} (h : 2 ^ n ∣ t ^ 5 - 1)
    (hs : 1 < t ^ 5) (hl : t ^ 5 < (2 ^ n) ^ 5) : False := by
  have ht : 1 < t := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 5
    omega
  have lt : t < 2 ^ n := by
    by_contra! hle
    exact hl.not_ge (Nat.pow_le_pow_left hle 5)
  let d := t ^ 4 + t ^ 3 + t ^ 2 + t + 1
  have ho : d % 2 = 1 := by
    unfold d
    have : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases this with e | e <;> simp [Nat.add_mod, Nat.pow_mod, e]
  have he : t ^ 5 - 1 = (t - 1) * d := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    unfold d
    rw [hu, Nat.add_sub_cancel_left]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [he] at h
  have := Nat.le_of_dvd (show 0 < t - 1 by omega) (cancelOdd ho h)
  omega

lemma minus {n t : ℕ} (hn : 3 ≤ n) (h : 2 ^ n - 1 = t ^ 5) : False := by
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have ht : 1 < t := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 5
    omega
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  rw [hu] at h ht
  let d := u ^ 4 + 3 * u ^ 3 + 4 * u ^ 2 + 2 * u + 1
  have ho : d % 2 = 1 := by
    unfold d
    have : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases this with e | e <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, e]
  have he : (u + 2) * d = 2 ^ n :=
    calc
      _ = (1 + u) ^ 5 + 1 := by unfold d; ring
      _ = _ := by omega
  have hh : 2 ^ n ∣ u + 2 := cancelOdd ho (dvd_of_eq he.symm)
  have := Nat.le_of_dvd (by omega : 0 < u + 2) hh
  have hd : 1 < d := by unfold d; omega
  nlinarith

lemma even_case (r y : ℕ) (hr : 0 < r) (he : 31 * y ^ 5 + 1 = 32 ^ (r + r)) : False := by
  let x := 2 ^ (5 * r)
  have ex : x = 32 ^ r := by unfold x; rw [pow_mul]; rfl
  have hx : 2 ≤ x := by
    rw [ex]
    exact le_trans (by decide : 2 ≤ 32 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  have hd : 31 ∣ x - 1 := by
    rw [ex, Nat.dvd_iff_mod_eq_zero]
    have hd := Nat.pow_sub_one_mod_pow_sub_one 32 1 r
    rw [Nat.mod_one, pow_zero] at hd
    exact hd
  have hc : (x + 1).Coprime (x - 1) := by
    have h2 : 2 ∣ x := dvd_pow_self 2 (by omega : 5 * r ≠ 0)
    have hodd : Odd (x - 1) := Nat.odd_iff.mpr (by omega)
    rw [show x + 1 = 2 + (x - 1) by omega, Nat.coprime_add_self_left]
    exact (Nat.coprime_two_right.mpr hodd).symm
  have h : (x + 1) * (x - 1) = 31 * y ^ 5 := by
    rw [pow_add, ← ex] at he
    have h0 := Nat.sub_add_cancel (by omega : 1 ≤ x)
    nlinarith
  obtain ⟨t, ht⟩ := extract hc hd h
  have hx' := Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 5)
  exact plus (n := 5 * r) (t := t) (by rw [← ht, Nat.add_sub_cancel])
    (by omega) (by change t ^ 5 < x ^ 5; nlinarith)

lemma odd_case (m y : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (he : 31 * y ^ 5 + 1 = 32 ^ m) : False := by
  let x := 2 ^ m
  let b := x ^ 4 + x ^ 3 + x ^ 2 + x + 1
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have h0 := Nat.sub_add_cancel (by omega : 1 ≤ x)
  have hb : (x - 1) * b + 1 = x ^ 5 := by
    unfold b
    linear_combination (x^4 + x^3 + x^2 + x + 1) * h0
  have h : (x - 1) * b = 31 * y ^ 5 := by
    have hx5 : x ^ 5 = 32 ^ m := by unfold x; rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
    omega
  have hc : (x - 1).Coprime b := by
    have hh : b = (x - 1) * (x ^ 3 + 2 * x ^ 2 + 3 * x + 4) + 5 := by
      unfold b
      symm
      linear_combination (x ^ 3 + 2 * x ^ 2 + 3 * x + 4) * h0
    rw [hh, Nat.coprime_mul_left_add_right, Nat.coprime_comm]
    apply (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
    intro hd
    have hm5 : (2 : ZMod 5) ^ m = 1 := by
      obtain ⟨v,hv⟩ := hd
      have hh' : 2 ^ m = 5 * v + 1 := by change x = _; omega
      have := congrArg (fun z : ℕ => (z : ZMod 5)) hh'
      simpa [show (5 : ZMod 5) = 0 by decide] using this
    obtain ⟨j,hj⟩ := ho
    have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rw [← Nat.mod_add_div m 4, pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide,
      one_pow, mul_one] at hm5
    rcases hm4 with h1 | h3
    · rw [h1] at hm5; exact (by decide : (2:ZMod 5)^1 ≠ 1) hm5
    · rw [h3] at hm5; exact (by decide : (2:ZMod 5)^3 ≠ 1) hm5
  have hd : 31 ∣ (x - 1) * b := by rw [h]; exact dvd_mul_right _ _
  rcases (show Nat.Prime 31 by decide).dvd_mul.mp hd with ha | hb'
  · obtain ⟨t, ht⟩ := extract hc.symm ha ((Nat.mul_comm b _).trans h)
    have hd' : x ∣ t ^ 5 - 1 := by
      rw [← ht]
      unfold b
      rw [Nat.add_sub_cancel]
      exact ⟨x ^ 3 + x ^ 2 + x + 1, by ring⟩
    have hl : 1 < t ^ 5 := by rw [← ht]; unfold b; omega
    have hs : t ^ 5 < x ^ 5 := by nlinarith
    exact plus hd' hl hs
  · obtain ⟨t, ht⟩ := extract hc hb' h
    exact minus hm ht

end PowerBlock297844

open PowerBlock297844 in
theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H2 := by
  intro e y he h
  rcases Nat.even_or_odd (e + 1) with ⟨r, hr⟩ | ho
  · rw [hr] at h
    exact even_case r y (by omega) h
  · exact odd_case (e + 1) y (by omega) ho h
