import OMAStatements.S_mo_337954
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
A divisor and square test for the sign pattern in MathOverflow 337954.

Order the positive terms so that x ≤ y. Set a = z-y, b = z-x and
s = x+y-z. The equation forces s = 3t and
    a b (a+b+6t) = 9t³-1.
For each t one need only factor 9t³-1 and inspect the small divisors a.
The smaller gap satisfies a²(2a+6t) ≤ 9t³-1 and in particular 16a < 17t. The other gap is fixed by
one square test with a positive discriminant. There is no upper cutoff on t.

The forward lemmas below establish that this restricted search does
not lose a solution. The two tasks left by the reduction are finding
a square in this family and the uniform conversion from a square
discriminant to a positive integral root. No witness is asserted here.

Problem source https://mathoverflow.net/questions/337954
For the wider signed search see Booker and Sutherland, On a question
of Mordell, https://arxiv.org/abs/2007.01209. No computational search
bound or unproved number theoretic assumption enters the conversion.
-/

namespace OMA.R_mo_337954_R1

/-- A one-parameter family of finite divisor searches. -/
def H1 : Prop :=
  ∃ t a : ℕ, 1 < t ∧ 0 < a ∧ a^2 * (2*a+6*t) ≤ 9*t^3-1 ∧
    a ∣ 9*t^3-1 ∧ IsSquare ((a+6*t)^2 + 4*((9*t^3-1)/a))

/-- Integer root recovery, independent of the cubic equation. -/
def H2 : Prop :=
  ∀ C n : ℕ, 0 < n → IsSquare (C^2+4*n) → ∃ b : ℕ, 0 < b ∧ b*(b+C) = n

lemma from_gaps {a b t : ℕ} (ht : 1 < t) (ha : 0 < a) (hab : a ≤ b)
    (h : a*b*(a+b+6*t)+1 = 9*t^3) : H1 := by
  have hn : 9*t^3-1 = a * (b*(b+(a+6*t))) := by
    rw [← h, Nat.add_sub_cancel]
    ring
  refine ⟨t, a, ht, ha, ?_, ⟨_, hn⟩, ?_⟩
  · rw [hn, pow_two]
    calc
      _ ≤ a*b*(a+b+6*t) := by
        rw [two_mul]
        gcongr
      _ = _ := by ring
  · rw [hn, Nat.mul_div_cancel_left _ ha]
    exact ⟨2*b+a+6*t, by ring⟩

/-- A linear cutoff for enumerating candidates without large products. -/
lemma divisor_cutoff {a t : ℕ} (ht : 1 < t) (h : a^2*(2*a+6*t) ≤ 9*t^3-1) :
    16*a < 17*t := by
  by_contra hn
  have ht3 := Nat.pow_le_pow_left (show 2 ≤ t by omega) 3
  have hlt : a^2*(2*a+6*t) < 9*t^3 := by omega
  have u : 17*t ≤ 16*a := by omega
  have hbound : (17*t)^2*(2*(17*t)+6*(16*t)) ≤ (16*a)^2*(2*(16*a)+6*(16*t)) := by
    gcongr
  nlinarith only [hbound, hlt, ht3]

lemma ordered_search {x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z)
    (h : x^3+y^3 = z^3+3) (hne : (x,y,z) ≠ (4,4,5)) : H1 := by
  have hyz : y < z := by
    by_contra hn
    have hzle : z ≤ y := by omega
    have hx1 : x = 1 := by
      by_contra h2
      have hh := Nat.pow_le_pow_left (show 2 ≤ x by omega) 3
      have hl := Nat.pow_le_pow_left hzle 3
      omega
    by_cases he : z = y
    · subst x
      subst y
      omega
    have hb := Nat.pow_le_pow_left (show z+1 ≤ y by omega) 3
    subst x
    nlinarith
  have hsum : z < x+y := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show x+y ≤ z by omega) 3
    nlinarith [Nat.zero_le (x^2*y), Nat.zero_le (x*y^2)]
  let a := z-y
  let b := z-x
  let s := x+y-z
  have ha : 0 < a := by unfold a; omega
  have hab : a ≤ b := by unfold a b; omega
  have hs : 0 < s := by unfold s; omega
  have ex : x = a+s := by unfold a s; omega
  have ey : y = b+s := by unfold b s; omega
  have ez : z = a+b+s := by unfold a b s; omega
  rw [ex, ey, ez] at h
  have hd : s^3 = 3*(1+a*b*(a+b+2*s)) := by nlinarith only [h]
  obtain ⟨t, et⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ s^3 from ⟨_, hd⟩)
  rw [et] at hd
  have he : a*b*(a+b+6*t)+1 = 9*t^3 := by nlinarith only [hd]
  have ht : 1 < t := by
    by_contra hsmall
    have ht1 : t = 1 := by omega
    subst t
    have hu := Nat.le_mul_of_pos_left (a+b+6*1) (Nat.mul_pos ha (ha.trans_le hab))
    have ea : a = 1 := by omega
    have eb : b = 1 := by omega
    apply hne
    exact Prod.ext (show x = 4 by omega) (Prod.ext (show y = 4 by omega) (show z = 5 by omega))
  exact from_gaps ht ha hab he

/-- Necessity, including the opposite ordering of the first two variables. -/
lemma search_of_solution {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^3+y^3 = z^3+3) (hne : (x,y,z) ≠ (4,4,5)) : H1 := by
  rcases le_total x y with hxy | hyx
  · exact ordered_search hx hxy hz h hne
  · apply ordered_search hy hyx hz (by rw [add_comm, h])
    simpa [Prod.mk.injEq, and_left_comm, and_comm, and_assoc] using hne

theorem main : H1 → H2 → type_of% @OMA.S_mo_337954.main := by
  rintro ⟨t, a, ht, ha, _, hd, hs⟩ roots
  have hp : 0 < 9*t^3-1 := by
    have := Nat.pow_le_pow_left (show 2 ≤ t by omega) 3
    omega
  have he := Nat.mul_div_cancel' hd
  have hq : 0 < (9*t^3-1)/a := by
    by_contra hzero
    rw [Nat.eq_zero_of_not_pos hzero, mul_zero] at he
    omega
  obtain ⟨b, hb, eb⟩ := roots (a+6*t) _ hq hs
  rw [← eb] at he
  have hh : a*(b*(b+(a+6*t)))+1 = 9*t^3 := by omega
  refine ⟨a+3*t, b+3*t, a+b+3*t, by omega, by omega, by omega, ?_, ?_⟩
  · nlinarith only [hh]
  · intro equal
    have ex : a+3*t = 4 := congrArg Prod.fst equal
    omega

end OMA.R_mo_337954_R1
