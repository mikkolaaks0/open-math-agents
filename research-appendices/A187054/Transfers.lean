import OMAStatements.S_oeis_a187054

namespace A187054

open OMA.S_oeis_a187054

def Three (n : ℕ) : Prop :=
  ∃ a b c : ℕ, IsPowerful a ∧ IsPowerful b ∧ IsPowerful c ∧ n = a+b+c

private theorem scaled_square {k : ℕ} (hk : IsPowerful k) {v : ℕ} (hv : 0 < v) :
    IsPowerful (k*v^2) := by
  refine ⟨Nat.mul_pos hk.1 (pow_pos hv _), fun p hp h => ?_⟩
  rcases hp.dvd_mul.mp h with h | h
  · exact dvd_mul_of_dvd_left (hk.2 p hp h) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

private theorem square {x : ℕ} (h : x > 0) : IsPowerful (x^2) := by
  exact ⟨pow_pos h _, fun q hq hd => pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) 2⟩

private theorem eight : IsPowerful 8 := by
  refine ⟨by decide, fun p hp h => ?_⟩
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n := 3) (by simpa using h)
  have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  subst p
  decide

private theorem positive_parallelogram {a b : ℕ} (h : a ≠ b) :
    ∃ d : ℕ, 0 < d ∧ (a+b)^2+d^2 = 2*(a^2+b^2) := by
  rcases le_total a b with hab | hba
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact ⟨t, by omega, by ring⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hba
    exact ⟨t, by omega, by ring⟩

/-- An odd square, an even square, and a nonzero even square give a decomposition
    of twice their sum. Parity enters only in ensuring the unequal coordinates. -/
theorem double_of_mixed_squares (x y t : ℕ) (hx : 0 < x) (ht : 0 < t) (hne : x ≠ y) :
    Three (2*(x^2+y^2+(2*t)^2)) := by
  obtain ⟨d,hd,he⟩ := positive_parallelogram hne
  exact ⟨_,_,_, square (show 0 < x+y by omega), square hd, scaled_square eight ht,
    by nlinarith only [he]⟩

/-- The two odd coordinates can coincide. In that case the positive last
    summand supplies two equal positive squares. -/
theorem half_of_squares (m u v t : ℕ) (ht : 0 < t)
    (hm : 2*m = (2*u+1)^2+(2*v+1)^2+(4*t)^2) : Three m := by
  by_cases heq : u = v
  · subst v
    exact ⟨_,_,_, square (show 0 < 2*u+1 by omega), square (show 0 < 2*t by omega),
      square (show 0 < 2*t by omega), by nlinarith only [hm]⟩
  · obtain ⟨d,hd,he⟩ := positive_parallelogram heq
    exact ⟨_,_,_, square (show 0 < u+v+1 by omega), square hd, scaled_square eight ht,
      by nlinarith only [hm,he]⟩

/-- Applied when m is 7 modulo 8. The square residues 1 and 9 modulo 16
    certify x ≠ y and the root of the square congruent to 4 is 2*t. -/
theorem four_of_double (m x y t : ℕ) (hx : 0 < x) (ht : 0 < t) (hne : x ≠ y)
    (hm : 2*m=x^2+y^2+(2*t)^2) : Three (4*m) := by
  obtain ⟨d,hd,he⟩ := positive_parallelogram hne
  exact ⟨_,_,_, square (show 0 < x+y by omega), square hd, scaled_square eight ht,
    by nlinarith only [hm,he]⟩

theorem residues_for_five_form (x y z : ZMod 8) (h : x^2+y^2+5*z^2=7) :
    x^2=1 ∧ y^2=1 ∧ z^2=1 := by
  revert x y z
  decide +kernel

theorem residues_for_three_form (x y z : ZMod 8) (h : x^2+y^2+3*z^2=7) :
    z^2=1 ∧ ((x^2=0 ∧ y^2=4) ∨ (x^2=4 ∧ y^2=0)) := by
  revert x y z
  decide +kernel

private theorem cube {p : ℕ} (hp : 0 < p) : IsPowerful (p^3) := by
  refine ⟨pow_pos hp _, fun q hq hd => ?_⟩
  exact dvd_trans (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hd) 2)
    (pow_dvd_pow p (by decide : 2 ≤ 3))

theorem nine_of_three_form (x y z : ℕ) (hxy : 0 < x ∨ 0 < y) (hz : 0 < z) :
    Three (9*(x^2+y^2+3*z^2)) := by
  have hz' : IsPowerful (27*z^2) := scaled_square (cube (by decide : 0 < 3)) hz
  by_cases hx : x = 0
  · subst x
    exact ⟨_,_,_, square (show 0 < y by omega), scaled_square eight (show 0 < y by omega),
      hz', by ring⟩
  by_cases hy : y = 0
  · subst y
    exact ⟨_,_,_, square (show 0 < x by omega), scaled_square eight (show 0 < x by omega),
      hz', by ring⟩
  exact ⟨_,_,_, square (show 0 < 3*x by omega), square (show 0 < 3*y by omega), hz',
    by ring⟩

theorem twenty_five_of_five_form (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Three (25*(x^2+y^2+5*z^2)) := by
  have hz' : IsPowerful (125*z^2) := scaled_square (cube (by decide : 0 < 5)) hz
  exact ⟨_,_,_, square (show 0 < 5*x by omega), square (show 0 < 5*y by omega), hz',
    by ring⟩

end A187054

#print axioms A187054.double_of_mixed_squares
#print axioms A187054.half_of_squares
#print axioms A187054.four_of_double
#print axioms A187054.residues_for_five_form
#print axioms A187054.residues_for_three_form
#print axioms A187054.nine_of_three_form
#print axioms A187054.twenty_five_of_five_form
