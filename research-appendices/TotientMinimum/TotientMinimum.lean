import Mathlib

namespace TotientMinimum

theorem divisor_alternatives {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hd : p ∣ m.totient) :
    p ^ 2 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % p = 1 := by
  rw [Nat.totient_eq_prod_factorization hm, Finsupp.prod] at hd
  obtain ⟨q, hq, hterm⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases hp.dvd_mul.mp hterm with hpow | hpred
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpow)
    subst q
    have he : 2 ≤ m.factorization p := by
      by_contra! h
      have hzero : m.factorization p - 1 = 0 := by omega
      simp [hzero, hp.not_dvd_one] at hpow
    exact Or.inl ((hp.pow_dvd_iff_le_factorization hm).mpr he)
  · have hmod := ((Nat.modEq_iff_dvd' hqp.one_lt.le).mpr hpred).symm
    exact Or.inr ⟨q, hqp, Nat.dvd_of_mem_primeFactors hq,
      Eq.trans hmod (Nat.mod_eq_of_lt hp.one_lt)⟩

noncomputable def leastTotient (p : ℕ) := sInf {m : ℕ | 0 < m ∧ p ∣ m.totient}
noncomputable def leastPrime (p : ℕ) := sInf {q : ℕ | q.Prime ∧ q % p = 1}

theorem exact_minimum (p : ℕ) (hp : p.Prime) :
    leastTotient p = min (p ^ 2) (leastPrime p) := by
  have hs : 0 < p ^ 2 ∧ p ∣ (p ^ 2).totient := by
    refine ⟨pow_pos hp.pos _, ?_⟩
    rw [show 2 = 1 + 1 by decide, Nat.totient_prime_pow_succ hp]
    simp
  obtain ⟨q, hq, _, hmod⟩ := Nat.exists_prime_gt_modEq_one 1 hp.ne_zero
  have hq' : q % p = 1 := Eq.trans hmod (Nat.mod_eq_of_lt hp.one_lt)
  have hb : (leastPrime p).Prime ∧ (leastPrime p) % p = 1 :=
    Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ q % p = 1}) ⟨q, hq, hq'⟩
  have ha : 0 < leastTotient p ∧ p ∣ (leastTotient p).totient :=
    Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ p ∣ m.totient}) ⟨p^2, hs⟩
  apply le_antisymm
  · apply le_min
    · exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ p ∣ m.totient}) hs
    · apply Nat.sInf_le (s := {m : ℕ | 0 < m ∧ p ∣ m.totient})
      refine ⟨hb.1.pos, ?_⟩
      rw [Nat.totient_prime hb.1]
      apply (Nat.modEq_iff_dvd' hb.1.one_lt.le).mp
      exact (Nat.mod_eq_of_lt hp.one_lt).trans hb.2.symm
  · rcases divisor_alternatives hp ha.1.ne' ha.2 with hsquare | ⟨r, hr, hrdiv, hrmod⟩
    · exact (min_le_left _ _).trans (Nat.le_of_dvd ha.1 hsquare)
    · have hbr : leastPrime p ≤ r :=
        Nat.sInf_le (s := {q : ℕ | q.Prime ∧ q % p = 1}) ⟨hr, hrmod⟩
      exact (min_le_right _ _).trans (hbr.trans (Nat.le_of_dvd ha.1 hrdiv))

end TotientMinimum
