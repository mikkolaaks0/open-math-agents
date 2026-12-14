import OMAReductions.R_oeis_a032446_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a032446.R1.H2.R1.H1.lean (via LTS Wiki)
-- The fourth power of the given divisor contains every p - 1 in the table.
-- Coprimality with p then places the entire p - 1 in the fourth power of the cofactor.
theorem OMA.solution : OMA.R_oeis_a032446_R1_H2_R1.H1 := by
  intro k x p hx hφ hd hp hpx hp2
  have table : ∀ r ∈ ([5, 13, 17, 19, 29, 37, 43, 73, 97, 109, 113, 127, 163, 193, 197, 257] : List ℕ),
      r.Prime ∧ (r - 1) ∣ 1764 ^ 4 := by
    intro r hr
    fin_cases hr <;> norm_num
  obtain ⟨hpp, hdv⟩ := table p hp
  obtain ⟨m, rfl⟩ := hpx
  have hm := Nat.pos_of_mul_pos_left hx
  have ha := Nat.sub_pos_of_lt hpp.one_lt
  have cop : Nat.Coprime (p - 1) p :=
    (Nat.coprime_self_sub_left hpp.pos).2 (Nat.coprime_one_left p)
  have div : p - 1 ∣ m ^ 4 := by
    apply (cop.pow_right 4).dvd_of_dvd_mul_left
    rw [← mul_pow]
    exact hdv.trans (pow_dvd_pow_of_dvd hd 4)
  have support := Nat.primeFactors_mono div (pow_ne_zero _ hm.ne')
  rw [Nat.primeFactors_pow m (by decide : 4 ≠ 0)] at support
  have hpm : ¬ p ∣ m := by
    intro h
    apply hp2
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p h
  -- In Euler's product, multiplication by p - 1 changes only the numerator.
  have htot : Nat.totient ((p - 1) * m) = Nat.totient (p * m) := by
    rw [Nat.totient_mul_of_prime_of_not_dvd hpp hpm, Nat.totient_eq_div_primeFactors_mul,
      Nat.primeFactors_mul ha.ne' hm.ne', Finset.union_eq_right.mpr support,
      Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd m), Nat.totient_eq_div_primeFactors_mul m,
      mul_assoc]
  have hlt : (p - 1) * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm
  exact ⟨(p - 1) * m, mul_pos ha hm, htot.trans hφ, hlt.ne⟩
