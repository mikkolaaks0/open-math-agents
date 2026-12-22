import OMAStatements.S_oeis_a092067

-- Credit: @ivillar
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a092067.lean (via LTS Wiki)
/- The least prime factor p of m is itself admissible. In the case n = 1
modulo p, the original equation already gives the needed equality. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a092067.main := by
  intro n hn
  let S := {m : ℕ | 1 < m ∧ m ∣ n ^ m + 1}
  have hne : S.Nonempty := by
    rcases Nat.even_or_odd n with he | ho
    · exact ⟨n + 1, by omega, by simpa using Odd.nat_add_dvd_pow_add_pow n 1 he.add_one⟩
    · exact ⟨2, by norm_num, ho.pow.add_one.two_dvd⟩
  let m := sInf S
  obtain ⟨hm, hd⟩ : 1 < m ∧ m ∣ n ^ m + 1 := Nat.sInf_mem hne
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hp
  have hp1 := hp.one_lt
  have hx : (n : ZMod p) ^ m + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr ((Nat.minFac_dvd m).trans hd)
  have hn0 : (n : ZMod p) ≠ 0 := fun h => by simp [h, zero_pow (by omega : m ≠ 0)] at hx
  have hc : Nat.Coprime m (p - 1) := Nat.coprime_of_lt_minFac (by omega) (show p - 1 < p by omega)
  have hg : (n : ZMod p) ^ Nat.gcd (m * 2) (p - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨by rw [pow_mul, eq_neg_of_add_eq_zero_left hx]; norm_num,
      ZMod.pow_card_sub_one_eq_one hn0⟩
  rw [hc.gcd_mul_left_cancel 2] at hg
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left 2 (p - 1)
  have hs : (n : ZMod p) * n = 1 := by rw [← pow_two, hk, pow_mul, hg, one_pow]
  have hmp : m ≤ p := Nat.sInf_le (s := S) ⟨hp1, (ZMod.natCast_eq_zero_iff _ p).mp (by
    push_cast
    rw [ZMod.pow_card]
    rcases mul_self_eq_one_iff.mp hs with h | h
    · simpa only [h, one_pow] using hx
    · rw [h, neg_add_cancel])⟩
  exact Nat.prime_def_minFac.mpr ⟨hm, le_antisymm (Nat.minFac_le (show 0 < m from Nat.zero_lt_of_lt hm)) hmp⟩
