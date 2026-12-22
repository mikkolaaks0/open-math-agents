import OMAStatements.S_oeis_a369378

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a369378.lean (via LTS Wiki)

private lemma two_pow_mod (j : ℕ) : (2 : ZMod (2 ^ (2 ^ j) + 1)) ^ (2 ^ j) = -1 := by
  have h : ((2 ^ (2 ^ j) + 1 : ℕ) : ZMod (2 ^ (2 ^ j) + 1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a369378.main := by
  intro n hn k hk hp
  have h4 : 2 ^ 2 ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right two_pos (by simpa using Nat.pow_le_pow_right two_pos hn)
  rw [pow_succ] at hp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, Nat.sub_add_cancel (by omega)] at hp
    rcases hp.eq_one_or_self_of_dvd 2 (dvd_mul_left _ _) with h | h <;> omega
  · obtain ⟨j, t, ht, hkt⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
    have hjn : j < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp
      (lt_of_le_of_lt (by rw [hkt]; exact Nat.le_mul_of_pos_right _ ht.pos) hk)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hjn
    have hdvd : 2 ^ 2 ^ j + 1 ∣ 2 ^ 2 ^ n * 2 - 1 + 2 ^ k := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      rw [hkt, hd, pow_succ, pow_add, mul_assoc (2^j), pow_mul _ (2^j), pow_mul _ (2^j), two_pow_mod, ht.neg_one_pow,
        pow_mul, pow_right_comm (-1)]
      norm_num
    have := Nat.pow_le_pow_right (two_pos (α := ℕ)) (Nat.pow_le_pow_right two_pos hjn.le)
    have := @Nat.one_le_two_pow (2 ^ j)
    have := @Nat.one_le_two_pow k
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
