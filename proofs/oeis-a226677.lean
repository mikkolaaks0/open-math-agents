import OMAStatements.S_oeis_a226677

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a226677.lean (via LTS Wiki)

open OMA.S_oeis_a226677 Finset Function

theorem OMA.solution : type_of% @OMA.S_oeis_a226677.main := by
  rintro (_ | _ | m) hn
  · omega
  · refine ⟨1, one_pos, odd_one, 1, one_pos, 1, one_pos, ?_, ?_, ?_, ?_⟩
    · simp [T]
    · intro q hq hq'; omega
    · simp
    · decide
  let k : ℤ := 3^(m+2) - 2^(m+2+1)
  let x := k + 2^(m+2)
  -- The odd prefix grows from x to 2*x, so the sole halving closes the orbit.
  have hk : Odd k := (Odd.pow (by decide : Odd (3 : ℤ))).sub_even ⟨2^(m+2), by ring⟩
  have pos : 0 < k := by
    have := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by decide : (2 : ℤ) ≤ 3) m
    unfold k
    ring_nf
    linarith [show (0 : ℤ) < 3^m by positivity]
  have hx : Odd x := hk.add_even ⟨2^(m+1), by ring⟩
  have iter (i j : ℕ) (h : i+j = m+2) : (T k)^[i] x = k + 3^i * 2^j := by
    induction i generalizing j with
    | zero => simp [x, show j = m+2 by omega]
    | succ i ih =>
      rw [iterate_succ_apply', ih (j+1) (by omega), T,
        if_neg (Int.not_even_iff_odd.2 (hk.add_even ⟨3^i * 2^j, by ring⟩)),
        show 3 * (k + 3^i * 2^(j+1)) - k = 2 * (k + 3^(i+1) * 2^j) by ring,
        Int.mul_ediv_cancel_left _ two_ne_zero]
  have last : (T k)^[m+2] x = 2*x := by
    rw [iter _ 0 rfl]
    unfold x k
    ring
  refine ⟨k, pos, hk, x, by unfold x; positivity, m+2+1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [iterate_succ_apply', last, T, if_pos (even_two_mul _),
      Int.mul_ediv_cancel_left _ two_ne_zero]
  · intro q hq h
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show q ≤ m+2 by omega)
    rw [iter q j hj.symm]
    apply ne_of_gt
    unfold x
    rw [hj, pow_add]
    exact Int.add_lt_add_left (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by decide) (by decide) hq.ne') (by positivity)) _
  · have dv (i : ℕ) (hi : i < m+2+1) :=
      Finset.gcd_dvd (f := fun j => (T k)^[j] x) (mem_range.2 hi)
    have h0 := dv 0 (by omega)
    simp only [iterate_zero_apply] at h0
    have h1 := dv 1 (by omega)
    rw [iter 1 (m+1) (by omega)] at h1
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact (IsCoprime.pow_left (m := m+1) (Int.isCoprime_two_left.2 hx)).isUnit_of_dvd'
      (by convert dvd_sub h1 h0 using 1; unfold x; ring) h0
  · rw [range_add_one, filter_insert, if_neg, filter_true_of_mem, card_range]
    · intro i hi
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (mem_range.mp hi)
      rw [iter i (j+1) (by omega)]
      exact hk.add_even ⟨3^i * 2^j, by ring⟩
    · rw [last, Int.not_odd_iff_even]
      exact even_two_mul _
