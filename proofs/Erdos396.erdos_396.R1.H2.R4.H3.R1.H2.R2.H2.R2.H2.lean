import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R2.H2.R2.H2
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1e2cb0bd6376e142a024da361eb4be5e035faca1/reductions/Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R2.H2.R2.lean (via LTS Wiki)
-- After division, adding d carries across the block of e ones.
-- Every modulus in the window then sees only the low part i / 2^e.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2.H2 := by
  intro s q i e hi he n r hr
  obtain ⟨lo, hi'⟩ := Finset.mem_Ico.mp hr
  let d := 2 ^ (s-e)
  let a := 2 ^ s * q + (2 ^ s - 1)
  have hsplit : d * 2 ^ e = 2 ^ s := by
    dsimp only [d]
    rw [← pow_add, Nat.sub_add_cancel he]
  have low : i / 2 ^ e < d := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e), hsplit]
    exact hi
  have large : d * 2 ≤ 2 ^ r := by
    dsimp only [d]
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) lo
  have multiple : 2 ^ r ∣ (a+1)*d := by
    apply dvd_mul_of_dvd_left
    have h : a+1 = 2^s * (q+1) := by
      have := Nat.two_pow_pos s
      dsimp only [a]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
  have carry : n / 2 ^ e + d = (a+1)*d + i / 2 ^ e := by
    change (a * 2^s + i) / 2^e + d = _
    rw [← hsplit, ← Nat.mul_assoc, Nat.add_comm _ i, Nat.add_mul_div_right _ _ (Nat.two_pow_pos e),
      Nat.add_mul a 1 d, Nat.one_mul]
    omega
  have rem : (n / 2 ^ e + d) % 2 ^ r = i / 2 ^ e := by
    rw [carry, Nat.add_mod, Nat.mod_eq_zero_of_dvd multiple, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  by_contra bad
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show d < 2 ^ r by omega),
    Nat.mod_eq_of_lt (by omega)] at rem
  omega
