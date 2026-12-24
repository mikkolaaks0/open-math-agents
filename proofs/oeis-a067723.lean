import OMAStatements.S_oeis_a067723
import Mathlib.Data.Nat.Digits.Div

-- First solve: @Volkopat, PR #34105.
-- Shortening: @momiji555, using Mathlib's palindrome divisibility theorem.
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a067723.lean (via LTS Wiki)

open Nat OMA.S_oeis_a067723
theorem OMA.solution : type_of% @OMA.S_oeis_a067723.main := by
  intro k ⟨hk, hp, hq⟩ he
  unfold IsPalindrome at hq
  have hd : 10 ∣ k.totient := totient_dvd_of_dvd
    (eleven_dvd_of_palindrome (.of_reverse_eq hp) he)
  have hn := totient_pos.mpr (show 0 < k by omega)
  have h := getLast_digit_ne_zero 10 hn.ne'
  simp only [List.getLast_eq_head_reverse, hq] at h
  simp [digits_def' (by decide : 1 < 10) hn, mod_eq_zero_of_dvd hd] at h
