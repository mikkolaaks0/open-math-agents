import OMAStatements.S_oeis_a332843
import Mathlib.Data.Nat.Log

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a332843.lean (via LTS Wiki)
-- Angelini and Duff's A332843, following the digit-block argument of @vpatel233.
open OMA.S_oeis_a332843

theorem OMA.solution : type_of% @OMA.S_oeis_a332843.main := by
  intro n a b c ha hb hc sa sb sc hsum
  let p := 10 ^ Nat.log 10 n
  have hp : 0 < p := Nat.pow_pos (by decide)
  have hn : p ≤ n := Nat.pow_log_le_self 10 (by omega)
  -- The longest proper suffix is below half of n.
  have suffix : 2 * (n % p) < n := by
    have := Nat.mod_lt n hp
    have := Nat.le_mul_of_pos_right p (Nat.div_pos hn hp)
    have := Nat.mod_add_div n p
    omega
  -- Every other proper block is bounded by the prefix missing one digit.
  have bound {x : ℕ} (h : IsDecimalSubstring n x) (lt : x < n) :
      x ≤ n / 10 ∨ x = n % p := by
    obtain ⟨s, w, _, _, rfl⟩ := h
    cases s with
    | succ i =>
      exact .inl ((Nat.mod_le ..).trans
        (Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero i) 10) (by decide)))
    | zero =>
      simp only [pow_zero, Nat.div_one] at lt ⊢
      have hw : 10 ^ w ≤ n := le_of_not_gt fun t => lt.ne (Nat.mod_eq_of_lt t)
      rcases (Nat.le_log_of_pow_le (by decide : 1 < 10) hw).lt_or_eq with h | h
      · have hi : 10 ^ (w + 1) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) h).trans hn
        rw [pow_succ] at hi
        exact .inl ((Nat.mod_lt n (Nat.pow_pos (by decide))).le.trans
          ((Nat.le_div_iff_mul_le (by decide)).mpr hi))
      · exact .inr (by rw [h])
  have := bound sa (by omega)
  have := bound sb (by omega)
  have := bound sc (by omega)
  omega
