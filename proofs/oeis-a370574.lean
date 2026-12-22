import OMAStatements.S_oeis_a370574

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a370574.lean (via LTS Wiki)
-- Credit: @mikkolaaks0

-- Lift the low bits one at a time. If the two squares straddle a multiple of
-- the modulus, reflection in half the modulus removes the carry.
namespace B1XorSq

theorem X (a b J : ℕ) (h : a / 2 ^ J = b / 2 ^ J) : a ^^^ b = a % 2 ^ J ^^^ b % 2 ^ J := by
  have := Nat.div_add_mod (a ^^^ b) (2 ^ J)
  rw [Nat.xor_div_two_pow, h, Nat.xor_self, Nat.xor_mod_two_pow] at this
  simpa using this.symm

theorem L (t : ℕ) (ht : t % 4 = 1) (i : ℕ) : ∃ k, k < 2 ^ (i + 1) ∧
    (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (i + 2) = t % 2 ^ (i + 2) := by
  induction i with
  | zero => exact ⟨0, by norm_num, by simpa using ht.symm⟩
  | succ i ih =>
    obtain ⟨k, hk, hmod⟩ := ih
    have : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
    rw [show i + 1 + 2 = (i + 2) + 1 from rfl]
    by_cases hb : ((k ^ 2 ^^^ (k + 1) ^ 2) / 2 ^ (i + 2)) % 2 = (t / 2 ^ (i + 2)) % 2
    · exact ⟨k, by omega, by rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := t), hmod, hb]⟩
    · refine ⟨k + 2 ^ (i + 1), by omega, ?_⟩
      have shift (x : ℕ) : (x + 2 ^ (i + 1)) ^ 2 = x ^ 2 + 2 ^ (i + 2) * (x + 2 ^ i) := by ring
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := t), ← hmod, Nat.xor_mod_two_pow,
        Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.xor_mod_two_eq, add_right_comm k (2 ^ (i+1)) 1, shift, shift,
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
        ← Nat.xor_mod_two_pow]
      rw [Nat.xor_div_two_pow, Nat.xor_mod_two_eq] at hb
      congr 2
      omega

theorem M (j k : ℕ) (hk : k < 2 ^ (j + 1)) : ∃ k',
    k' ^ 2 ^^^ (k' + 1) ^ 2 = (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (j + 2) := by
  by_cases h : k ^ 2 / 2 ^ (j + 2) = (k + 1) ^ 2 / 2 ^ (j + 2)
  · exact ⟨k, by rw [Nat.xor_mod_two_pow]; exact X _ _ _ h⟩
  obtain ⟨c, hc⟩ : ∃ c, k + c + 1 = 2 ^ (j + 1) := ⟨2 ^ (j + 1) - 1 - k, by omega⟩
  refine ⟨c, ?_⟩
  let M := 2 ^ (j + 2)
  let P := 2 ^ j
  have hM2 : M = 2 * (k + c + 1) := by rw [hc]; unfold M; ring
  have hSS : (k + c + 1) ^ 2 = M * P := by rw [hc]; unfold M P; ring
  rw [Nat.xor_mod_two_pow, Nat.xor_comm]
  have hM : 0 < M := by unfold M; positivity
  have i1 : (c + 1) ^ 2 + M * k = k ^ 2 + M * P := by rw [← hSS, hM2]; ring
  have i2 : c ^ 2 + M * (k + 1) = (k + 1) ^ 2 + M * P := by rw [← hSS, hM2]; ring
  have m1 := congrArg (· % M) i1
  have m2 := congrArg (· % M) i2
  have d1 := congrArg (· / M) i1
  have d2 := congrArg (· / M) i2
  simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM] at m1 m2 d1 d2
  -- The two quotient increments sum to one. Both are nonnegative.
  have mono (x : ℕ) : x ^ 2 / M ≤ (x + 1) ^ 2 / M := Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ x) _)
  change k ^ 2 / M ≠ (k + 1) ^ 2 / M at h
  have hkq := mono k
  have hcq := mono c
  have eq : (c+1)^2 / M = c^2 / M := by omega
  rw [X ((c+1)^2) (c^2) (j+2) eq, m1, m2]

end B1XorSq

open B1XorSq in
theorem OMA.solution : type_of% @OMA.S_oeis_a370574.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      by_cases hq : 2 < q
      · obtain ⟨k, m, hk, hm, e⟩ := ih q (by omega) hq
        refine ⟨2 * k, 2 * m, by omega, by omega, ?_⟩
        have key (a : ℕ) : (2 * a) ^ 2 = a ^ 2 <<< 2 := by rw [Nat.shiftLeft_eq]; ring
        rw [key, key, key, ← Nat.shiftLeft_xor_distrib, e]
      · obtain rfl : q = 2 := by omega
        exact ⟨3, 5, by norm_num, by norm_num, by decide⟩
    · obtain ⟨k, hk, hmod⟩ := L (n ^ 2) (by rcases Nat.odd_iff.2 h with ⟨r, rfl⟩; ring_nf; omega) (n ^ 2)
      obtain ⟨k', hex⟩ := M (n ^ 2) k hk
      rw [hmod, Nat.mod_eq_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))] at hex
      refine ⟨k', k' + 1, Nat.pos_of_ne_zero ?_, by omega, ?_⟩
      · rintro rfl
        simp at hex
        nlinarith
      · rw [← hex, Nat.xor_comm (k' ^ 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
