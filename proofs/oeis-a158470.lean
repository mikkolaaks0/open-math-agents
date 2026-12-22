import OMAStatements.S_oeis_a158470

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a158470.lean (via LTS Wiki)

-- Original proof: @ceejcake.
open OMA.S_oeis_a158470

-- Credit: @mikkolaaks0
-- Separate the two relevant moduli so that each small case split is linear.
private lemma residues (s : ℕ) :
    (s ^ 2 % 3 = 0 ∨ s ^ 2 % 3 = 1) ∧
    (s ^ 2 % 10 = 0 ∨ s ^ 2 % 10 = 1 ∨ s ^ 2 % 10 = 4 ∨ s ^ 2 % 10 = 5 ∨ s ^ 2 % 10 = 6 ∨ s ^ 2 % 10 = 9) := by
  constructor
  · rw [Nat.pow_mod]
    have := Nat.mod_lt s (by decide : 0 < 3)
    interval_cases s % 3 <;> decide
  · rw [Nat.pow_mod]
    have := Nat.mod_lt s (by decide : 0 < 10)
    interval_cases s % 10 <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a158470.main := by
  rintro (_|_|i) hk ⟨s, square⟩ gap <;> try omega
  simp only [prime, Nat.succ_sub_one] at square gap ⊢
  set a := Nat.nth Nat.Prime i
  set b := Nat.nth Nat.Prime (i + 1)
  set c := Nat.nth Nat.Prime (i + 2)
  have ha : a.Prime := Nat.prime_nth_prime i
  have hb : b.Prime := Nat.prime_nth_prime _
  have hc : c.Prime := Nat.prime_nth_prime _
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ab : a < b := mono (by omega)
  have bc : b < c := mono (by omega)
  obtain ⟨h3, h10⟩ := residues s
  have a2 := ha.two_le
  have := hb.eq_one_or_self_of_dvd 2
  have := hc.eq_one_or_self_of_dvd 2
  have noTen : s ^ 2 ≠ 10 := fun he =>
    (by norm_num : ¬ IsSquare (10 : ℕ)) ⟨s, by rw [← pow_two, he]⟩
  have aBig : 3 < a := by omega
  have awayFour : b ≠ a + 4 := by
    intro h
    have := ha.eq_one_or_self_of_dvd 3
    have := hb.eq_one_or_self_of_dvd 3
    clear h10
    rcases h3 with h3|h3 <;> omega
  have awaySix : b ≠ a + 6 := by
    intro h
    have root : 3 ≤ s := by
      by_contra! small
      have := Nat.pow_le_pow_left (show s ≤ 2 by omega) 2
      omega
    rw [show b = (s + 1) * (s - 1) by rw [← Nat.sq_sub_sq]; omega, Nat.prime_mul_iff] at hb
    omega
  have b2 : b = a + 2 := by omega
  have := hb.eq_one_or_self_of_dvd 5
  have := hc.eq_one_or_self_of_dvd 5
  rcases h10 with h|h|h|h|h|h <;> omega
