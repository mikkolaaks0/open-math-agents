import OMAStatements.S_oeis_a373738
import Mathlib

/-!
A fixed squarefree kernel with two primes suffices to refute A373738.
Compare 2 * 65537^b and 32 * 65537^b for each positive exponent b.
-/

namespace A373738TwoPrimes

open OMA.S_oeis_a373738
open scoped BigOperators

private theorem onePrimeCount {n : ℕ} (hn : 0 < n) :
    smoothCount [2] n = Nat.log 2 n + 1 := by
  rw [smoothCount]
  calc
    _ = ∑ _j ∈ Finset.range (Nat.log 2 n + 1), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hle : j ≤ Nat.log 2 n := by
        have := Finset.mem_range.mp hj
        omega
      have hdiv : 0 < n / 2 ^ j :=
        Nat.div_pos (Nat.pow_le_of_le_log hn.ne' hle) (by positivity)
      simp [smoothCount, hdiv.ne']
    _ = _ := by simp

private theorem logTwoShift {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    Nat.log 2 (2 ^ a * n) = Nat.log 2 n + a := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hpos : (2 : ℕ) ^ a * n ≠ 0 := by positivity
      rw [show 2 ^ (a + 1) * n = (2 ^ a * n) * 2 by rw [pow_succ]; ring,
        Nat.log_mul_base (by decide) hpos, ih, Nat.add_assoc]

private theorem logAtPower {q c : ℕ} (hc : 1 ≤ c) (hsmall : c < q) (b : ℕ) :
    Nat.log q (c * q ^ b) = b := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · simpa using Nat.mul_le_mul_right (q ^ b) hc
  · rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hsmall (pow_pos (by omega) b)

private theorem divAtPower {q : ℕ} (hq : 0 < q) (c b j : ℕ) (hj : j ≤ b) :
    (c * q ^ b) / q ^ j = c * q ^ (b - j) := by
  have hpow : q ^ b = q ^ (b - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (pow_pos hq j)]

private theorem countDiff {q : ℕ} (hq : 32 < q) (b : ℕ) :
    smoothCount [q, 2] (32 * q ^ b) =
      smoothCount [q, 2] (2 * q ^ b) + 4 * (b + 1) := by
  have hq0 : 0 < q := by omega
  have h2q : 2 < q := by omega
  change (∑ j ∈ Finset.range (Nat.log q (32 * q ^ b) + 1),
      smoothCount [2] (32 * q ^ b / q ^ j)) =
    (∑ j ∈ Finset.range (Nat.log q (2 * q ^ b) + 1),
      smoothCount [2] (2 * q ^ b / q ^ j)) + 4 * (b + 1)
  rw [logAtPower (by decide) hq, logAtPower (by decide) h2q]
  calc
    _ = ∑ j ∈ Finset.range (b + 1), (smoothCount [2] (2 * q ^ b / q ^ j) + 4) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjb : j ≤ b := by have := Finset.mem_range.mp hj; omega
      rw [divAtPower hq0 32 b j hjb, divAtPower hq0 2 b j hjb,
        onePrimeCount (by positivity), onePrimeCount (by positivity)]
      have shift := logTwoShift (n := 2 * q ^ (b - j)) (by positivity) 4
      rw [show (2 : ℕ)^4 * (2 * q ^ (b-j)) = 32 * q ^ (b-j) by ring] at shift
      omega
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

end A373738TwoPrimes

namespace A373738Counterexample
open OMA.S_oeis_a373738

theorem volume_gap (b : ℕ) :
    volume [65537,2] (32*65537^b) - volume [65537,2] (2*65537^b) + 1 <
      4*((b : ℝ)+1) := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : 0 < Real.log 65537 := Real.log_pos (by norm_num)
  have hlog : 14*Real.log 2 < Real.log 65537 := by
    have h := Real.log_lt_log (show 0 < (2 : ℝ)^14 by norm_num)
      (show (2 : ℝ)^14 < 65537 by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have h32 : Real.log 32 = 5*Real.log 2 := by
    simpa only [show (2 : ℝ)^5 = 32 by norm_num, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 5
  have ident : volume [65537,2] (32*65537^b) - volume [65537,2] (2*65537^b) =
      4*(b : ℝ)+2+14*Real.log 2/Real.log 65537 := by
    simp only [volume, List.length_cons, List.length_nil, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (by positivity : (65537 : ℝ)^b ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (65537 : ℝ)^b ≠ 0),
      Real.log_pow,h32]
    norm_num [Nat.factorial]
    field_simp [hlq.ne',hl₂.ne']
    ring
  rw [ident]
  have hdiv := (div_lt_one hlq).mpr hlog
  linarith

end A373738Counterexample

namespace A373738Kernel

theorem factor_set {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b) :
    (p^a*q^b).primeFactors = ([q,p] : List ℕ).toFinset := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_pow _ ha.ne', Nat.primeFactors_pow _ hb.ne',hp.primeFactors,hq.primeFactors]
  ext d
  simp [or_comm]

theorem q_prime : Nat.Prime 65537 := by norm_num1

theorem factor_set_32 {b : ℕ} (hb : 0 < b) :
    (32*65537^b).primeFactors = ([65537,2] : List ℕ).toFinset := by
  exact factor_set (a := 5) Nat.prime_two q_prime (by decide) hb

theorem factor_set_2 {b : ℕ} (hb : 0 < b) :
    (2*65537^b).primeFactors = ([65537,2] : List ℕ).toFinset := by
  simpa using factor_set (a := 1) Nat.prime_two q_prime (by decide) hb

end A373738Kernel

namespace A373738TwoPrimes

open OMA.S_oeis_a373738
open A373738Counterexample A373738Kernel

/-- At every exponent, at least one of the two counts disagrees with the formula. -/
theorem oneOfTwo (b : ℕ) :
    (smoothCount [65537, 2] (2 * 65537 ^ b) : ℤ) ≠
      ⌊volume [65537, 2] (2 * 65537 ^ b)⌋ ∨
    (smoothCount [65537, 2] (32 * 65537 ^ b) : ℤ) ≠
      ⌊volume [65537, 2] (32 * 65537 ^ b)⌋ := by
  by_contra! h
  obtain ⟨hLow, hHigh⟩ := h
  have lowBound := Int.lt_floor_add_one (volume [65537, 2] (2 * 65537 ^ b))
  have highBound := Int.floor_le (volume [65537, 2] (32 * 65537 ^ b))
  rw [← hLow] at lowBound
  rw [← hHigh] at highBound
  push_cast at lowBound highBound
  have counts :
      (smoothCount [65537, 2] (32 * 65537 ^ b) : ℝ) =
        (smoothCount [65537, 2] (2 * 65537 ^ b) : ℝ) + 4 * ((b : ℝ) + 1) := by
    exact_mod_cast countDiff (q := 65537) (by decide) b
  linarith [volume_gap b]

/-- The formula fails arbitrarily far out for the fixed squarefree kernel 2 * 65537. -/
theorem arbitrarilyLarge (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ k.primeFactors = ([65537, 2] : List ℕ).toFinset ∧
      (smoothCount [65537, 2] k : ℤ) ≠ ⌊volume [65537, 2] k⌋ := by
  let b := N + 1
  have hb : 0 < b := Nat.succ_pos N
  have hp : b < (65537 : ℕ) ^ b := Nat.lt_pow_self (by decide)
  have hbN : N ≤ b := Nat.le_succ N
  rcases oneOfTwo b with low | high
  · exact ⟨2 * 65537 ^ b, by omega, factor_set_2 hb, low⟩
  · exact ⟨32 * 65537 ^ b, by omega, factor_set_32 hb, high⟩

end A373738TwoPrimes

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373738.main) := by
  intro h
  obtain ⟨N, hN⟩ := h [65537, 2] (by decide) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact A373738Kernel.q_prime
    · exact Nat.prime_two) (by decide)
  obtain ⟨k, hk, hkFactors, hkFails⟩ := A373738TwoPrimes.arbitrarilyLarge N
  exact hkFails (hN k hk hkFactors)
