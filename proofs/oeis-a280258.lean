import OMAStatements.S_oeis_a280258

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a280258.lean (via LTS Wiki)
-- Credit to caa1982 for the totative-parity and even-divisor reductions.
-- The divisor count is odd iff all prime exponents are even.
open OMA.S_oeis_a280258 ArithmeticFunction Finset

private lemma pxi_mod (m : ℕ) (hm : 1 ≤ m) :
    pxi m % 2 = if m % 2 = 0 ∨ m = 1 then 1 else 0 := by
  unfold pxi
  split
  next h =>
    rw [← Nat.odd_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd,
      Nat.prime_two.prime.dvd_finsetProd_iff]
    rintro ⟨k, hk, h₂⟩
    simp only [mem_filter, mem_Icc] at hk
    have := Nat.dvd_gcd h₂ (by omega : 2 ∣ m)
    rw [hk.2] at this
    omega
  next h =>
    apply Nat.mod_eq_zero_of_dvd
    apply dvd_prod_of_mem (fun k : ℕ => k)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩,
      Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))⟩

private lemma a_mod (n : ℕ) (hn : 1 ≤ n) :
    a n % 2 = (1 + (n.divisors.filter (fun d => d % 2 = 0)).card) % 2 := by
  have t : n.divisors.filter (fun d => d % 2 = 0 ∨ d = 1) =
      insert 1 (n.divisors.filter (fun d => d % 2 = 0)) := by
    ext d
    by_cases h : d = 1 <;> simp [h, Nat.mem_divisors, show n ≠ 0 by omega]
  have h := congrArg Finset.card t
  rw [card_insert_of_notMem (by simp), add_comm] at h
  unfold a
  rw [sum_nat_mod, ← h, card_filter]
  exact congrArg (· % 2) (sum_congr rfl fun d hd => pxi_mod d (Nat.pos_of_mem_divisors hd))

private lemma even_div_even (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m).divisors.filter (fun d => d % 2 = 0)).card = m.divisors.card := by
  have t : (2 * m).divisors.filter (fun d => d % 2 = 0) = m.divisors.image (fun e => 2 * e) := by
    ext d
    simp only [mem_filter, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, h₂⟩
      obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero h₂
      exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (by decide) hd, by omega⟩, rfl⟩
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, by omega⟩
  rw [t, card_image_of_injective _ (fun x y h => by simpa using h)]

private lemma tau_odd (n : ℕ) (hn : n ≠ 0) : n.divisors.card % 2 = 1 ↔ ∃ k, n = k ^ 2 := by
  rw [← Nat.odd_iff, ← Nat.not_even_iff_odd, even_iff_two_dvd, ← sigma_zero_apply,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_zero, pow_zero, sum_const, card_range, smul_eq_mul, mul_one]
  rw [Nat.prime_two.prime.dvd_finsetProd_iff]
  constructor
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hn).trans (prod_congr rfl ?_)
    intro p hp
    have : ¬ 2 ∣ n.factorization p + 1 := fun h₂ => h ⟨p, hp, h₂⟩
    rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by omega]
  · rintro ⟨k, rfl⟩ ⟨p, _, hp⟩
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a280258.main := by
  intro n hn
  suffices h : Even (a n) ↔ ∃ k : ℕ, n = 2 * k ^ 2 from
    ⟨fun h' => Nat.not_even_iff_odd.mp (mt h.mp h'), h.mpr⟩
  rw [Nat.even_iff, a_mod n hn]
  by_cases h : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [even_div_even m (by omega),
      show (∃ k, 2 * m = 2 * k ^ 2) ↔ (∃ k, m = k ^ 2) by simp, ← tau_odd m (by omega)]
    omega
  · have t : n.divisors.filter (fun d => d % 2 = 0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun _ hd h₂ => h ((Nat.dvd_of_mod_eq_zero h₂).trans (Nat.dvd_of_mem_divisors hd))
    rw [t, card_empty]
    exact ⟨by simp, fun ⟨_, hk⟩ => (h ⟨_, hk⟩).elim⟩
