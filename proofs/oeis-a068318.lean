import OMAStatements.S_oeis_a068318

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c6217668b3199e3338b9f0501f2c25b9bcae8c2/proofs/oeis-a068318.lean (via LTS Wiki)

open OMA.S_oeis_a068318 in
theorem OMA.solution : type_of% @OMA.S_oeis_a068318.main := by
  have pq : ∀ p q : ℕ, p.Prime → q.Prime →
      (p * q).primeFactorsList.length = 2 ∧ (p * q).primeFactorsList.sum = p + q := by
    intro p q hp hq
    have h := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h
    exact ⟨h.length_eq.trans (by simp), h.sum_eq.trans (by simp)⟩
  let P (s : ℕ) := s.primeFactorsList.length = 2
  have hinf : (Set.ofPred P).Infinite :=
    Set.infinite_of_forall_exists_gt fun M => by
      obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 1)
      exact ⟨2 * p, (pq 2 p Nat.prime_two hp).1, by omega⟩
  have term : ∀ k : ℕ, (∃ n : ℕ, 1 ≤ n ∧ a n = k) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = k := by
    intro k
    constructor
    · rintro ⟨n, _, hn⟩
      let s := Nat.nth P (n - 1)
      have hs : s.primeFactorsList.length = 2 := Nat.nth_mem_of_infinite hinf (n-1)
      obtain ⟨p,q,e⟩ := List.length_eq_two.mp hs
      change s.primeFactorsList.sum = k at hn
      exact ⟨p,q, Nat.prime_of_mem_primeFactorsList (n:=s) (by simp [e]),
        Nat.prime_of_mem_primeFactorsList (n:=s) (by simp [e]), by simpa [e] using hn⟩
    · rintro ⟨p, q, hp, hq, rfl⟩
      have h1 := pq p q hp hq
      refine ⟨Nat.count P (p * q) + 1, by omega, ?_⟩
      unfold a
      rw [Nat.add_sub_cancel,
        Nat.nth_count (p := P) h1.1]
      exact h1.2
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [term k]
    constructor
    · rintro ⟨p, q, hp, hq, rfl⟩
      obtain ⟨r, hr⟩ := hk
      rcases hp.eq_two_or_odd with rfl | h2
      · simpa using hq
      · rcases hq.eq_two_or_odd with rfl | h3
        · simpa using hp
        · omega
    · intro hk2
      exact ⟨2, k-2, Nat.prime_two, hk2, by have := hk2.two_le; omega⟩
  · intro hG k hk4 hke
    rw [term k]
    exact hG k (by omega) hke
