import OMAStatements.S_oeis_a221018

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a221018.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a221018.main := by
  rintro k ⟨hk, h0, h1, h2⟩
  have rank b d (hb : 0 < b) (hd : d ∣ Nat.fib b)
      (s : ∀ g : Fin (b + 1), (g : ℕ) ∣ b → d ∣ Nat.fib g → (g : ℕ) = b)
      (h : d ∣ k ∨ d ∣ k + 1 ∨ d ∣ k - 1) : b ∣ k := by
    have e : d ∣ Nat.fib k :=
      h.elim (·.trans h0) fun t => t.elim (·.trans h1) (·.trans h2)
    rw [← s ⟨_, Nat.lt_succ_of_le (Nat.gcd_le_left k hb)⟩ (Nat.gcd_dvd_left b k)
      (by rw [Nat.fib_gcd]; exact Nat.dvd_gcd hd e)]
    exact Nat.gcd_dvd_right b k
  -- One of the three consecutive divisors is a multiple of 3, forcing 4 ∣ k.
  have h4 := rank 4 3 (by decide) (by decide) (by decide) (by grind)
  by_contra hn
  have h5 := rank 5 5 (by decide) (by decide) (by decide) (by grind)
  omega
