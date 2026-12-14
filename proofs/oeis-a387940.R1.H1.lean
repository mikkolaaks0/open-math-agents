import OMAReductions.R_oeis_a387940_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a387940.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- The short lists below were obtained by greedily covering the unchecked n.
-- A factorial gcd tests all potential prime divisors up to the square root.

open Nat

private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 729 && Nat.beq (p.gcd (min 26 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 26 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 27 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

-- If q = 2n+p then n²+pq = (n+p)².
private def covers (n : ℕ) : Bool :=
  [3,61,29,5,97,11,43,7,17].any fun p => Q (2*n+p) && Q p

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a387940_R1.H1 := by
  intro n hn h0
  have h : covers n := List.all_eq_true.mp
    (show (List.range' 1 300).all covers by decide +kernel)
    n (List.mem_range'_1.mpr ⟨h0, by omega⟩)
  simp only [covers, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨p, _, hq, hp⟩ := h
  have p' := sound hp
  have q' := sound hq
  refine ⟨_, ?_, Nat.Prime.mul_isAlmostPrime_two p' q', ⟨n+p, by ring⟩⟩
  exact (Nat.squarefree_mul ((Nat.coprime_primes p' q').2 (by omega))).2
    ⟨p'.squarefree, q'.squarefree⟩
