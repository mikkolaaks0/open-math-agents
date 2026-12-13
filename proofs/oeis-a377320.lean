import OMAStatements.S_oeis_a377320

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a377320.lean (via LTS Wiki)
-- The distinct-primes Goldbach hypothesis supplies a prime gap.
-- Its minimum alone witnesses nonemptiness and the upper bound
-- for equal-factor gaps, since both prime factor lists are singletons.
open OMA.S_oeis_a377320 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377320.main := by
  intro g n hn
  obtain ⟨p, q, hp, hq, lt, e⟩ := g (n + n) (by omega) ⟨n, rfl⟩
  have P : (primeGaps n).Nonempty :=
    ⟨n - p, by omega, by have := hp.pos; omega,
      by rwa [show n - (n - p) = p by omega], by rwa [show n + (n - p) = q by omega]⟩
  have G : sInf (primeGaps n) ∈ equalFactorGaps n := by
    obtain ⟨a, b, c, d⟩ := Nat.sInf_mem P
    exact ⟨a, b, by rw [Nat.primeFactorsList_prime c, Nat.primeFactorsList_prime d]; rfl⟩
  have E := Set.nonempty_of_mem G
  exact ⟨P, E, (Nat.sInf_mem E).1, Nat.sInf_le G⟩
