import OMAStatements.S_oeis_a377109

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a377109.lean (via LTS Wiki)
-- Credit: @DomTheDeveloper for the formal statement.
-- The original counterexample uses p = 2. Hits at 1 and 3 force
-- a gap of at most 2, regardless of their positions in the enumeration.
open OMA.S_oeis_a377109 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377109.main) := by
  intro h
  obtain ⟨k, hk, hits, -, table⟩ := h 2 Nat.prime_two
  obtain ⟨j, hj⟩ := (hits 1).1 (by decide)
  obtain ⟨i, hi⟩ := (hits 3).1 (by decide)
  obtain ⟨phase, hp⟩ := (table [4] (by decide)).1
  have lt : j < i := hk.lt_iff_lt.mp (by omega)
  have le := hk.monotone (show j + 1 ≤ i from lt)
  have gap4 : k (j + 1) - k j = 4 := by simpa [gap, Nat.mod_one] using hp j
  omega
