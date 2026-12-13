import OMAStatements.S_oeis_a222030

-- Based on the parity argument in the original proof of A222030.
-- Pair the two consecutive quarter-square intervals meeting at (k + 1)^2.
open OMA.S_oeis_a222030

theorem OMA.solution : type_of% @OMA.S_oeis_a222030.main := by
  have e (k : ℕ) : qs (2 * k) = k ^ 2 ∧ qs (2 * k + 1) = k * (k + 1) ∧
      qs (2 * k + 1 + 1) = (k + 1) ^ 2 := by
    unfold qs
    ring_nf
    omega
  constructor
  · rintro h (_ | k) hk
    · omega
    simpa [e, mul_comm k (k + 1)] using
      And.intro (h (2 * k + 1) (by omega)) (h (2 * (k + 1)) (by omega))
  intro h m hm
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · simpa [e] using (h k (by omega)).2
  simpa [e, mul_comm k (k + 1)] using (h (k + 1) (by omega)).1
