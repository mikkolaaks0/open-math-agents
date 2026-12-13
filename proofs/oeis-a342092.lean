import OMAStatements.S_oeis_a342092

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342092.lean#L5-L8 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342092.lean#L10-L19 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342092.lean#L21-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a342092.lean#L49-L72 (via LTS Wiki)
-- OEIS A342092. Statement credit: @sobrien032.
-- For an aliquot preimage of 5 both factors of any nontrivial factorization
-- are proper divisors, so their product is at most 25.
open OMA.S_oeis_a342092

theorem OMA.solution : type_of% @OMA.S_oeis_a342092.main := by
  constructor
  · rintro gold m ⟨j, hj⟩ hm
    obtain ⟨p, q, hp, hq, ne, e⟩ := gold (m-1) ⟨j, by omega⟩ (by omega)
    have s := ((Nat.coprime_primes hp hq).2 ne).sum_divisors_mul
    rw [hp.sum_divisors, hq.sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self] at s
    have sum : m = 1+p+q := by omega
    exact ⟨p, q, hp, hq, ne, sum, by unfold aliquotSum; linarith⟩
  intro rep k
  constructor
  · rintro ⟨ho, _, hs⟩
    by_cases h : 7 < k
    · obtain ⟨p, q, hp, hq, _, _, e⟩ := rep k ho h
      exact (hs _ (Nat.mul_pos hp.pos hq.pos) e).elim
    obtain ⟨j, hj⟩ := ho
    rcases (by omega : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) with rfl | rfl | rfl | rfl
    · exact (hs 2 (by decide) (by decide)).elim
    · exact (hs 4 (by decide) (by decide)).elim
    · rfl
    · exact (hs 8 (by decide) (by decide)).elim
  · rintro rfl
    refine ⟨⟨2, rfl⟩, by decide, ?_⟩
    intro n hn e
    have small : n ≤ 25 := by
      by_contra! h
      have np : ¬ n.Prime := by
        rw [← Nat.sum_properDivisors_eq_one_iff_prime]
        unfold aliquotSum at e
        omega
      obtain ⟨a, b, ha, hb, eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).1 np
      have bound {x} (hx : x < n) (hd : x ∣ n) : x ≤ 5 := by
        rw [← e]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
          (Nat.mem_properDivisors.mpr ⟨hd, hx⟩)
      have := Nat.mul_le_mul (bound ha ⟨b, eq.symm⟩) (bound hb ⟨a, eq.symm.trans (mul_comm ..)⟩)
      omega
    exact (by decide : ∀ i ≤ 25, aliquotSum i ≠ 5) n small e
