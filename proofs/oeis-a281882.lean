import OMAStatements.S_oeis_a281882

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a281882.lean (via LTS Wiki)
-- C. R. Greathouse IV's argument in OEIS A281882, formalized by @timehub-uk.
open Nat OMA.S_oeis_a281882

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := by
  intro p hp
  rw [IsTerm, ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> decide⟩
  obtain ⟨e, o, ho, hm⟩ := exists_eq_two_pow_mul_odd p.add_one_ne_zero
  simp [hm, (ho.coprime_two_left.pow_left e).card_divisors_mul,
    divisors_prime_pow prime_two, Nat.prime_mul_iff] at h
  rcases h with ⟨h, rfl⟩ | ⟨-, rfl⟩
  · have he : Nat.Prime e := Nat.Prime.of_mersenne (by
      unfold mersenne
      rwa [show 2 ^ e - 1 = p by omega])
    have := he.two_le
    have := h.eq_two_or_odd
    rcases he.eq_two_or_odd with rfl | _ <;> omega
  · have := hp.eq_two_or_odd
    cases ho
    omega
