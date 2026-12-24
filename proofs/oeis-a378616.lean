import OMAStatements.S_oeis_a378616

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a378616.lean (via LTS Wiki)

open Nat OMA.S_oeis_a378616

theorem OMA.solution : type_of% @OMA.S_oeis_a378616.main := by
  intro n hn
  have p : (prime n).Prime := nth_mem_of_infinite infinite_setOfPred_prime _
  have := p.two_le
  rw [a, findGreatest_eq_iff, InA159611]
  refine ⟨fun ⟨_,h,_⟩ ⟨_,m,e⟩ => h (by omega) (by
    simp [e, prime_two.isPrimePow.pow]), fun h =>
    ⟨by omega, fun _ q => h ⟨hn, ?_⟩, by
      intro k _ _
      have := p.isPrimePow
      grind⟩⟩
  have := q.two_le
  obtain ⟨r,k,hr,hk,e⟩ := (isPrimePow_nat_iff _).1 q
  obtain rfl := (prime_dvd_prime_iff_eq prime_two hr).1
    (prime_two.dvd_of_dvd_pow (show 2 ∣ r^k by rcases p.eq_two_or_odd with h|h <;> omega))
  obtain ⟨m,rfl⟩ := pow_of_pow_add_prime one_lt_two hk.ne' (by rwa [e, Nat.sub_add_cancel (by omega)])
  grind
