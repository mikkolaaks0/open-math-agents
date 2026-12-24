import OMAStatements.S_oeis_a058249

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a058249.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a058249.main := by
  intro n hn
  have hx : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have E := Nat.exists_infinite_primes (2 ^ n)
  have hp := Nat.find_spec E
  have hq := Nat.findGreatest_spec (P := Nat.Prime) hx Nat.prime_two
  have hle : Nat.findGreatest Nat.Prime (2^n) ≤ 2^n := Nat.findGreatest_le _
  refine ⟨_, ⟨_, _, hp.2, hq, rfl, hle, hp.1, fun _ hr h => Nat.find_min' E ⟨h,hr⟩,
    fun _ hr h => Nat.le_findGreatest h hr⟩, ?_⟩
  rintro e ⟨p,q,hp',hq',rfl,hqle,hple,H,K⟩
  rw [le_antisymm (H _ hp.2 hp.1) (Nat.find_min' E ⟨hple,hp'⟩),
    le_antisymm (Nat.le_findGreatest hqle hq') (K _ hq hle)]
