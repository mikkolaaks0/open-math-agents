import OMAReductions.R_oeis_a307818_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a307818.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- The short lists below were obtained by greedily covering the unchecked n.
-- A factorial gcd tests all potential prime divisors up to the square root.

open Nat

private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 120409 && Nat.beq (p.gcd (min 346 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 346 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 347 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

private def covers (n : ℕ) : Bool :=
  [3,137,19,211,191,67,83,29,163,101,139,5,7,47,31,43,149,41,151,53,157,61,239,
    13,227,229,89,127,109,113,233,181,251,223,263,103,131,11,97,167,283,73,79,313].any
    fun p => Q (2*n-p) && Q p && Nat.blt (p^2) (2*n-2)

-- Keep the kernel check for each block independent.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rows (i : Fin 29) :
    (List.range' (31638 + 1000*i.val) (min 1000 (28363 - 1000*i.val))).all covers := by
  fin_cases i <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a307818_R1.H1 := by
  intro n hn h60000
  have h := List.all_eq_true.mp (rows ⟨(n-31638)/1000, by omega⟩) n
    (List.mem_range'_1.mpr (by dsimp only; omega))
  simp only [covers, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨p, _, ⟨hq, hp⟩, lt⟩ := h
  have le : p ≤ p^2 := Nat.le_self_pow (by decide) p
  exact ⟨p, 2*n-p, sound hp, sound hq, by omega, lt⟩
