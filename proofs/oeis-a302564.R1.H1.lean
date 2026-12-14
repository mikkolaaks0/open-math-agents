import OMAReductions.R_oeis_a302564_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a302564.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- The short lists below were obtained by greedily covering the unchecked n.
-- A factorial gcd tests all potential prime divisors up to the square root.

open Nat

private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 10201 && Nat.beq (p.gcd (min 100 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 100 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 101 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

private def covers (n : ℕ) : Bool :=
  [2,3,19,11,67,13,5,251,211,199,17,97,53,151,281,163,29,61,173,71,139,83].any
    fun q => Nat.blt q n && Q (2*n+1-2*q) && Q q

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a302564_R1.H1 := by
  intro n hn h5000
  have h : covers n := List.all_eq_true.mp
    (show (List.range' 3 4998).all covers by decide +kernel)
    n (List.mem_range'_1.mpr ⟨hn, by omega⟩)
  simp only [covers, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨q, _, ⟨lt, hp⟩, hq⟩ := h
  exact ⟨2*n+1-2*q, q, sound hp, sound hq, by omega⟩
