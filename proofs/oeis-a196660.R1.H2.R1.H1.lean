import OMAReductions.R_oeis_a196660_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a196660.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- The short lists below were obtained by greedily covering the unchecked n.
-- A factorial gcd tests all potential prime divisors up to the square root.

open Nat

private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 450241 && Nat.beq (p.gcd (min 670 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 670 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 671 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

private def covers (n : ℕ) : Bool :=
  [29,5,59,149,89,41,83,113,65,77,95,1,129,7].any
    fun k => Nat.blt 0 k && Nat.blt k n && Q (k*n+(n-1))

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R1.H1 := by
  intro n _ hn h3000
  have h : covers n := List.all_eq_true.mp
    (show (List.range' 1002 1999).all covers by decide +kernel)
    n (List.mem_range'_1.mpr ⟨hn, by omega⟩)
  simp only [covers, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨k, _, ⟨pos, lt⟩, hp⟩ := h
  exact ⟨k, pos, lt, sound hp⟩
