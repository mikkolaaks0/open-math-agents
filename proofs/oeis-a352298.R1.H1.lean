import OMAReductions.R_oeis_a352298_R1

-- The witnesses come from the original proof of this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a352298.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- Up to 1518 every composite has a factor at most 38.
-- Truncating at p-1 keeps smaller primes in the count as well.

open Nat OMA.S_oeis_a352298

private def Q (p : ℕ) := Nat.beq (p.gcd (min 38 (p-1))!) 1

private theorem test {p : ℕ} (a : 1 < p) (b : p < 1521) : p.Prime ↔ Q p := by
  rw [Q, Nat.beq_eq, ← Nat.coprime_iff_gcd_eq_one, coprime_factorial_iff (by omega)]
  constructor
  · intro h
    rw [h.minFac_eq]
    omega
  · intro h
    by_contra hp
    have := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
    have : p.sqrt < 39 := sqrt_lt'.2 b
    have := sqrt_lt_self a
    omega

private def M (n : ℕ) :=
  [10,22,34,48,60,78,84,90,114,144,120,168,180,234,246,288,240,210,324,300,360,
   474,330,528,576,390,462,480,420,570,510,672,792,756,876,714,798,690,1038,630,
   1008,930,780,960,870,924,900,1134,1434,840,990,1302,1080,1230,1518,1050,1140,
   1386,1290].getD (n-2) 0

private def ways (m : ℕ) :=
  ((Finset.Icc 3 (m/2)).filter fun p => (Q p && Q (m-p)) = true).card

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a352298_R1.H1 := by
  intro n hn h60
  have h := List.all_eq_true.mp
    (show (List.range' 2 59).all (fun i => Nat.blt (M i) 1521 &&
      Nat.beq (ways (M i)) i) from by decide +kernel)
    n (List.mem_range'_1.mpr ⟨hn, by omega⟩)
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  refine ⟨M n, Eq.trans ?_ h.2⟩
  unfold oddPrimeWays ways
  congr 1
  apply Finset.filter_congr
  intro p hp
  obtain ⟨u,v⟩ := Finset.mem_Icc.mp hp
  rw [Bool.and_eq_true, test (p := p) (by omega) (by omega),
    test (p := M n - p) (by omega) (by omega)]
