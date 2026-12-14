import OMAReductions.R_oeis_a306790_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a306790.R1.H1.lean (via LTS Wiki)
-- Bitset method adapted from OeisA262824.conjecture_2.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/OeisA262824.conjecture_2.R1.H1.lean
-- Each shift adds one of the next summands to the set of reachable values.
-- The alternating index enumerates 1,-1,2,-2,...,14,-14.

private def shifts (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => shifts B f k ||| B <<< f k

private theorem unpack {B i : ℕ} {f : ℕ → ℕ} : ∀ {k},
    (shifts B f k).testBit i → ∃ a, f a ≤ i ∧ B.testBit (i-f a)
  | 0, h => by simp [shifts] at h
  | k+1, h => by
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim unpack (fun v => ⟨k, v⟩)

private def idx (j : ℕ) : ℤ :=
  if j%2 = 0 then (j/2 : ℕ) + (1 : ℤ) else -((j/2 : ℕ) + (1 : ℤ))

private def P (x : ℤ) : ℤ := x*(3*x+1)/2
private def C (y : ℕ) (d : ℤ) : ℤ := (y : ℤ)*(y+1)*(y+2)/d

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a306790_R1.H1 := by
  intro n hn hpos
  have cover : ∀ n ≤ 300, 0 < n →
      (shifts (shifts (shifts 1 (fun i => (P (idx i)).toNat) 28) (fun y => (C y 2).toNat) 8) (fun z => (C z 6).toNat) 12).testBit n := by
    decide +kernel
  obtain ⟨z, a2, h⟩ := unpack (cover n hn hpos)
  obtain ⟨y, a1, h⟩ := unpack h
  obtain ⟨i, a0, h⟩ := unpack h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  have hx : idx i ≠ 0 := by unfold idx; split <;> omega
  have hp : 0 ≤ P (idx i) := by
    unfold P
    refine Int.ediv_nonneg ?_ (by decide)
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (by omega)
    · exact mul_nonneg hpos.le (by omega)
  have hy : 0 ≤ C y 2 := by unfold C; exact Int.ediv_nonneg (by positivity) (by decide)
  have hz : 0 ≤ C z 6 := by unfold C; exact Int.ediv_nonneg (by positivity) (by decide)
  refine ⟨idx i, y, z, hx, ?_⟩
  change P (idx i) + C y 2 + C z 6 = (n : ℤ)
  omega
