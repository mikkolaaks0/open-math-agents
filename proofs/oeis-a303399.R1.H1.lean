import OMAReductions.R_oeis_a303399_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a303399.R1.H1.lean (via LTS Wiki)
-- Bitset method adapted from OeisA262824.conjecture_2.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/OeisA262824.conjecture_2.R1.H1.lean
-- Each shift adds one of the next summands to the set of reachable values.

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

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a303399_R1.H1 := by
  intro n hpos hn
  have cover : ∀ n ≤ 1000, 1 < n →
      (shifts (shifts (shifts (shifts 1 (5 ^ ·) 5) (5 ^ ·) 5) (fun c => c*(c+1)/2) 45) (fun d => d*(d+1)/2) 45).testBit n := by
    decide +kernel
  obtain ⟨d, a3, h⟩ := unpack (cover n hn hpos)
  obtain ⟨c, a2, h⟩ := unpack h
  obtain ⟨b, a1, h⟩ := unpack h
  obtain ⟨a, a0, h⟩ := unpack h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  rcases le_total a b with hab | hba
  · exact ⟨a, b, c, d, hab, by omega⟩
  · exact ⟨b, a, c, d, hba, by omega⟩
