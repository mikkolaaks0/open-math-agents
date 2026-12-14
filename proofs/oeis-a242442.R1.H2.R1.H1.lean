import OMAReductions.R_oeis_a242442_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a242442.R1.H2.R1.H1.lean (via LTS Wiki)
-- Bitset method adapted from OeisA262824.conjecture_2.R1.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/OeisA262824.conjecture_2.R1.H1.lean
-- Each shift adds one of the next summands to the set of reachable values.
-- The final bit belongs to 2*n after removing the common factor 12, with n running over 130, 132, ..., 2000.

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
theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R1.H1 := by
  intro n h0 he hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 130 + 2*k := ⟨n/2-65, by omega⟩
  have cover : ∀ n ≤ 935,
      (shifts (shifts (shifts 1 (fun x => x*(x+1)) 43) (fun y => 8*y*(y+1)+2) 9)
        (fun z => (3*z+2)*(z+1)) 36).testBit (2*(130+2*n)) := by
    decide +kernel
  obtain ⟨z, a2, h⟩ := unpack (cover k (by omega))
  obtain ⟨y, a1, h⟩ := unpack h
  obtain ⟨x, a0, h⟩ := unpack h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  have t : 2*(130+2*k) = x*(x+1)+(8*y*(y+1)+2)+(3*z+2)*(z+1) := by omega
  have e : 24*(130+2*k)+4 = 3*(2*x+1)^2 + 24*(2*y+1)^2 + (6*z+5)^2 := by
    rw [show 24*(130+2*k) = 12*(2*(130+2*k)) by ring, t]
    ring
  exact ⟨2*x+1, 2*y+1, 6*z+5, odd_two_mul_add_one _, odd_two_mul_add_one _,
    by omega, by omega, by exact_mod_cast e⟩
