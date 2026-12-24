import OMAStatements.S_oeis_a286051

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a286051.lean (via LTS Wiki)

open OMA.S_oeis_a286051 Nat

theorem scanPair (k : ℕ) (h : 2 ∣ pos (2*k)) :
    ((w (2*k) = 0 ∧ w (2*k+1) = 1) ∨ (w (2*k) = 1 ∧ w (2*k+1) = 0)) ∧ 2 ∣ pos (2*k+2) := by
  obtain ⟨j, hj⟩ := h
  have : tm (2*j) + tm (2*j+1) = 1 := by
    cases j <;> simp [tm, mul_add_div] <;> omega
  simp only [w, pos, hj]
  split_ifs <;> omega

theorem pairsCount (k : ℕ) : 2 ∣ pos (2*k) ∧ count (w · = 1) (2*k) = k := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    rcases scanPair k ih.1 with ⟨h | h, p⟩ <;> simp [mul_add_one, count_succ, ih, h, p]

theorem OMA.solution : type_of% @OMA.S_oeis_a286051.main := by
  rintro (_ | k) h
  · omega
  obtain ⟨d,c⟩ := pairsCount k
  rcases (scanPair k d).1 with ⟨hz,ho⟩ | ⟨ho,hz⟩ <;>
    have := nth_count (p := (w · = 1)) ho <;> simp_all [a, count_succ] <;> omega
