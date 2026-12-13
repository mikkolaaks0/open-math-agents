import OMAStatements.S_oeis_a267623

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a267623.lean (via LTS Wiki)
-- The elementary rule is checked on its eight Boolean inputs.
open OMA.S_oeis_a267623 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267623.main := by
  have r : ∀ l c b, rule l c b = (!c || b) := by decide
  -- Every positive site stays on from the first step, forcing the centre on from step two.
  have right (n : ℕ) (x : ℤ) (hx : 0 < x) : state (n+1) x = true := by
    induction n generalizing x with
    | zero => simp [state, step, r, initial, hx.ne']
    | succ n ih =>
      change step (state (n+1)) x = true
      simp [step, r, ih (x+1) (by omega)]
  have jump (n : ℕ) : a (n+2) = 10 * a (n+1) + 1 := by
    have h : state (n+2) 0 = true := by
      change step (state (n+1)) 0 = true
      simp [step, r, right n 1 (by decide)]
    rw [a, column, a, h] <;> rfl
  have recu (n : ℕ) (hn : 2 < n) :
      (a n : ℤ) = 11 * (a (n-1) : ℤ) - 10 * (a (n-2) : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (a (m+3) : ℤ) = 11 * (a (m+2) : ℤ) - 10 * (a (m+1) : ℤ)
    have h₁ := jump m
    have h₂ : a (m+3) = 10 * a (m+2) + 1 := jump (m+1)
    omega
  refine ⟨recu, ?_⟩
  rw [show series * ((1-X)*(1-10*X)) =
    series - C 11 * (series * X^1) + C 10 * (series * X^2) by simp; ring]
  ext n
  simp only [series, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : n < 3
  · interval_cases n <;> decide
  · have := recu n (by omega)
    split_ifs <;> omega
