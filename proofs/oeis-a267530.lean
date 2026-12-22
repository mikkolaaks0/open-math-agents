import OMAStatements.S_oeis_a267530

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a267530.lean (via LTS Wiki)

open OMA.S_oeis_a267530 Finset PowerSeries

def row (t : ℕ) (i : ℤ) : Bool :=
  decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ ¬(i = -(t : ℤ) ∨ i = -(t : ℤ) + 1 ∨
      (i % 2 = 1 ∧ 2 - (t : ℤ) ≤ i ∧ i ≤ 1))))

lemma cells (t : ℕ) (i : ℤ) : cell 141 t i = row t i := by
  have transition : ∀ l c r : Bool, ruleOut 141 l c r = true ↔
      (l = false ∧ r = false) ∨ (c = true ∧ r = true) := by decide
  induction t generalizing i with
  | zero => simp [cell, row]
  | succ t ih =>
    rw [cell, Bool.eq_iff_iff, transition, ih, ih, ih]
    simp [row]
    omega

lemma count (t : ℕ) (ht : 2 ≤ t) : a t = (t + 1) / 2 + 2 := by
  let s := range (2*t + 1)
  let p (j : ℕ) := ((j : ℤ) - t) % 2 = 1 ∧ 2 ≤ j ∧ j ≤ t + 1
  let holes := s.filter p
  have eq : s.filter (fun j : ℕ => cell 141 t ((j : ℤ) - t) ≠ true) = insert 0 (insert 1 holes) := by
    ext j
    simp [holes, s, p, cells, row]
    omega
  have hc : holes.card = (t+1)/2 := by
    rw [← card_range ((t+1)/2)]
    refine card_bij' (fun j _ => (t+1-j)/2) (fun k _ => t+1-2*k) ?_ ?_ ?_ ?_
    all_goals intro x hx; simp only [holes, s, p, mem_filter, mem_range] at *; omega
  have total := card_filter_add_card_filter_not (s := s) (fun j : ℕ => cell 141 t ((j : ℤ)-t) = true)
  rw [eq, card_insert_of_notMem (by simp [holes,p]), card_insert_of_notMem (by simp [holes,p]), hc] at total
  simp only [s, card_range, card_filter] at total
  unfold a onCount
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267530.main := by
  have recurrence (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = a (n-1) + a (n-2) - a (n-3) := by
    exact_mod_cast (show a n = a (n-1) + a (n-2) - a (n-3) by
      simp (disch := omega) only [count]; omega)
  refine ⟨recurrence, ?_⟩
  have init : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 4 := by decide
  rw [show ∀ f : ℚ⟦X⟧, f * ((1-X)^2*(1+X)) = f - f*X^1 - f*X^2 + f*X^3 by intro; ring,
    show (X*(2+X-X^2-X^3) : ℚ⟦X⟧) = X^1 + X^1 + X^2 - X^3 - X^4 by ring]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : n < 5
  · interval_cases n <;> norm_num [init]
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recurrence n (by omega)]
