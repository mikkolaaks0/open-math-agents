import OMAStatements.S_oeis_a079269

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a079269.lean (via LTS Wiki)

open OMA.S_oeis_a079269

/-! Writing `iterate n = N / D` in lowest terms, `iterate (n + 1) = N (N + 2 D) / (D (N + D))`, again in
lowest terms; eliminating `D` between two consecutive steps gives the stated recurrence for the numerators. -/

lemma iterate_pos (n : ℕ) : 0 < iterate n := by
  induction n <;> simp only [iterate] <;> positivity

/-- With `q = N / D` in lowest terms, the next iterate is `N (N + 2 D) / (D (N + D))`, again in lowest terms. -/
lemma iterate_step (n : ℕ) :
    let q := iterate n
    (iterate (n + 1)).num = q.num * (q.num + 2 * q.den) ∧
    ((iterate (n + 1)).den : ℤ) = q.den * (q.num + q.den) := by
  intro q
  have hp : 0 < q.num := Rat.num_pos.2 (iterate_pos n)
  have hB : (0 : ℤ) < q.den * (q.num + q.den) := by positivity
  have h := Rat.isCoprime_num_den q
  have t := h.add_mul_right_left 1
  rw [one_mul] at t
  have hco := Int.isCoprime_iff_gcd_eq_one.mp
    ((h.mul_right (by simpa using h.mul_add_right_right 1 : IsCoprime q.num (q.num + q.den))).mul_left
      ((h.add_mul_right_left 2).mul_right (by
        rw [two_mul, ← add_assoc]
        simpa using t.symm.mul_add_right_left 1)))
  rw [iterate, show q + 1 / (1 + 1 / q) = ((q.num * (q.num + 2 * q.den) : ℤ) : ℚ) / ((q.den * (q.num + q.den) : ℤ) : ℚ) by
    push_cast; conv_lhs => rw [← Rat.num_div_den q]
    field_simp; ring]
  exact ⟨Rat.num_div_eq_of_coprime hB hco, Rat.den_div_eq_of_coprime hB hco⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a079269.main := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  have hp := Rat.num_pos.2 (iterate_pos k)
  simp only [a, Nat.add_sub_cancel, (iterate_step (k+1)).1, (iterate_step k).1, (iterate_step k).2]
  push_cast
  field_simp
  ring
