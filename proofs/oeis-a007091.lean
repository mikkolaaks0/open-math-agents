import OMAStatements.S_oeis_a007091

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a007091.lean (via LTS Wiki)

open Nat OMA.S_oeis_a007091

-- Recursion on k with n = k/2 (carry k%2): one recursive call at (k/10, n/10) rewrites the digit
-- predicate, then omega; the range of a is the numbers whose decimal digits are all below 5.
theorem key (k n : ℕ) (e : k / 2 = n) : (digits 10 k).sum ≤ 2 * (digits 10 n).sum + k % 2 ∧
    (2 * (digits 10 n).sum + k % 2 = (digits 10 k).sum ↔ ∀ d ∈ digits 10 n, d < 5) := by
  by_cases h : k < 2
  · subst e; interval_cases k <;> simp
  have := key (k/10) (n/10) (by omega)
  rw [digits_def' (by decide) (by omega : 0 < n), digits_def' (by decide) (by omega : 0 < k)]
  simp [← this.2]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007091.main := by
  intro n
  have t := (key (2*n) n (by simp)).2
  simp at t
  rw [t]
  exact ⟨by rintro ⟨m, rfl⟩; rw [a, digits_ofDigits _ (by decide) _ (fun l hl => (digits_lt_base' hl).trans (by decide)) fun h => getLast_digit_ne_zero _ (mt (· ▸ rfl) h)]; exact fun d => digits_lt_base',
    fun h => ⟨_, by rw [a, digits_ofDigits _ (by decide) _ h fun h => getLast_digit_ne_zero _ (mt (· ▸ rfl) h), ofDigits_digits]⟩⟩
