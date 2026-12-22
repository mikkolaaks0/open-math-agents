import OMAStatements.S_oeis_a376499

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a376499.lean (via LTS Wiki)

open Finset Complex OMA.S_oeis_a376499
open scoped Real

theorem OMA.solution : type_of% @OMA.S_oeis_a376499.main := by
  intro n k _ hk
  have hM : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  set ζ := exp (2 * π * I / (2 * n + 1))
  have h0 : ζ ≠ 0 := exp_ne_zero _
  have hζ : ζ ^ (2 * n + 1) = 1 := by rw [← exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ hM, exp_two_pi_mul_I]
  set f := fun t : ℕ => (ζ ^ t - ζ⁻¹ ^ t) ^ (2 * k)
  set ξ := fun r => ζ ^ r * ζ⁻¹ ^ (2 * k - r)
  set c := fun r => if ξ r = 1 then (-1 : ℤ) ^ (2 * k - r) * (2 * k).choose r else 0
  have hT : ∑ t ∈ range (2 * n + 1), f t = (2 * n + 1) * ∑ r ∈ range (2 * k + 1), (c r : ℂ) := by
    simp only [f, sub_eq_add_neg, add_pow, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    trans (-1 : ℂ) ^ (2*k-r) * (2*k).choose r * ∑ t ∈ range (2*n+1), ξ r ^ t
    · rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [neg_pow, mul_pow, pow_right_comm ζ t, pow_right_comm ζ⁻¹ t]
      ring
    by_cases h : ξ r = 1
    · simp [c, h]; ring
    · rw [geom_sum_eq h, mul_pow, pow_right_comm ζ r, pow_right_comm ζ⁻¹ (2*k-r), inv_pow, hζ]
      simp [c, h]
  have h2 : ∑ t ∈ range (2 * n + 1), f t = 2 * ∑ j ∈ range n, f (j + 1) := by
    have : f 0 = 0 := by simp [f, zero_pow (by omega : 2 * k ≠ 0)]
    rw [sum_range_succ', show 2 * n = n + n by ring, sum_range_add, two_mul, this, add_zero, ← sum_range_reflect]
    apply congr_arg _
    apply sum_congr rfl
    intro j hj
    simp at hj
    rw [show n + j + 1 = 2*n+1-(n-1-j+1) by omega]
    simp only [f, pow_sub₀ _ h0 (by omega : n-1-j+1 ≤ 2*n+1), inv_pow, hζ, one_mul, inv_inv]
    rw [← neg_sub, (even_two_mul k).neg_pow]
  have hE : (entry n k : ℂ) = (-1) ^ k * ∑ j ∈ range n, f (j + 1) := by
    simp only [entry, angle, mul_sum]; push_cast
    refine sum_congr rfl fun j _ => ?_
    have e1 : ζ ^ (j + 1) = exp (2 * (j + 1) * π / (2 * n + 1) * I) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    simp only [f, inv_pow, e1, Complex.sin, ← exp_neg, neg_mul]
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1; ring_nf; rw [I_sq]; ring
  have hc : ∀ j ≤ 2 * k, c (2 * k - j) = c j := fun j hj => by
    have : ξ (2 * k - j) = (ξ j)⁻¹ := by simp only [ξ, Nat.sub_sub_self hj, mul_inv, inv_pow, inv_inv]; ring
    simp only [c, this, inv_eq_one, Nat.sub_sub_self hj, Nat.choose_symm hj]
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := 2 * k - j), show (2 * k - j) % 2 = j % 2 by omega]
  obtain ⟨z, hz⟩ : 2 ∣ ∑ r ∈ range (2 * k + 1), c r := by
    rw [show 2 * k + 1 = k + 1 + k by ring, sum_range_add, sum_range_succ, ← sum_range_reflect (fun j => c (k + 1 + j))]
    have : c k = (-1) ^ k * (2 * k).choose k := by simp [c, ξ, h0, show 2*k-k=k by omega]
    rw [sum_congr rfl fun j hj => show c (k + 1 + (k - 1 - j)) = c j by
      simp at hj; rw [show k + 1 + (k - 1 - j) = 2 * k - j by omega, hc j (by omega)],
      this, ← Nat.centralBinom_eq_two_mul_choose]
    obtain ⟨q, hq⟩ := Nat.two_dvd_centralBinom_of_one_le hk
    exact ⟨∑ j ∈ range k, c j + (-1) ^ k * q, by rw [hq]; push_cast; ring⟩
  refine ⟨(-1) ^ k * z, ?_⟩
  rw [div_eq_iff (by positivity)]
  apply ofReal_injective
  have := h2.symm.trans hT
  rw [← Int.cast_sum, hz] at this
  push_cast at this ⊢
  linear_combination hE + (-1) ^ k / 2 * this
