import OMAStatements.S_oeis_a291520

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f06a314cb0942d2b62382c4eab8e85e2e1ad24b5/proofs/oeis-a291520.lean (via LTS Wiki)
-- Retain the divisor argument, then use the two-step coefficient shift.
open OMA.S_oeis_a291520 PowerSeries

theorem V (n d : ℕ) (hd : 0 < d) : val n 4 2 d = min (n : ℤ) (if d = 3 then 6 else if 2 ∣ d ∧ d ≤ 4 then 4 else 5) := by
  by_cases h : 4 < d
  · have hc : ∀ k : ℕ, 0 < k → k ≤ d → ⌈(k : ℚ) / d⌉ = 1 := fun k hk hkd => Int.ceil_eq_iff.mpr
      ⟨by norm_num; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hkd)⟩
    have := hc 2 (by norm_num) (by omega); have := hc 4 (by norm_num) (by omega)
    simp_all [val, min_def]; split_ifs <;> omega
  · interval_cases d <;> norm_num [val, delta]

theorem A (n : ℕ) : a n = min (n : ℤ) (if 2 ∣ n then 4 else 5) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  unfold a uhat
  apply le_antisymm
  · refine (Finset.fold_min_le _).2 (.inr ?_)
    split_ifs with h
    · exact ⟨2, by simp [h]; omega, by rw [V n 2 (by omega)]; norm_num⟩
    · exact ⟨1, by simp; omega, by rw [V n 1 one_pos]; norm_num⟩
  · refine (Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩
    have := (Nat.mem_divisors.1 hd).1
    have := fun h : 2 ∣ d => h.trans this
    rw [V n d (Nat.pos_of_mem_divisors hd)]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a291520.main := by
  refine ⟨fun n hn => by simp only [A]; split_ifs <;> omega,
    .trans ?_ (show -X^1 - 2 • (X^2 + X^3 + X^4 + X^5) = _ by ring)⟩
  ext n
  simp only [mul_sub, mul_one, map_neg, map_sub, map_add, map_nsmul,
    coeff_mul_X_pow', coeff_X_pow, coeff_mk, A, two_smul]
  split_ifs <;> omega
