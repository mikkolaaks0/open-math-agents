import OMAStatements.S_oeis_a291568

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a291568.lean (via LTS Wiki)
-- Robert Price's OEIS entry A291568, Wu's recurrence and generating function.
-- Statement formalized by @jleguina. The linked proof identifies the
-- minimum at gcd(n,5). Use periodicity above the support of the numerator.
open OMA.S_oeis_a291568 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a291568.main := by
  have K (n : ℕ) (hn : 0 < n) : a n = 2 - (Nat.gcd n 5 : ℤ) := by
    have V (d : ℕ) (hd : 0 < d) : val n 5 5 d = if d ∣ 5 then 2 - (d : ℤ) else 1 := by
      by_cases h : 5 < d
      · have hc : ⌈(5 : ℚ) / d⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; positivity,
          (div_le_one (by positivity)).mpr (by exact_mod_cast h.le)⟩
        rw [if_neg fun e => h.not_ge (Nat.le_of_dvd (by decide) e)]
        norm_num [val, hc, show (5 : ℤ) ≤ d - 1 by omega]; omega
      · interval_cases d <;> norm_num [val, delta] <;> omega
    have hp := Nat.gcd_pos_of_pos_left 5 hn
    unfold a uhat
    apply le_antisymm
    · exact (Finset.fold_min_le _).2 (.inr ⟨_, Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left n 5, hn.ne'⟩,
        by rw [V _ hp, if_pos (Nat.gcd_dvd_right n 5)]⟩)
    refine (Finset.le_fold_min _).2 ⟨by omega, fun d hd => ?_⟩
    rw [V d (Nat.pos_of_mem_divisors hd)]
    split_ifs with h
    · have := Nat.le_of_dvd hp (Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) h)
      omega
    · omega
  have P (n : ℕ) (hn : 5 < n) : a n = a (n - 5) := by
    rw [K n (by omega), K (n - 5) (by omega), Nat.gcd_sub_self_left hn.le]
  refine ⟨P, .trans ?_ (show 3 • X^5 - X^4 - X^3 - X^2 - X^1 = _ by ring)⟩
  ext n
  simp only [mul_sub, mul_one, map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  by_cases h : 5 < n
  · rw [P n h]
    simp (disch := omega) [if_neg, if_pos]
  · interval_cases n <;> decide +kernel
