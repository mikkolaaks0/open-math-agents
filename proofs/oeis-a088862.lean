import OMAStatements.S_oeis_a088862

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a088862.lean (via LTS Wiki)

open Finset OMA.S_oeis_a088862

private theorem good_prime (n : ℕ) :
    ∃ p : Nat.Primes, ∀ d ≤ n, ∀ t : ℕ, 2 ^ t ≤ (p : ℕ) ^ d → 2 ^ t ≤ ((p : ℕ) - 1) ^ d := by
  classical
  by_contra! h
  choose d hd t hlo hhi using h
  let f (p : Nat.Primes) : Fin (n + 1) × ℕ := (⟨d p, Nat.lt_succ_of_le (hd p)⟩, t p)
  have hf : Function.Injective f := by
    suffices ∀ p q, f p = f q → (p : ℕ) ≤ q from
      fun {p q} h => Subtype.ext (le_antisymm (this p q h) (this q p h.symm))
    intro p q e
    simp [f] at e
    by_contra! h
    have lo := hlo q
    rw [← e.1, ← e.2] at lo
    exact (hhi p).not_ge (lo.trans (Nat.pow_le_pow_left (by omega) _))
  let c := ((↑(n + 1) : ℝ))⁻¹
  let s : ℝ := ((2 : ℝ) ^ c)⁻¹
  let w (x : Fin (n + 1) × ℕ) : ℝ := s ^ x.2
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : ‖s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [s]; positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hc)
  have hw : Summable w := (summable_prod_of_nonneg (fun x => by dsimp [w, s]; positivity)).2
    ⟨fun _ => summable_geometric_of_norm_lt_one hs, (hasSum_fintype _).summable⟩
  apply Nat.Primes.not_summable_one_div
  refine (hw.comp_injective hf).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
  have hnat := (hlo p).trans (Nat.pow_le_pow_right p.prop.pos (show d p ≤ n + 1 from (hd p).trans (Nat.le_succ _)))
  have he : ((2 : ℝ) ^ c) ^ t p ≤ p := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero n) (by positivity)
    rw [← pow_mul, mul_comm, pow_mul, Real.rpow_inv_natCast_pow (by norm_num) (Nat.succ_ne_zero n)]
    exact_mod_cast hnat
  simpa [Function.comp_def, w, f, s, one_div, inv_pow] using one_div_le_one_div_of_le (by positivity) he

theorem OMA.solution : type_of% @OMA.S_oeis_a088862.main := by
  classical
  intro n
  obtain ⟨⟨p, hp⟩, hgap⟩ := good_prime n
  have hex : ∃ m, eligible n m := ⟨p ^ n, pow_pos hp.pos _, by simp [hp.primeFactorsList_pow], by
    intro a ha ha' b hb _ t hab
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 ha
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hb
    have hij : i ≤ j := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hab ▸ Nat.div_le_self _ _)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    cases d with
    | zero => simp
    | succ d =>
      have hpos : 0 < 2 ^ t := by positivity
      have h₁ := (Nat.le_div_iff_mul_le hpos).1 hab.ge
      have h₂ := (Nat.div_lt_iff_lt_mul hpos).1 (Nat.lt_succ_of_le hab.le)
      rw [pow_add] at h₁ h₂
      have hcut := hgap (d + 1) (by omega) t (Nat.le_of_mul_le_mul_left h₁ (pow_pos hp.pos _))
      have hi0 : i ≠ 0 := by rintro rfl; simp at ha'
      have hpi : p ≤ p ^ i := Nat.le_self_pow hi0 p
      have hstep : (p ^ i + 1) * (p - 1) ≤ p ^ i * p := by
        nlinarith [congrArg (p ^ i * ·) (Nat.sub_add_cancel hp.pos)]
      have hmul : (p ^ i + 1) * (p - 1) ^ (d + 1) ≤ p ^ i * p ^ (d + 1) := by
        simp only [pow_succ', ← mul_assoc]
        exact Nat.mul_le_mul hstep (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      exact False.elim (not_lt_of_ge ((Nat.mul_le_mul_left _ hcut).trans hmul) h₂)⟩
  exact ⟨_, Nat.isLeast_find hex⟩
