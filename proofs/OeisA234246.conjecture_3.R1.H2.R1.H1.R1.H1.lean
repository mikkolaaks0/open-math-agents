import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/OeisA234246.conjecture_3.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Check odd divisors in increasing order and stop at the square root.
private def trial : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && trial f x (d + 2))

private theorem trial_sound : ∀ f x d, trial f x d = true →
    ∀ m, d ≤ m → m ≤ x.sqrt → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro x d h; simp [trial] at h
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [trial, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact False.elim ((Nat.sqrt_lt.mpr h).not_ge (hm.trans hmx))
    · rcases hm.eq_or_lt with rfl | hlt
      · omega
      exact ih x (d + 2) h2 m (by omega) hmx (by omega)

private def pr (x : ℕ) : Bool :=
  Nat.blt 2 x && Nat.blt 0 (x % 2) && trial x x 3

private theorem prime_of_pr {x : ℕ} (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hx, odd⟩, ht⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hx.le, ?_⟩
  intro m hm hs hd
  have hn : ¬ 2 ∣ m := fun e => odd.ne' (Nat.mod_eq_zero_of_dvd (e.trans hd))
  exact trial_sound _ _ _ ht m (by omega) hs (by omega) (Nat.mod_eq_zero_of_dvd hd)

-- Only multiples of six arise. Nine choices for the smaller summand suffice.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  have cover : ∀ i ≤ 895, 2 ≤ i →
      ∃ p ∈ [7, 103, 31, 79, 43, 47, 37, 59, 71],
        p ≤ 103 ∧ p ≤ 6 * i ∧ pr p = true ∧ pr (6 * i - p) = true := by decide +kernel
  intro n lo hi he hd
  have h2 := even_iff_two_dvd.mp he
  obtain ⟨i, rfl⟩ : 6 ∣ n := by omega
  obtain ⟨p, _, hp, hle, h₁, h₂⟩ := cover i (by omega) (by omega)
  exact ⟨p, 6 * i - p, prime_of_pr h₁, prime_of_pr h₂, by omega, hp⟩
