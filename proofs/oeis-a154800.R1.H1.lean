import OMAReductions.R_oeis_a154800_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a154800.R1.H1.lean (via LTS Wiki)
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

-- The same short set of offsets covers every centre in the indicated range.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a154800_R1.H1 := by
  have cover : ∀ n ≤ 1003, 4 ≤ n →
      ∃ d ∈ [105, 30, 42, 15, 35, 3, 110, 90, 84, 21, 28, 7, 93, 20, 55, 18, 91,
              26, 255, 210, 140, 78, 5, 57, 143, 2, 6, 129, 136, 49, 60, 22, 189, 12,
              33, 145, 1, 4, 69, 72, 150, 13, 40],
        0 < d ∧ d < n ∧ pr (n - d) = true ∧ pr (n + d) = true := by decide +kernel
  intro n lo hi
  obtain ⟨d, _, hd, hn, h₁, h₂⟩ := cover n hi lo
  exact ⟨d, hd, hn, prime_of_pr h₁, prime_of_pr h₂⟩
