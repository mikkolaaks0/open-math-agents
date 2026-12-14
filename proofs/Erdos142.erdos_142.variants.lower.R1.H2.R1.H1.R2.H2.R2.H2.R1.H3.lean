import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R2.H2.R1.H3.lean (via LTS Wiki)
-- Use the base-12 colouring of the original proof. The pair equivalence
-- keeps the higher digits and the last digit separate throughout the induction.
private def digit (r : ℕ) : Fin 3 := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD r 0

private theorem digit_spec : ∀ r < 12, ∀ s < 12,
    digit r = digit ((r + s) % 12) →
    digit ((r + s) % 12) = digit ((r + 2 * s) % 12) → s = 0 := by decide

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R2_H2_R1.H3 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => ⟨0, by simp⟩, fun _ _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    rw [pow_succ, pow_succ']
    refine ⟨fun a => finProdFinEquiv (c (a / 12), digit (a % 12)), ?_⟩
    intro a t h1 h2
    obtain ⟨v1, d1⟩ := Prod.mk.inj (finProdFinEquiv.injective h1)
    obtain ⟨v2, d2⟩ := Prod.mk.inj (finProdFinEquiv.injective h2)
    rw [Nat.add_mod a t 12] at d1 d2
    rw [show (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 by omega] at d2
    have hs := digit_spec (a % 12) (by omega) (t % 12) (by omega) d1 d2
    obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero hs
    rw [show (a + 12 * u) / 12 = a / 12 + u by omega] at v1 v2
    rw [show (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u by omega] at v2
    exact Nat.mul_dvd_mul_left 12 (hc (a / 12) u v1 v2)
