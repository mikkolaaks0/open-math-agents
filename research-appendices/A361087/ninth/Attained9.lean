import OMAStatements.S_oeis_a361087

namespace A361087Witness
open OMA.S_oeis_a361087

theorem val_of_solution {n : ℕ} (m b : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ)
    (hab : m*b = 1) (hs : m.mulVec x = fun _ => 1) : val m = ∑ j, x j^2 := by
  have hprod : m.det * b.det = 1 := by simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hab
  have hd : m.det ≠ 0 := by intro h; simp [h] at hprod
  have heq : m.cramer (fun _ => 1) = m.det • x := by
    apply m.mulVec_injective_of_det_ne_zero hd
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hs]
  rw [val, if_neg hd]
  apply Finset.sum_congr rfl
  intro j _
  have hh : withColOnes m j = m.updateCol j (fun _ => 1) := by
    ext i k
    simp only [withColOnes, Matrix.updateCol_apply]
  rw [hh, ← Matrix.cramer_apply, heq, Pi.smul_apply, smul_eq_mul]
  field_simp


theorem attained9 : ∃ f : Fin 9 × Fin 9 → Bool, val (matOf f) = 5819 := by
  let f : Fin 9 × Fin 9 → Bool := fun p => (![121, 158, 173, 226, 299, 308, 327, 332, 401] : Fin 9 → ℕ) p.1 |>.testBit p.2
  let b : Matrix (Fin 9) (Fin 9) ℚ := ![![1, 1, 1 / 2, 1, 1 / 2, 1 / 2, 1, 1 / 2, 1], ![3 / 2, 2, 1 / 2, 2, 1, 1, 3 / 2, 1, 3 / 2], ![2, 5 / 2, 1, 5 / 2, 1, 3 / 2, 2, 3 / 2, 2], ![5 / 2, 3, 1, 3, 3 / 2, 3 / 2, 2, 2, 5 / 2], ![3, 7 / 2, 1, 7 / 2, 3 / 2, 2, 5 / 2, 2, 3], ![7 / 2, 4, 3 / 2, 9 / 2, 2, 5 / 2, 3, 5 / 2, 7 / 2], ![4, 9 / 2, 3 / 2, 5, 2, 5 / 2, 7 / 2, 3, 4], ![9 / 2, 11 / 2, 2, 6, 5 / 2, 3, 4, 7 / 2, 5], ![5, 6, 2, 13 / 2, 3, 7 / 2, 9 / 2, 4, 11 / 2]]
  let x : Fin 9 → ℚ := ![7, 12, 16, 19, 22, 27, 30, 36, 40]
  have hab : (matOf f) * b = 1 := by decide +revert +kernel
  have hs : (matOf f).mulVec x = fun _ => 1 := by decide +revert +kernel
  have hnorm : ∑ j, x j ^ 2 = 5819 := by decide +revert +kernel
  exact ⟨f, (val_of_solution (matOf f) b x hab hs).trans hnorm⟩

end A361087Witness
