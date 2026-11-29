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


theorem attained8 : ∃ f : Fin 8 × Fin 8 → Bool, val (matOf f) = 995 := by
  let f : Fin 8 × Fin 8 → Bool := fun p => (![59, 92, 102, 112, 150, 165, 168, 195] : Fin 8 → ℕ) p.1 |>.testBit p.2
  let b : Matrix (Fin 8) (Fin 8) ℚ := ![![1 / 2, 1 / 2, 0, 0, 0, 1 / 2, 0, 1 / 2], ![1, 1, 1 / 2, 0, 1 / 2, 1 / 2, 1 / 2, 1], ![1, 3 / 2, 1 / 2, 0, 1 / 2, 1, 1 / 2, 1], ![3 / 2, 2, 1 / 2, 0, 1 / 2, 1, 1, 3 / 2], ![2, 5 / 2, 1 / 2, 1 / 2, 1, 3 / 2, 1, 2], ![5 / 2, 3, 1, 1 / 2, 1, 2, 3 / 2, 5 / 2], ![5 / 2, 7 / 2, 1, 1 / 2, 1, 2, 3 / 2, 3], ![3, 4, 1, 1 / 2, 3 / 2, 5 / 2, 2, 7 / 2]]
  let x : Fin 8 → ℚ := ![2, 5, 6, 8, 11, 14, 15, 18]
  have hab : (matOf f) * b = 1 := by decide +revert +kernel
  have hs : (matOf f).mulVec x = fun _ => 1 := by decide +revert +kernel
  have hnorm : ∑ j, x j ^ 2 = 995 := by decide +revert +kernel
  exact ⟨f, (val_of_solution (matOf f) b x hab hs).trans hnorm⟩

end A361087Witness
