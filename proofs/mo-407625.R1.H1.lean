import OMAReductions.R_mo_407625_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/mo-407625.R1.H1.lean (via LTS Wiki)
-- Reversing the fourth axis puts the given left quaternion action into complex coordinates.
-- The two diagonal factors act on the row and column signs of each entry.
open OMA.S_mo_407625
open scoped Matrix

theorem OMA.solution : OMA.R_mo_407625_R1.H1 := by
  rintro Γ ⟨p, hp⟩
  let D : Mat4 := Matrix.diagonal ![1, 1, 1, -1]
  have hD : D * Dᵀ = 1 := by
    unfold D
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  let d : O4 := ⟨D, (Matrix.mem_orthogonalGroup_iff (A := D)).2 hD⟩
  refine ⟨d * p, ?_⟩
  intro a
  obtain ⟨r, s, t, u, _, ha⟩ := hp a
  let B : Mat4 := (D * p.val) * (a.val : Mat4) * (D * p.val)ᵀ
  change B * complexStructure = complexStructure * B
  have hB : B = D * (p.val * (a.val : Mat4) * p.valᵀ) * Dᵀ := by
    simp only [B, Matrix.transpose_mul, mul_assoc]
  rw [hB, ha]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply (M := complexStructure)]
  simp only [D, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [complexStructure, Fin.sum_univ_succ]
