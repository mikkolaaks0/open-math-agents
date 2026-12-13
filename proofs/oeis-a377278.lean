import OMAStatements.S_oeis_a377278

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a377278.lean (via LTS Wiki)
-- Credit: @Ezekia1 for the Schur-complement argument.
-- The reciprocal differences telescope. Invert the diagonal
-- pointwise, using the same positivity proof for both steps.
open OMA.S_oeis_a377278 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a377278.main := by
  intro r
  have pos (j : ℕ) : 0 < rowDivisor (j + 1) :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.succ_ne_zero j))
  have e (j : ℕ) : 1 / (rowDivisor (j + 1) * rowDivisor (j + 2)) =
      1 / rowDivisor (j + 1) - 1 / rowDivisor (j + 1 + 1) - 1 / rowDivisor (j + 2) := by
    have h := pos j
    rw [show j + 2 = j + 1 + 1 from rfl,
      show rowDivisor (j + 1 + 1) = 2 * rowDivisor (j + 1) + 1 by unfold rowDivisor; ring]
    have h' : 0 < 2 * rowDivisor (j + 1) + 1 := by positivity
    field_simp
    ring
  have t : row r = 1 - ∑ i ∈ range r, 1 / rowDivisor (i + 2) := by
    simp_rw [OMA.S_oeis_a377278.row, e]
    rw [sum_sub_distrib, sum_range_sub' (fun i => 1 / rowDivisor (i + 1)),
      show rowDivisor (0 + 1) = 1 by norm_num [rowDivisor]]
    ring
  let d (i : Fin r) := rowDivisor (i.val + 2)
  have nz (i) : d i ≠ 0 := (pos (i.val + 1)).ne'
  letI : Invertible d := ⟨fun i => (d i)⁻¹, funext fun i => inv_mul_cancel₀ (nz i),
    funext fun i => mul_inv_cancel₀ (nz i)⟩
  letI := diagonalInvertible d
  have hd : ⅟d = fun i => (d i)⁻¹ := rfl
  have hn : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nz i
  have hp : principal r = fromBlocks (Matrix.of fun _ _ => (1 : ℚ)) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) (diagonal d) := rfl
  rw [t, hp, twoFactorial, det_fromBlocks₂₂, det_diagonal, mul_div_cancel_left₀ _ hn,
    det_unique, invOf_diagonal_eq, hd]
  simp [Matrix.mul_apply, diagonal_apply, Finset.sum_range, d]
