import OMAStatements.S_oeis_a355259

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a355259.lean#L18-L21 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a355259.lean#L23-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a355259.lean#L35-L42 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a355259.lean#L44-L51 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a355259.lean#L55-L55 (via LTS Wiki)
-- Upstream: formal-conjectures statements/oeis-a355259.lean:0 (declaration OMA.S_oeis_a355259.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Express the column in the rising factorial basis, then use uniqueness at k+1 nodes.
open OMA.S_oeis_a355259 Finset Nat Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a355259.main := by
  intro k n
  let P : ℚ[X] := ∑ j ∈ Icc 1 (k+1),
    C ((((k+1).factorial / j * (2^j - 1) : ℕ) : ℚ) / (k+1-j).factorial) *
      ascPochhammer ℚ (k+1-j)
  have he (m : ℕ) : P.eval (m : ℚ) = (A m (k+1) : ℚ) := by
    unfold P A
    rw [eval_finset_sum, cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [eval_mul, eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
      ascFactorial_eq_factorial_mul_choose', Nat.add_sub_assoc (mem_Icc.mp hj).2]
    have hf : ((k+1-j).factorial : ℚ) ≠ 0 := by positivity
    simp only [cast_mul]
    field_simp
  have hd : P.natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
    rw [ascPochhammer_natDegree]
    have := mem_Icc.mp hj
    omega
  have hdeg : P.degree < ((range (k+1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast lt_succ_of_le hd)
  rw [← Lagrange.eq_interpolate_of_eval_eq (r := fun m => (A m (k+1) : ℚ))
    (f := P) cast_injective.injOn hdeg (fun i _ => he i)]
  exact he n
