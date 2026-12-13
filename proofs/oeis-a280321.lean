import OMAStatements.S_oeis_a280321

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a280321.lean (via LTS Wiki)
-- Credit: @AkiRA-COM-FP
-- Colin Barker's formula for OEIS A280321.
open OMA.S_oeis_a280321 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a280321.main := by
  have closed (n : ℕ) (hn : 1 < n) : a n = (1 + 2 * n) ^ 2 := by
    -- Treat the two diagonal products as independent nonnegative integers.
    have key (x y : ℕ) : (x : ℤ) - y = n * (x + y) ↔ x = 0 ∧ y = 0 := by
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ n by omega)
          (show 0 ≤ (x : ℤ) + y by positivity)
        omega
      · rintro ⟨rfl, rfl⟩
        simp
    let Z := (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 * p.2 = 0)
    have size : Z.card = 1 + 2 * n := by
      have z : Z = ({0} ×ˢ range (n + 1)) ∪ (Icc 1 n ×ˢ {0}) := by
        ext ⟨x, y⟩
        simp [Z, mul_eq_zero]
        omega
      rw [z, card_union_of_disjoint (by rw [disjoint_product]; left; simp)]
      simp
      omega
    rw [a, ← size, sq, ← card_product]
    apply card_nbij' (fun t => ((t.1, t.2.2.2), (t.2.1, t.2.2.1)))
      (fun p => (p.1.1, p.2.1, p.2.2, p.1.2))
    iterate 2
      intro _ h
      simp only [mem_coe, mem_filter, mem_product, Z, ← Nat.cast_mul, key] at h ⊢
      tauto
    all_goals intro _ _; rfl
  refine ⟨closed, ?_⟩
  intro n hn
  simp (disch := omega) only [closed, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub, Nat.cast_ofNat]
  ring
