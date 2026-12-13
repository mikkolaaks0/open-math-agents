import OMAStatements.S_oeis_a376868

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a376868.lean (via LTS Wiki)
-- Credit: @marcelopierry for the original proof.
-- Transpose before fixing the permutation. Then only one coordinate
-- of each independent row contributes, leaving n - 1 free bits.
open OMA.S_oeis_a376868 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a376868.main := by
  intro n
  have row (c : Fin n) : (∑ r : Fin n → Fin 2, (r c : ℕ)) = 2 ^ (n - 1) := by
    have h (j : Fin n) : (∑ x : Fin 2, if j = c then (x : ℕ) else 1) =
        if j = c then 1 else 2 := by
      split_ifs <;> simp [Fin.sum_univ_two]
    have t := Fintype.prod_sum (fun j (x : Fin 2) => if j = c then (x : ℕ) else 1)
    simp only [h, prod_ite_eq', mem_univ, if_true] at t
    rw [← t, prod_ite, prod_const_one, one_mul, prod_const, filter_ne' univ c,
      card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
  have q : a n = ∑ _ : Equiv.Perm (Fin n), (2 ^ (n - 1)) ^ n := by
    rw [a, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
      ← pow_mul, Nat.choose_two_right, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, mul_comm n]
  simp only [Matrix.permanent, Matrix.map_apply]
  rw [← Equiv.sum_comp Matrix.of,
    ← Equiv.sum_comp (Equiv.piComm (fun (_ : Fin n) (_ : Fin n) => Fin 2)), sum_comm, q]
  apply sum_congr rfl
  intro σ _
  change (∑ x : Fin n → Fin n → Fin 2, ∏ i, (x i (σ i) : ℕ)) = _
  rw [← Fintype.prod_sum (fun i (r : Fin n → Fin 2) => (r (σ i) : ℕ))]
  simp [row]
