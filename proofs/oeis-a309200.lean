import OMAStatements.S_oeis_a309200

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a309200.lean (via LTS Wiki)
-- Credit: @AssamTx for the Catalan divisibility argument.
-- Injectivity makes the chosen divisors tend to infinity. A missing m
-- would still be eligible at a late index k with 6m dividing k+3.
open OMA.S_oeis_a309200 in
theorem OMA.solution : type_of% @OMA.S_oeis_a309200.main := by
  have recCat (n : ℕ) : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    have h := Nat.succ_mul_centralBinom_succ n
    rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    nlinarith only [h]
  have pos (n) : 0 < catalan n := by
    have h := Nat.centralBinom_pos n
    rw [← succ_mul_catalan_eq_centralBinom] at h
    exact Nat.pos_of_ne_zero fun e => by simp [e] at h
  have grows : StrictMono fun n => catalan (n + 1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h := Nat.mul_lt_mul_of_pos_right
      (show n + 1 + 2 < 2 * (2 * (n + 1) + 1) by omega) (pos (n + 1))
    rw [← recCat] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have seen (n x) : x ∈ used n ↔ ∃ j < n, a j = x := by
    induction n with
    | zero => simp [used]
    | succ n ih =>
      change (x = a n ∨ x ∈ used n) ↔ _
      rw [ih, Nat.exists_lt_succ_right (n := n), eq_comm, or_comm]
  have pick (n) : a n ∈ candidates n (used n) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      apply Nat.sInf_mem
      refine ⟨catalan (n + 1), pos _, dvd_rfl, ?_⟩
      intro h
      obtain ⟨j, hj, he⟩ := (seen _ _).mp h
      exact (grows hj).not_ge (he.ge.trans (Nat.le_of_dvd (pos _) (ih j hj).2.1))
  have inj : Function.Injective a :=
    .of_lt_imp_ne fun i j h e => (pick j).2.2 ((seen _ _).mpr ⟨i, h, e⟩)
  refine ⟨inj, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    exact (pick j).1
  change 0 < m → _
  intro hm
  by_contra absent
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop (m + 1)
  let k := 6 * m * (N + 1) - 3
  have B : N + 3 ≤ 6 * m * (N + 1) := by nlinarith
  have hd (n : ℕ) : n + 2 ∣ 6 * catalan n := by
    rw [Nat.dvd_add_iff_right (dvd_mul_right (n + 2) (catalan (n + 1))), recCat]
    exact ⟨4 * catalan n, by ring⟩
  apply (Nat.not_le_of_lt (hN k (by unfold k; omega)))
  apply Nat.sInf_le
  refine ⟨hm, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6) ?_, ?_⟩
  · exact dvd_trans (show 6 * m ∣ k + 1 + 2 from ⟨N + 1, by unfold k; omega⟩) (hd _)
  · intro h
    obtain ⟨j, _, e⟩ := (seen _ _).mp h
    exact absent ⟨j, e⟩
