import OMAStatements.S_oeis_a095116

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a095116.lean (via LTS Wiki)

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a095116 Nat Nat.Prime in
theorem OMA.solution : type_of% @OMA.S_oeis_a095116.main := by
  have L : ∀ x y, x ≤ y → π y ≤ π x + (y - x) := fun x => le_induction (by simp) fun y _ _ => by
    unfold primeCounting primeCounting' at *; grind
  have P : π 0 = 0 ∧ π 1 = 0 ∧ π 3 = 2 ∧ π 4 = 2 := by decide
  intro n _
  have A := (antitone_const_tsub (c := n)).comp_monotone monotone_primeCounting
  have Q : ∀ i, b n (2 * i + 2) ≤ b n (2 * i) := Nat.rec (Nat.sub_le _ _) fun _ h => A (A h)
  obtain ⟨M, h⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) fun i => b n (2 * i)
  have h := (Q M).antisymm (not_lt.1 h)
  have T k j (h : b n (j+k) = b n j) : ∀ i, j ≤ i → b n (i+k) = b n i :=
    le_induction h fun i _ t => by
      rw [add_right_comm]
      exact congrArg (n - π ·) t
  have K x y (u : y = n - π x) (v : x = n - π y) (g : x ≠ y) : n = 3 ∨ ∃ m, 1 ≤ m ∧ n = a m := by
    wlog h : x < y generalizing x y
    · exact this y x v u g.symm (by omega)
    have F i (l : x ≤ i) (r : i < y) : (i+1).Prime :=
      count_lt_count_succ_iff.1 (by have := L x i l; have := L (i+1) y r; omega : π i < π (i+1))
    have p := F x le_rfl h
    by_cases h' : x+2 ≤ y
    · have := p.two_le
      have := p.eq_two_or_odd
      have := (F _ (le_succ _) h').eq_two_or_odd
      have t : x = 1 := by omega
      rw [t] at u v h'
      have := (le_or_gt 4 y).imp_left (L 4 y)
      exact .inl (by omega)
    · exact .inr ⟨π x+1, Nat.succ_pos _, by rw [a, Nat.add_sub_cancel, show nth Nat.Prime (π x) = _ from nth_count p]; omega⟩
  refine ⟨⟨_, T 2 _ h⟩, fun c => K _ _ rfl h.symm fun g => c ⟨_, T 1 _ g.symm⟩, ?_⟩
  rintro h ⟨J, j⟩
  have e : n - π (b n J) = b n J := j J le_rfl
  rcases h with rfl | ⟨m, s, r⟩
  · have O : ∀ i, b 3 i = 3 ∨ b 3 i = 1 :=
      Nat.rec (.inl rfl) fun _ h => by rcases h with h | h <;> simp [b,h,P]
    rcases O J with h | h <;> simp [h, P] at e
  · have : m - 1 < π (b n J) ↔ nth Nat.Prime (m - 1) < _ + 1 :=
      lt_nth_iff_count_lt infinite_setOfPred_prime
    have := L 0 _ (zero_le (b n J))
    rw [a] at r
    omega
