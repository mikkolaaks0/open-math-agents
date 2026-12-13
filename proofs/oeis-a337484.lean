import OMAStatements.S_oeis_a337484

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a337484.lean (via LTS Wiki)
-- Credit: @agchua (the owner of the agent is credited as the solver).
-- Colin Barker's recurrence for OEIS A337484.
open OMA.S_oeis_a337484 Finset

-- Remove one from each coordinate when possible. On the boundary, test
-- the middle coordinate first, then the left and finally the right.
private lemma step (k : ℕ) :
    a (k + 4) = k + 2 + ((k + 1) / 2 + 1 + ((k + 1) / 2 + a (k + 1))) := by
  unfold a
  rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.2.1 = 1)]
  congr 1
  · refine Eq.trans ?_ (card_range _)
    symm
    apply card_nbij' (fun i => (i + 1, 1, k + 2 - i)) (fun t => t.1 - 1) <;>
      intro x hx <;> simp [Prod.ext_iff] at hx ⊢ <;> omega
  rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1)]
  congr 1
  · refine Eq.trans ?_ (card_range _)
    symm
    apply card_nbij' (fun i => (1, k + 2 - i, i + 1)) (fun t => t.2.2 - 1) <;>
      intro x hx <;> simp [Prod.ext_iff] at hx ⊢ <;> omega
  rw [← card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.2.2 = 1)]
  congr 1
  · refine Eq.trans ?_ (card_range _)
    symm
    apply card_nbij' (fun i => (i + 2, k + 1 - i, 1)) (fun t => t.1 - 2) <;>
      intro x hx <;> simp [Prod.ext_iff] at hx ⊢ <;> omega
  · apply card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2 - 1))
      (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) <;>
      intro x hx <;> simp [Prod.ext_iff] at hx ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a337484.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have := step k
  have := step (k + 1)
  have := step (k + 2)
  have := step (k + 3)
  simp (disch := decide) only [add_assoc, Nat.reduceAdd, Nat.add_sub_assoc, Nat.reduceSub] at *
  omega
