import OMAStatements.S_oeis_a283050

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a283050.lean (via LTS Wiki)

open OMA.S_oeis_a283050 Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a283050.main := by
  have H (k : ℕ) : IsTerm (4*(k+1)) :=
    ⟨by omega, by rw [(minFac_eq_two_iff _).2 ⟨2*(k+1),by ring⟩]; exact ⟨k+1,rfl⟩⟩
  intro n
  have m : StrictMono a := nth_strictMono (Set.infinite_of_forall_exists_gt fun k => ⟨_,H k,by omega⟩)
  have := m n.lt_add_one
  refine ⟨by omega, ?_⟩
  by_contra! h
  have g : 4*(a n/4+1) < a (n+1) := by omega
  have : 4*(a n/4+1) ≤ a n := le_nth_of_lt_nth_succ g (H _)
  omega
