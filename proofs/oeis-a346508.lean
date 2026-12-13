import OMAStatements.S_oeis_a346508

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L16-L17 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L19-L25 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L27-L28 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L30-L36 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L38-L39 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L41-L60 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a346508.lean#L64-L71 (via LTS Wiki)
-- Upstream: formal-conjectures statements/oeis-a346508.lean:0 (declaration OMA.S_oeis_a346508.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- The progression 11j+1 bounds every gap by 11. Divide the gap by the previous term itself.
open OMA.S_oeis_a346508 Filter

theorem OMA.solution : type_of% @OMA.S_oeis_a346508.main := by
  have term j (hj : 1 ≤ j) : IsTerm (11*j+1) :=
    ⟨by omega, 11, 10*j+1, by decide, by omega, by decide, by omega, by ring⟩
  have inf : (Set.ofPred IsTerm).Infinite :=
    Set.infinite_of_forall_exists_gt fun n => ⟨_, term (n+1) (by omega), by omega⟩
  have mono := Nat.nth_strictMono inf
  have pos m : 0 < Nat.nth IsTerm m := (Nat.nth_mem_of_infinite inf m).1
  have gap m : Nat.nth IsTerm (m+1) ≤ Nat.nth IsTerm m + 11 := by
    by_contra! h
    have := pos m
    have := Nat.le_nth_of_lt_nth_succ (k := m)
      (by omega : 11 * ((Nat.nth IsTerm m + 10) / 11) + 1 < Nat.nth IsTerm (m+1))
      (term _ (by omega))
    omega
  have up : Tendsto (fun m => (1 : ℝ) + 11 / Nat.nth IsTerm m) atTop (nhds 1) := by
    simpa [Function.comp_def] using
      ((tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).comp mono.tendsto_atTop).const_add (1 : ℝ)
  rw [← tendsto_add_atTop_iff_nat 2]
  change Tendsto (fun m => (Nat.nth IsTerm (m+1) : ℝ) / Nat.nth IsTerm m) atTop (nhds 1)
  have hp m : (0 : ℝ) < Nat.nth IsTerm m := by exact_mod_cast pos m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up ?_ ?_
  · intro m
    rw [one_le_div (hp m)]
    exact_mod_cast (mono (Nat.lt_succ_self m)).le
  · intro m
    dsimp only
    rw [← div_self (hp m).ne', ← add_div, div_le_div_iff_of_pos_right (hp m)]
    exact_mod_cast gap m
