import OMAStatements.S_oeis_a225664

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a225664.lean#L12-L69 (via LTS Wiki)
-- A225664, statement PR #31211 and first disproof PR #37142.
-- The two-step descent on [k, 2] comes from that disproof. One induction
-- counts zeros both in the initial decimal word and in a single nonzero bucket.
open OMA.S_oeis_a225664

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225664.main) := by
  have counts (n : ℕ) : histogram (bump n []) = [n, 1] ∧
      histogram (List.replicate (n + 1) 0) = [n + 1] := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      change bump 0 (histogram (bump n [])) = _ ∧
        bump 0 (histogram (List.replicate (n + 1) 0)) = _
      rw [ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have reach (t : ℕ) : histogram^[2 * t] [t + 3, 2] = [3, 2] := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply]
      change histogram^[2 * t] (bump 0 (bump 0 (bump 1 (histogram (bump (t + 1) []))))) = _
      rw [(counts _).1]
      exact ih
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 10 ^ (t + 3) * 11) ?_ ?_
  · intro i j h
    change 10 ^ (i + 3) * 11 = 10 ^ (j + 3) * 11 at h
    have := Nat.pow_right_injective (by decide : 2 ≤ 10)
      (show 10 ^ (i + 3) = 10 ^ (j + 3) by omega)
    omega
  intro t
  have start : histogram (decimal (10 ^ (t + 3) * 11)) = [t + 3, 2] := by
    rw [decimal, if_neg (by positivity), Nat.digits_base_pow_mul (by decide) (by decide),
      show Nat.digits 10 11 = [1, 1] by decide]
    simp only [List.reverse_append, List.reverse_replicate]
    change bump 1 (bump 1 (histogram (List.replicate (t + 3) 0))) = _
    rw [(counts (t + 2)).2]
    rfl
  change oddPreperiod (decimal (10 ^ (t + 3) * 11))
  refine ⟨t + 1, ?_⟩
  dsimp only
  rw [show 2 * (t + 1) = 1 + (2 * t + 1) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_one, start, reach]
  decide
