import OMAStatements.S_oeis_a383061

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383061.lean (via LTS Wiki)
-- The infinite-range argument also draws on the sibling proof of A383246.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383246.lean (via LTS Wiki)
open OMA.S_oeis_a383061 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383061.main := by
  let r (k : ℕ) := 10 ^ (k + 1) * 2
  have digits (k) : Nat.digits 10 (r k) = List.replicate (k + 1) 0 ++ [2] := by
    unfold r
    rw [Nat.digits_base_pow_mul (by decide) (by decide), Nat.digits_of_lt 10 2 (by decide) (by decide)]
  have ok (k) : admissible (r k) := by
    rw [admissible, digits, List.reverse_append, List.reverse_replicate]
    change (2 :: List.replicate (k + 1) 0).IsChain digitStep
    rw [List.replicate_succ, List.isChain_cons_cons, ← List.replicate_succ]
    exact ⟨by simp [digitStep], List.isChain_replicate_of_rel _ (by simp [digitStep])⟩
  have inf : (Set.range r).Infinite :=
    Set.infinite_range_of_injective fun i j h => by
      simpa [digits] using congrArg (fun x => (Nat.digits 10 x).length) h
  have before (p k) : follows p (r k) := by
    simp [follows, firstDigit, digits, digitStep]
  have used (n : ℕ) : (state n).1 = (Finset.range n).image a := by
    induction n with
    | zero => simp [state]
    | succ n ih => change insert (a n) (state n).1 = _; simp [Finset.range_add_one, ih]
  have pick (n : ℕ) : admissible (a n) ∧ a n ∉ (state n).1 := by
    obtain ⟨_, ⟨k, rfl⟩, hf⟩ := inf.exists_notMem_finset (state n).1
    have h := Nat.sInf_mem (s := {v | admissible v ∧ v ∉ (state n).1 ∧ follows (state n).2 v})
      ⟨r k, ok k, hf, before _ k⟩
    exact ⟨h.1, h.2.1⟩
  have inj : Function.Injective a := .of_lt_imp_ne fun i j hij e =>
    (pick j).2 (by rw [used]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hij, e⟩)
  have free {m} (h : ¬ ∃ n, a n = m) (n) : m ∉ (state n).1 := by
    rw [used]
    intro hm
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp hm
    exact h ⟨i, e⟩
  have range_eq (m : ℕ) : (∃ n, a n = m) ↔ admissible m := by
    refine ⟨fun ⟨n, e⟩ => e ▸ (pick n).1, fun hm => ?_⟩
    by_contra h
    -- Every connector would have to occur immediately before a term at most m.
    apply inf
    refine (((Set.finite_le_nat m).preimage (inj.comp Nat.succ_injective).injOn).image a).subset ?_
    rintro _ ⟨k, rfl⟩
    have ⟨i, hi⟩ : ∃ i, a i = r k := by
      by_contra miss
      exact Set.infinite_range_of_injective inj ((Set.finite_le_nat (r k)).subset
        fun _ ⟨n, e⟩ => e ▸ Nat.sInf_le ⟨ok k, free miss n, before _ k⟩)
    refine ⟨i, show a (i + 1) ≤ m from Nat.sInf_le ⟨hm, free h _, ?_⟩, hi⟩
    change follows (a i) m
    rw [hi]
    simp [follows, lastDigit, digits, List.replicate_succ, digitStep] <;> omega
  intro m
  rw [range_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [admissible, inEntry]
  simp only [inEntry, admissible, hm, true_and, List.isChain_iff_forall_rel_of_append_cons_cons,
    digitStep, not_forall, exists_prop, not_lt,
    List.IsInfix, List.append_assoc, List.cons_append, List.nil_append, exists_and_right, eq_comm]
