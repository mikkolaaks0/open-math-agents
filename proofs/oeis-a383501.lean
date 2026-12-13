import OMAStatements.S_oeis_a383501

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383501.lean (via LTS Wiki)
-- The repeated-digit construction and the infinite-range argument also draw on A383246.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383246.lean (via LTS Wiki)
open OMA.S_oeis_a383501 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383501.main := by
  let r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 8)
  have digits (k) : Nat.digits 10 (r k) = List.replicate (k + 1) 8 :=
    Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
  have ok (k) : admissible (r k) := by
    refine ⟨by simp [digits], ?_⟩
    rw [digits, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])
  have inf : (Set.range r).Infinite :=
    Set.infinite_range_of_injective fun i j h => by
      simpa [digits] using congrArg (fun x => (Nat.digits 10 x).length) h
  have before (p k) : follows p (r k) := by
    simp [follows, firstDigit, digits, List.replicate_succ', digitStep]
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
  refine ⟨inj, fun m => ⟨fun ⟨n, e⟩ => e ▸ (pick n).1, fun hm => ?_⟩⟩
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
  simp only [follows, lastDigit, digits, List.replicate_succ, List.headD_cons, digitStep]
  have hf : firstDigit m = 0 ∨ firstDigit m ∈ Nat.digits 10 m := by
    rw [← List.mem_reverse, firstDigit]
    cases (Nat.digits 10 m).reverse <;> simp
  rcases hf with he | he
  · omega
  have := Nat.digits_lt_base (by decide : 1 < 10) he
  have : firstDigit m ≠ 9 := fun e => hm.1 (e ▸ he)
  omega
