import OMAStatements.S_oeis_a383247

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383247.lean (via LTS Wiki)
-- The repeated-digit construction and the infinite-range argument also draw on A383246.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383246.lean (via LTS Wiki)
open OMA.S_oeis_a383247 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383247.main := by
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
  have before (p k) (hp : admissible p) : follows p (r k) := by
    have := hp.1
    simp [follows, firstDigit, lastDigit, digits, List.replicate_succ', digitStep]
    cases e : Nat.digits 10 p with
    | nil => simp
    | cons d l =>
      have hd := Nat.digits_lt_base (by decide : 1 < 10) (show d ∈ Nat.digits 10 p by simp [e])
      simp [e] at this ⊢
      omega
  have used (n m) : m ∈ (state n).1 ↔ ∃ i < n, a i = m := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      change m ∈ insert (a n) (state n).1 ↔ _
      simp only [Finset.mem_insert, ih, Nat.exists_lt_succ_right, eq_comm, or_comm]
  have step (n : ℕ) (hp : admissible (state n).2) : admissible (a n) ∧ a n ∉ (state n).1 := by
    obtain ⟨_, ⟨k, rfl⟩, hf⟩ := inf.exists_notMem_finset (state n).1
    have h := Nat.sInf_mem (s := {v | admissible v ∧ v ∉ (state n).1 ∧ follows (state n).2 v})
      ⟨r k, ok k, hf, before _ k hp⟩
    exact ⟨h.1, h.2.1⟩
  have prev (n : ℕ) : admissible (state n).2 := by
    induction n with
    | zero => simp [state, admissible]
    | succ n ih => exact (step n ih).1
  have pick (n) := step n (prev n)
  have inj : Function.Injective a := .of_lt_imp_ne fun i j hij e =>
    (pick j).2 ((used _ _).mpr ⟨i, hij, e⟩)
  have free {m} (h : ¬ ∃ n, a n = m) (n) : m ∉ (state n).1 := by
    intro hm
    obtain ⟨i, _, e⟩ := (used n m).mp hm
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
        fun _ ⟨n, e⟩ => e ▸ Nat.sInf_le ⟨ok k, free miss n, before _ k (prev n)⟩)
    refine ⟨i, show a (i + 1) ≤ m from Nat.sInf_le ⟨hm, free h _, ?_⟩, hi⟩
    change follows (a i) m
    rw [hi]
    simp [follows, lastDigit, digits, List.replicate_succ, digitStep]
  intro m
  rw [range_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [admissible, inEntry]
  simp only [inEntry, admissible, hm, true_and, List.isChain_iff_forall_rel_of_append_cons_cons,
    digitStep, not_and_or, Classical.not_not, not_forall, exists_prop, not_lt,
    List.IsInfix, List.append_assoc, List.cons_append, List.nil_append, exists_and_right, eq_comm]
