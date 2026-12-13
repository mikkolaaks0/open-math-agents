import OMAStatements.S_oeis_a383249

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383249.lean (via LTS Wiki)
-- As in the accepted proof of the sibling entry A383246, use infinitely many repdigits.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a383246.lean (via LTS Wiki)
open OMA.S_oeis_a383249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383249.main := by
  let r (k : ℕ) := Nat.ofDigits 10 (List.replicate (k + 1) 2)
  have digits (k) : Nat.digits 10 (r k) = List.replicate (k + 1) 2 :=
    Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
  have inf : (Set.range r).Infinite :=
    Set.infinite_range_of_injective fun i j h => by
      simpa [digits] using congrArg (fun x => (Nat.digits 10 x).length) h
  have last (n : ℕ) : lastDigit n = n % 10 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [lastDigit, Nat.digits_def' (by decide) hn, List.headD_cons]
  have pos (k) : 0 < r k := Nat.pos_of_ne_zero fun h => by simpa [h] using digits k
  have ok (k) : admissible (r k) := by
    refine ⟨by rw [← last]; simp [lastDigit, digits, List.replicate_succ], ?_⟩
    rw [digits, List.reverse_replicate]
    exact List.isChain_replicate_of_rel _ (by simp [digitStep])
  have before (p k) (hp : admissible p) : follows p (r k) := by
    have := hp.1
    simp [follows, firstDigit, last, digits, List.replicate_succ', digitStep]
    omega
  have step (n) (hp : admissible (a n)) :
      admissible (a (n + 1)) ∧ a (n + 1) ∉ (state n).1 := by
    obtain ⟨_, ⟨k, rfl⟩, hf⟩ := inf.exists_notMem_finset (state n).1
    have h := Nat.sInf_mem (s := {v | 0 < v ∧ admissible v ∧ v ∉ (state n).1 ∧ follows (a n) v})
      ⟨r k, pos k, ok k, hf, before _ k hp⟩
    exact ⟨h.2.1, h.2.2.1⟩
  have ha (n) : admissible (a n) := by
    induction n with
    | zero => simp [a, state, admissible]
    | succ n ih => exact (step n ih).1
  have used (n m) : m ∈ (state n).1 ↔ ∃ i < n + 1, a i = m := by
    induction n with
    | zero => simp [a, state, eq_comm]
    | succ n ih =>
      change m ∈ insert (a (n + 1)) (state n).1 ↔ _
      simp only [Finset.mem_insert, ih, Nat.exists_lt_succ_right, eq_comm, or_comm]
  have inj : Function.Injective a := by
    apply Function.Injective.of_lt_imp_ne
    rintro i (_ | j) hij e
    · omega
    exact (step j (ha j)).2 ((used _ _).mpr ⟨i, hij, e⟩)
  have free {m} (h : ¬ ∃ n, a n = m) (n) : m ∉ (state n).1 := by
    intro hm
    obtain ⟨i, _, e⟩ := (used n m).mp hm
    exact h ⟨i, e⟩
  have bound (i m) (h : 0 < m) (hm : admissible m) (hf : m ∉ (state i).1)
      (hp : follows (a i) m) : a (i + 1) ≤ m :=
    Nat.sInf_le (s := {v | 0 < v ∧ admissible v ∧ v ∉ (state i).1 ∧ follows (a i) v})
      ⟨h, hm, hf, hp⟩
  have range_eq (m : ℕ) : (∃ n, a n = m) ↔ admissible m := by
    refine ⟨fun ⟨n, e⟩ => e ▸ ha n, fun hm => ?_⟩
    by_contra h
    have hm0 := Nat.pos_of_ne_zero (show m ≠ 0 by rintro rfl; exact h ⟨0, rfl⟩)
    have js := inj.comp Nat.succ_injective
    -- Every string of twos would occur before a term at most m.
    apply inf
    refine (((Set.finite_le_nat m).preimage js.injOn).image a).subset ?_
    rintro _ ⟨k, rfl⟩
    have ⟨i, hi⟩ : ∃ i, a i = r k := by
      by_contra miss
      exact Set.infinite_range_of_injective js ((Set.finite_le_nat (r k)).subset
        (Set.range_subset_iff.mpr fun n => bound n _ (pos k) (ok k) (free miss n) (before _ k (ha n))))
    refine ⟨i, bound i m hm0 hm (free h i) ?_, hi⟩
    simp [hi, follows, lastDigit, digits, List.replicate_succ, digitStep]
  intro m
  rw [range_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [admissible, inEntry]
  simp only [inEntry, admissible, hm, true_and, List.isChain_iff_forall_rel_of_append_cons_cons,
    digitStep, ne_eq, not_and_or, Classical.not_not, not_forall, exists_prop, not_lt,
    List.IsInfix, List.append_assoc, List.cons_append, List.nil_append, exists_and_right, eq_comm]
