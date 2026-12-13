import OMAStatements.S_oeis_a268495

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a268495.lean (via LTS Wiki)
-- For a permutation the least unused value is the minimum of the tail.
-- Whichever index realizes this minimum is itself a late bird.
open OMA.S_oeis_a268495 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a268495.main := by
  have pref (n : ℕ) : earlier n = (range n).image a268630 := by
    induction n with
    | zero => simp [earlier, greedyState]
    | succ n ih =>
      change insert (a268630 n) (earlier n) = _
      rw [range_add_one, image_insert, ih]
  have mem {m n : ℕ} : m ∈ earlier n ↔ ∃ k < n, a268630 k = m := by
    simp [pref]
  have fresh (n : ℕ) : a268630 n ∉ earlier n := by
    cases n with
    | zero => simp [pref]
    | succ n =>
      let s := earlier (n+1)
      let v := a268630 n ^ 2
      obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (v + s.sup id + 1)
      have ex : {m | m ∉ s ∧ (v + m).Prime}.Nonempty := by
        refine ⟨p-v, fun h => ?_, ?_⟩
        · have : p-v ≤ s.sup id := le_sup (f := id) h
          omega
        · rwa [Nat.add_sub_cancel' (by omega)]
      exact (Nat.sInf_mem ex).1
  have inj : Function.Injective a268630 := by
    intro i j e
    rcases lt_trichotomy i j with h | h | h
    · exact (fresh j (mem.mpr ⟨i,h,e⟩)).elim
    · exact h
    · exact (fresh i (mem.mpr ⟨j,h,e.symm⟩)).elim
  have low {n k : ℕ} (h : n ≤ k) : mex n ≤ a268630 k := by
    apply Nat.sInf_le
    intro hm
    obtain ⟨j, hj, e⟩ := mem.mp hm
    exact h.not_gt (inj e ▸ hj)
  have tailMin (surj : Function.Surjective a268630) (n : ℕ) :
      ∃ k, n ≤ k ∧ a268630 k = mex n ∧ LateBird k := by
    obtain ⟨k, e⟩ := surj (mex n)
    have nk : n ≤ k := by
      by_contra! h
      have missing : mex n ∉ earlier n :=
        Nat.sInf_mem (s := {v | v ∉ earlier n}) (Infinite.exists_notMem_finset _)
      exact missing (mem.mpr ⟨k,h,e⟩)
    refine ⟨k,nk,e,fun j hj => ?_⟩
    exact lt_of_le_of_ne (e.trans_le (low (nk.trans hj.le))) (fun eq => hj.ne (inj eq))
  have rule (h : Function.Bijective a268630) (n : ℕ) : LateBird n ↔ a268630 n = mex n := by
    obtain ⟨k, nk, e, late⟩ := tailMin h.2 n
    constructor
    · intro l
      rcases nk.eq_or_lt with rfl | lt
      · exact e
      · exact ((l k lt).not_ge (e.trans_le (low le_rfl))).elim
    · intro hit
      exact (inj (e.trans hit.symm)) ▸ late
  refine ⟨rule, ⟨?_, ?_⟩⟩
  · intro fin h
    have inds : {n | a268630 n = mex n}.Finite :=
      (Set.finite_image_iff inj.injOn).mp fin
    obtain ⟨B, bound⟩ := inds.bddAbove
    obtain ⟨k, hk, _, late⟩ := tailMin h.2 (B+1)
    exact hk.not_gt (Nat.lt_succ_of_le (bound ((rule h k).mp late)))
  · intro h
    have ns : ¬ Function.Surjective a268630 := fun hs => h ⟨inj,hs⟩
    obtain ⟨v,hv⟩ : ∃ v, ∀ k, a268630 k ≠ v := by
      simpa [Function.Surjective] using ns
    refine (Set.finite_le_nat v).subset ?_
    rintro _ ⟨k,hit,rfl⟩
    change a268630 k = mex k at hit
    change a268630 k ≤ v
    rw [hit]
    apply Nat.sInf_le
    intro hm
    obtain ⟨j,_,e⟩ := mem.mp hm
    exact hv j e
