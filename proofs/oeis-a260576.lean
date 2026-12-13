import OMAStatements.S_oeis_a260576

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a260576.lean#L5-L39 (via LTS Wiki)
-- Robert Israel's CRT construction. The pairwise coprime product is the lcm,
-- so divisibility can be checked at each modulus separately.
open OMA.S_oeis_a260576 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a260576.main := by
  classical
  intro n hn
  let p := Nat.nth IsP
  have hp (i) (hi : i ∈ range n) : IsP (p i) := hn i (mem_range.mp hi)
  have hc (i) (hi : i ∈ range n) : Nat.count IsP (p i) = i :=
    Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (hp i hi).1.ne_zero)
  have cop : Set.Pairwise (range n) (Nat.Coprime.onFun p) := fun i hi j hj h =>
    (Nat.coprime_primes (hp i hi).1 (hp j hj).1).2 fun e =>
      h ((hc i hi).symm.trans ((congrArg (Nat.count IsP) e).trans (hc j hj)))
  obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset (fun i => (p i - 1).sqrt) p
    (range n) (fun i hi => (hp i hi).1.ne_zero) cop
  refine Nat.sInf_mem (s := {k : ℕ | b n ∣ k ^ 2 + 1}) ⟨z, ?_⟩
  change (∏ i ∈ range n, p i) ∣ z ^ 2 + 1
  rw [← lcm_eq_prod cop]
  refine lcm_dvd fun i hi => ((((hz i hi).pow 2).add_right 1).dvd_iff dvd_rfl).2 ?_
  obtain ⟨m, hm⟩ := (hp i hi).2
  simp [hm]
