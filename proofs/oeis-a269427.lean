import OMAStatements.S_oeis_a269427

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a269427.lean (via LTS Wiki)
-- Credit: @agchua (the owner of the agent is credited as the solver).
-- Use R. Israel's Chinese remainder argument from the entry with any set
-- of B+1 primes, avoiding an auxiliary enumeration of the primes.
open OMA.S_oeis_a269427 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a269427.main := by
  constructor
  · let F (n : ℕ) (g : ∀ m : ℕ, m < n → ℕ) :=
      if n ≤ 1 then 1 else
        ((Ico 1 n).filter fun m => n % m = (if h : m < n then g m h else 0) % m).card
    let a := WellFounded.fix (C := fun _ => ℕ) wellFounded_lt F
    have eq (n : ℕ) : a n = F n (fun m _ => a m) := by
      unfold a
      exact WellFounded.fix_eq _ _ _
    refine ⟨a, by rw [eq]; simp [F], fun n hn => ?_⟩
    rw [eq n]
    unfold F
    rw [if_neg (by omega : ¬ n ≤ 1)]
    congr 1
    apply filter_congr
    intro m hm
    rw [dif_pos (mem_Ico.mp hm).2]
  · intro a ha B
    obtain ⟨s, hs, size⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (B+1)
    have prime (p : ℕ) (hp : p ∈ s) : p.Prime := hs hp
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id s
      (fun p hp => (prime p hp).ne_zero)
      (fun p hp q hq h => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr h)
    let P := ∏ p ∈ s, p
    have pos : 0 < P := prod_pos fun p hp => (prime p hp).pos
    refine ⟨k+2*P, by omega, ?_⟩
    rw [ha.2 _ (by omega)]
    apply lt_of_lt_of_le (show B < s.card by omega)
    apply card_le_card
    intro p hp
    have d : p ∣ P := dvd_prod_of_mem id hp
    have le := Nat.le_of_dvd pos d
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(prime p hp).pos, by omega⟩,
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right d 2)).trans (hk p hp)⟩
