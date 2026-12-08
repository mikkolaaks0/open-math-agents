import OMAReductions.R_oeis_a093504_R1_H2_R1

/-! Finite bounds for the A093504 exceptions in terms of consecutive prime
gaps. The moment sums over left endpoints, as in Theorem 1 of
Julia Stadlmann, "On the mean square gap between primes", arXiv:2212.10867v2. -/

open OMA.S_oeis_a093504

namespace A093504Gaps

noncomputable def nextPrime (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting p)

noncomputable def gap (p : ℕ) : ℕ := nextPrime p - p

noncomputable def gapMoment (x : ℕ) : ℕ := ∑ p ∈ x.primesLE, gap p ^ 2

noncomputable def exceptions (K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico K (2 * K)).filter fun i => Successive (b i) (b (i + 1))

theorem mem_exceptions {K i : ℕ} :
    i ∈ exceptions K ↔ (K ≤ i ∧ i < 2 * K) ∧ Successive (b i) (b (i + 1)) := by
  classical
  simp [exceptions]

private theorem increase (i : ℕ) : b i + (i + 1) ≤ b (i + 1) := by
  change b i + (i + 1) ≤ sInf {p : ℕ | p.Prime ∧ b i + (i + 1) ≤ p}
  rw [← Nat.nth_count_eq_sInf]
  exact Nat.le_nth_count Nat.infinite_setOfPred_prime _

private theorem b_strictMono : StrictMono b := strictMono_nat_of_lt_succ fun i => by
  have h := increase i
  omega

theorem nextPrime_eq {p q : ℕ} (h : Successive p q) : nextPrime p = q := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) = q
  rw [Nat.nth_count_eq_sInf]
  have hq : q ∈ {r : ℕ | r.Prime ∧ p + 1 ≤ r} := ⟨h.2.1, h.2.2.1⟩
  refine le_antisymm (Nat.sInf_le hq) ?_
  have hmin := Nat.sInf_mem (Set.nonempty_of_mem hq)
  by_contra! hlt
  exact h.2.2.2 _ hmin.2 hlt hmin.1

theorem exceptional_count_mul_sq_le_moment (K : ℕ) :
    K ^ 2 * (exceptions K).card ≤ gapMoment (b (2 * K)) := by
  classical
  have hsub : (exceptions K).image b ⊆ (b (2 * K)).primesLE := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨_, hiK⟩, hsucc⟩ := mem_exceptions.mp hi
    exact Nat.mem_primesLE.mpr ⟨(b_strictMono hiK).le, hsucc.1⟩
  calc
    K ^ 2 * (exceptions K).card = ∑ _i ∈ exceptions K, K ^ 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ exceptions K, gap (b i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨⟨hKi, _⟩, hsucc⟩ := mem_exceptions.mp hi
      apply Nat.pow_le_pow_left _ 2
      change K ≤ nextPrime (b i) - b i
      rw [nextPrime_eq hsucc]
      have h := increase i
      omega
    _ = ∑ p ∈ (exceptions K).image b, gap p ^ 2 :=
      (Finset.sum_image (s := exceptions K) (f := fun p => gap p ^ 2)
        (fun _ _ _ _ h => b_strictMono.injective h)).symm
    _ ≤ gapMoment (b (2 * K)) := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Nat.zero_le _)

private noncomputable def stepRank (i : ℕ) : ℕ := Nat.count Nat.Prime (b i + (i + 1))

private theorem indexed_step (i : ℕ) : b (i + 1) = Nat.nth Nat.Prime (stepRank i) :=
  (Nat.nth_count_eq_sInf Nat.Prime (b i + (i + 1))).symm

private theorem b_prime (i : ℕ) : (b i).Prime := by
  cases i with
  | zero => exact Nat.prime_two
  | succ i => rw [indexed_step]; exact Nat.prime_nth_prime _

private theorem below_stepRank (i : ℕ) : Nat.count Nat.Prime (b i) < stepRank i :=
  Nat.count_strict_mono (b_prime i) (by omega)

/-- The prime immediately preceding the selected endpoint of transition i. -/
noncomputable def predecessor (i : ℕ) : ℕ := Nat.nth Nat.Prime (stepRank i - 1)

private theorem left_le_predecessor (i : ℕ) : b i ≤ predecessor i := by
  calc
    b i = Nat.nth Nat.Prime (Nat.count Nat.Prime (b i)) := (Nat.nth_count (b_prime i)).symm
    _ ≤ predecessor i := Nat.nth_monotone Nat.infinite_setOfPred_prime (by
      have h := below_stepRank i
      omega)

private theorem predecessor_lt_cutoff (i : ℕ) : predecessor i < b i + (i + 1) := by
  apply Nat.nth_lt_of_lt_count
  change stepRank i - 1 < stepRank i
  have h := below_stepRank i
  omega

private theorem predecessor_strictMono : StrictMono predecessor := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (predecessor_lt_cutoff i).trans_le ((increase i).trans (left_le_predecessor (i + 1)))

private theorem next_predecessor (i : ℕ) : nextPrime (predecessor i) = b (i + 1) := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.nth Nat.Prime (stepRank i - 1) + 1)) = _
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime, indexed_step]
  congr 1
  have h := below_stepRank i
  omega

private noncomputable def overshoot (i : ℕ) : ℕ := b (i + 1) - (b i + (i + 1))

private theorem overshoot_le (i : ℕ) : overshoot i ≤ gap (predecessor i) := by
  rw [gap, next_predecessor]
  exact Nat.sub_le_sub_left (predecessor_lt_cutoff i).le _

private theorem sum_steps (k : ℕ) : 2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith only [ih]

private theorem telescope (k : ℕ) :
    b k = 2 + (∑ i ∈ Finset.range k, (i + 1)) + ∑ i ∈ Finset.range k, overshoot i := by
  induction k with
  | zero => change 2 = _; simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    have h := increase k
    change _ = _ + (_ + (b (k + 1) - (b k + (k + 1))))
    omega

theorem squared_excess_le_moment (k : ℕ) :
    (b k - (2 + k * (k + 1) / 2)) ^ 2 ≤ k * gapMoment (b k) := by
  classical
  have ha := sum_steps k
  have hb := telescope k
  have he : b k - (2 + k * (k + 1) / 2) = ∑ i ∈ Finset.range k, overshoot i := by omega
  have hsub : (Finset.range k).image predecessor ⊆ (b k).primesLE := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hi' := Finset.mem_range.mp hi
    exact Nat.mem_primesLE.mpr ⟨(predecessor_lt_cutoff i).le.trans
      ((increase i).trans (b_strictMono.monotone hi')), Nat.prime_nth_prime _⟩
  rw [he]
  calc
    (∑ i ∈ Finset.range k, overshoot i) ^ 2 ≤ k * ∑ i ∈ Finset.range k, overshoot i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => 1) overshoot
    _ ≤ k * ∑ i ∈ Finset.range k, gap (predecessor i) ^ 2 :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (overshoot_le i) 2))
    _ = k * ∑ p ∈ (Finset.range k).image predecessor, gap p ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => predecessor_strictMono.injective h)]
    _ ≤ k * gapMoment (b k) := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg
      hsub (fun _ _ _ => Nat.zero_le _))

end A093504Gaps
