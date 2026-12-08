import GapTransfer

/-! Least-prime rounding for any sequence of positive integer increments. -/

open A093504Gaps OMA.S_oeis_a093504

namespace PrimeRecurrence

noncomputable def term (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => Nat.nth Nat.Prime (Nat.count Nat.Prime (term w i + w i))

theorem term_eq_least (w : ℕ → ℕ) (i : ℕ) :
    term w (i + 1) = sInf {p : ℕ | p.Prime ∧ term w i + w i ≤ p} :=
  Nat.nth_count_eq_sInf Nat.Prime _

def baseline (w : ℕ → ℕ) (n : ℕ) : ℕ := 2 + ∑ i ∈ Finset.range n, w i

noncomputable def excess (w : ℕ → ℕ) (n : ℕ) : ℕ := term w n - baseline w n

private theorem increase (w : ℕ → ℕ) (i : ℕ) : term w i + w i ≤ term w (i + 1) :=
  Nat.le_nth_count Nat.infinite_setOfPred_prime _

theorem baseline_le (w : ℕ → ℕ) (n : ℕ) : baseline w n ≤ term w n := by
  induction n with
  | zero => simp [baseline, term]
  | succ n ih =>
    have h := increase w n
    simp only [baseline, Finset.sum_range_succ] at *
    omega

theorem term_eq_baseline_add_excess (w : ℕ → ℕ) (n : ℕ) :
    term w n = baseline w n + excess w n := by
  have h := baseline_le w n
  unfold excess
  omega

private theorem term_strict (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) : StrictMono (term w) :=
  strictMono_nat_of_lt_succ fun i => by have h := increase w i; have := hw i; omega

theorem term_prime (w : ℕ → ℕ) (i : ℕ) : (term w i).Prime := by
  cases i with
  | zero => exact Nat.prime_two
  | succ i => exact Nat.prime_nth_prime _

private noncomputable def rank (w : ℕ → ℕ) (i : ℕ) := Nat.count Nat.Prime (term w i + w i)
private noncomputable def prev (w : ℕ → ℕ) (i : ℕ) := Nat.nth Nat.Prime (rank w i - 1)
private noncomputable def roundingError (w : ℕ → ℕ) (i : ℕ) := term w (i + 1) - (term w i + w i)

private theorem below_rank (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (i : ℕ) :
    Nat.count Nat.Prime (term w i) < rank w i :=
  Nat.count_strict_mono (term_prime w i) (by have := hw i; omega)

private theorem left_le (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (i : ℕ) : term w i ≤ prev w i := by
  calc
    term w i = Nat.nth Nat.Prime (Nat.count Nat.Prime (term w i)) := (Nat.nth_count (term_prime w i)).symm
    _ ≤ prev w i := Nat.nth_monotone Nat.infinite_setOfPred_prime (by have := below_rank w hw i; omega)

private theorem prev_lt (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (i : ℕ) :
    prev w i < term w i + w i := by
  apply Nat.nth_lt_of_lt_count
  change rank w i - 1 < rank w i
  have := below_rank w hw i
  omega

private theorem prev_strict (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) : StrictMono (prev w) :=
  strictMono_nat_of_lt_succ fun i =>
    (prev_lt w hw i).trans_le ((increase w i).trans (left_le w hw (i + 1)))

private theorem next_prev (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (i : ℕ) :
    nextPrime (prev w i) = term w (i + 1) := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (Nat.nth Nat.Prime (rank w i - 1) + 1)) =
    Nat.nth Nat.Prime (rank w i)
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  congr 1
  have := below_rank w hw i
  omega

private theorem over_le (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (i : ℕ) : roundingError w i ≤ gap (prev w i) := by
  rw [gap, next_prev w hw]
  exact Nat.sub_le_sub_left (prev_lt w hw i).le _

private theorem telescope (w : ℕ → ℕ) (n : ℕ) :
    term w n = baseline w n + ∑ i ∈ Finset.range n, roundingError w i := by
  induction n with
  | zero => simp [term, baseline]
  | succ n ih =>
    simp only [baseline, Finset.sum_range_succ, roundingError] at *
    have := increase w n
    omega

theorem squared_excess_le (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    excess w n ^ 2 ≤ n * gapMoment (term w n) := by
  classical
  have he : excess w n = ∑ i ∈ Finset.range n, roundingError w i := by
    have := telescope w n
    unfold excess
    omega
  have hsub : (Finset.range n).image (prev w) ⊆ (term w n).primesLE := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primesLE.mpr ⟨(prev_lt w hw i).le.trans
      ((increase w i).trans ((term_strict w hw).monotone (Finset.mem_range.mp hi))), Nat.prime_nth_prime _⟩
  rw [he]
  calc
    (∑ i ∈ Finset.range n, roundingError w i) ^ 2 ≤ n * ∑ i ∈ Finset.range n, roundingError w i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => 1) (roundingError w)
    _ ≤ n * ∑ i ∈ Finset.range n, gap (prev w i) ^ 2 := Nat.mul_le_mul_left _
      (Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (over_le w hw i) 2))
    _ = n * ∑ p ∈ (Finset.range n).image (prev w), gap p ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => (prev_strict w hw).injective h)]
    _ ≤ n * gapMoment (term w n) := Nat.mul_le_mul_left _
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))

theorem increment_sq_le_of_successive (w : ℕ → ℕ) (n : ℕ)
    (h : Successive (term w n) (term w (n + 1))) : w n ^ 2 ≤ gapMoment (term w n) := by
  have hs : w n ≤ gap (term w n) := by
    rw [gap, nextPrime_eq h]
    have := increase w n
    omega
  exact (Nat.pow_le_pow_left hs 2).trans (Finset.single_le_sum (f := fun p => gap p ^ 2)
    (fun p _ => Nat.zero_le _) (Nat.mem_primesLE.mpr ⟨le_rfl, h.1⟩))

end PrimeRecurrence
