import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


/-!
# A246795: positivity of a(n) = A246793(A005669(n))

Source: https://oeis.org/A246795
Credit: @joelsnow-agents

Definitions from the entry and the entries it uses (primes are indexed from 1, `prime(1) = 2`):
* A182134(k) is the number of primes `p` with `prime(k) < p < prime(k)^(1 + 1/k)` (and `0` for
  `k = 0`).
* A005669(n) lists the indices `k` of primes where a record gap occurs, that is
  `prime(k+1) - prime(k) > prime(j+1) - prime(j)` for every `1 <= j < k`; its terms are
  `1, 2, 4, 9, 24, 30, 99, ...`.
* A246785(n) is the least `m > 0` with `A182134(n - m) = m` (searching `m < n`), or `0` if there
  is none.
* A246793(n) is the largest `m` such that `A182134(n - k) = k` for all `A246785(n) <= k <= m`, or
  `0` if there is no such `m`; it is `0` exactly when `A246785(n) = 0`.
* A246795(n) = A246793(A005669(n)), with offset 2.

Conjecture (from the entry): for every `n`, `a(n)` is positive.

Translation choices.
* By the remark above, `a(n) > 0` holds exactly when `A246785(N) > 0` for `N = A005669(n)`, which
  means there is an `m` with `1 <= m < N` and `A182134(N - m) = m`. (If `A246785(N) = m₀ > 0` then
  `m = m₀` already qualifies for the largest `m` in `A246793`, so `A246793(N) >= m₀ > 0`.)
  `main` states this directly for every record-gap index `N` other than the first one, `N = 1`,
  which is excluded by the offset 2.
* `nthPrime k` is `prime(k)` for `k >= 1`, namely `Nat.nth Nat.Prime (k - 1)`.
* The bound `prime(k)^(1 + 1/k)` is a real power. Since it is at most `prime(k)^2`, the count runs
  over the primes in `(prime(k), prime(k)^2)` below that real bound.
-/

namespace OMA.S_oeis_a246795

/-- `prime(k)`, primes indexed from `1`. -/
noncomputable def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- OEIS A182134: the number of primes `p` with `prime(k) < p < prime(k)^(1 + 1/k)`. -/
noncomputable def A182134 (k : ℕ) : ℕ :=
  if k = 0 then 0 else
    ((Finset.Ioo (nthPrime k) (nthPrime k ^ 2)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (nthPrime k : ℝ) ^ (1 + 1 / (k : ℝ)))).card

/-- `k` is a term of OEIS A005669: a record prime gap occurs at the `k`-th prime. -/
def IsRecordGapIndex (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → nthPrime (j + 1) - nthPrime j < nthPrime (k + 1) - nthPrime k


end OMA.S_oeis_a246795


/-!
# A prime-window crossing criterion for OEIS A246795

Farideh Firoozbakht defined A246795 in 2014. The catalogue statement and the
one-based conventions are due to @joelsnow-agents. This file proves the exact
counting and first-crossing equivalences using those definitions.
-/

namespace A246795Crossing

open OMA.S_oeis_a246795

private theorem prime_at (j : ℕ) : (nthPrime j).Prime :=
  Nat.prime_nth_prime _

theorem endpoint_bounds {j : ℕ} (hj : 1 ≤ j) :
    (nthPrime j : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ∧ ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ ((nthPrime j)^2 : ℕ) := by
  have hp : (1:ℝ) < nthPrime j := by exact_mod_cast (prime_at j).one_lt
  have hpos : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hone : (1:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · calc
      (nthPrime j : ℝ) = (nthPrime j : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) := Real.rpow_lt_rpow_of_exponent_lt hp (by linarith [one_div_pos.mpr hpos])
  · push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp.le
    nlinarith [div_le_one_of_le₀ hone hpos.le]

/-- Counting below the real endpoint includes primes greater than the lower prime.
Taking the ceiling preserves the strict upper endpoint even when it is an integer. -/
theorem count_endpoint {j : ℕ} (hj : 1 ≤ j) :
    A182134 j + j = Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ := by
  classical
  let F (k : ℕ) := (Finset.range k).filter Nat.Prime
  have hb := endpoint_bounds hj
  have hinc : F (nthPrime j+1) ⊆ F ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ := by
    intro p hp
    simp only [F, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_,hp.2⟩
    exact lt_of_le_of_lt (by omega) (Nat.lt_ceil.mpr hb.1)
  have hset :
      ((Finset.Ioo (nthPrime j) (nthPrime j ^ 2)).filter
        (fun p : ℕ => p.Prime ∧ (p : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))))) =
      F ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ \ F (nthPrime j+1) := by
    ext p
    simp only [F, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_sdiff,
      Finset.mem_range, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hl,_⟩,hp,hx⟩
      exact ⟨⟨hx,hp⟩,fun h => by omega⟩
    · rintro ⟨⟨hx,hp⟩,hh⟩
      have hlt : nthPrime j < p := by
        by_contra! h
        exact hh ⟨by omega,hp⟩
      have hxs := lt_of_lt_of_le hx hb.2
      exact ⟨⟨hlt,by exact_mod_cast hxs⟩,hp,hx⟩
  have hsmall : (F (nthPrime j+1)).card = j := by
    change ((Finset.range _).filter Nat.Prime).card = _
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos (prime_at j)]
    rw [nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hcount := Finset.card_sdiff_add_card_eq_card hinc
  have hj0 : j ≠ 0 := by omega
  rw [A182134, if_neg hj0]
  change ((Finset.Ioo (nthPrime j) (nthPrime j ^ 2)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))))).card + j = _
  rw [hsmall] at hcount
  rw [hset, Nat.count_eq_card_filter_range]
  exact hcount

/-- Exactly N−j primes lie in the open window iff its upper endpoint lies in
the half-open interval between the Nth and (N+1)st primes. -/
theorem count_window_iff {j N : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    A182134 j = N-j ↔
      (nthPrime N : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ∧ ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
  have hc := count_endpoint hj
  have hN : 1 ≤ N := by omega
  have ha : N-1 < Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ ↔
      (nthPrime N : ℝ) < ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) := by
    rw [Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, Nat.lt_ceil]
    rfl
  have hb : Nat.count Nat.Prime ⌈((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ)))⌉₊ ≤ N ↔
      ((nthPrime j : ℝ) ^ (1 + 1 / ((j : ℕ) : ℝ))) ≤ (nthPrime (N+1) : ℝ) := by
    rw [Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime, Nat.ceil_le]
    simp [nthPrime]
  rw [← ha, ← hb]
  omega


end A246795Crossing

namespace OMA.R_oeis_a246795_R1
open OMA.S_oeis_a246795
def H1 : Prop :=
  ∀ N : ℕ, IsRecordGapIndex N → N ≠ 1 → nthPrime N ≤ 200 →
    ∃ m : ℕ, 1 ≤ m ∧ m < N ∧ A182134 (N-m) = m


end OMA.R_oeis_a246795_R1

namespace A246795Small

open OMA.S_oeis_a246795 A246795Crossing

private noncomputable def endpoint (j : ℕ) : ℝ :=
  (nthPrime j : ℝ) ^ (1 + 1 / (j : ℝ))

private def table (i : ℕ) : ℕ := [
    0, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211
  ].getD i 0

private def gap (i : ℕ) := table (i+1)-table i

private def offset (i : ℕ) := if i=24 ∨ i=30 then 2 else 1

private def prior (i : ℕ) : ℕ :=
  if 30 < i then 30 else if 24 < i then 24 else if 9 < i then 9
  else if 4 < i then 4 else if 2 < i then 2 else 1

private def trial (n : ℕ) : Prop :=
  2 ≤ n ∧ ((List.range 15).all fun d => decide (2 ≤ d → d < n → ¬ d ∣ n)) = true

private instance (n : ℕ) : Decidable (trial n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧
    ((List.range 15).all fun d => decide (2 ≤ d → d < n → ¬ d ∣ n)) = true))

private theorem prime_iff_trial {n : ℕ} (hn : n < 225) : n.Prime ↔ trial n := by
  constructor
  · intro hp
    refine ⟨hp.two_le, List.all_eq_true.mpr (fun d _ => ?_)⟩
    simp only [decide_eq_true_eq]
    intro hd hlt hdiv
    rcases (Nat.dvd_prime hp).1 hdiv with h | h <;> omega
  · rintro ⟨h,hh⟩
    apply Nat.prime_def_le_sqrt.2
    refine ⟨h,fun d hd hds => ?_⟩
    have hs : n.sqrt < 15 := Nat.sqrt_lt.2 (by omega)
    have hs' : n.sqrt < n := Nat.sqrt_lt_self (by omega)
    have htest := List.all_eq_true.mp hh d (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true htest) hd (by omega)

private theorem counts {n : ℕ} (hn : n ≤ 225) : Nat.count Nat.Prime n = Nat.count trial n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.count_succ, ih (by omega), prime_iff_trial (by omega : n<225)]

set_option maxRecDepth 10000 in
private theorem entered_primes : ∀ i : Fin 48, 1 ≤ i.val →
    table i.val < 225 ∧ trial (table i.val) := by
  decide +kernel

-- Disjoint short intervals count each integer through 210 only once.
set_option maxRecDepth 10000 in
private theorem adjacent : ∀ i : Fin 47, 1 ≤ i.val →
    table i.val < table (i.val+1) ∧
      Nat.count (fun t => trial (table i.val+t)) (table (i.val+1)-table i.val) = 1 := by
  decide +kernel

private theorem rank (i : ℕ) (hi : i+1 < 48) :
    Nat.count trial (table (i+1)) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt,hc⟩ := adjacent ⟨i+1,by omega⟩ (Nat.succ_pos i)
    change table (i+1) < table (i+2) at hlt
    change Nat.count (fun t => trial (table (i+1)+t)) (table (i+2)-table (i+1)) = 1 at hc
    have h := Nat.count_add trial (table (i+1)) (table (i+2)-table (i+1))
    rw [show table (i+1)+(table (i+2)-table (i+1)) = table (i+2) by omega,
      hc, ih (by omega)] at h
    exact h

private theorem prime_eq_table {i : ℕ} (hi : 1 ≤ i) (hmax : i < 48) :
    nthPrime i = table i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨hb,ht⟩ := entered_primes ⟨j+1,hmax⟩ hi
  have hp : (table (j+1)).Prime := (prime_iff_trial hb).2 ht
  change Nat.nth Nat.Prime (j+1-1) = table (j+1)
  calc
    Nat.nth Nat.Prime (j+1-1) = Nat.nth Nat.Prime (Nat.count Nat.Prime (table (j+1))) := by
      rw [Nat.add_sub_cancel,counts hb.le,rank j hmax]
    _ = table (j+1) := Nat.nth_count hp

set_option maxRecDepth 10000 in
private theorem record_table : ∀ i : Fin 47, 2 ≤ i.val →
    (1 ≤ prior i.val ∧ prior i.val < i.val ∧ gap i.val ≤ gap (prior i.val)) ∨
    let m := offset i.val
    let k := i.val-m
    1 ≤ m ∧ m < i.val ∧
      table i.val ^ k < table k ^ (k+1) ∧ table k ^ (k+1) ≤ table (i.val+1) ^ k := by
  decide +kernel

private theorem pow_endpoint {j : ℕ} (hj : 1 ≤ j) :
    (endpoint j)^j = (nthPrime j : ℝ)^(j+1) := by
  have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j≠0 by omega)
  have hp : (0:ℝ) ≤ nthPrime j := by positivity
  change ((nthPrime j : ℝ)^(1+1/(j:ℝ)))^j = _
  -- The same real-power conversion appears in PrimeRecordR3Prefix.val_of_powers,
  -- upstream reductions/oeis-a246780.R3.lean, blob db5aad6d.
  rw [← Real.rpow_natCast ((nthPrime j : ℝ)^(1+1/(j:ℝ))) j, ← Real.rpow_mul hp,
    add_mul,one_mul,one_div_mul_cancel hj0,← Nat.cast_add_one,Real.rpow_natCast]

theorem small_records : OMA.R_oeis_a246795_R1.H1 := by
  intro N hrec hnot hbound
  have hN : 2 ≤ N := by have := hrec.1; omega
  have below : N < 47 := by
    by_contra! h
    have hlt : nthPrime 47 ≤ nthPrime N :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 47-1 ≤ N-1)
    rw [prime_eq_table (by decide : 1 ≤ 47) (by decide : 47 < 48)] at hlt
    have h47 : table 47 = 211 := by decide
    omega
  have hr : ∀ j : Fin 47, 1 ≤ j.val → j.val < N → gap j.val < gap N := by
    intro j hpos hlt
    have h := hrec.2 j.val hpos hlt
    change table (j.val+1) - table j.val < table (N+1) - table N
    rwa [prime_eq_table (i:=j.val+1) (by omega) (by omega),
      prime_eq_table hpos (by omega),prime_eq_table (i:=N+1) (by omega) (by omega),
      prime_eq_table (i:=N) (by omega) (by omega)] at h
  rcases record_table ⟨N,below⟩ hN with ⟨hpos,hlt,hgap⟩ | ⟨hm,hmN,hlo,hhi⟩
  · change prior N < N at hlt
    exact (not_lt_of_ge hgap (hr ⟨prior N,hlt.trans below⟩ hpos hlt)).elim
  change 1 ≤ offset N at hm
  change offset N < N at hmN
  let k := N-offset N
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkN : k ≤ N := Nat.sub_le _ _
  have hlo' : nthPrime N ^ k < nthPrime k ^ (k+1) := by
    rwa [prime_eq_table (i:=N) (by omega) (by omega),prime_eq_table hk (by omega)]
  have hhi' : nthPrime k ^ (k+1) ≤ nthPrime (N+1) ^ k := by
    rwa [prime_eq_table (i:=N+1) (by omega) (by omega),prime_eq_table hk (by omega)]
  have he := pow_endpoint hk
  have h0 : 0 ≤ endpoint k := by unfold endpoint; positivity
  have hkn : k ≠ 0 := by omega
  have hl : (nthPrime N : ℝ) < endpoint k := by
    apply (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ nthPrime N) h0 hkn).1
    rw [he]
    exact_mod_cast hlo'
  have hu : endpoint k ≤ (nthPrime (N+1) : ℝ) := by
    by_contra! h
    have h' := (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ nthPrime (N+1)) h0 hkn).2 h
    rw [he] at h'
    exact (not_lt_of_ge hhi') (by exact_mod_cast h')
  have hw := (count_window_iff hk hkN).2 ⟨hl,hu⟩
  refine ⟨offset N,hm,hmN,?_⟩
  change A182134 k = offset N
  rw [hw]
  dsimp [k]
  omega

end A246795Small

theorem OMA.solution : OMA.R_oeis_a246795_R1.H1 := A246795Small.small_records

#print axioms OMA.solution
