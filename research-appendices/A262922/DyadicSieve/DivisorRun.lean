import Mathlib

/-!
Product bounds for nontrivial divisors picked independently at consecutive integers.
Each dyadic threshold contributes one binary digit of guaranteed size whenever the
integer is coprime to every prime below that threshold.
-/

open Finset Nat

namespace DivisorRun

def wheel (k : ℕ) := primorial (2 ^ (k + 1) - 1)

theorem wheel_pos (k : ℕ) : 0 < wheel k := primorial_pos _

def score (K L : ℕ) : ℕ :=
  ∑ k ∈ range K, (L / wheel k) * (wheel k).totient

theorem score_mono (K : ℕ) : Monotone (score K) := by
  intro m n h
  exact sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

private theorem block_sum (a W : ℕ) :
    (∑ i ∈ range W, if W.Coprime (a + i) then 1 else 0) = W.totient := by
  have h : (∑ i ∈ Ico a (a + W), if W.Coprime i then 1 else 0) = W.totient := by
    rw [Finset.sum_boole, Nat.filter_coprime_Ico_eq_totient, Nat.cast_id]
  rw [Finset.sum_Ico_eq_sum_range] at h
  simpa only [Nat.add_sub_cancel_left] using h

private theorem consecutive_count (a W L : ℕ) :
    (L / W) * W.totient ≤
      ∑ i ∈ range L, if W.Coprime (a + i) then 1 else 0 := by
  have aux (b : ℕ) :
      (∑ i ∈ range (b * W), if W.Coprime (a + i) then 1 else 0) = b * W.totient := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
      simp only [← Nat.add_assoc]
      rw [block_sum]
  rw [← aux]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self L W))
    (fun _ _ _ => Nat.zero_le _)

private theorem threshold {d m k : ℕ} (hd : 2 ≤ d) (hdm : d ∣ m)
    (h : (wheel k).Coprime m) : 2 ^ (k + 1) ≤ d := by
  by_contra! hsmall
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hw : d.minFac ∣ wheel k :=
    hp.dvd_primorial_iff.mpr ((Nat.minFac_le (show 0 < d by omega)).trans (by omega))
  have hcommon := Nat.dvd_gcd hw ((Nat.minFac_dvd d).trans hdm)
  rw [show (wheel k).gcd m = 1 from h] at hcommon
  exact hp.ne_one (Nat.dvd_one.mp hcommon)

private theorem pointwise {d m : ℕ} (hd : 2 ≤ d) (hdm : d ∣ m) (K : ℕ) :
    2 ^ (∑ k ∈ range K, if (wheel k).Coprime m then 1 else 0) ≤ d := by
  induction K with
  | zero => simp; omega
  | succ K ih =>
    rw [sum_range_succ]
    split
    next h =>
      have count : (∑ k ∈ range K, if (wheel k).Coprime m then 1 else 0) ≤ K := by
        calc
          _ ≤ ∑ _k ∈ range K, 1 := sum_le_sum fun k _ => by split <;> omega
          _ = K := by simp
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.add_le_add_right count 1)).trans (threshold hd hdm h)
    next => simpa only [add_zero] using ih

theorem layered_bound (a L : ℕ) (d : ℕ → ℕ) (hd : ∀ i < L, 2 ≤ d i)
    (hdiv : ∀ i < L, d i ∣ a + i) (K : ℕ) :
    2 ^ score K L ≤ ∏ i ∈ range L, d i := by
  have hscore : score K L ≤
      ∑ i ∈ range L, ∑ k ∈ range K, if (wheel k).Coprime (a + i) then 1 else 0 := by
    rw [sum_comm]
    exact sum_le_sum fun k _ => consecutive_count a (wheel k) L
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hscore).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi =>
    pointwise (hd i (mem_range.mp hi)) (hdiv i (mem_range.mp hi)) K

end DivisorRun
