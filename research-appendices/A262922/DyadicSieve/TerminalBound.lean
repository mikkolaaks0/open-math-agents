import DivisorRun

/-!
Tracking the cost of the final divisions before a constant output.
The offset invariant is due to @logic233-art (A262922 board, 8 December 2026).
Keeping the entire product of consecutive divisors lets us apply all sieve
layers at once.
-/

open Finset

namespace DivisorRun

private def Tail (T : ℕ) (s g : ℕ → ℕ) (w : ℕ → ℤ) (i : ℕ) : Prop :=
  w i ≤ 5 * (s i : ℤ) + 6 * T ∧
    ∃ b ≤ i, w i ≤ (6 + ((i - b : ℕ) : ℤ)) * s i ∧
      (∀ j < i - b, 2 ≤ g (b + j)) ∧
      (∏ j ∈ range (i - b), g (b + j)) * s i ≤ 6 * T

private theorem new_tail {T : ℕ} {s g : ℕ → ℕ} {w : ℕ → ℤ} {i : ℕ}
    (hs : s i ≤ 6 * T) (hw : w i ≤ 6 * (s i : ℤ)) : Tail T s g w i := by
  refine ⟨by omega, i, le_rfl, ?_, ?_, ?_⟩
  · simpa using hw
  · simp
  · simpa using hs

private theorem extend_tail {T : ℕ} {s g : ℕ → ℕ} {w : ℕ → ℤ} {i : ℕ}
    (prev : Tail T s g w i) (hmax : s i ≤ 6 * T)
    (hg : 2 ≤ g i) (hs : s i = g i * s (i + 1))
    (hw : (g i : ℤ) * w (i + 1) = w i + s i) : Tail T s g w (i + 1) := by
  obtain ⟨hcap, b, hb, hprev, hr, hp⟩ := prev
  have hg' : 0 < (g i : ℤ) := by omega
  have hs' : (s i : ℤ) = g i * (s (i + 1) : ℤ) := by exact_mod_cast hs
  have hsmall : s (i + 1) ≤ 3 * T := by
    have h := Nat.mul_le_mul_right (s (i + 1)) hg
    omega
  have hlen : i + 1 - b = (i - b) + 1 := by omega
  refine ⟨?_, b, by omega, ?_, ?_, ?_⟩
  · have h : w (i + 1) ≤ 6 * (s (i + 1) : ℤ) + 3 * T := by
      apply le_of_mul_le_mul_left _ hg'
      rw [hw]
      have htg : 2 * (T : ℤ) ≤ g i * (T : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith only [hcap, hs', htg]
    omega
  · rw [hlen, Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hg'
    rw [hw]
    rw [hs'] at hprev ⊢
    linarith only [hprev]
  · rw [hlen]
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · rwa [he, Nat.add_sub_of_le hb]
    · exact hr j hl
  · rw [hlen, prod_range_succ, Nat.add_sub_of_le hb, mul_assoc, ← hs]
    exact hp

theorem terminal_score {T R Q : ℕ} (s g : ℕ → ℕ) (w : ℕ → ℤ)
    (hmax : ∀ i, s i ≤ 6 * T) (hw : w 0 ≤ 0)
    (hdiv : ∀ i, g i ∣ Q + i)
    (hstep : ∀ i, (s (i + 1) = s i + T ∧ w (i + 1) = w i + s i) ∨
      (2 ≤ g i ∧ s i = g i * s (i + 1) ∧ (g i : ℤ) * w (i + 1) = w i + s i) ∨
      w (i + 1) ≤ 0)
    (hend : ∃ i, 0 < s i ∧ w i = ((R : ℤ) - 1) * s i) (K : ℕ) :
    2 ^ score K (R - 7) ≤ 6 * T := by
  have ht (i : ℕ) : Tail T s g w i := by
    induction i with
    | zero => exact new_tail (hmax _) (by omega)
    | succ i ih =>
      rcases hstep i with ⟨hs, he⟩ | ⟨hg, hs, he⟩ | hr
      · exact new_tail (hmax _) (by have := ih.1; omega)
      · exact extend_tail ih (hmax _) hg hs he
      · exact new_tail (hmax _) (by omega)
  obtain ⟨i, hi, he⟩ := hend
  obtain ⟨_, b, hb, hlen, hrun, hprod⟩ := ht i
  rw [he] at hlen
  have hk : R - 7 ≤ i - b := by
    have hi' : 0 < (s i : ℤ) := by omega
    have := le_of_mul_le_mul_right hlen hi'
    omega
  have div (j : ℕ) (_ : j < i - b) : g (b + j) ∣ Q + b + j := by
    rw [Nat.add_assoc]
    exact hdiv _
  calc
    _ ≤ 2 ^ score K (i - b) := Nat.pow_le_pow_right (by decide) (score_mono K hk)
    _ ≤ ∏ j ∈ range (i - b), g (b + j) := layered_bound (Q + b) _ _ hrun div K
    _ ≤ _ := (Nat.le_mul_of_pos_right _ hi).trans hprod

end DivisorRun
