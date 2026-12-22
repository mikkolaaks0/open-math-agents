import OMAStatements.S_oeis_a321580

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a321580.lean (via LTS Wiki)
-- Credit: @mikkolaaks0

-- The last card is fixed for odd deck sizes. For even decks, shuffling
-- doubles every one-based position modulo k+1.
open Function OMA.S_oeis_a321580

namespace OMA.Shuffle321580

def p (k i : ℕ) := if i < k / 2 then 2 * i + 1 else 2 * (i - k / 2)

lemma it (k j i : ℕ) : (shuffle k)^[j] (· + 1) i = (p k)^[j] i + 1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply, ← ih]
    unfold shuffle p; split_ifs <;> rfl

lemma ev (k : ℕ) (h : k % 2 = 0) (j : ℕ) :
    ∀ i < k, (p k)^[j] i < k ∧ (p k)^[j] i + 1 ≡ 2 ^ j * (i + 1) [MOD k + 1] := by
  induction j with
  | zero => exact fun i hi => ⟨hi, by simp [Nat.ModEq]⟩
  | succ j ih =>
    intro i hi
    have q : p k i < k ∧ p k i + 1 ≡ 2 * (i + 1) [MOD k + 1] := by
      unfold p Nat.ModEq; split_ifs
      · exact ⟨by omega, by ring_nf⟩
      · rw [show 2 * (i + 1) = 2 * (i - k / 2) + 1 + (k + 1) by omega, Nat.add_mod_right]; omega
    obtain ⟨a, b⟩ := ih _ q.1
    rw [iterate_succ_apply]
    exact ⟨a, b.trans (by rw [pow_succ, mul_assoc]; exact q.2.mul_left _)⟩

lemma iq (k : ℕ) : InSeq k ↔ 1 ≤ k ∧ DividesTwoPowAddOne (k + 1) := by
  simp only [InSeq, it]
  apply and_congr_right
  intro hk
  by_cases h1 : k = 1
  · subst k
    exact ⟨fun _ => ⟨0, by norm_num⟩, fun _ => ⟨1, le_rfl, fun i hi => by interval_cases i; rfl⟩⟩
  constructor
  · rintro ⟨j, _, hr⟩
    by_cases h : k % 2 = 0
    · have := hr 0 hk ▸ (ev k h j 0 hk).2
      norm_num at this
      exact ⟨j, Nat.modEq_zero_iff_dvd.1 ((this.add_right 1).symm.trans (by simp [Nat.ModEq]))⟩
    · have := hr (k - 1) (by omega)
      rw [iterate_fixed (show p k (k - 1) = k - 1 by unfold p; split_ifs <;> omega)] at this
      omega
  · rintro ⟨j, hd⟩
    obtain _ | j := j
    · have := Nat.le_of_dvd (by norm_num) hd
      norm_num at this
      omega
    have h : k % 2 = 0 := by
      by_contra ho
      have : 2 ∣ 2 ^ (j+1) + 1 := (Nat.dvd_of_mod_eq_zero (by omega : (k + 1) % 2 = 0)).trans hd
      rw [pow_succ] at this
      omega
    refine ⟨j+1, by omega, fun i hi => ?_⟩
    obtain ⟨a, b⟩ := ev k h (j+1) i hi
    have := Nat.modEq_zero_iff_dvd.2 (hd.mul_right (i + 1))
    rw [add_one_mul] at this
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (Nat.modEq_zero_iff_dvd.1 ((b.add_right (i + 1)).trans this)) (by omega)
    omega

end OMA.Shuffle321580

open OMA.Shuffle321580 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321580.main := by
  classical
  intro n hn
  have hi : {k | InSeq k}.Infinite := Set.infinite_of_forall_exists_gt fun b =>
    ⟨2 ^ b, (iq _).2 ⟨Nat.one_le_two_pow, b, dvd_rfl⟩, Nat.lt_two_pow_self⟩
  have h := Nat.nth_mem_of_infinite hi (n - 1)
  have c := Nat.count_nth_of_infinite hi (n - 1)
  rw [iq] at h
  obtain ⟨x, hx⟩ : ∃ x, Nat.nth InSeq (n - 1) = x + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h.1).symm⟩
  rw [hx] at h c
  have := Nat.nth_count h.2
  have d1 : DividesTwoPowAddOne 1 := ⟨0, one_dvd _⟩
  have d0 : ¬DividesTwoPowAddOne 0 := fun ⟨j, h⟩ => by simp at h
  simp [Nat.count_succ', iq, d1, d0] at this c
  unfold a A014657
  rw [hx, show n + 1 - 1 = n - 1 + 1 by omega, ← c, this]
  omega
