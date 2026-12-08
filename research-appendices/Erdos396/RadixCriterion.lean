import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2

theorem OMA.thresholdDigit
    (p m j : Nat) (h : p ^ j ≤ 2 * (m % p ^ j)) :
    ∃ r : Nat, p ≤ 2 * (m / p ^ r % p) := by
  by_cases hw : ∃ r : Nat, p ≤ 2 * (m / p ^ r % p)
  · exact hw
  · have hsmall (r : Nat) : 2 * (m / p ^ r % p) + 1 ≤ p := by
      have hn : ¬ p ≤ 2 * (m / p ^ r % p) := fun hr => hw ⟨r, hr⟩
      omega
    have hrem : ∀ k : Nat, 2 * (m % p ^ k) < p ^ k := by
      intro k
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        have hm := Nat.mul_le_mul_left (p ^ k) (hsmall k)
        rw [Nat.mul_add, Nat.mul_one] at hm
        rw [Nat.mod_pow_succ, Nat.pow_succ, Nat.mul_add]
        have ha : 2 * (p ^ k * (m / p ^ k % p)) =
            p ^ k * (2 * (m / p ^ k % p)) := by ac_rfl
        omega
    exact False.elim (Nat.not_le_of_lt (hrem j) h)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2.H1 := by
  exact OMA.thresholdDigit
