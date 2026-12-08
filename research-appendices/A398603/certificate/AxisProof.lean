import OMAReductions.R_oeis_a398603_R1_H1_R2_H2_R1
import AxisSound

open OMA.S_oeis_a398603 AxisCertificate

private theorem all_moduli :
    ∀ p ∈ moduli, Nat.Prime p.1 ∧ p.1%4 = 3 := by
  have h : moduli.all (fun p => decide (Nat.Prime p.1 ∧ p.1%4 = 3)) = true := by
    decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem axis_result_of_checked (axis_checked : ∀ t : ℕ, t ≤ 5774 → checked t = true) : OMA.R_oeis_a398603_R1_H1_R2_H2_R1.H1 := by
  intro n B hcases a k i t hk hi hbound hterms haxis hprim
  have hn : 31 ≤ n ∧ n ≤ 33 ∧ B ≤ 33344305 := by
    rcases hcases with h | h | h <;> omega
  have step_le := Nat.mul_le_mul_right (924*k) (show 30 ≤ n-1 by omega)
  have hk' : k ≤ 1202 := by omega
  have hi_le := Nat.mul_le_mul_right (924*k) (show i ≤ n-1 by omega)
  have ht : t ≤ 5774 := by
    by_contra! h
    have hsq := Nat.mul_self_le_mul_self (show 5775 ≤ t by omega)
    rw [pow_two] at haxis
    omega
  have hp : primitive t = true := by simpa [primitive, and_assoc] using hprim
  apply row_represented moduli (witness t) hp (axis_checked t ht) hk hk' hn.1 hn.2.1 hi haxis
  intro q hq z hz
  obtain ⟨hpq, hm⟩ := all_moduli q hq
  have hd := OMA.R_oeis_a398603_R1_H1_R2_H2_R1.squareDivides hpq hm (hterms z hz)
  simp only [bad, Bool.and_eq_false_iff]
  by_cases dvd : q.1 ∣ a+z*(924*k)
  · have hd1 := Nat.mod_eq_zero_of_dvd dvd
    have hd2 := Nat.mod_eq_zero_of_dvd (hd dvd)
    simp [hd1, ← pow_two, hd2]
  · have hnot := mt Nat.dvd_of_mod_eq_zero dvd
    simp [hnot]
