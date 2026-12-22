import OMAReductions.R_mo_226001_R1_H2_R1

-- Step mo-226001.R1.H2.R1.H1: exclude the fast part of the orbit decomposition.
-- Credit: @mikkolaaks0
open OMA.S_mo_226001

private lemma twoSteps (n : ℕ) : 2 * (f (f n) + 2) ≤ 3 * (n + 2) := by
  unfold f
  split_ifs <;> omega

/-- Absorb the gap between the two-step growth factors 3/2 and 2 into
the linear weight k+3. This avoids any asymptotic argument. -/
private lemma orbitBound (a k : ℕ) :
    (k + 3) * (f^[2*k] a + 2) ≤ 3 * (a + 2) * 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ 2 k, Nat.add_comm (2*k), Function.iterate_add_apply, pow_succ]
    change (k+1+3) * (f (f (f^[2*k] a)) + 2) ≤ _
    have ht := Nat.mul_le_mul_left (k + 4) (twoSteps (f^[2*k] a))
    nlinarith [Nat.zero_le (k * (f^[2*k] a + 2))]

theorem OMA.solution : OMA.R_mo_226001_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro h _ _ fast _ n
  by_contra hn
  obtain ⟨i, hi⟩ := fast n hn
  let a := f^[i] n
  let k := 3 * (a + 2)
  have lower := hi (2*k)
  rw [Function.iterate_add_apply, Nat.mul_comm 2 k, pow_mul, Nat.mul_comm k 2] at lower
  have le : 2^k ≤ f^[2*k] a + 1 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp lower
  have hlt : k * 2^k < (k+3) * (f^[2*k] a + 2) := by
    nlinarith [Nat.mul_le_mul_left k le]
  exact (not_lt_of_ge (orbitBound a k)) hlt
