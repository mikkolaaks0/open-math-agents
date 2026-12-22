import OMAStatements.S_oeis_a211343

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e29217e28bd16c23bc6bea72da010b84897f3eb9/proofs/oeis-a211343.lean (via LTS Wiki)

-- Credit: @mikkolaaks0
open OMA.S_oeis_a211343 Finset

theorem S (k a : ℕ) : ∑ i ∈ range k, (a + 1 + i) = k * (k + 1) / 2 + k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) by ring]
    ring_nf
    omega

theorem L {n k a : ℕ} (hk : 0 < k) : ∑ i ∈ range k, (a + 1 + i) = n ↔ T n k = a + 1 := by
  rw [S, T]
  constructor
  · rintro rfl
    simp [hk.ne']
  · intro h
    split_ifs at h with h1
    have := Nat.mul_div_cancel' h1.2
    have := congrArg (k * ·) (Nat.succ.inj h)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211343.main := by
  refine ⟨fun n k _ hk _ ht => ?_, fun n hn => ?_⟩
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [ha]
    exact (L hk).2 ha
  let P (k : ℕ) := ∃ a < n + 1, 1 ≤ a ∧ ∑ i ∈ range k, (a + i) = n
  have h1 : P 1 := ⟨n, by omega, hn, by simp⟩
  have hk : 1 ≤ A109814 n := Nat.le_findGreatest hn h1
  obtain ⟨_ | a, -, ha, hs⟩ : P (A109814 n) := Nat.findGreatest_spec hn h1
  · omega
  have hT := (L hk).1 hs
  rw [S] at hs
  refine ⟨hk, by omega, by omega, fun l hl hb => ?_⟩
  by_contra h
  obtain ⟨b, e⟩ := Nat.exists_eq_succ_of_ne_zero h
  have v := (L (by omega)).2 e
  apply hl.not_ge
  have := Nat.mul_le_mul_left l (show 2 ≤ l+1 by omega)
  apply Nat.le_findGreatest
  · omega
  · refine ⟨b+1, ?_, by omega, v⟩
    rw [S] at v
    have := Nat.le_mul_of_pos_left b (show 0 < l by omega)
    omega
