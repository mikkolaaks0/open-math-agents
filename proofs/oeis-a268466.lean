import OMAStatements.S_oeis_a268466

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5025b3f8e79da786ef6c4bf1a519a5bb3d6066c0/proofs/oeis-a268466.lean (via LTS Wiki)
-- For an odd base the geometric sum with m terms is odd. Hence the full
-- power of two in m^m - 1 must already divide m - 1.
open OMA.S_oeis_a268466 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a268466.main := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  have big := (k+1).lt_two_pow_self
  refine ⟨2 ^ (k+1), ⟨by omega, ?_⟩, by omega⟩
  have e : Even (2 ^ (k+1) : ℕ) := even_two.pow_of_ne_zero (Nat.succ_ne_zero k)
  rw [e.neg_one_pow]
  norm_cast
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have h : 2 ^ (k+1) + 1 ≡ 1 [MOD 2 ^ (k+1)] := by simp
    simpa using h.pow (2 ^ (k+1) + 1)
  · rintro m ⟨hm, h⟩
    have ho : Odd m := by
      rw [← Nat.odd_pow_iff (show m ≠ 0 by omega), ← Nat.not_even_iff_odd,
        even_iff_two_dvd, h.dvd_iff e.two_dvd]
      decide
    have hs : Odd (∑ i ∈ range m, m ^ i) := by
      rw [odd_sum_iff_odd_card_odd, filter_true_of_mem (fun _ _ => ho.pow), card_range]
      exact ho
    have hd := h.symm.dvd'
    rw [← geom_sum_mul_of_one_le hm.le] at hd
    have := Nat.le_of_dvd (by omega)
      (((Nat.coprime_two_left.mpr hs).pow_left (k+1)).dvd_of_dvd_mul_left hd)
    omega
