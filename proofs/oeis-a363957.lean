import OMAStatements.S_oeis_a363957

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a363957.lean (via LTS Wiki)
-- The finite searches are exhaustive by power growth.
-- For unboundedness, scale 13^5 + 91^3 = 104^3 with weights 3, 5, 5.
open OMA.S_oeis_a363957 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363957.main := by
  have spec (N n : ℕ) : n ∈ termsUpTo N ↔ n ≤ N ∧ ∃ a b c z : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 3 ≤ z ∧ a^5 + b^3 = n ∧ c^z = n := by
    simp only [termsUpTo, List.mem_filter, List.mem_range, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hn, ⟨⟨a, _, b, _, ⟨ha, hb⟩, e⟩, c, _, z, _, ⟨hc, hz⟩, f⟩⟩
      exact ⟨hn, a, b, c, z, ha, hb, hc, hz, e, f⟩
    rintro ⟨hn, a, b, c, z, ha, hb, hc, hz, e, f⟩
    have := Nat.le_self_pow (by decide : 5 ≠ 0) a
    have := Nat.le_self_pow (by decide : 3 ≠ 0) b
    have := Nat.le_self_pow (by omega : z ≠ 0) c
    have h : 1 < c := by
      by_contra! h
      have := Nat.pow_le_pow_left h z
      simp at this
      omega
    have := Nat.lt_pow_self (n := z) h
    exact ⟨hn, ⟨a, by omega, b, by omega, ⟨ha, hb⟩, e⟩, c, by omega, z, by omega, ⟨hc, hz⟩, f⟩
  refine ⟨spec, fun N => ?_⟩
  let t := N + 1
  refine ⟨1124864 * t^15, ?_, (spec _ _).2 ⟨le_rfl, 13*t^3, 91*t^5, 104*t^5, 3,
    by positivity, by positivity, by positivity, le_rfl, by ring, by ring⟩⟩
  have := Nat.le_self_pow (by decide : 15 ≠ 0) t
  dsimp [t] at *
  omega
