import OMAStatements.S_oeis_a261678

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a261678.lean (via LTS Wiki)

open OMA.S_oeis_a261678

private theorem pal_parity {n : ℕ} (h : pal n) : n = 0 ∨ n % 2 = 1 := by
  by_cases hn : n = 0
  · exact .inl hn
  have hd := Nat.getLast_digit_ne_zero 2 hn
  simp only [List.getLast_eq_head_reverse, List.Palindrome.reverse_eq h] at hd
  have hh := Nat.head!_digits (n := n) (by decide : 2 ≠ 1)
  simp [List.head!_eq_head?_getD, List.head?_eq_some_head (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at hh
  exact .inr (by omega)

private theorem even_three {n : ℕ} (he : Even n) (ht : three n) : two n := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := ht
  rcases he with ⟨k, hk⟩
  have hzero : a = 0 ∨ b = 0 ∨ c = 0 := by grind [→ pal_parity]
  rcases hzero with rfl | rfl | rfl <;> simp only [zero_add, add_zero] <;> refine ⟨_, _, ?_, ?_, rfl⟩ <;> assumption

theorem OMA.solution : type_of% @OMA.S_oeis_a261678.main := by
  have ⟨zero, one⟩ : pal 0 ∧ pal 1 := by simp [pal, List.Palindrome.iff_reverse_eq]
  have subset : {n | Even n ∧ ¬ two n} ⊆ {n | ¬ three n} :=
    fun _ hn ht => hn.2 (even_three hn.1 ht)
  refine ⟨subset, fun h => subset.antisymm ?_, ?_⟩
  · intro n ht
    refine ⟨(Nat.even_or_odd n).resolve_right (fun ho => ht (h n ho)), ?_⟩
    rintro ⟨a, b, ha, hb, rfl⟩
    exact ht ⟨a, b, 0, ha, hb, zero, (add_zero _).symm⟩
  constructor
  · intro h n
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
    · by_cases e : n = 0
      · exact ⟨0, 0, 0, 0, zero, zero, zero, zero, e⟩
      obtain ⟨a, b, c, ha, hb, hc, he⟩ := h (n-1) ⟨k-1, by omega⟩
      exact ⟨a, b, c, 1, ha, hb, hc, one, by omega⟩
    · obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := h n ho
      exact ⟨a, b, c, 0, ha, hb, hc, zero, rfl⟩
  · intro h n ⟨k, hk⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h n
    have hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 := by grind [→ pal_parity]
    rcases hzero with rfl | rfl | rfl | rfl <;> simp only [zero_add, add_zero] <;>
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> assumption
