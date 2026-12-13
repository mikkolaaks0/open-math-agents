import OMAStatements.S_oeis_a352425

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352425.lean (via LTS Wiki)
open OMA.S_oeis_a352425 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a352425.main := by
  intro n hn
  -- An odd run sums to its length times its middle term.
  have rs (l m : ℕ) : runSum l (2*m + 1) = (2*m + 1) * (l + m) := by
    have h := sum_range_id_mul_two (2*m + 1)
    rw [Nat.add_sub_cancel] at h
    rw [runSum, Finset.sum_add_distrib, Finset.sum_const, card_range, smul_eq_mul]
    linarith
  refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨l, d⟩ h
    simp only [runs, mem_filter, mem_product, mem_Icc] at h
    obtain ⟨⟨⟨hl, -⟩, -, hd⟩, ⟨m, rfl⟩, hs⟩ := h
    rw [rs] at hs
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨l+m, hs.symm⟩, hn.ne'⟩, ⟨m, rfl⟩,
      Nat.le_findGreatest hd ?_⟩
    rw [← hs]
    nlinarith
  · rintro ⟨l, d⟩ h ⟨u, e⟩ g he
    change d = e at he
    subst e
    simp only [runs, mem_filter] at h g
    obtain ⟨-, ⟨m, rfl⟩, hs⟩ := h
    have ht := g.2.2
    rw [rs] at hs ht
    have h₁ := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2*m)) (hs.trans ht.symm)
    exact Prod.ext (Nat.add_right_cancel h₁) rfl
  · intro d hd
    simp only [lengths, mem_filter] at hd
    obtain ⟨hd, ⟨m, rfl⟩, le⟩ := hd
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hd
    have bound := Nat.divisor_le hd
    have hqn : q ≤ n := Nat.le_of_dvd hn (by rw [hq]; exact dvd_mul_left _ _)
    have hmq : m < q := by
      have h := (Nat.mul_le_mul le (Nat.succ_le_succ le)).trans
        (Nat.findGreatest_spec (P := fun d => d * (d+1) ≤ 2*n) (Nat.zero_le n) (by simp))
      rw [hq] at h
      nlinarith
    refine ⟨(q - m, 2*m + 1), ?_, rfl⟩
    simp only [runs, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, bound⟩, ⟨m, rfl⟩, ?_⟩
    rw [rs, Nat.sub_add_cancel hmq.le, hq]
