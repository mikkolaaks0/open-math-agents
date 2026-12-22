import OMAStatements.S_oeis_a298865

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/25156385657de2d5e8142a0fcb4236abd67dd814/proofs/oeis-a298865.lean (via LTS Wiki)

/-A nonsquare cannot have a zero factor. Use uniqueness of the difference of squares to fix the sum of each factor pair. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a298865.main := by
  intro n
  have C (m : ℕ) (h1 : m ≠ 1) (h : ∀ a j, a * (a + j) = m → a + (a + j) = m + 1) : m.Prime := by
    by_contra p
    rcases m.eq_zero_or_pos with rfl | q
    · simpa using h 0 0
    obtain ⟨j, i⟩ := Nat.exists_eq_add_of_le (Nat.minFac_le_div q p)
    have e := Nat.mul_div_cancel' m.minFac_dvd
    rw [i] at e
    nlinarith [h _ _ e, (Nat.minFac_prime h1).two_le]
  constructor
  · rintro ⟨h, p | ⟨p, q, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := p.odd_of_ne_two h
      refine ⟨p.prime.not_isSquare, (k + 1, k), ⟨by simp, by ring⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨l, e⟩
      simp only at l e
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
      rw [show 2 * k + 1 = (d + 1) * (d + 1 + 2 * y) by nlinarith, Nat.prime_mul_iff] at p
      obtain rfl : d = 0 := by grind
      ext <;> simp <;> nlinarith
    · refine ⟨?_, (p + 1, p - 1), ⟨by simp, ?_⟩, ?_⟩
      · rintro ⟨r, e⟩
        obtain ⟨s, rfl | rfl⟩ := r.even_or_odd'
        · exact q.prime.not_isSquare ⟨s, by nlinarith⟩
        · ring_nf at e; omega
      · simp only; nlinarith [Nat.sub_add_cancel q.pos]
      rintro ⟨x, y⟩ ⟨l, e⟩
      simp only at l e
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
      obtain ⟨s, rfl | rfl⟩ := d.even_or_odd'
      · ring_nf at e; omega
      · rw [show p = (s + 1) * (s + 1 + y) by nlinarith, Nat.prime_mul_iff] at q
        obtain rfl : s = 0 := by grind
        obtain rfl : p = y + 1 := by nlinarith
        simp
  · rintro ⟨s, ⟨x, y⟩, ⟨l, e⟩, u⟩
    have hn : n ≠ 0 := fun h => s ⟨0,h⟩
    have F a k (h : a * (a + 2 * k) = n) : a + k = x :=
      congrArg Prod.fst (u (a + k, k) ⟨by
        have : a ≠ 0 := by rintro rfl; simp at h; omega
        simp only; omega, by simp only; nlinarith⟩)
    simp only at l e
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l
    have E : n = (d + 1) * (d + 1 + 2 * y) := by nlinarith
    obtain ⟨t, rfl | rfl⟩ := d.even_or_odd'
    · have o : n = 2 * (n / 2) + 1 := by ring_nf at E; omega
      refine ⟨by omega, .inl (C n (fun h => s ⟨1, h⟩) fun a j h => ?_)⟩
      obtain ⟨k, rfl | rfl⟩ := j.even_or_odd'
      · have := F a k h
        have := F 1 (n / 2) (by omega)
        omega
      · obtain ⟨b, rfl | rfl⟩ := a.even_or_odd' <;> ring_nf at h <;> omega
    · have E : n = 4 * ((t + 1) * (t + 1 + y)) := by nlinarith
      generalize (t + 1) * (t + 1 + y) = m at E
      refine ⟨by omega, .inr ⟨m, C m (fun h => s ⟨2, by omega⟩) fun a j h => ?_, E⟩⟩
      have := F (2 * a) j (by nlinarith)
      have := F 2 (m - 1) (by omega)
      omega
