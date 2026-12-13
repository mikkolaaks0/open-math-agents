import OMAStatements.S_oeis_a352796

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352796.lean#L8-L17 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352796.lean#L19-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352796.lean#L25-L42 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352796.lean#L44-L58 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a352796.lean#L62-L69 (via LTS Wiki)
-- Adjacent sums with equal products have outer factors a,b and inner factors a+x,a+y.
-- Their sum and product identities force b=a+x+y+1 and a=x*y.
open OMA.S_oeis_a352796 Finset

private lemma outer {a b c d : ℕ} (hab : a ≤ b) (hp : a*b = c*d)
    (hs : a+b = c+d+1) : bipronic (a*b) := by
  have lower (u v : ℕ) (e : a*b = u*v) (s : a+b = u+v+1) : a ≤ u := by
    by_contra! h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_lt h
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt (h.trans_le hab)
    rw [hx, hy] at e s
    nlinarith [congrArg (u * ·) s, Nat.zero_le (x*y)]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (lower c d hp hs)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (lower d (a+x) (hp.trans (mul_comm ..)) (by omega))
  have hb : b = a+x+y+1 := by omega
  have ha : a = x*y := by rw [hb] at hp; nlinarith
  exact ⟨x, y, by rw [hb, ha]; ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a352796.main := by
  intro m
  rcases m.eq_zero_or_pos with rfl | hm
  · have h : bipronic 0 := ⟨0, 0, rfl⟩
    simp [h]
  have pair s : s ∈ sums m ↔ ∃ a b : ℕ, a*b = m ∧ a+b = s := by
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact ⟨a, m/a, Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1, rfl⟩
    · rintro ⟨a, b, rfl, rfl⟩
      exact mem_image.mpr ⟨a, Nat.mem_divisors.mpr ⟨dvd_mul_right a b, hm.ne'⟩,
        by rw [Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hm)]⟩
  rw [and_iff_right hm]
  apply not_congr
  constructor
  · rintro ⟨s, h, h'⟩
    obtain ⟨a, b, rfl, e⟩ := (pair _).1 h'
    obtain ⟨c, d, p, f⟩ := (pair _).1 h
    rcases le_total a b with l | l
    · exact outer l p.symm (by omega)
    rw [mul_comm a b]
    exact outer l ((mul_comm b a).trans p.symm) (by omega)
  · rintro ⟨x, y, rfl⟩
    refine ⟨_, (pair _).2 ⟨x*(y+1), (x+1)*y, by ring, rfl⟩, ?_⟩
    exact (pair _).2 ⟨x*y, (x+1)*(y+1), by ring, by ring⟩
