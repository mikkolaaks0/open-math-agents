import OMAReductions.R_oeis_a334339_R2

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee35ca9f39adcbbe5a26498de537024feb95211f/proofs/oeis-a334339.R2.H1.lean (via LTS Wiki)
open ArithmeticFunction

private lemma primeSum {p : ℕ} (h : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) h

private lemma avoid {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (lt : n < p) :
    n.Coprime p :=
  (Nat.coprime_of_lt_prime hn.ne' lt hp).symm

theorem OMA.solution : OMA.R_oeis_a334339_R2.H1 := by
  intro clusters f hf
  obtain ⟨i,j,A,hij,h⟩ := clusters f hf
  refine ⟨i,j,hij,?_⟩
  have fresh (B a : ℕ) (hb : 0 < B) (ha : a = f i ∨ a = f j) :
      ∃ x t : ℕ, 0 < x ∧ B.Coprime x ∧ sigma 1 x = a*A*t^3 := by
    obtain ⟨p,q,r,t,bp,pq,qr,hp,hq,hr,e⟩ := h B a ha
    refine ⟨p*q*r,t,mul_pos (mul_pos hp.pos hq.pos) hr.pos,?_,?_⟩
    · exact ((avoid hb hp bp).mul_right (avoid hb hq (bp.trans pq))).mul_right
        (avoid hb hr ((bp.trans pq).trans qr))
    · rw [isMultiplicative_sigma.map_mul_of_coprime
          ((avoid hp.pos hr (pq.trans qr)).mul_left (avoid hq.pos hr qr)),
        isMultiplicative_sigma.map_mul_of_coprime (avoid hp.pos hq pq),
        primeSum hp, primeSum hq, primeSum hr]
      exact e
  intro R hR
  -- Exclude the whole support already used, keeping the three products coprime.
  obtain ⟨x,u,hx,cx,sx⟩ := fresh R (f i) hR (.inl rfl)
  obtain ⟨y,v,hy,cy,sy⟩ := fresh (R*x) (f j) (by positivity) (.inr rfl)
  obtain ⟨z,w,hz,cz,sz⟩ := fresh (R*(x*y)) (f j) (by positivity) (.inr rfl)
  obtain ⟨ry,cxy⟩ := Nat.coprime_mul_iff_left.mp cy
  obtain ⟨rz,cxyz⟩ := Nat.coprime_mul_iff_left.mp cz
  refine ⟨x*y*z,A*u*v*w,by positivity,(cx.mul_right ry).mul_right rz,?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime cxyz,
    isMultiplicative_sigma.map_mul_of_coprime cxy, sx, sy, sz]
  ring
