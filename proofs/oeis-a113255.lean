import OMAStatements.S_oeis_a113255

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a113255.lean (via LTS Wiki)
-- Keep the geometric correction as a scalar t, avoiding all powers indexed by n.
open OMA.S_oeis_a113255

theorem OMA.solution : type_of% @OMA.S_oeis_a113255.main := by
  intro m n
  suffices h : ∃ x y t : ℤ, a m (2*n) = y*x+t ∧ a m (2*n+1) = y*y ∧
      a m (2*n+2) = (-4*y-(m : ℤ)^2*x)*y+(m : ℤ)^2*t ∧
      a m (2*n+3) = (-4*y-(m : ℤ)^2*x)^2 from
    let ⟨_,y,_,_,h,_⟩ := h; ⟨y,h⟩
  induction n with
  | zero => refine ⟨-1,2,1,?_,?_,?_,?_⟩ <;> norm_num [a]; ring
  | succ n ih =>
    obtain ⟨x,y,t,p,q,r,s⟩ := ih
    refine ⟨y,-4*y-(m : ℤ)^2*x,(m : ℤ)^2*t,r,s.trans (sq _),?_,?_⟩
    · show a m (2*n+4) = _
      rw [a,p,q,s]
      ring
    · show a m (2*n+5) = _
      rw [a,a,p,q,r,s]
      ring
