import OMAStatements.S_oeis_a343917

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a343917.lean#L12-L14 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a343917.lean#L16-L22 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a343917.lean#L26-L34 (via LTS Wiki)
-- Sun's conjecture, OEIS A343917. Statement credit: @luciusacarr.
-- Construction from the earlier proof by @Aryan-Poonacha.
-- The simultaneous witness induction follows @CubeJerry's Pell-family proof for A343913.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a343913.lean#L3-L10
-- With x=d+y, the increment in xy is (d+y)(58d+56y).
theorem OMA.solution : type_of% @OMA.S_oeis_a343917.main :=
  have grow (B : ℕ) : ∃ d y m : ℕ, B < m ∧ 2 < d ∧
      (d:ℤ)^2 + 164 = 56*y*(d+y) ∧ (m:ℤ) + 116 = 41*y*(d+y) :=
    B.rec ⟨54, 1, 2139, by decide⟩ fun B ⟨d,y,m,h,hd,e,f⟩ =>
      ⟨57*d+56*y, d+y, m+41*(d+y)*(58*d+56*y),
        by nlinarith, by omega, by push_cast; linarith, by push_cast; linarith⟩
  Set.infinite_of_forall_exists_gt fun B =>
    let ⟨d,y,m,h,hd,e,f⟩ := grow B
    ⟨m, ⟨by omega, d+y, y, by
      push_cast
      linear_combination 2*((m:ℤ)+41*y*(d+y)-116)*f - ((d:ℤ)^2+60*y*(d+y)-164)*e,
      by push_cast; rw [abs_of_pos] <;> omega⟩, h⟩
