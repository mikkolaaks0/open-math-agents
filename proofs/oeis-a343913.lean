import OMAStatements.S_oeis_a343913

-- Credit: @CubeJerry (Pell family). With x = d + y, the map (d,y) to (17d+12y, 7d+5y) preserves
-- 7d^2+17 = 12y(d+y) and 12m = 17d^2+19. Work over the naturals until
-- the final quartic equation, with the increase of m given in factored form.
-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a343913.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a343913.main :=
  have (B : ℕ) : ∃ d y m, B < m ∧ 1 < d ∧ 7*d^2+17 = 12*y*(d+y) ∧ 12*m = 17*d^2+19 :=
    B.rec ⟨7, 3, 71, by decide⟩ fun B ⟨d, y, m, _⟩ => ⟨17*d+12*y, 7*d+5*y, m+34*(3*d+2*y)*(4*d+3*y),
      by nlinarith, by omega, by linarith, by linarith⟩
  Set.infinite_of_forall_exists_gt fun B => let ⟨d, y, m, hB, hd, _⟩ := this B
    ⟨m, ⟨by omega, d+y, y, by zify at *; nlinarith, by simpa⟩, hB⟩
