import OMAStatements.S_oeis_a256370

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a256370.lean (via LTS Wiki)

open OMA.S_oeis_a256370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256370.main := by
  rintro n ⟨-, hp⟩
  have h : 6 < f n := by
    unfold f
    have h := Nat.pow_le_pow_left (show 4 ≤ n+4 by omega) 4
    norm_num at h
    omega
  have g := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)).symm.gcd_eq_one
  rw [Nat.gcd_rec] at g
  refine (by decide : ∀ r < 6, (f r % 6).gcd 6 = 1 → r = 1) _ (n.mod_lt (by omega)) ?_
  simpa [f,Nat.add_mod,Nat.pow_mod] using g
