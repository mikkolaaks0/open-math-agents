import OMAStatements.S_oeis_a217448

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a217448.lean (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a217448.main := by
  intro n hn
  set p := (1 + n ^ 2).minFac
  refine ⟨p.factorial, p.factorial_pos, ?_⟩
  -- The shift preserves divisibility by every positive integer at most p.
  have e : 1 + (n + p.factorial) ^ 2 ≡ 1 + n ^ 2 [MOD p.factorial] :=
    (Nat.add_modEq_right.pow 2).add_left 1
  have hp := Nat.minFac_prime (show 1 + n ^ 2 ≠ 1 by simp [hn.ne'])
  have h := Nat.minFac_le_of_dvd hp.two_le
    ((e.dvd_iff (Nat.dvd_factorial hp.pos le_rfl)).2 (Nat.minFac_dvd _))
  exact le_antisymm (Nat.minFac_le_of_dvd (Nat.minFac_prime (by simp [hn.ne'])).two_le
    ((e.dvd_iff (Nat.dvd_factorial (Nat.minFac_pos _) h)).1 (Nat.minFac_dvd _))) h
