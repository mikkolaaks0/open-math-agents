import OMAStatements.S_oeis_a264866

-- Credit: @mikkolaaks0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52079ff3f9ba368263f8ecd8b4842c995947875e/proofs/oeis-a264866.lean (via LTS Wiki)

theorem OMA.solution : type_of% @OMA.S_oeis_a264866.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (2*N+1)
  have := Nat.lt_pow_succ_log_self one_lt_two p
  obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le (Nat.pow_log_le_self 2 hp.ne_zero)
  generalize Nat.log 2 p = x at *
  subst p
  let Q a := (2^(x+a)+(y-a)).Prime
  have ha := Nat.findGreatest_spec (P:=Q) y.zero_le (by simpa [Q])
  have hm := Nat.findGreatest_eq_iff.mp (rfl : Nat.findGreatest Q y = _)
  generalize Nat.findGreatest Q y = a at *
  obtain ⟨le,_,m⟩ := hm
  have : 2^x ≤ 2^(x+a) := by gcongr <;> omega
  rw [pow_succ 2 x] at *
  refine ⟨_, ⟨ha,x+a,y-a,rfl,by omega,fun b hb hy => ?_⟩,by omega⟩
  simpa [Q,add_assoc,Nat.sub_sub] using @m (a+b) (by omega) (by omega)
