import OMAStatements.S_oeis_a322004

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a322004.lean (via LTS Wiki)
-- OEIS A322004, formalized by @trnorga. Gerbicz's covering congruence
-- with shift 14475 can be checked by one gcd in each residue class.
private def M : ℕ := 1647030

private def advance (z : ℕ × ℕ) : ℕ × ℕ := (z.2, (z.1 + z.2) % M)
private def residues (i : ℕ) := advance^[i] (0, 1)

private lemma spec (i : ℕ) :
    residues i = (Nat.fib i % M, Nat.fib (i + 1) % M) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [residues, Function.iterate_succ_apply']
    change advance (residues i) = (Nat.fib (i + 1) % M, Nat.fib (i + 2) % M)
    rw [ih]
    simp only [advance, Nat.fib_add_two (n := i), Nat.mod_add_mod, Nat.add_mod_mod]

private lemma cover : ∀ r : Fin 240,
    1 < Nat.gcd ((residues r.val).1 + 14475) M ∧
      Nat.gcd ((residues r.val).1 + 14475) M ≤ 253 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322004.main) := by
  intro h
  obtain ⟨i, hi, hp⟩ := h 1632555
  have period : Function.Periodic residues 240 := by
    apply Function.periodic_iterate_iff.mpr
    change residues 240 = (0, 1)
    decide +kernel
  let d := Nat.gcd (Nat.fib i % M + 14475) M
  have hd : 1 < d ∧ d ≤ 253 := by
    have e : Nat.fib i % M = (residues (i % 240)).1 := by rw [period.map_mod_nat, spec]
    unfold d
    rw [e]
    exact cover ⟨i % 240, Nat.mod_lt _ (by decide)⟩
  have hm : d ∣ M := Nat.gcd_dvd_right ..
  have hf : d ∣ Nat.fib i - 1632555 := by
    have t : d ∣ (Nat.fib i % M + 14475) + M * (Nat.fib i / M) :=
      dvd_add (Nat.gcd_dvd_left ..) (hm.mul_right _)
    rw [add_right_comm, Nat.mod_add_div] at t
    apply (Nat.dvd_add_iff_left hm).mpr
    rwa [show Nat.fib i - 1632555 + M = Nat.fib i + 14475 by unfold M; omega]
  have := (hp.dvd_iff_eq hd.1.ne').mp hf
  have h31 : Nat.fib 31 = 1346269 := by decide +kernel
  have h32 : Nat.fib 32 = 2178309 := by decide +kernel
  rcases Nat.lt_or_ge i 32 with hi | hi
  · have := Nat.fib_mono (show i ≤ 31 by omega)
    omega
  · have := Nat.fib_mono hi
    omega
