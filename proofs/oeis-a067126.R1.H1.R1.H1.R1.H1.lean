import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a067126.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- A single factorial gcd excludes all candidate divisors up to the square root.
private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 1002001 && Nat.beq (p.gcd (min 1000 (p-1))!) 1

private theorem sound {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 1000 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 1001 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

-- The kth digit gives an odd offset above n(n-1)+1, for n=2k+5.
-- All interval bounds and all gcds are checked in the kernel.
private def D : ℕ := 103262206693655006207721999768527994599137381630303846190666958099927842341004875093963102068189880597933140071198345391754692115557857198234480366171952527743263124634918527517803440570203522695209036543389398866805266352078038690341571910541536367148627929034226794509324280381118489711190228266743585762582924333509188509920830519821513328960311985116943517456551280571301892653495145091944407234207846264525702507382709616055076990600477809677948447012805338397348779182306718131474070884198909182390495242815154007249721966784847812130005761900492257263141668769600713025067367693468715891201599436865350818248720078609093948205958558655224112924214998171985653478372591128533301454617219511612624078621899834562766938850853078286077444415369898528264137889465746412816547867044588789586356861174741628197212436772156397226757969548450005050

private def T (k : ℕ) : Bool :=
  let n := 2*k+5
  let p := n*(n-1)+3+2*((D/50^k)%50)
  Nat.blt p (n*n) && Q p


set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1.H1 := by
  intro n hn a b
  have odd := Nat.odd_iff.1 (hn.odd_of_ne_two (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k + 5 := ⟨n/2-2, by omega⟩
  have h : T k := List.all_eq_true.1
    (show (List.range' 0 498).all T by decide +kernel) k (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [T, Bool.and_eq_true, Nat.blt_eq] at h
  rw [sq]
  exact ⟨_, sound h.2, by omega, h.1⟩
