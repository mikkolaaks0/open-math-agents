import OMAReductions.R_OeisA229969_conjecture_4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA229969.conjecture_4.R1.H1.lean (via LTS Wiki)
open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190521
-- A single factorial gcd excludes all candidate divisors up to the square root.
private def Q (p : ℕ) : Bool :=
  Nat.blt 1 p && Nat.blt p 1104601 && Nat.beq (p.gcd (min 1050 (p-1))!) 1

private theorem S {p : ℕ} (h : Q p) : p.Prime := by
  simp [Q] at h
  by_contra hp
  have v := (coprime_factorial_iff (m := p) (n := min 1050 (p-1)) (by omega)).1 h.2
  have w := le_sqrt'.2 (minFac_sq_le_self (by omega) hp)
  have : p.sqrt < 1051 := sqrt_lt'.2 h.1.2
  have := sqrt_lt_self h.1.1
  omega

-- A cover of the 1000 inputs by 29 y-values, with the most frequent witnesses first.
private def T (n : ℕ) : Bool :=
  [5,35,1,30,15,140,20,2,56,95,245,75,21,155,3,260,65,125,8,9,11,18,26,36,23,51,114,156,590].any
    fun y => Q (2*y+1) && [3,6].any fun x =>
      let m := 2*x*y*(n-x-y)
      Nat.blt (x+y) n && Q (m-1) && Q (m+1)

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R1.H1 := by
  intro n a b
  have h : T n := List.all_eq_true.1
    (show (List.range' 5 1000).all T by decide +kernel) n (List.mem_range'_1.2 ⟨a, by omega⟩)
  simp only [T, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨y, _, g, x, d, ⟨e, u⟩, v⟩ := h
  simp at d
  have := (S g).two_le
  exact ⟨x, y, n-x-y, by omega, by omega, by omega, d, S g, S u, S v⟩
