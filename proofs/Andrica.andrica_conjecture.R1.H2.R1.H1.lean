import OMAReductions.R_Andrica_andrica_conjecture_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Andrica.andrica_conjecture.R1.H2.R1.H1.lean (via LTS Wiki)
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

-- The n-2 digit gives the offset modulo 8 in the list of odd numbers above n².
-- All interval bounds and all gcds are checked in the kernel.
private def D : ℕ := 27382199404917385099104900165911405647777472344174340494717156016964568557478338018685423585371448949188317021907036380933399591174181579249470137627953696579642736995004455977636914104961193489453754700682650876532564417453649439977029230560999657051785962257372312315152515077586946560104256284944716968297730793100546234407947219306152761058280396162972264916333326238756934917987074601969583875657292410380642284266101975149889480482488409411726991968076032966950337743981335034032386611032455234162629190539075606977077412435063627503303296835878416795302830239802301964924493896839399225947489549847856166294889485509618854816884083407075086870297457856933140982367400731050982624598760729051288516585340159366268154877419425300069376308924526694878599348598302364912285618756604982496392916756995460704089742914547555098135266772706830660261573824355973761892299220047119678850319715526114574848

private def T (n : ℕ) : Bool :=
  (List.range 4).any fun j =>
    let p := n*n + n%2 + 1 + 2*((D / 8^(n-2))%8+8*j)
    Nat.blt p (n*(n+1)) && Q p


set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H2_R1.H1 := by
  intro n a b
  have h : T n := List.all_eq_true.1
    (show (List.range' 2 999).all T by decide +kernel) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [T, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨j, _, hi, hp⟩ := h
  rw [sq]
  exact ⟨_, Finset.mem_Ioo.mpr ⟨by omega, hi⟩, sound hp⟩
