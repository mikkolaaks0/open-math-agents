import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R3.H3.lean (via LTS Wiki)

open Finset

-- Inductively add a digit of weight p^j. Its doubled contribution
-- leaves enough room below p^(j+1) for the lower j digits.
private lemma no_carry_of_small_digits {p q : ℕ}
    (hsmall : ∀ d : ℕ, 2 * ((q / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    rw [pow_succ, Nat.mod_mul]
    have h := Nat.mul_le_mul_left (p ^ j) (show 2 * ((q / p ^ j) % p) + 1 ≤ p from hsmall j)
    linarith only [h, ih]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H3 := by
  intro p q j hp hp2 _ hjc
  have hex : ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p) := by
    by_contra! hsmall
    have hlt := no_carry_of_small_digits hsmall j
    omega
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · omega
