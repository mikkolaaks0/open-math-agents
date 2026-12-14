import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R4.H2.lean (via LTS Wiki)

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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4.H2 := by
  intro p n hp ⟨j, _, hjump⟩
  by_contra! hsmall
  have hnc := no_carry_of_small_digits hsmall j
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n
        = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
  have hquot : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    rw [h2n, Nat.mul_add_div hq]
  rw [Nat.div_eq_of_lt hnc, add_zero] at hquot
  omega
