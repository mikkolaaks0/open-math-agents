import SquarePrimeWitness
import SquareGapLower
import SquareTotientBound

namespace A053000Square

/-- The gap to the first prime above the square is at most 225 on the verified interval. -/
theorem gap_le_225 (n : ℕ) (hlo : 20000 < n) (hhi : n ≤ 100000) :
    OeisA53000.a n ≤ 225 := by
  obtain ⟨p, hp, hn, hgap⟩ := prime_above_square n hlo hhi
  have hmin : sInf {q : ℕ | q.Prime ∧ n ^ 2 < q} ≤ p := Nat.sInf_le ⟨hp, hn⟩
  unfold OeisA53000.a
  omega

/-- The uniform bound of 225 is attained. -/
theorem gap_at_87598 : OeisA53000.a 87598 = 225 :=
  le_antisymm (gap_le_225 87598 (by decide) (by decide)) lower_at_87598

/-- The A053000 conjecture on the additional range from 20001 through 100000. -/
theorem conjecture_on_interval (n : ℕ) (hlo : 20000 < n) (hhi : n ≤ 100000) :
    OeisA53000.a n ≤ 1 + n.totient :=
  bound_of_prime_above_square hlo (prime_above_square n hlo hhi)

end A053000Square
