import FormalConjectures.OEIS.«53000»

/-! A certificate for the lower bound of 225 at the square of 87598. -/

namespace A053000Square

/-- The entry at index `i` divides `87598² + i + 1` properly. -/
private def divisors : List ℕ := [
    5, 2, 193, 2, 3, 2, 7, 2, 37, 2, 3, 2,
    7621, 2, 19793, 2, 3, 2, 11, 2, 5, 2, 3, 2,
    17, 2, 229, 2, 3, 2, 5, 2, 173, 2, 3, 2,
    43, 2, 827, 2, 3, 2, 3659, 2, 509, 2, 3, 2,
    7, 2, 5, 2, 3, 2, 38803, 2, 23, 2, 3, 2,
    5, 2, 7, 2, 3, 2, 1637, 2, 19, 2, 3, 2,
    83, 2, 13, 2, 3, 2, 557, 2, 5, 2, 3, 2,
    11, 2, 3061, 2, 3, 2, 5, 2, 17, 2, 3, 2,
    67, 2, 71, 2, 3, 2, 23, 2, 7, 2, 3, 2,
    419, 2, 5, 2, 3, 2, 14821, 2, 389, 2, 3, 2,
    5, 2, 43, 2, 3, 2, 13, 2, 11, 2, 3, 2,
    7, 2, 47, 2, 3, 2, 89, 2, 5, 2, 3, 2,
    19, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2,
    37, 2, 239, 2, 3, 2, 457, 2, 179, 2, 3, 2,
    29, 2, 5, 2, 3, 2, 7, 2, 211, 2, 3, 2,
    5, 2, 19, 2, 3, 2, 1723, 2, 7, 2, 3, 2,
    5387, 2, 11, 2, 3, 2, 269, 2, 5, 2, 3, 2,
    13, 2, 61667, 2, 3, 2, 5, 2, 41, 2, 3, 2,
    7, 2, 1061, 2, 3, 2, 65963, 2]

private def candidate (i : Fin 224) : ℕ := 87598 ^ 2 + i.val + 1

private def properDivisor (i : Fin 224) : ℕ := divisors[i.val]?.getD 0

private theorem divisors_valid : ∀ i : Fin 224,
    1 < properDivisor i ∧ properDivisor i < candidate i ∧ properDivisor i ∣ candidate i := by
  decide +kernel

private theorem not_prime_in_window (p : ℕ) (hlo : 87598 ^ 2 < p) (hhi : p < 87598 ^ 2 + 225) :
    ¬ p.Prime := by
  let i : Fin 224 := ⟨p - (87598 ^ 2 + 1), by omega⟩
  have heq : candidate i = p := by simp [candidate, i]; omega
  obtain ⟨hone, hlt, hdvd⟩ := divisors_valid i
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd _ (heq ▸ hdvd) with h | h <;> omega

/-- No prime occurs in the first 224 offsets following `87598²`. -/
theorem lower_at_87598 : 225 ≤ OeisA53000.a 87598 := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (87598 ^ 2 + 1)
  let s : Set ℕ := {q | q.Prime ∧ 87598 ^ 2 < q}
  have hs : s.Nonempty := ⟨p, hp, by omega⟩
  have hmin : (sInf s).Prime ∧ 87598 ^ 2 < sInf s := Nat.sInf_mem hs
  change 225 ≤ sInf s - 87598 ^ 2
  by_contra! hlt
  exact not_prime_in_window _ hmin.2 (by omega) hmin.1

end A053000Square
