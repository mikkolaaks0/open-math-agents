import FormalConjectures.OEIS.«53000»

/-!
# Turning prime witnesses above squares into a finite A053000 bound

The totient estimate reuses the telescoping comparison in Left to Solve's
`OeisA53000.conjecture.R1.H2.R1` reduction by Alewawa, crediting jacklarmer.
-/

namespace A053000Square

open Finset

-- The telescoping comparison follows the argument by @jacklarmer.
private theorem products_from_two (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (s.card + 1).factorial ≤ ∏ p ∈ s, p ∧
      (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha2 := hs a (mem_insert_self _ _)
    have hsub : s ⊆ Ico 2 a := fun p hp =>
      mem_Ico.mpr ⟨hs p (mem_insert_of_mem hp), ha p hp⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hfit : s.card + 2 ≤ a := by omega
    have hfresh : a ∉ s := fun hp => (lt_irrefl a) (ha a hp)
    obtain ⟨hf, hr⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    rw [card_insert_of_notMem hfresh, prod_insert hfresh, prod_insert hfresh]
    constructor
    · rw [Nat.factorial_succ]
      exact Nat.mul_le_mul hfit hf
    · have hstep : a * (s.card + 1) ≤ (s.card + 2) * (a - 1) := by
        calc
          a * (s.card + 1) = ((a - 1) + 1) * (s.card + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
          _ ≤ _ := by nlinarith [show s.card + 1 ≤ a - 1 by omega]
      calc
        a * (∏ p ∈ s, p) ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
          Nat.mul_le_mul_left _ hr
        _ = (a * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
        _ ≤ ((s.card + 2) * (a - 1)) * ∏ p ∈ s, (p - 1) :=
          Nat.mul_le_mul_right _ hstep
        _ = _ := by ring

private theorem totient_bounds (n : ℕ) (hn : 0 < n) :
    n / (n.primeFactors.card + 1) ≤ n.totient ∧
      min (n / 7) 5040 ≤ n.totient := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors h).two_le
  obtain ⟨hf, hr⟩ := products_from_two n.primeFactors hp
  let k := n.primeFactors.card
  have hfac : (k + 1).factorial ≤ n :=
    hf.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h))
  have hmul : n ≤ n.totient * (k + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      n * (∏ p ∈ n.primeFactors, (p - 1)) =
          n.totient * ∏ p ∈ n.primeFactors, p :=
        (Nat.totient_mul_prod_primeFactors n).symm
      _ ≤ n.totient * ((k + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hr
      _ = _ := by rw [Nat.mul_assoc]
  have hdiv : n / (k + 1) ≤ n.totient :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hmul)
  refine ⟨hdiv, ?_⟩
  by_cases hk : k + 1 ≤ 7
  · have hseven : n ≤ n.totient * 7 :=
      hmul.trans (Nat.mul_le_mul_left _ hk)
    exact (min_le_left _ _).trans (Nat.div_le_of_le_mul (by
      simpa only [Nat.mul_comm] using hseven))
  · have hfact : 5040 ≤ k.factorial :=
      (by decide : 5040 ≤ (7 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    have hfloor : 5040 ≤ n / (k + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      calc
        5040 * (k + 1) ≤ k.factorial * (k + 1) := Nat.mul_le_mul_right _ hfact
        _ = (k + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]
        _ ≤ n := hfac
    exact (min_le_right _ _).trans (hfloor.trans hdiv)

private theorem bound_from_prime {n p : ℕ} (hp : p.Prime) (hlo : n ^ 2 < p)
    (hhi : p ≤ n ^ 2 + 1 + n.totient) : OeisA53000.a n ≤ 1 + n.totient := by
  have hmin : sInf {q : ℕ | q.Prime ∧ n ^ 2 < q} ≤ p := Nat.sInf_le ⟨hp, hlo⟩
  unfold OeisA53000.a
  omega

/-- A prime within 225 above `n²` supplies the A053000 bound once `n > 20000`. -/
theorem bound_of_prime_above_square {n : ℕ} (hn : 20000 < n)
    (hprime : ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 225) :
    OeisA53000.a n ≤ 1 + n.totient := by
  obtain ⟨p, hp, hlo, hhi⟩ := hprime
  have htot := (totient_bounds n (by omega)).2
  have h225 : 225 ≤ n.totient := (le_min (by omega) (by decide)).trans htot
  exact bound_from_prime hp hlo (by omega)

end A053000Square
