import OMAStatements.S_oeis_a325023

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a325023.lean (via LTS Wiki)
-- Credit: @KoaOkano. Conjecture of Jaroslav Krizek, https://oeis.org/A325023,
-- formalized by Sudharsan Rajendiran. The witness is Carmichael's fivefold perfect
-- number (1911), entry 5.0944123 in Achim Flammenkamp's Multiply Perfect Numbers
-- database, https://wwwhomes.uni-bielefeld.de/achim/mpn.html.
namespace Carmichael325023

open ArithmeticFunction

private def number : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * number fs

-- Use the closed geometric sum, so the certificate only evaluates integer operations.
private def stat (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs =>
    (if k = 0 then e + 1 else ((p ^ k) ^ (e + 1) - 1) / (p ^ k - 1)) * stat k fs

private def Certified : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, e) :: fs => p.Prime ∧ (p ^ e).Coprime (number fs) ∧ Certified fs

private lemma statistics (fs : List (ℕ × ℕ)) (h : Certified fs) (k : ℕ) :
    sigma k (number fs) = stat k fs := by
  induction fs with
  | nil => simp [number, stat]
  | cons pe fs ih =>
    obtain ⟨p, e⟩ := pe
    obtain ⟨hp, hc, hs⟩ := h
    rw [number, stat, isMultiplicative_sigma.map_mul_of_coprime hc, ih hs]
    by_cases hk : k = 0
    · rw [if_pos hk, hk, sigma_zero_apply_prime_pow hp]
    · rw [if_neg hk, sigma_apply_prime_pow hp]
      simp only [pow_mul', Nat.geomSum_eq (Nat.one_lt_pow hk hp.one_lt)]

private def factors : List (ℕ × ℕ) :=
  [(2, 42), (3, 13), (7, 5), (11, 2), (13, 1), (19, 2), (31, 1), (41, 1), (43, 1),
   (61, 1), (83, 1), (127, 1), (163, 1), (307, 1), (331, 1), (431, 1), (547, 2),
   (613, 1), (1093, 1), (9719, 1), (2099863, 1)]

private lemma certificate : Certified factors := by
  simp only [factors, Certified]
  repeat' apply And.intro
  all_goals norm_num <;> decide +kernel

end Carmichael325023

open Carmichael325023 OMA.S_oeis_a325023

set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325023.main) := by
  intro h
  -- Substitute before specializing, so no divisor set of the large witness is evaluated.
  have test (fs : List (ℕ × ℕ)) (hc : Certified fs) :
      0 < number fs → number fs ∣ stat 1 fs →
      stat 1 fs ∣ number fs * (number fs - stat 0 fs) → stat 1 fs ∣ number fs * stat 0 fs := by
    have hs : sigma (number fs) = stat 1 fs :=
      (ArithmeticFunction.sigma_one_apply _).symm.trans (statistics fs hc 1)
    have ht : tau (number fs) = stat 0 fs :=
      (ArithmeticFunction.sigma_zero_apply _).symm.trans (statistics fs hc 0)
    have e := Set.ext_iff.mp h (number fs)
    simp only [Set.mem_setOf_eq, IsTerm, hs, ht] at e
    exact fun a b c => (e.mp ⟨a, b, c⟩).2.2.1
  exact absurd (test factors certificate) (by decide +kernel)
