import OMAStatements.S_oeis_a200218

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/def358bb3db8c28dc9028de48515d807386a2597/proofs/oeis-a200218.lean (via LTS Wiki)
-- The signed Pell coordinate and rounding bounds below adapt the companion
-- proof of A200217 (statement #26379, first proof #30202, shortening #55884).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab5596fe49347485b8a9cb033c851d8aa375ba4e/proofs/oeis-a200217.lean
namespace DanilovGap
open OMA.S_oeis_a200218

private def P (j : ℕ) := pw (2 * j + 1)

private lemma advance (j : ℕ) : P (j + 1) =
    (930249 * (P j).1 + 10400500 * (P j).2, 83204 * (P j).1 + 930249 * (P j).2) := by
  unfold P
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]
  generalize 2 * j + 1 = k
  simp only [pw]
  apply Prod.ext <;> ring

private lemma pell (j : ℕ) :
    (P j).1 ^ 2 + 1 = 125 * (P j).2 ^ 2 ∧ 0 ≤ (P j).1 ∧ 1 ≤ (P j).2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨h, he, hf⟩ := ih
    rw [advance]
    exact ⟨by dsimp; linear_combination h, by dsimp; linarith, by dsimp; linarith⟩

private def signed (j : ℕ) : ℤ := (-1) ^ (j + 1) * (P j).1

private lemma radius (j : ℕ) : signed j ^ 2 + 1 = 125 * (P j).2 ^ 2 := by
  rw [signed, mul_pow, ← pow_mul, Even.neg_one_pow (show Even ((j + 1) * 2) from ⟨j + 1, by omega⟩), one_mul]
  exact (pell j).1

-- A single residual identity both certifies rounding to z and evaluates a.
private lemma residual (s f : ℝ) (z : ℤ) (hf : 1 ≤ f) (h : s ^ 2 + 1 = 125 * f ^ 2)
    (hz : (z : ℝ) = f * (s ^ 2 - 9 * s + 19)) :
    let x := (s ^ 2 - 6 * s + 4) / 5
    x ^ 3 - (round (Real.sqrt (x ^ 3)) : ℝ) ^ 2 = 27 * (2 * s - 11) / 125 := by
  intro x
  have large : 124 ≤ s ^ 2 := by nlinarith [sq_nonneg (f - 1)]
  have plus : s + 6 ≤ s ^ 2 - 9 * s + 19 := by nlinarith [sq_nonneg (s - 10)]
  have minus : -s + 6 ≤ s ^ 2 - 9 * s + 19 := by nlinarith [sq_nonneg (s - 8)]
  have lower : s ^ 2 - 9 * s + 19 ≤ (z : ℝ) := by
    rw [hz]
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ s ^ 2 - 9 * s + 19 by linarith)]
  have gap : x ^ 3 - (z : ℝ) ^ 2 = 27 * (2 * s - 11) / 125 := by
    rw [hz]
    dsimp [x]
    linear_combination (s ^ 2 - 9 * s + 19) ^ 2 / 125 * h
  have nearest : round (Real.sqrt (x ^ 3)) = z := by
    rw [round_eq_iff]
    constructor
    · apply Real.le_sqrt_of_sq_le
      nlinarith only [gap, plus, minus, lower]
    · apply (Real.sqrt_lt' (by linarith : 0 < (z : ℝ) + 1 / 2)).2
      nlinarith only [gap, plus, minus, lower]
  rwa [nearest]

private lemma formula (j : ℕ) : (a (j + 1) : ℝ) = 27 * (2 * (signed j : ℝ) - 11) / 125 := by
  have hx : (x (j + 1) : ℝ) = ((signed j : ℝ) ^ 2 - 6 * (signed j : ℝ) + 4) / 5 := by
    unfold x t signed P
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    push_cast
    ring
  unfold a y
  push_cast
  rw [hx]
  refine residual (signed j) (P j).2 ((P j).2 * (signed j ^ 2 - 9 * signed j + 19)) ?_ ?_ ?_
  · exact_mod_cast (pell j).2.2
  · exact_mod_cast radius j
  · push_cast <;> rfl

end DanilovGap

open DanilovGap OMA.S_oeis_a200218 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200218.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  simp only [Nat.reduceSubDiff, formula, signed, advance]
  push_cast
  ring
