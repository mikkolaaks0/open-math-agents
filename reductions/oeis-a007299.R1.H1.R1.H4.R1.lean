import OMAReductions.R_oeis_a007299_R1_H1_R1

-- Reduction of oeis-a007299.R1.H1.R1.H4 by prime-power descent.
-- Credit: @mikkolaaks0
-- Statement: https://oeis.org/A007299, formalized by @divmxnd0x.

/-!
# Large odd Hadamard indices: descent for prime powers congruent to 1 modulo 4

For an odd prime power q congruent to 1 modulo 4, write q - 1 = 2^b · 4j
with j odd. A matrix of order 4j gives order q - 1 by b doublings and
then order 4q by Miyamoto over the field of q elements. As j < q, all
large bases are available by strong induction. Small Paley bases are
constructed directly.

H1 and H2 concern the remaining non-prime-powers and prime powers
congruent to 3 modulo 4. H3 concerns only indices q whose descent reaches
a non-Paley odd base j ≤ 500 in one step. The general theorem
miyamoto_of_odd_base below allows a solution of H3 to use just the finite
small-order certificates for those bases, independently of q and b.

This adapts the prime step in @RequirePants's reduction, extending the
descent to Galois fields of every odd prime-power order and keeping the
matrix entries integral throughout the construction.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/reductions/Hadamard.HadamardConjecture.R2.lean (via LTS Wiki)
-- Shared formalization of Miyamoto by @RequirePants and @AlexZander-666.
-- The latter's integer version is in commit fa86a7887533186e73cc4b77b47352c97ceaf13c.
-- Code adapted under Apache-2.0. No numerical certificates are imported here.

namespace OMA.R_oeis_a007299_R1_H1_R1_H4_R1

open Finset Matrix OMA.S_oeis_a007299

-- The parent reduction's Paley lemmas are private.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/reductions/oeis-a007299.R1.H1.R1.lean#L21-L230 (via LTS Wiki)
private lemma reindex_witness {order : ℕ} {Index : Type*} [Fintype Index] [DecidableEq Index]
    (size : Fintype.card Index = order) (table : Matrix Index Index ℤ)
    (signs : ∀ row col, table row col = 1 ∨ table row col = -1)
    (gram : table * table.transpose = (order : ℤ) • 1) :
    ∃ result : Matrix (Fin order) (Fin order) ℤ, IsHadamardMatrix result := by
  let perm := (Fintype.equivFinOfCardEq size).symm
  refine ⟨table.submatrix perm perm, fun row col => signs (perm row) (perm col), ?_⟩
  change table.submatrix perm perm * table.transpose.submatrix perm perm = _
  rw [Matrix.submatrix_mul_equiv, gram, Matrix.submatrix_smul]
  change (order : ℤ) • (1 : Matrix Index Index ℤ).submatrix perm perm = _
  rw [Matrix.submatrix_one_equiv]

private lemma sign_neg {entry : ℤ} (sign : entry = 1 ∨ entry = -1) :
    -entry = 1 ∨ -entry = -1 := by
  rcases sign with rfl | rfl <;> norm_num

private lemma doubled_blocks {Index : Type*} [Fintype Index] [DecidableEq Index]
    {first second : Matrix Index Index ℤ} {weight : ℤ}
    (sumGram : first * first.transpose + second * second.transpose = weight • 1)
    (cross : first * second.transpose = second * first.transpose) :
    let table := Matrix.fromBlocks first second second (-first)
    table * table.transpose = weight • 1 := by
  intro table
  dsimp only [table]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one (l := Index) (m := Index), Matrix.fromBlocks_smul]
  simp [sumGram, cross, add_comm, Matrix.transpose_neg]

private lemma doubled_signs {Index : Type*} {first second : Matrix Index Index ℤ}
    (left : ∀ row col, first row col = 1 ∨ first row col = -1)
    (right : ∀ row col, second row col = 1 ∨ second row col = -1) :
    ∀ row col, Matrix.fromBlocks first second second (-first) row col = 1 ∨
      Matrix.fromBlocks first second second (-first) row col = -1 := by
  rintro (row | row) (col | col)
  · exact left row col
  · exact right row col
  · exact right row col
  · exact sign_neg (left row col)

private lemma doubling {order : ℕ} {table : Matrix (Fin order) (Fin order) ℤ}
    (good : IsHadamardMatrix table) :
    ∃ result : Matrix (Fin (2 * order)) (Fin (2 * order)) ℤ, IsHadamardMatrix result := by
  apply reindex_witness (Index := Fin order ⊕ Fin order) (by simp; omega)
    (Matrix.fromBlocks table table table (-table)) (doubled_signs good.1 good.1)
  apply doubled_blocks _ rfl
  rw [good.2, ← add_smul]
  push_cast
  congr 1; ring

private lemma character_correlation {FieldType : Type*} [Field FieldType] [Fintype FieldType]
    [DecidableEq FieldType] (oddChar : ringChar FieldType ≠ 2) (left right : FieldType)
    (different : left ≠ right) :
    ∑ col : FieldType, quadraticChar FieldType (col - left) *
      quadraticChar FieldType (col - right) = -1 := by
  classical
  let char := quadraticChar FieldType
  let scale := right - left
  have nonzero : scale ≠ 0 := sub_ne_zero.mpr different.symm
  let perm := (Equiv.mulLeft₀ scale nonzero).trans (Equiv.addRight left)
  have at_col (col : FieldType) : char (perm col - left) * char (perm col - right) =
      char (-1) * (char col * char (1 - col)) := by
    have first : perm col - left = scale * col := by change scale * col + left - left = _; ring
    have second : perm col - right = (-1) * scale * (1 - col) := by
      change (right - left) * col + left - right = -1 * (right - left) * (1 - col)
      ring
    rw [first, second, map_mul, map_mul, map_mul]
    have hs : char scale ^ 2 = 1 := quadraticChar_sq_one nonzero
    calc
      _ = char scale ^ 2 * (char (-1) * (char col * char (1 - col))) := by ring
      _ = _ := by rw [hs, one_mul]
  have jac : ∑ col : FieldType, char col * char (1 - col) = -char (-1) := by
    have hh := jacobiSum_nontrivial_inv (quadraticChar_ne_one oddChar)
    rw [(quadraticChar_isQuadratic FieldType).inv] at hh
    exact hh
  rw [← Equiv.sum_comp perm (fun col => char (col - left) * char (col - right))]
  simp only [at_col, ← Finset.mul_sum, jac]
  have hsq : char (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  nlinarith

private lemma paley_conference (FieldType : Type*) [Field FieldType] [Fintype FieldType]
    [DecidableEq FieldType] (oddChar : ringChar FieldType ≠ 2) :
    ∃ core : Matrix (Option FieldType) (Option FieldType) ℤ,
      (∀ row, core row row = 0) ∧ (∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) ∧
      core * core.transpose = (Fintype.card FieldType : ℤ) • (1 : Matrix _ _ ℤ) ∧
      core.transpose = quadraticChar FieldType (-1) • core := by
  classical
  let char := quadraticChar FieldType
  let side := char (-1)
  let core : Matrix (Option FieldType) (Option FieldType) ℤ := fun row col =>
    match row, col with
    | none, none => 0
    | none, some _ => 1
    | some _, none => side
    | some left, some right => char (right - left)
  have signs : side = 1 ∨ side = -1 := quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)
  have square : side * side = 1 := by rcases signs with hh | hh <;> rw [hh] <;> norm_num
  have zeroSum (row : FieldType) : ∑ col : FieldType, char (col - row) = 0 := by
    simpa [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (-row)) (fun col => char col)).trans
        (quadraticChar_sum_zero oddChar)
  have diagSum (row : FieldType) : ∑ col : FieldType, char (col - row) * char (col - row) =
      (Fintype.card FieldType : ℤ) - 1 := by
    calc
      _ = ∑ col : FieldType, ((1 : ℤ) - if col = row then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro col _
        by_cases eq : col = row
        · simp [eq, char]
        · rw [if_neg eq, sub_zero, ← sq]; exact quadraticChar_sq_one (sub_ne_zero.mpr eq)
      _ = _ := by simp [Finset.sum_sub_distrib]
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · rintro (_ | row) <;> simp [core, char]
  · rintro (_ | row) (_ | col) different
    · exact (different rfl).elim
    · exact Or.inl rfl
    · exact signs
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun eq => different (congrArg some eq.symm)))
  · ext row col
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Fintype.sum_option]
    cases row with
    | none => cases col <;> simp [core, zeroSum]
    | some left => cases col with
      | none => simp [core, zeroSum]
      | some right =>
        by_cases same : left = right
        · subst right
          simp [core, square, diagSum]
        · have cross : ∑ col, char (col - left) * char (col - right) = -1 :=
            character_correlation oddChar left right same
          simp [core, square, same, cross]
  · ext row col
    cases row with
    | none => cases col with
      | none => change 0 = side * 0; simp
      | some right => change side = side * 1; simp
    | some left => cases col with
      | none => change 1 = side * side; exact square.symm
      | some right =>
        change char (left - right) = char (-1) * char (right - left)
        rw [← map_mul]; congr 1; ring

private lemma conference_entries {Index : Type*} [DecidableEq Index] {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1) :
    (∀ row col, (core + 1) row col = 1 ∨ (core + 1) row col = -1) ∧
    (∀ row col, (core - 1) row col = 1 ∨ (core - 1) row col = -1) := by
  constructor <;> intro row col <;> by_cases same : row = col
  · subst col; simp [diag]
  · simpa [Matrix.one_apply, same] using off row col same
  · subst col; simp [diag]
  · simpa [Matrix.one_apply, same] using off row col same

private lemma from_skew {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (skew : core.transpose = -core) :
    ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table := by
  apply reindex_witness size (core + 1) (conference_entries diag off).1
  simp only [Matrix.transpose_add, Matrix.transpose_one, add_mul, mul_add, gram,
    Matrix.one_mul, Matrix.mul_one]
  rw [skew, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  abel

private lemma from_symmetric {Index : Type*} [Fintype Index] [DecidableEq Index] {weight : ℕ}
    (size : Fintype.card Index = weight + 1) {core : Matrix Index Index ℤ}
    (diag : ∀ row, core row row = 0)
    (off : ∀ row col, row ≠ col → core row col = 1 ∨ core row col = -1)
    (gram : core * core.transpose = (weight : ℤ) • 1) (symm : core.transpose = core) :
    ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ, IsHadamardMatrix table := by
  obtain ⟨plus, minus⟩ := conference_entries diag off
  apply reindex_witness (Index := Index ⊕ Index) (by simp [size]; omega)
    (Matrix.fromBlocks (core + 1) (core - 1) (core - 1) (-(core + 1))) (doubled_signs plus minus)
  apply doubled_blocks
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, add_mul, mul_add,
      sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, gram]
    push_cast
    rw [show (2 : ℤ) * (weight : ℤ) + 2 = weight + weight + 1 + 1 by ring]
    simp only [add_smul, one_smul]
    abel
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, symm, add_mul,
      mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel

private lemma paley_orders {weight : ℕ} (power : IsPrimePow weight) (odd : weight % 2 = 1) :
    (weight % 4 = 3 →
      ∃ table : Matrix (Fin (weight + 1)) (Fin (weight + 1)) ℤ, IsHadamardMatrix table) ∧
    (weight % 4 = 1 →
      ∃ table : Matrix (Fin (2 * (weight + 1))) (Fin (2 * (weight + 1))) ℤ,
        IsHadamardMatrix table) := by
  classical
  obtain ⟨prime, exponent, hp, he, value⟩ := (isPrimePow_nat_iff weight).mp power
  let _ : Fact prime.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField prime exponent) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField prime exponent) = weight := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card prime exponent he.ne', value]
  have oddChar : ringChar (GaloisField prime exponent) ≠ 2 := by
    intro hh
    have parity := FiniteField.even_card_of_char_two hh
    omega
  obtain ⟨core, diag, off, gram, trans⟩ := paley_conference (GaloisField prime exponent) oddChar
  rw [card] at gram
  rw [quadraticChar_neg_one oddChar, card] at trans
  have size : Fintype.card (Option (GaloisField prime exponent)) = weight + 1 := by simp [card]
  constructor <;> intro modFour
  · rw [ZMod.χ₄_nat_three_mod_four modFour, neg_one_smul] at trans
    exact from_skew size diag off gram trans
  · rw [ZMod.χ₄_nat_one_mod_four modFour, one_smul] at trans
    exact from_symmetric size diag off gram trans

-- Four-row completion and Miyamoto from the cited OMA proof.
-- Here the signed entries of the completed integer array already give
-- the requested matrix. Only a permutation of the columns is needed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46b1bd83fcfcf3fc6d38b3858ffcad5913362623/proofs/oeis-a007299.R2.H1.lean#L1005-L1813 (via LTS Wiki)
lemma one_le_mul_self_of_ne_zero {m : ℤ} (h : m ≠ 0) : 1 ≤ m * m := by
  have h1 : 0 < m * m := mul_self_pos.mpr h
  omega

lemma four_le_mul_self_of_even {x : ℤ} (h2 : (2 : ℤ) ∣ x) (h0 : x ≠ 0) : 4 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h2
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

lemma sixteen_le_mul_self_of_four_dvd {x : ℤ} (h4 : (4 : ℤ) ∣ x) (h0 : x ≠ 0) : 16 ≤ x * x := by
  obtain ⟨m, rfl⟩ := h4
  have hm : m ≠ 0 := by rintro rfl; simp at h0
  nlinarith [one_le_mul_self_of_ne_zero hm]

/-- Classification of a column of `N`: even entries, pairwise congruent mod 4, squares summing to 16. -/
lemma four_types (w0 w1 w2 w3 : ℤ) (e0 : (2 : ℤ) ∣ w0) (e1 : (2 : ℤ) ∣ w1) (e2 : (2 : ℤ) ∣ w2)
    (e3 : (2 : ℤ) ∣ w3) (c1 : (4 : ℤ) ∣ w0 - w1) (c2 : (4 : ℤ) ∣ w0 - w2) (c3 : (4 : ℤ) ∣ w0 - w3)
    (hs : w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3 = 16) :
    (((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) ∨
    ((w0 = 2 ∨ w0 = -2) ∧ (w1 = 2 ∨ w1 = -2) ∧ (w2 = 2 ∨ w2 = -2) ∧ (w3 = 2 ∨ w3 = -2)) := by
  obtain ⟨v0, rfl⟩ := e0
  obtain ⟨v1, rfl⟩ := e1
  obtain ⟨v2, rfl⟩ := e2
  obtain ⟨v3, rfl⟩ := e3
  have hs' : v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 = 4 := by nlinarith
  have b0l : -2 ≤ v0 := by nlinarith [mul_self_nonneg (v0 + 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b0u : v0 ≤ 2 := by nlinarith [mul_self_nonneg (v0 - 2), mul_self_nonneg v1, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1l : -2 ≤ v1 := by nlinarith [mul_self_nonneg (v1 + 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b1u : v1 ≤ 2 := by nlinarith [mul_self_nonneg (v1 - 2), mul_self_nonneg v0, mul_self_nonneg v2, mul_self_nonneg v3]
  have b2l : -2 ≤ v2 := by nlinarith [mul_self_nonneg (v2 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b2u : v2 ≤ 2 := by nlinarith [mul_self_nonneg (v2 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v3]
  have b3l : -2 ≤ v3 := by nlinarith [mul_self_nonneg (v3 + 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  have b3u : v3 ≤ 2 := by nlinarith [mul_self_nonneg (v3 - 2), mul_self_nonneg v0, mul_self_nonneg v1, mul_self_nonneg v2]
  clear hs
  interval_cases v0 <;> interval_cases v1 <;> interval_cases v2 <;> interval_cases v3 <;> omega

/-- Two columns of the second type whose inner product is divisible by 4 have the same parity. -/
lemma parity_same (w0 w1 w2 w3 x0 x1 x2 x3 p : ℤ)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (g0 : x0 = 2 ∨ x0 = -2) (g1 : x1 = 2 ∨ x1 = -2) (g2 : x2 = 2 ∨ x2 = -2) (g3 : x3 = 2 ∨ x3 = -2)
    (h : 4 * p = w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3) (hd : (4 : ℤ) ∣ p) :
    w0 * w1 * w2 * w3 = x0 * x1 * x2 * x3 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases g0 with rfl | rfl <;> rcases g1 with rfl | rfl <;>
    rcases g2 with rfl | rfl <;> rcases g3 with rfl | rfl <;> omega

lemma cubeB (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h0 : w0 = 2 ∨ w0 = -2) (h1 : w1 = 2 ∨ w1 = -2) (h2 : w2 = 2 ∨ w2 = -2) (h3 : w3 = 2 ∨ w3 = -2)
    (hπ : w0 * w1 * w2 * w3 = -16 * σ) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

lemma cubeA (σ w0 w1 w2 w3 : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h : ((w0 = 4 ∨ w0 = -4) ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0) ∨ (w0 = 0 ∧ (w1 = 4 ∨ w1 = -4) ∧ w2 = 0 ∧ w3 = 0) ∨
      (w0 = 0 ∧ w1 = 0 ∧ (w2 = 4 ∨ w2 = -4) ∧ w3 = 0) ∨ (w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ (w3 = 4 ∨ w3 = -4))) :
    (σ * w0 + w1 + w2 + w3 = 4 ∨ σ * w0 + w1 + w2 + w3 = -4) ∧
    (σ * w0 - w1 + w2 - w3 = 4 ∨ σ * w0 - w1 + w2 - w3 = -4) ∧
    (σ * w0 + w1 - w2 - w3 = 4 ∨ σ * w0 + w1 - w2 - w3 = -4) ∧
    (σ * w0 - w1 - w2 + w3 = 4 ∨ σ * w0 - w1 - w2 + w3 = -4) := by
  rcases hσ with rfl | rfl <;>
    rcases h with ⟨h0 | h0, h1, h2, h3⟩ | ⟨h0, h1 | h1, h2, h3⟩ | ⟨h0, h1, h2 | h2, h3⟩ |
      ⟨h0, h1, h2, h3 | h3⟩ <;>
    subst h0 h1 h2 h3 <;> omega

lemma hallHs_gram (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ * (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases hσ with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

section Abstract

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Extension step: fewer than four pairwise orthogonal columns can always be extended. -/
lemma extend_orth (P : Matrix κ κ ℤ) (n : ℤ) (hκ : (Fintype.card κ : ℤ) = n)
    (hdiag : ∀ a, P a a = 4) (hrow : ∀ c, ∑ j, P c j * P c j = 4 * n)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c)
    (T : Finset κ) (hT : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → P c c' = 0) (hne : T.Nonempty)
    (hcard : T.card < 4) : ∃ j, j ∉ T ∧ ∀ c ∈ T, P c j = 0 := by
  by_contra hcon
  push_neg at hcon
  have hcardZ : (T.card : ℤ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hcard
  have hposZ : (0 : ℤ) < T.card := by exact_mod_cast hne.card_pos
  have keyT : ∀ j ∈ T, 16 ≤ ∑ c ∈ T, P c j * P c j := by
    intro j hj
    calc (16 : ℤ) = P j j * P j j := by rw [hdiag]; norm_num
      _ ≤ ∑ c ∈ T, P c j * P c j :=
        Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hj
  have key : ∀ j, 4 * (T.card : ℤ) ≤ ∑ c ∈ T, P c j * P c j := by
    intro j
    by_cases hj : j ∈ T
    · linarith [keyT j hj]
    · obtain ⟨c0, hc0, hne0⟩ := hcon j hj
      by_cases h4 : (4 : ℤ) ∣ P c0 j
      · have : 16 ≤ P c0 j * P c0 j := sixteen_le_mul_self_of_four_dvd h4 hne0
        have h2 : P c0 j * P c0 j ≤ ∑ c ∈ T, P c j * P c j :=
          Finset.single_le_sum (f := fun c => P c j * P c j) (fun c _ => mul_self_nonneg _) hc0
        linarith
      · have hall : ∀ c ∈ T, 4 ≤ P c j * P c j := by
          intro c hc
          apply four_le_mul_self_of_even (heven c j)
          intro h0
          by_cases hcc : c = c0
          · subst hcc; exact hne0 h0
          · have hcj : c ≠ j := fun h => hj (h ▸ hc)
            have hc0j : c0 ≠ j := fun h => hj (h ▸ hc0)
            have := htri c0 c j (Ne.symm hcc) hcj hc0j
            rw [hT c0 hc0 c hc (Ne.symm hcc), h0] at this
            simp at this
            exact h4 this
        calc 4 * (T.card : ℤ) = ∑ _c ∈ T, (4 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ c ∈ T, P c j * P c j := Finset.sum_le_sum hall
  have total : ∑ j, ∑ c ∈ T, P c j * P c j = 4 * n * T.card := by
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, nsmul_eq_mul]
    ring
  have lower : ∑ j : κ, (4 * (T.card : ℤ) + if j ∈ T then 16 - 4 * (T.card : ℤ) else 0) ≤
      ∑ j, ∑ c ∈ T, P c j * P c j := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · linarith [keyT j hj]
    · linarith [key j]
  rw [total, Finset.sum_add_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
    at lower
  rw [hκ] at lower
  nlinarith

end Abstract

lemma hallHs_row (σ : ℤ) (w : Fin 4 → ℤ) :
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 0 3 * w 3 =
      σ * w 0 + w 1 + w 2 + w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 1 3 * w 3 =
      σ * w 0 - w 1 + w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 2 3 * w 3 =
      σ * w 0 + w 1 - w 2 - w 3) ∧
    ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 0 * w 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 1 * w 1 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 2 * w 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) 3 3 * w 3 =
      σ * w 0 - w 1 - w 2 + w 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

section Abstract2

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Abstract completion: a matrix with the properties of `n I - Mᵀ M` factors as `Rᵀ R` with `R` a
`4 × n` matrix of ±1. -/
theorem exists_cube_factor (P : Matrix κ κ ℤ) (n : ℤ) (hn : 0 < n) (hκ : (Fintype.card κ : ℤ) = n)
    (hsym : ∀ a b, P a b = P b a) (hdiag : ∀ a, P a a = 4) (hsq : P * P = n • P)
    (heven : ∀ a b, (2 : ℤ) ∣ P a b)
    (htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c) :
    ∃ R : Matrix (Fin 4) κ ℤ, (∀ t j, R t j = 1 ∨ R t j = -1) ∧ Rᵀ * R = P := by
  have hrow : ∀ c, ∑ j, P c j * P c j = 4 * n := by
    intro c
    have h : ∑ j, P c j * P j c = n * 4 := by
      have := congrFun (congrFun hsq c) c
      simpa [Matrix.mul_apply, hdiag] using this
    calc ∑ j, P c j * P c j = ∑ j, P c j * P j c :=
          Finset.sum_congr rfl fun j _ => by rw [hsym j c]
      _ = 4 * n := by rw [h]; ring
  have hne : Nonempty κ := by
    rcases isEmpty_or_nonempty κ with h | h
    · exfalso
      have : (Fintype.card κ : ℤ) = 0 := by simp
      linarith
    · exact h
  obtain ⟨x0⟩ := hne
  have ext1 := extend_orth P n hκ hdiag hrow heven htri
  -- second column
  obtain ⟨x1, -, o1⟩ := ext1 {x0}
    (by intro c hc d hd hcd; simp at hc hd; exact absurd (hc.trans hd.symm) hcd)
    (by simp) (by simp)
  have e01 : P x0 x1 = 0 := o1 x0 (by simp)
  -- third column
  obtain ⟨x2, -, o2⟩ := ext1 {x0, x1}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_two (by norm_num))
  have e02 : P x0 x2 = 0 := o2 x0 (by simp)
  have e12 : P x1 x2 = 0 := o2 x1 (by simp)
  -- fourth column
  obtain ⟨x3, -, o3⟩ := ext1 {x0, x1, x2}
    (by
      intro c hc d hd hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hcd
        | assumption
        | (rw [hsym]; assumption))
    (by simp) (lt_of_le_of_lt Finset.card_le_three (by norm_num))
  have e03 : P x0 x3 = 0 := o3 x0 (by simp)
  have e13 : P x1 x3 = 0 := o3 x1 (by simp)
  have e23 : P x2 x3 = 0 := o3 x2 (by simp)
  set c : Fin 4 → κ := ![x0, x1, x2, x3] with hc
  have horth : ∀ a b, a ≠ b → P (c a) (c b) = 0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [hc, e01, e02, e12, e03, e13, e23, hsym x1 x0, hsym x2 x0, hsym x2 x1, hsym x3 x0,
          hsym x3 x1, hsym x3 x2]
  -- the matrix of the four chosen columns
  set N : Matrix κ (Fin 4) ℤ := Matrix.of fun j a => P j (c a) with hN
  have hPN : P * N = n • N := by
    ext j a
    have h := congrFun (congrFun hsq j) (c a)
    simpa [Matrix.mul_apply, hN] using h
  have hsymM : Pᵀ = P := by
    ext a b; exact hsym b a
  have hNP : Nᵀ * P = n • Nᵀ := by
    have := congrArg Matrix.transpose hPN
    rwa [Matrix.transpose_mul, hsymM, Matrix.transpose_smul] at this
  have hNN : Nᵀ * N = (4 * n) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext a b
    have h := congrFun (congrFun hsq (c a)) (c b)
    rw [Matrix.mul_apply] at h
    have e : ∀ j, P j (c a) * P j (c b) = P (c a) j * P j (c b) := fun j => by rw [hsym j (c a)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hN, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    rw [Finset.sum_congr rfl fun j _ => e j, h, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [hdiag, if_pos rfl]; ring
    · rw [horth a b hab, if_neg hab]; ring
  set Q : Matrix κ κ ℤ := (4 : ℤ) • P - N * Nᵀ with hQ
  have e1 : P * (N * Nᵀ) = n • (N * Nᵀ) := by
    rw [← Matrix.mul_assoc, hPN, Matrix.smul_mul]
  have e2 : N * Nᵀ * P = n • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, hNP, Matrix.mul_smul]
  have e3 : N * Nᵀ * (N * Nᵀ) = (4 * n) • (N * Nᵀ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, hNN, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hQQ : Q * Q = (4 * n) • Q := by
    rw [hQ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
    rw [hsq, e1, e2, e3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQsym : ∀ j k, Q j k = Q k j := by
    intro j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [hsym j k]
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hQnonneg : ∀ j, 0 ≤ Q j j := by
    intro j
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    have hpos : 0 ≤ ∑ k, Q j k * Q k j :=
      Finset.sum_nonneg fun k _ => by rw [hQsym k j]; exact mul_self_nonneg _
    rw [h] at hpos
    by_contra hneg
    push_neg at hneg
    nlinarith
  have htrace : ∑ j, Q j j = 0 := by
    have t1 : ∑ j, (N * Nᵀ) j j = 16 * n := by
      have := Matrix.trace_mul_comm N Nᵀ
      simp only [Matrix.trace, Matrix.diag_apply] at this
      rw [this, hNN]
      simp [Matrix.smul_apply, Fin.sum_univ_four]
      ring
    have t0 : ∀ j, Q j j = 16 - (N * Nᵀ) j j := by
      intro j
      rw [hQ, Matrix.sub_apply, Matrix.smul_apply, hdiag]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => t0 j, Finset.sum_sub_distrib, t1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hκ]; ring
  have hQdiag0 : ∀ j, Q j j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hQnonneg j).mp htrace j (Finset.mem_univ j)
  have hQ0 : ∀ j k, Q j k = 0 := by
    intro j k
    have h := congrFun (congrFun hQQ j) j
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, smul_eq_mul, hQdiag0, mul_zero] at h
    have hnn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Q j k * Q k j := fun k _ => by
      rw [hQsym k j]; exact mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h k (Finset.mem_univ k)
    rw [hQsym k j] at this
    exact mul_self_eq_zero.mp this
  have h4P : ∀ j k, 4 * P j k = ∑ a, N j a * N k a := by
    intro j k
    have := hQ0 j k
    simp only [hQ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply] at this
    linarith
  -- arithmetic of a column of N
  have hNapp : ∀ j a, N j a = P j (c a) := fun j a => rfl
  have hNev : ∀ j a, (2 : ℤ) ∣ N j a := fun j a => heven j (c a)
  have hNcong : ∀ j a b, (4 : ℤ) ∣ N j a - N j b := by
    intro j a b
    rw [hNapp, hNapp]
    by_cases hab : a = b
    · subst hab; simp
    · have hcab : c a ≠ c b := fun h => by
        have := horth a b hab
        rw [h, hdiag] at this
        norm_num at this
      by_cases hja : j = c a
      · subst hja; rw [hdiag, horth a b hab]; norm_num
      · by_cases hjb : j = c b
        · subst hjb; rw [hdiag, hsym (c b) (c a), horth a b hab]; norm_num
        · have h := htri (c a) (c b) j hcab (Ne.symm hjb) (Ne.symm hja)
          rw [horth a b hab, hsym (c b) j, hsym (c a) j] at h
          have h2 := heven j (c b)
          omega
  have hNsq : ∀ j, N j 0 * N j 0 + N j 1 * N j 1 + N j 2 * N j 2 + N j 3 * N j 3 = 16 := by
    intro j
    have := h4P j j
    rw [hdiag, Fin.sum_univ_four] at this
    linarith
  have htype := fun j => four_types (N j 0) (N j 1) (N j 2) (N j 3) (hNev j 0) (hNev j 1)
    (hNev j 2) (hNev j 3) (hNcong j 0 1) (hNcong j 0 2) (hNcong j 0 3) (hNsq j)
  -- all columns of the second type have the same parity
  have hpar : ∀ j k,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) →
      ((N k 0 = 2 ∨ N k 0 = -2) ∧ (N k 1 = 2 ∨ N k 1 = -2) ∧ (N k 2 = 2 ∨ N k 2 = -2) ∧
        (N k 3 = 2 ∨ N k 3 = -2)) →
      N j 0 * N j 1 * N j 2 * N j 3 = N k 0 * N k 1 * N k 2 * N k 3 := by
    intro j k hj hk
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hc0 : ∀ i, (N i 0 = 2 ∨ N i 0 = -2) → i ≠ c 0 := by
        intro i hi h
        rw [h, hNapp, hdiag] at hi
        norm_num at hi
      have h := htri (c 0) j k (Ne.symm (hc0 j hj.1)) hjk (Ne.symm (hc0 k hk.1))
      rw [hsym (c 0) j, hsym (c 0) k, ← hNapp, ← hNapp] at h
      have hd : (4 : ℤ) ∣ P j k := by
        rcases hj.1 with e | e <;> rcases hk.1 with f | f <;> rw [e, f] at h <;> omega
      have h4 := h4P j k
      rw [Fin.sum_univ_four] at h4
      exact parity_same _ _ _ _ _ _ _ _ (P j k) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hk.1 hk.2.1
        hk.2.2.1 hk.2.2.2 h4 hd
  obtain ⟨σ, hσ, hσB⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ j,
      ((N j 0 = 2 ∨ N j 0 = -2) ∧ (N j 1 = 2 ∨ N j 1 = -2) ∧ (N j 2 = 2 ∨ N j 2 = -2) ∧
        (N j 3 = 2 ∨ N j 3 = -2)) → N j 0 * N j 1 * N j 2 * N j 3 = -16 * σ := by
    by_cases hex : ∃ j0, ((N j0 0 = 2 ∨ N j0 0 = -2) ∧ (N j0 1 = 2 ∨ N j0 1 = -2) ∧
        (N j0 2 = 2 ∨ N j0 2 = -2) ∧ (N j0 3 = 2 ∨ N j0 3 = -2))
    · obtain ⟨j0, hj0⟩ := hex
      have hprod : N j0 0 * N j0 1 * N j0 2 * N j0 3 = 16 ∨
          N j0 0 * N j0 1 * N j0 2 * N j0 3 = -16 := by
        obtain ⟨h0, h1, h2, h3⟩ := hj0
        rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;>
          rcases h3 with e3 | e3 <;> rw [e0, e1, e2, e3] <;> norm_num
      rcases hprod with hp | hp
      · exact ⟨-1, Or.inr rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
      · exact ⟨1, Or.inl rfl, fun j hj => by rw [hpar j j0 hj hj0, hp]; norm_num⟩
    · exact ⟨1, Or.inl rfl, fun j hj => absurd ⟨j, hj⟩ hex⟩
  have hcol : ∀ j,
      (σ * N j 0 + N j 1 + N j 2 + N j 3 = 4 ∨ σ * N j 0 + N j 1 + N j 2 + N j 3 = -4) ∧
      (σ * N j 0 - N j 1 + N j 2 - N j 3 = 4 ∨ σ * N j 0 - N j 1 + N j 2 - N j 3 = -4) ∧
      (σ * N j 0 + N j 1 - N j 2 - N j 3 = 4 ∨ σ * N j 0 + N j 1 - N j 2 - N j 3 = -4) ∧
      (σ * N j 0 - N j 1 - N j 2 + N j 3 = 4 ∨ σ * N j 0 - N j 1 - N j 2 + N j 3 = -4) := by
    intro j
    rcases htype j with hA | hB
    · exact cubeA σ _ _ _ _ hσ hA
    · exact cubeB σ _ _ _ _ hσ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 (hσB j hB)
  -- the four new rows
  set R4 : Matrix (Fin 4) κ ℤ := (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) * Nᵀ with hR4
  have hR4app : ∀ t j, R4 t j = (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 0 * N j 0 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 1 * N j 1 +
      (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 2 * N j 2 + (!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ) t 3 * N j 3 := by
    intro t j
    rw [hR4, Matrix.mul_apply, Fin.sum_univ_four]
    rfl
  have hR4val : ∀ t j, R4 t j = 4 ∨ R4 t j = -4 := by
    intro t j
    obtain ⟨c0, c1, c2, c3⟩ := hcol j
    obtain ⟨r0, r1, r2, r3⟩ := hallHs_row σ (fun a => N j a)
    fin_cases t
    · change R4 0 j = 4 ∨ R4 0 j = -4
      rw [hR4app, r0]; exact c0
    · change R4 1 j = 4 ∨ R4 1 j = -4
      rw [hR4app, r1]; exact c1
    · change R4 2 j = 4 ∨ R4 2 j = -4
      rw [hR4app, r2]; exact c2
    · change R4 3 j = 4 ∨ R4 3 j = -4
      rw [hR4app, r3]; exact c3
  refine ⟨Matrix.of fun t j => R4 t j / 4, fun t j => ?_, ?_⟩
  · show R4 t j / 4 = 1 ∨ R4 t j / 4 = -1
    rcases hR4val t j with h | h <;> rw [h] <;> norm_num
  · have hR4R : ∀ t j, R4 t j = 4 * (R4 t j / 4) := by
      intro t j
      rcases hR4val t j with h | h <;> rw [h] <;> norm_num
    have hm : R4ᵀ * R4 = (4 : ℤ) • (N * Nᵀ) := by
      rw [hR4, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((!![σ, 1, 1, 1; σ, -1, 1, -1; σ, 1, -1, -1; σ, -1, -1, 1] : Matrix (Fin 4) (Fin 4) ℤ))ᵀ, hallHs_gram σ hσ, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    ext j k
    have h16 := congrFun (congrFun hm j) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h16
    rw [← h4P j k] at h16
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have e2 : ∑ t, R4 t j * R4 t k = 16 * ∑ t, (R4 t j / 4) * (R4 t k / 4) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      conv_lhs => rw [hR4R t j, hR4R t k]
      ring
    linarith

end Abstract2

/-- **Completion, four rows short (integer form).** -/
theorem hadOrder_of_int_partial_four {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) (hc : Fintype.card ι + 4 = n) (h4 : 4 ∣ n) :
    ∃ table : Matrix (Fin n) (Fin n) ℤ, IsHadamardMatrix table := by
  have hsq1 : ∀ i j, M i j * M i j = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  set P : Matrix (Fin n) (Fin n) ℤ := (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - Mᵀ * M with hP
  have hPapp : ∀ a b, P a b = (if a = b then (n : ℤ) else 0) - ∑ r, M r a * M r b := by
    intro a b
    rw [hP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcZ : (Fintype.card ι : ℤ) + 4 = n := by exact_mod_cast hc
  have h4Z : (4 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h4
  have hn : (0 : ℤ) < n := by
    have : (0 : ℤ) ≤ Fintype.card ι := Int.natCast_nonneg _
    linarith
  have hsym : ∀ a b, P a b = P b a := by
    intro a b
    rw [hPapp, hPapp]
    congr 1
    · by_cases h : a = b
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    · exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hdiag : ∀ a, P a a = 4 := by
    intro a
    rw [hPapp, if_pos rfl]
    simp only [hsq1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hMM : Mᵀ * M * (Mᵀ * M) = (n : ℤ) • (Mᵀ * M) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  have hsq : P * P = (n : ℤ) • P := by
    rw [hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
    rw [hMM]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heven : ∀ a b, (2 : ℤ) ∣ P a b := by
    intro a b
    have hs : (2 : ℤ) ∣ ∑ r, (M r a * M r b + 1) := Finset.dvd_sum fun r _ => by
      rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rw [h, g] <;> norm_num
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    rw [hPapp]
    have hn2 : (2 : ℤ) ∣ (n : ℤ) := Dvd.dvd.trans (by norm_num) h4Z
    split_ifs <;> omega
  have htri : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → (4 : ℤ) ∣ P a b + P b c + P a c := by
    intro a b c hab hbc hac
    have hs : (4 : ℤ) ∣ ∑ r, (M r a * M r b + M r b * M r c + M r a * M r c + 1) :=
      Finset.dvd_sum fun r _ => by
        rcases h1 r a with h | h <;> rcases h1 r b with g | g <;> rcases h1 r c with f | f <;>
          rw [h, g, f] <;> norm_num
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    rw [hPapp, hPapp, hPapp, if_neg hab, if_neg hbc, if_neg hac]
    omega
  obtain ⟨R, hR1, hR2⟩ := exists_cube_factor P n hn (by simp) hsym hdiag hsq heven htri
  -- assemble the square matrix
  set F : Matrix (ι ⊕ Fin 4) (Fin n) ℤ :=
    Matrix.of fun s j => Sum.elim (fun i => M i j) (fun t => R t j) s with hF
  have hFF : ∀ a b, ∑ s, F s a * F s b = if a = b then (n : ℤ) else 0 := by
    intro a b
    rw [Fintype.sum_sum_type]
    have hR := congrFun (congrFun hR2 a) b
    rw [Matrix.mul_apply] at hR
    simp only [Matrix.transpose_apply] at hR
    simp only [hF, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hR, hPapp]
    ring
  have hFentry : ∀ s a, F s a = 1 ∨ F s a = -1 := by
    intro s a
    rcases s with i | t
    · exact h1 i a
    · exact hR1 t a
  let e : ι ⊕ Fin 4 ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_fin]; exact hc)
  refine ⟨Matrix.of fun a k => F (e.symm k) a, fun a k => hFentry (e.symm k) a, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  rw [Equiv.sum_comp e.symm (fun s => F s a * F s b), hFF]
  split_ifs <;> simp

/-- Completion, four rows short, for an arbitrary finite column type. -/
theorem hadOrder_of_int_partial_four' {ρ κ : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (M : Matrix ρ κ ℤ) (h1 : ∀ i j, M i j = 1 ∨ M i j = -1)
    (h2 : M * Mᵀ = (n : ℤ) • (1 : Matrix ρ ρ ℤ)) (hρ : Fintype.card ρ + 4 = n)
    (hκ : Fintype.card κ = n) (h4 : 4 ∣ n) : ∃ table : Matrix (Fin n) (Fin n) ℤ, IsHadamardMatrix table := by
  let e := Fintype.equivFinOfCardEq hκ
  refine hadOrder_of_int_partial_four (M.submatrix id e.symm) (fun i j => h1 _ _) ?_ hρ h4
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, h2]

theorem hadOrder_of_decoupled {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (hs : Fintype.card ι = 2 * s) (U V : Matrix ι ι ℤ) (C0 : Matrix ι (Fin 4) ℤ)
    (hA : ∀ i j, U i j + V i j = 1 ∨ U i j + V i j = -1)
    (hB : ∀ i j, U i j - V i j = 1 ∨ U i j - V i j = -1)
    (hC : ∀ i t, C0 i t = 1 ∨ C0 i t = -1)
    (hV : V * Vᵀ = ((s : ℤ) + 1) • (1 : Matrix ι ι ℤ))
    (hU : (2 : ℤ) • (U * Uᵀ) + C0 * C0ᵀ = (2 * (s : ℤ) + 2) • (1 : Matrix ι ι ℤ)) :
    ∃ table : Matrix (Fin (4 * s + 4)) (Fin (4 * s + 4)) ℤ, IsHadamardMatrix table := by
  have hVe : ∀ i k, ∑ j, V i j * V k j = ((s : ℤ) + 1) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hV i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have hUe : ∀ i k, 2 * ∑ j, U i j * U k j + ∑ t, C0 i t * C0 k t =
      (2 * (s : ℤ) + 2) * (if i = k then 1 else 0) := by
    intro i k
    have := congrFun (congrFun hU i) k
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.one_apply] at this
    simp only [Matrix.transpose_apply, smul_eq_mul] at this
    exact this
  have same : ∀ i k, ∑ j, (U i j + V i j) * (U k j + V k j) + ∑ j, (U i j - V i j) * (U k j - V k j) =
      2 * ∑ j, U i j * U k j + 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have cross : ∀ i k, ∑ j, (U i j + V i j) * (U k j - V k j) + ∑ j, (U i j - V i j) * (U k j + V k j) =
      2 * ∑ j, U i j * U k j - 2 * ∑ j, V i j * V k j := by
    intro i k
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  set M : Matrix (ι ⊕ ι) (Fin 4 ⊕ (ι ⊕ ι)) ℤ := Matrix.of fun r c =>
    Sum.elim
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j + V i j) (fun j => U i j - V i j)) c)
      (fun i => Sum.elim (fun t => C0 i t)
        (Sum.elim (fun j => U i j - V i j) (fun j => U i j + V i j)) c) r with hM
  refine hadOrder_of_int_partial_four' M ?_ ?_ ?_ ?_ ⟨s + 1, by ring⟩
  · rintro (i | i) (t | j | j) <;> simp only [hM, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hC i t
    · exact hA i j
    · exact hB i j
    · exact hC i t
    · exact hB i j
    · exact hA i j
  · ext r r'
    rcases r with i | i <;> rcases r' with k | k <;>
      simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_zero]
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
    · have h1 := cross i k
      have h2 := hUe i k
      have h3 := hVe i k
      linarith
    · have h1 := cross k i
      have h2 := hUe i k
      have h3 := hVe i k
      have e1 : ∑ j, (U i j - V i j) * (U k j + V k j) = ∑ j, (U k j + V k j) * (U i j - V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e2 : ∑ j, (U i j + V i j) * (U k j - V k j) = ∑ j, (U k j - V k j) * (U i j + V i j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : ∑ j, U k j * U i j = ∑ j, U i j * U k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e4 : ∑ j, V k j * V i j = ∑ j, V i j * V k j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    · have h1 := same i k
      have h2 := hUe i k
      have h3 := hVe i k
      push_cast
      split_ifs at h2 h3 ⊢ <;> linarith
  · rw [Fintype.card_sum, hs]; ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hs]; ring

lemma int_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℤ) (n : ℤ)
    (hn : n ≠ 0) (h : K * Kᵀ = n • (1 : Matrix ι ι ℤ)) : Kᵀ * K = n • (1 : Matrix ι ι ℤ) := by
  set Kq : Matrix ι ι ℚ := K.map (Int.cast : ℤ → ℚ) with hKq
  have hq : Kq * Kqᵀ = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
    have h2 := congrArg (Int.cast : ℤ → ℚ) this
    push_cast at h2
    exact h2
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h1 : Kq * (((n : ℚ)⁻¹) • Kqᵀ) = 1 := by
    rw [Matrix.mul_smul, hq, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have h2 : (((n : ℚ)⁻¹) • Kqᵀ) * Kq = 1 := mul_eq_one_comm.mp h1
  have h3 : Kqᵀ * Kq = (n : ℚ) • (1 : Matrix ι ι ℚ) := by
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hnq, one_smul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hKq, Matrix.map_apply] at this ⊢
  have key : ((∑ k, K k i * K k j : ℤ) : ℚ) = ((n * (if i = j then (1 : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    exact this
  exact_mod_cast key

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section FieldChar

variable {chiZ : F → ℤ} (hchiZ : ∀ x : F, chiZ x = quadraticChar F x)

include hchiZ

lemma chiZ_cases {a : F} (ha : a ≠ 0) : chiZ a = 1 ∨ chiZ a = -1 := by
  rw [hchiZ]
  exact quadraticChar_dichotomy ha

lemma chiZ_mul_self {a : F} (ha : a ≠ 0) : chiZ a * chiZ a = 1 := by
  rcases chiZ_cases hchiZ ha with h | h <;> rw [h] <;> norm_num

lemma chiZ_corr (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ y : F, chiZ (a - y) * chiZ (b - y) = -1 := by
  simp_rw [hchiZ]
  have different : -a ≠ -b := by
    intro h
    apply hab
    simpa only [neg_neg] using congrArg (fun z : F => -z) h
  have h := character_correlation hF (-a) (-b) different
  rw [← Equiv.sum_comp (Equiv.neg F)
    (fun y => quadraticChar F (y - -a) * quadraticChar F (y - -b))] at h
  simpa only [Equiv.neg_apply, neg_sub_neg] using h

lemma chiZ_corr_self (a : F) :
    ∑ y : F, chiZ (a - y) * chiZ (a - y) = (Fintype.card F : ℤ) - 1 := by
  simp_rw [hchiZ]
  calc
    _ = ∑ y : F, ((1 : ℤ) - if y = a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y = a
      · simp [h]
      · rw [if_neg h, sub_zero, ← sq]
        exact quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))
    _ = _ := by simp [Finset.sum_sub_distrib]

/-- Gram matrix of the core `𝒞 x y = χ(x - y)` on the nonzero elements. -/
lemma core_gram (hF : ringChar F ≠ 2) (x y : {x : F // x ≠ 0}) :
    ∑ z : {z : F // z ≠ 0}, chiZ (x.1 - z.1) * chiZ (y.1 - z.1) =
      if x = y then (Fintype.card F : ℤ) - 2 else -1 - chiZ x.1 * chiZ y.1 := by
  have key := Fintype.sum_eq_add_sum_subtype_ne (fun z : F => chiZ (x.1 - z) * chiZ (y.1 - z)) 0
  simp only [sub_zero] at key
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    rw [chiZ_corr_self hchiZ, chiZ_mul_self hchiZ x.2] at key
    linarith
  · rw [if_neg hxy]
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [chiZ_corr hchiZ hF hne] at key
    linarith

end FieldChar

/-- **Miyamoto's theorem** (via the decoupled form): a finite field of odd order `q` and a Hadamard
matrix of order `q - 1` give a Hadamard matrix of order `4q`. -/
theorem hadOrder_miyamoto (hF : ringChar F ≠ 2) (hK : ∃ table : Matrix (Fin (Fintype.card F - 1)) (Fin (Fintype.card F - 1)) ℤ, IsHadamardMatrix table) :
    ∃ table : Matrix (Fin (4 * Fintype.card F)) (Fin (4 * Fintype.card F)) ℤ, IsHadamardMatrix table := by
  classical
  obtain ⟨chiZ, hchiZ⟩ : ∃ chiZ : F → ℤ, ∀ x : F, chiZ x = quadraticChar F x := ⟨_, fun _ => rfl⟩
  have hcard0 : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
    simp [Fintype.card_subtype_compl]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  set s := Fintype.card F - 1 with hs
  obtain ⟨K0, hK0e, hK0g⟩ := hK
  have hsq : (Fintype.card F : ℤ) = (s : ℤ) + 1 := by
    have : Fintype.card F = s + 1 := by omega
    exact_mod_cast this
  let e : {x : F // x ≠ 0} ≃ Fin s := Fintype.equivFinOfCardEq hcard0
  set K : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := K0.submatrix e e with hKdef
  have hKe : ∀ x y, K x y = 1 ∨ K x y = -1 := fun x y => hK0e _ _
  have hKK : K * Kᵀ = (s : ℤ) • (1 : Matrix _ _ ℤ) := by
    rw [hKdef, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hK0g]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff]
  -- the two matrices and the border
  set Cc : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℤ := Matrix.of fun x y => chiZ (x.1 - y.1)
    with hCc
  have hCc_diag : ∀ x, Cc x x = 0 := fun x => by simp [hCc, hchiZ]
  have hCc_off : ∀ x y, x ≠ y → (Cc x y = 1 ∨ Cc x y = -1) := fun x y hxy => by
    have : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hxy (Subtype.ext h)
    simpa [hCc] using chiZ_cases hchiZ this
  have hCcG : ∀ x y, ∑ z, Cc x z * Cc y z =
      if x = y then (s : ℤ) - 1 else -1 - chiZ x.1 * chiZ y.1 := by
    intro x y
    have := core_gram hchiZ hF x y
    simp only [hCc, Matrix.of_apply]
    rw [this, hsq]
    split_ifs <;> ring
  have hs0 : s ≠ 0 := by
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hsZ : (s : ℤ) ≠ 0 := by exact_mod_cast hs0
  have hKtK : Kᵀ * K = (s : ℤ) • (1 : Matrix _ _ ℤ) := int_transpose_mul_self K s hsZ hKK
  set U : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks Cc 0 0 Cc with hU
  set V : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) ℤ :=
    Matrix.fromBlocks 1 K (-Kᵀ) 1 with hV
  set C0 : Matrix ({x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) (Fin 4) ℤ := Matrix.of fun r =>
    Sum.elim (fun x => ![1, 1, chiZ x.1, chiZ x.1]) (fun x => ![1, -1, chiZ x.1, -chiZ x.1]) r
    with hC0
  have hres := hadOrder_of_decoupled (ι := {x : F // x ≠ 0} ⊕ {x : F // x ≠ 0}) s
    (by rw [Fintype.card_sum, hcard0]; ring) U V C0 ?_ ?_ ?_ ?_ ?_
  · have e4 : 4 * s + 4 = 4 * Fintype.card F := by omega
    rwa [e4] at hres
  · -- U + V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · simpa [hU, hV] using hKe x y
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- U - V
    rintro (x | x) (y | y)
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
    · rcases hKe x y with h | h <;> simp [hU, hV, h]
    · rcases hKe y x with h | h <;> simp [hU, hV, h]
    · by_cases hxy : x = y
      · subst hxy; simp [hU, hV, hCc_diag]
      · rcases hCc_off x y hxy with h | h <;> simp [hU, hV, h, Matrix.one_apply_ne hxy]
  · -- C0 entries
    rintro (x | x) t <;> fin_cases t <;> rcases chiZ_cases hchiZ x.2 with h | h <;> simp [hC0, h]
  · -- V Vᵀ
    rw [hV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hKK, hKtK, smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [add_smul, one_smul, add_comm]
    · abel
    · abel
    · rw [add_smul, one_smul]
  · -- 2 U Uᵀ + C0 C0ᵀ
    ext r r'
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_four]
    rcases r with x | x <;> rcases r' with y | y <;>
      simp only [hU, hC0, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hCcG, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring
    · ring
    · ring
    · by_cases hxy : x = y
      · subst hxy
        have := chiZ_mul_self hchiZ x.2
        rw [if_pos rfl, if_pos rfl]
        nlinarith
      · simp only [if_neg hxy]; ring

end Field

private lemma double_pow {m : ℕ}
    (h : ∃ M : Matrix (Fin m) (Fin m) ℤ, IsHadamardMatrix M) (b : ℕ) :
    ∃ M : Matrix (Fin (2 ^ b * m)) (Fin (2 ^ b * m)) ℤ, IsHadamardMatrix M := by
  induction b with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ b ih =>
    obtain ⟨M, hM⟩ := ih
    rw [pow_succ', mul_assoc]
    exact doubling hM

/-- A base of order 4j suffices for every prime power q with
    q - 1 = 2^b · 4j and q congruent to 1 modulo 4. -/
theorem miyamoto_of_odd_base {q b j : ℕ} (hq : IsPrimePow q) (hm : q % 4 = 1)
    (shape : q - 1 = 2 ^ b * (4 * j))
    (base : ∃ M : Matrix (Fin (4 * j)) (Fin (4 * j)) ℤ, IsHadamardMatrix M) :
    ∃ M : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ, IsHadamardMatrix M := by
  classical
  obtain ⟨p, e, hp, he, value⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  have card : Fintype.card (GaloisField p e) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne', value]
  have oddChar : ringChar (GaloisField p e) ≠ 2 := by
    intro hh
    have parity := FiniteField.even_card_of_char_two hh
    omega
  have lift := hadOrder_miyamoto (F := GaloisField p e) oddChar
  rw [card] at lift
  apply lift
  rw [shape]
  exact double_pow base b

def H1 : Prop :=
  ∀ q : ℕ, 500 < q → Odd q → ¬ IsPrimePow q →
    ¬ IsPrimePow (4 * q - 1) → ¬ IsPrimePow (2 * q - 1) →
    ∃ M : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ, IsHadamardMatrix M

def H2 : Prop :=
  ∀ q : ℕ, 500 < q → IsPrimePow q → q % 4 = 3 →
    ¬ IsPrimePow (4 * q - 1) → ¬ IsPrimePow (2 * q - 1) →
    ∃ M : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ, IsHadamardMatrix M

def H3 : Prop :=
  ∀ q b j : ℕ, 500 < q → IsPrimePow q → q % 4 = 1 →
    ¬ IsPrimePow (4 * q - 1) → ¬ IsPrimePow (2 * q - 1) →
    q - 1 = 2 ^ b * (4 * j) → Odd j → j ≤ 500 →
    ¬ IsPrimePow (4 * j - 1) → ¬ IsPrimePow (2 * j - 1) →
    ∃ M : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ, IsHadamardMatrix M

/-- The finite list of small residual orders suffices for the entire third step. -/
theorem h3_of_small (small : ∀ j : Fin 501, Odd j.val →
    ¬ IsPrimePow (4 * j.val - 1) → ¬ IsPrimePow (2 * j.val - 1) →
    ∃ M : Matrix (Fin (4 * j.val)) (Fin (4 * j.val)) ℤ, IsHadamardMatrix M) : H3 := by
  intro q b j _ power hm _ _ shape odd bounded no₄ no₂
  apply miyamoto_of_odd_base power hm shape
  exact small ⟨j, by omega⟩ odd no₄ no₂

theorem main : H1 → H2 → H3 → OMA.R_oeis_a007299_R1_H1_R1.H4 := by
  intro h1 h2 h3 q
  induction q using Nat.strong_induction_on with
  | h q earlier =>
    intro large odd no₄ no₂
    by_cases power : IsPrimePow q
    · have parity := Nat.odd_iff.mp odd
      by_cases hm : q % 4 = 3
      · exact h2 q large power hm no₄ no₂
      have one : q % 4 = 1 := by omega
      obtain ⟨b, j, oddj, factored⟩ :=
        Nat.exists_eq_two_pow_mul_odd (show (q - 1) / 4 ≠ 0 by omega)
      have shape : q - 1 = 2 ^ b * (4 * j) := by
        calc
          q - 1 = 4 * ((q - 1) / 4) := by omega
          _ = 2 ^ b * (4 * j) := by rw [factored]; ring
      have below : j < q := by
        have le : j ≤ 2 ^ b * j := Nat.le_mul_of_pos_left j (by positivity)
        omega
      have parityj := Nat.odd_iff.mp oddj
      by_cases p4 : IsPrimePow (4 * j - 1)
      · apply miyamoto_of_odd_base power one shape
        have base := (paley_orders p4 (by omega)).1 (by omega)
        rwa [show 4 * j - 1 + 1 = 4 * j by omega] at base
      by_cases p2 : IsPrimePow (2 * j - 1)
      · apply miyamoto_of_odd_base power one shape
        have base := (paley_orders p2 (by omega)).2 (by omega)
        rwa [show 2 * (2 * j - 1 + 1) = 4 * j by omega] at base
      by_cases bounded : j ≤ 500
      · exact h3 q b j large power one no₄ no₂ shape oddj bounded p4 p2
      exact miyamoto_of_odd_base power one shape
        (earlier j below (by omega) oddj p4 p2)
    · exact h1 q large odd power no₄ no₂

end OMA.R_oeis_a007299_R1_H1_R1_H4_R1
